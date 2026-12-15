use std::collections::{HashMap, HashSet};
use std::time::Instant;

use serde::Serialize;

use crate::data::ast::{Decl, Expr, Program, Visibility};
use crate::data::error::MetelError;
use crate::data::error::TypeErrorCode;
use crate::data::typed_ast::{TypedDecl, TypedModule, TypedModuleGraph};
use crate::identity::FrozenIdentity;
use crate::identity::symbols::Namespace;
use crate::pipeline::name_resolution::name_resolver::{GlobTier, ResolvedNames};
use crate::pipeline::parsing::module_loader::LoadedModule;
use crate::pipeline::path_normalization::NormalizedModuleGraph;
use crate::pipeline::type_checking::type_engine::{
    GenericBound, InferContext, InferType, Substitution, TypeDefinitionRegistry, TypeScheme,
    TypeVar, TypeVarGenerator, generalize_with_names,
};

mod callable_call;
pub(crate) mod chain_arity;
mod closure_uses;
mod construction;
mod construction_call;
mod conversions;
mod handoff;
mod inference;
mod keyword_binding;
pub(crate) use inference::impl_aspect_param_name;
mod object_safety;
mod projections;
mod registry;
mod signature_advice;

#[derive(Clone, Copy, Default)]
pub struct GenericBodyOptions<'a> {
    pub expected_ret: Option<&'a crate::data::types::Type>,
    pub capture_types: &'a [crate::data::typed_ast::CaptureType],
    /// The types the call passes for the callee's evidence parameters, in the order of
    /// `TypeScheme::evidence_positions` (RFC-0282 decision 1, metel-core#2482).
    pub type_arguments: &'a [crate::data::types::Type],
}
pub mod type_engine;

type SchemeEnv = HashMap<String, TypeScheme>;
/// A module's schemes keyed by the declaration they belong to, built beside the name-keyed
/// [`SchemeEnv`] so construction can read a scheme through the binding a use site resolved to.
type SchemeIds = HashMap<crate::identity::BindingId, TypeScheme>;
type DeferredGlobConflicts = HashMap<String, Vec<Vec<String>>>;

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct TypecheckPhaseTimings {
    pub registry_ns: u64,
    pub inference_ns: u64,
    pub solve_ns: u64,
    pub scheme_env_ns: u64,
    pub construction_ns: u64,
    pub finalize_ns: u64,
    pub solve_calls: u64,
    pub constraints_processed: u64,
}

#[derive(Debug, Clone)]
struct CheckImplReport {
    typed_decls: Vec<TypedDecl>,
    scheme_env: SchemeEnv,
    scheme_ids: SchemeIds,
    registry: TypeDefinitionRegistry,
    timings: TypecheckPhaseTimings,
}

#[allow(dead_code)] // public profiling API for benchmark workflows
#[derive(Debug)]
pub struct CheckGraphReport {
    pub graph: TypedModuleGraph,
    pub timings: TypecheckPhaseTimings,
    /// Non-fatal diagnostics emitted while checking the graph.
    pub warnings: Vec<String>,
    /// What the checker's own scan of closure bodies found wanting (closures legality-8 and legality-25): a
    /// consumed capture without `once`, a write to a capture without `var`. The move check judges the same
    /// uses on typed trees, and is the one that reports them when it runs; a caller that does not run it
    /// reports the first of these, which is what the checker used to do itself.
    pub capability_diagnostics: Vec<MetelError>,
}

thread_local! {
    static CAPABILITY_DIAGNOSTICS: std::cell::RefCell<Vec<MetelError>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Set aside a diagnostic of the closure-capability scan. See [`CheckGraphReport::capability_diagnostics`].
pub(super) fn defer_capability_diagnostic(error: MetelError) {
    CAPABILITY_DIAGNOSTICS.with(|diagnostics| diagnostics.borrow_mut().push(error));
}

fn take_capability_diagnostics() -> Vec<MetelError> {
    CAPABILITY_DIAGNOSTICS.with(|diagnostics| std::mem::take(&mut *diagnostics.borrow_mut()))
}

// ── ScopedEnv ─────────────────────────────────────────────────────────────────

/// A single resolved import binding, tracking the source module for conflict
/// reporting. Used by `ScopedEnv` and by #177 (T0011 conflict detection).
#[allow(dead_code, clippy::large_enum_variant)]
enum Binding {
    /// Unambiguous: one scheme from one source module.
    Single {
        scheme: TypeScheme,
        source: ModulePath,
    },
    /// Conflicting glob imports both export the same name.
    /// Deferred error: T0011 fires when the name is looked up.
    Conflict { sources: Vec<ModulePath> },
}

/// Per-module import scope, seeded imports-first then local declarations.
/// Used to build the `SchemeEnv` passed to `check_impl`. (#177 will use this.)
#[allow(dead_code)]
type ScopedEnv = HashMap<String, Binding>;

struct FunGeneralization {
    name: String,
    /// The declaration's span: the key `FrozenIdentity::binding_spans` records its binder under.
    span: crate::data::ast::Span,
    fun_ty: InferType,
    env_fvs: HashSet<TypeVar>,
    /// Maps `TypeVar` ID → source-level generic param name, for scheme `param_names`.
    name_map: HashMap<TypeVar, String>,
    /// Maps `TypeVar` ID → aspect bounds, attached to the re-generalized scheme
    /// so bounds survive prelude/export scheme propagation.
    bounds: HashMap<TypeVar, Vec<GenericBound>>,
    /// Maps `TypeVar` ID → negative aspect bounds (RFC-0072, issue #243).
    neg_bounds: HashMap<TypeVar, Vec<GenericBound>>,
    /// Maps `TypeVar` ID → whether the parameter is record-kinded.
    record_kinds: HashMap<TypeVar, bool>,
    /// Maps final (post-solve) `TypeVar` ID → associated-type projection metadata
    /// (RFC-0082, issue #242), attached to the re-generalized scheme so a function
    /// returning `T::AssocType` still resolves correctly when called through the
    /// re-exported `scheme_env` (which is what the construction pass actually
    /// reads, not the local scheme bound during inference).
    assoc_projections: HashMap<TypeVar, (usize, String, String, TypeVar)>,
    /// Maps `TypeVar` ID → associated-type equality constraints (RFC-0082 §4,
    /// issue #242), same re-export rationale as `assoc_projections` above.
    assoc_eq: HashMap<TypeVar, Vec<(String, String, InferType)>>,
    /// The aspect type arguments the function's bounds name, same re-export rationale (metel-core#1988).
    aspect_arguments: crate::pipeline::type_checking::type_engine::AspectTypeArguments,
    /// Maps `TypeVar` ID → opaque-return metadata (RFC-0037, issue #240):
    /// `(aspect_name, concrete_type)`. Attached to the re-generalized scheme so
    /// the opaque-return identity survives the rebuild into `scheme_env` (which
    /// is what the construction pass actually reads), and through
    /// `refresh_scheme_for_export` for cross-module calls.
    opaque_returns: HashMap<TypeVar, (String, crate::data::types::Type)>,
    /// Maps a `where R = { labels.., ..Rest }` equation's `Rest` `TypeVar` to its
    /// `R` var and the labels the equation removes (RFC-0121 §2). Attached to the
    /// re-generalized scheme so `Rest` is derived from `R` at each call site.
    row_remainders: HashMap<TypeVar, Vec<(TypeVar, Vec<String>)>>,
    row_view_consumes: HashSet<TypeVar>,
    /// Anonymous type variables that represent `{ ..R }` function parameters.
    /// Preserved when rebuilding the construction-pass scheme so callers can
    /// distinguish an abstract open row from an ordinary type parameter.
    open_row_params: HashSet<TypeVar>,
    /// Declared type parameters that carry evidence (RFC-0282 decision 1), quantified even where
    /// the signature does not mention them (metel-core#2482).
    evidence_vars: Vec<TypeVar>,
}

// ── CorePrelude ────────────────────────────────────────────────────────────────

/// The `std::core` scheme surface, derived entirely by parsing the embedded
/// `stdlib/core.mtl` (METEL-181): free native functions plus the joined-key
/// static constructors (`List::new`). Seeded into every module's scheme env so
/// the single-program pipeline (which performs no module loading) sees the
/// same names the module-graph path gets from the real `std::core` module.
pub struct CorePrelude {
    schemes: SchemeEnv,
}

impl CorePrelude {
    /// No standard library names pre-loaded. Use in tests that do not need std.
    #[allow(dead_code)] // public API used by module-loading test harness
    #[must_use]
    pub fn empty() -> Self {
        Self {
            schemes: HashMap::new(),
        }
    }

    pub(super) fn schemes(&self) -> &SchemeEnv {
        &self.schemes
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        self.schemes.contains_key(name)
    }
}

impl Default for CorePrelude {
    /// All built-in function schemes (print, assert, `List::new`, …), derived
    /// from the embedded `std::core` source.
    ///
    /// The generator draws from the prelude range so that prelude `TypeVars` never collide
    /// with the registry `TypeVars` allocated by `build_registry` (the local range). See ADR-0027.
    fn default() -> Self {
        let mut schemes = HashMap::new();
        let mut type_var_gen = TypeVarGenerator::in_range(type_engine::PRELUDE);
        registry::populate_std_schemes(&mut schemes, &mut type_var_gen);
        Self { schemes }
    }
}

// ── GlobalExports ─────────────────────────────────────────────────────────────

type ModulePath = Vec<String>;

struct ModuleExports {
    pub_schemes: SchemeEnv,
}

struct GlobalExports {
    modules: HashMap<ModulePath, ModuleExports>,
}

impl GlobalExports {
    fn new() -> Self {
        Self {
            modules: HashMap::new(),
        }
    }

    fn insert(&mut self, path: ModulePath, exports: ModuleExports) {
        self.modules.insert(path, exports);
    }

    fn get_scheme(&self, module_path: &[String], name: &str) -> Option<&TypeScheme> {
        self.modules.get(module_path)?.pub_schemes.get(name)
    }

    fn all_pub_schemes(&self, module_path: &[String]) -> Option<&SchemeEnv> {
        Some(&self.modules.get(module_path)?.pub_schemes)
    }
}

/// Alpha-rename a scheme's quantified vars (and their occurrences in the body)
/// into the dedicated export `TypeVar` range. Sound for the closed schemes that
/// cross module boundaries (T0010 guarantees pub functions are fully annotated;
/// native signatures are annotation-derived). See `export_gen` in `check_graph`.
fn refresh_scheme_for_export(
    scheme: &TypeScheme,
    type_var_gen: &mut TypeVarGenerator,
) -> TypeScheme {
    if scheme.quantified_vars.is_empty() {
        return scheme.clone();
    }
    let (ty, renaming) = crate::pipeline::type_checking::type_engine::instantiate_with_renaming(
        scheme,
        type_var_gen,
    );
    let quantified_vars = scheme.quantified_vars.iter().map(|v| renaming[v]).collect();
    let mut rename = crate::pipeline::type_checking::type_engine::Substitution::new();
    for (old, new) in &renaming {
        rename.bind(*old, InferType::Var(*new));
    }
    TypeScheme {
        quantified_vars,
        param_names: scheme.param_names.clone(),
        param_ids: scheme.param_ids.clone(),
        // Order is preserved by the renaming, so positional bounds stay valid.
        bounds: scheme.bounds.clone(),
        neg_bounds: scheme.neg_bounds.clone(),
        record_kinds: scheme.record_kinds.clone(),
        // Positional like `record_kinds`; dropping it would silently lose
        // RFC-0121's by-value width-subtyping check across modules.
        open_row_params: scheme.open_row_params.clone(),
        // Positional (var positions, not TypeVars), so the renaming is irrelevant;
        // dropping it would lose `Rest` derivation across modules.
        row_remainders: scheme.row_remainders.clone(),
        row_view_consumes: scheme.row_view_consumes.clone(),
        assoc_projections: vec![],
        body_projections: vec![],
        // Equality constraints (`S: Source<Item = i64>`) name quantified vars in their types, which the renaming
        // moved; carried so a caller in another module checks them (metel-core#1988).
        assoc_eq_constraints: scheme
            .assoc_eq_constraints
            .iter()
            .map(|per_var| {
                per_var
                    .iter()
                    .map(|(aspect, assoc, ty)| (aspect.clone(), assoc.clone(), rename.apply(ty)))
                    .collect()
            })
            .collect(),
        // The aspect arguments a bound names mention quantified vars, which the renaming moved.
        aspect_arguments: scheme
            .aspect_arguments
            .iter()
            .map(|per_var| {
                per_var
                    .iter()
                    .map(|(aspect, arguments)| {
                        (
                            aspect.clone(),
                            arguments
                                .iter()
                                .map(|argument| rename.apply(argument))
                                .collect(),
                        )
                    })
                    .collect()
            })
            .collect(),
        // RFC-0037 opaque-return metadata is positional (index-aligned with
        // `quantified_vars`) and stores fully-concrete `Type` values with no
        // TypeVar references, so the renaming doesn't affect it. Must NOT be
        // dropped here the way `assoc_projections`/`assoc_eq_constraints` are
        // above (issue #242's cross-module landmine) — a `pub fun` returning
        // `impl Aspect` called from another module silently loses its
        // concrete-type backfill if this is zeroed.
        opaque_returns: scheme.opaque_returns.clone(),
        ty,
    }
}

// ── check_pub_annotations ─────────────────────────────────────────────────────

/// Enforce T0010: every `pub` function must have explicit return type and
/// explicit parameter type annotations. Runs before inference so errors are
/// surfaced early with clear messages rather than cryptic inference failures
/// when downstream modules attempt to import the function.
fn check_pub_annotations(loaded: &LoadedModule, names: &ResolvedNames) -> Result<(), MetelError> {
    let Some(pub_surface) = names.pub_surface.get(&loaded.module_path) else {
        return Ok(());
    };

    for decl in &loaded.program.decls {
        match decl {
            Decl::Fun(fd) if fd.visibility == Visibility::Public => {
                if !pub_surface.contains(&(Namespace::Value, fd.name.clone())) {
                    continue;
                }
                // Native (stdlib host-backed) functions are exempt: their
                // signature is validated by `native_fun_ty` (which requires
                // parameter annotations), and an omitted return type is unit.
                if fd.native.is_some() {
                    continue;
                }
                if fd.return_type.is_none() {
                    // A record literal has an anonymous type, which is the one a caller
                    // cannot be expected to write out; point at the short spellings.
                    let record_hint =
                        matches!(fd.body.tail.as_deref(), Some(Expr::RecordLiteral { .. }))
                            .then_some(
                                "; the body is a record literal, so write its fields in full \
                         (`-> { x: i64 }`), or name a `record` or a type alias for it",
                            );
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0010,
                        format!(
                            "public declaration `{}` requires an explicit return type annotation; \
                             add `-> <Type>` after the parameter list{}",
                            fd.name,
                            record_hint.unwrap_or_default()
                        ),
                        &fd.span,
                    ));
                }
                for param in &fd.params {
                    if param.type_ann.is_none() {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0010,
                            format!(
                                "public declaration `{}` requires explicit type annotations on \
                                 all parameters; add `: <Type>` to parameter `{}`",
                                fd.name, param.name
                            ),
                            &param.span,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

// ── check_graph ───────────────────────────────────────────────────────────────

/// Typecheck a normalized module graph. Processes modules in topological order
/// (dependencies before dependents); each module is typechecked against its
/// declared imports, with results accumulated into `GlobalExports`. See
/// ADR-0022 for the `GlobalExports` accumulator pattern and the invariant that
/// `imported_schemes` must reach both inference and construction.
///
/// # Errors
/// Returns an error if any module fails to typecheck.
// arch-implements: ["arch.type-construction.requirement-1"]
// limit: ["LIMIT-TYPE-INFERENCE-006"]
pub fn check_graph(
    graph: &NormalizedModuleGraph,
    std_prelude: &CorePrelude,
    identity: FrozenIdentity<'_>,
) -> Result<TypedModuleGraph, MetelError> {
    let report = check_graph_with_report(graph, std_prelude, identity)?;
    // Without the move check to judge them, the checker's own findings are errors, as they always were.
    if let Some(error) = report.capability_diagnostics.into_iter().next() {
        return Err(error);
    }
    Ok(report.graph)
}

/// # Errors
/// Returns an error if any module fails to typecheck.
///
/// `identity` bundles the frozen-identity tables (ADR-0054): the member table
/// (#1051), so construction stamps field accesses / enum-variant literals with
/// their `FieldId` / `VariantId` (#1062), and the span → `BindingId` bridge
/// (#1052), so `TypedExpr::Ident` carries its resolved binding. It is required: a caller
/// builds the tables from the parsed graph before normalization (`identity::allocate_for_graph`,
/// `identity::collect_members_for_graph`), so construction resolves every binding by identity.
// arch-implements: ["arch.type-construction.requirement-2"]
// arch-implements: ["arch.type-construction.requirement-14"]
pub fn check_graph_with_report(
    graph: &NormalizedModuleGraph,
    std_prelude: &CorePrelude,
    identity: FrozenIdentity<'_>,
) -> Result<CheckGraphReport, MetelError> {
    // std::core is a real module in the graph (synthesized ahead of user code),
    // so its exports land in GlobalExports through the normal per-module loop —
    // no seeding needed (METEL-181).
    let mut global_exports = GlobalExports::new();

    let mut typed_modules: Vec<TypedModule> = Vec::new();
    // Accumulated resolved type definitions from already-checked modules.
    // Passed to check_impl so cross-module struct/enum field references are visible.
    // See ADR-0032.
    let mut type_registry = TypeDefinitionRegistry::new();
    let mut timings = TypecheckPhaseTimings::default();
    let mut warnings = Vec::new();
    let mut capability_diagnostics = Vec::new();
    // Exported schemes are alpha-renamed into a dedicated high TypeVar range so
    // their ids can never collide with any module's local generator (which
    // restarts at the bottom of the local range per module). Without this, an imported
    // scheme whose quantified var id matches a live local var can produce a cyclic
    // substitution and hang `Substitution::apply` (METEL-181; the ranges are declared and
    // checked in `type_engine::type_var_space`).
    let mut export_gen = TypeVarGenerator::in_range(type_engine::EXPORT);

    for loaded in graph.modules() {
        let checked = check_one_module(
            loaded,
            graph,
            &global_exports,
            &type_registry,
            std_prelude,
            identity,
            &mut export_gen,
        )?;
        accumulate_typecheck_timings(&mut timings, checked.timings);
        type_registry = checked.registry;
        warnings.extend(checked.warnings);
        capability_diagnostics.extend(checked.capability_diagnostics);
        global_exports.insert(loaded.module_path.clone(), checked.exports);
        typed_modules.push(checked.typed_module);
    }

    Ok(CheckGraphReport {
        graph: TypedModuleGraph {
            modules: typed_modules,
            type_registry,
            names: graph.names.clone(),
        },
        timings,
        warnings,
        capability_diagnostics,
    })
}

/// One module's outcome from [`check_one_module`]: everything the per-module
/// loop (in either `check_graph_with_report` or
/// [`check_graph_collecting_diagnostics`]) needs to fold into its running
/// state.
struct CheckedModule {
    typed_module: TypedModule,
    exports: ModuleExports,
    registry: TypeDefinitionRegistry,
    timings: TypecheckPhaseTimings,
    warnings: Vec<String>,
    capability_diagnostics: Vec<MetelError>,
}

/// Check one module against already-accumulated `global_exports` and
/// `type_registry`. Extracted from `check_graph_with_report`'s own loop body
/// (metel-core#1045) so [`check_graph_collecting_diagnostics`] can share the
/// exact same per-module logic and differ only in what it does with an
/// `Err` (propagate vs. record-and-skip) -- the two entry points can never
/// silently drift apart on what "checking a module" means.
// clippy-allow: one argument per already-accumulated graph-wide input, each
// threaded through unchanged from `check_graph_with_report`'s own signature.
#[allow(clippy::too_many_arguments)]
fn check_one_module(
    loaded: &LoadedModule,
    graph: &NormalizedModuleGraph,
    global_exports: &GlobalExports,
    type_registry: &TypeDefinitionRegistry,
    std_prelude: &CorePrelude,
    identity: FrozenIdentity<'_>,
    export_gen: &mut TypeVarGenerator,
) -> Result<CheckedModule, MetelError> {
    let names = &graph.names;
    // Whatever an earlier module that failed left behind is not this module's.
    take_capability_diagnostics();
    check_pub_annotations(loaded, names)?;
    // RFC-0243 (records legality-4): `pub` on a field of a private struct is not inert, since it puts
    // the field in the struct's row; only a `pub` alias naming a private field warns.
    let warnings =
        crate::pipeline::parsing::type_alias::take_inert_pub_alias_warnings(&loaded.module_path);
    let (imported_schemes, deferred_conflicts) =
        build_import_schemes(loaded, names, global_exports, graph)?;
    let report = type_engine::with_hidden_fields(
        type_registry.private_fields_hidden_from(&loaded.module_path),
        || {
            check_impl_with_report(
                &loaded.program,
                &imported_schemes,
                deferred_conflicts,
                type_registry,
                std_prelude,
                &loaded.module_path,
                Some(&names.symbols),
                Some(&names.scopes),
                identity,
            )
        },
    )?;

    // Export pub names from this module's scheme_env, plus re-exported names
    // pulled from their source modules in GlobalExports (#178).
    let pub_schemes = filter_pub_schemes(&report.scheme_env, loaded, names, global_exports);
    let pub_schemes = pub_schemes
        .into_iter()
        .map(|(name, scheme)| (name, refresh_scheme_for_export(&scheme, export_gen)))
        .collect();

    Ok(CheckedModule {
        typed_module: TypedModule {
            module_path: loaded.module_path.clone(),
            decls: report.typed_decls,
            scheme_ids: report.scheme_ids,
        },
        exports: ModuleExports { pub_schemes },
        registry: report.registry,
        timings: report.timings,
        warnings,
        capability_diagnostics: take_capability_diagnostics(),
    })
}

/// The result of a diagnostics-collecting graph typecheck (metel-core#1045):
/// every module that could be checked, plus one diagnostic per module that
/// independently failed and a list of the modules skipped as a consequence
/// (never their own diagnostic -- see [`check_graph_collecting_diagnostics`]).
#[derive(Debug)]
pub struct ModuleDiagnosticsReport {
    /// Only the modules that type-checked; a module that failed, or that was
    /// skipped because a dependency failed, has no entry here.
    pub graph: TypedModuleGraph,
    pub timings: TypecheckPhaseTimings,
    pub warnings: Vec<String>,
    /// See [`CheckGraphReport::capability_diagnostics`].
    pub capability_diagnostics: Vec<MetelError>,
    /// One [`MetelError`] per module that independently failed to typecheck.
    pub diagnostics: Vec<MetelError>,
    /// Module paths skipped because a dependency of theirs already failed —
    /// never carries a diagnostic of its own, since the real problem is
    /// already reported against the failed dependency.
    pub skipped: Vec<Vec<String>>,
}

/// Diagnostics-collecting twin of [`check_graph_with_report`] for tooling
/// consumers (metel-core#1045): one independently-failing module no longer
/// sinks every other module's typecheck.
///
/// "Independent" is drawn from `names.scopes` (the same explicit-import /
/// glob / re-export fields `build_import_schemes` already reads): before attempting a module, this checks whether any module
/// it imports from is already known to have failed and, if so, skips it too
/// (propagating transitively for free, since `graph.modules()` is already in
/// topological order) rather than calling [`check_one_module`] on it. This
/// is necessary here in a way it is *not* for a module that merely failed to
/// *load* (metel-core#1045's loader-level `load_root_collecting_diagnostics`):
/// a module that failed to typecheck still parsed fine and is genuinely
/// visible in `names.declared_names` (name resolution ran on its real AST),
/// so without this check a dependent's own `build_import_schemes` call would
/// misreport a `T0009 "not public"` instead of the real problem being
/// upstream.
#[must_use]
pub fn check_graph_collecting_diagnostics(
    graph: &NormalizedModuleGraph,
    std_prelude: &CorePrelude,
    identity: FrozenIdentity<'_>,
) -> ModuleDiagnosticsReport {
    let names = &graph.names;
    let mut global_exports = GlobalExports::new();
    let mut typed_modules: Vec<TypedModule> = Vec::new();
    let mut type_registry = TypeDefinitionRegistry::new();
    let mut timings = TypecheckPhaseTimings::default();
    let mut warnings = Vec::new();
    let mut export_gen = TypeVarGenerator::in_range(type_engine::EXPORT);
    let mut diagnostics = Vec::new();
    let mut capability_diagnostics = Vec::new();
    let mut skipped: Vec<Vec<String>> = Vec::new();
    let mut failed: HashSet<Vec<String>> = HashSet::new();

    for loaded in graph.modules() {
        if module_dependencies(names, &loaded.module_path)
            .iter()
            .any(|dep| failed.contains(dep))
        {
            failed.insert(loaded.module_path.clone());
            skipped.push(loaded.module_path.clone());
            continue;
        }

        match check_one_module(
            loaded,
            graph,
            &global_exports,
            &type_registry,
            std_prelude,
            identity,
            &mut export_gen,
        ) {
            Ok(checked) => {
                accumulate_typecheck_timings(&mut timings, checked.timings);
                type_registry = checked.registry;
                warnings.extend(checked.warnings);
                capability_diagnostics.extend(checked.capability_diagnostics);
                global_exports.insert(loaded.module_path.clone(), checked.exports);
                typed_modules.push(checked.typed_module);
            }
            Err(e) => {
                diagnostics.push(e);
                failed.insert(loaded.module_path.clone());
            }
        }
    }

    ModuleDiagnosticsReport {
        graph: TypedModuleGraph {
            modules: typed_modules,
            type_registry,
            names: graph.names.clone(),
        },
        timings,
        warnings,
        capability_diagnostics,
        diagnostics,
        skipped,
    }
}

/// A module's cross-module dependencies: every source module its explicit
/// imports, glob imports, or re-exports name (metel-core#1045). The same
/// fields `build_import_schemes` itself reads to
/// pull in another module's checked facts, so "does this module depend on
/// that one" and "would checking this module actually need that one's
/// results" are the same question by construction.
fn module_dependencies(names: &ResolvedNames, module_path: &[String]) -> HashSet<Vec<String>> {
    let Some(scope) = names.scopes.get(module_path) else {
        return HashSet::new();
    };
    scope
        .explicit
        .values()
        .map(|b| b.source_module.clone())
        .chain(scope.globs.iter().map(|(_, m)| m.clone()))
        .chain(scope.re_exports.values().map(|b| b.source_module.clone()))
        .collect()
}

/// Build the set of imported name→scheme bindings for a module, drawn from
/// `GlobalExports`. Explicit imports take precedence over glob imports.
///
/// For explicit imports: if the name is absent from `GlobalExports`, checks
/// `names.declared_names` to distinguish T0009 (private item — declared but
/// not pub) from T0003 (name does not exist). See #191.
/// Returns the resolved import schemes plus a map of deferred same-tier glob conflicts.
/// Conflicts are not rejected here; T0011 fires at the use site. (METEL-98)
// arch-implements: ["arch.type-construction.requirement-8"]
fn build_import_schemes(
    loaded: &LoadedModule,
    names: &ResolvedNames,
    global_exports: &GlobalExports,
    graph: &NormalizedModuleGraph,
) -> Result<(SchemeEnv, DeferredGlobConflicts), MetelError> {
    let mut env: SchemeEnv = HashMap::new();
    let mut deferred_conflicts: HashMap<String, Vec<Vec<String>>> = HashMap::new();
    let Some(scope) = names.scopes.get(&loaded.module_path) else {
        return Ok((env, deferred_conflicts));
    };

    // Glob imports (lower priority — added first so explicit can override).
    // Process Std globs before User globs so User silently wins cross-tier conflicts.
    // T0011 fires only when two globs of the **same** tier export the same name. See ADR-0026.
    let mut glob_source: HashMap<String, (Vec<String>, GlobTier)> = HashMap::new();
    let ordered_globs = scope
        .globs
        .iter()
        .filter(|(t, _)| *t == GlobTier::Std)
        .chain(scope.globs.iter().filter(|(t, _)| *t == GlobTier::User));
    for (tier, glob_module) in ordered_globs {
        let Some(all_schemes) = global_exports.all_pub_schemes(glob_module) else {
            continue;
        };
        for (name, scheme) in all_schemes {
            let conflict = glob_source
                .get(name.as_str())
                .map(|(s, t)| (s.clone(), t.clone()));
            match conflict {
                Some((prior_source, ref prior_tier)) if prior_tier == tier => {
                    // Same-tier conflict — defer T0011 to the use site. (METEL-98)
                    // Remove the name from env so a use site that sees None gets our error,
                    // not a spurious T0003.
                    env.remove(name.as_str());
                    let entry = deferred_conflicts.entry(name.clone()).or_default();
                    if !entry.contains(&prior_source) {
                        entry.push(prior_source.clone());
                    }
                    if !entry.contains(&glob_module.clone()) {
                        entry.push(glob_module.clone());
                    }
                }
                Some((_, GlobTier::User)) => {
                    // Prior User glob claimed this name; current Std glob cannot override.
                }
                _ => {
                    // Either no prior claim, or current User tier overrides a prior Std.
                    glob_source.insert(name.clone(), (glob_module.clone(), tier.clone()));
                    env.insert(name.clone(), scheme.clone());
                }
            }
        }
    }

    // Explicit imports (higher priority — overwrite globs).
    for ((namespace, local_name), binding) in &scope.explicit {
        // A function scheme belongs to the value namespace; a type-namespace binding of the same
        // name (`struct Foo` beside `fun Foo`) adds no scheme of its own.
        if *namespace == Namespace::Value
            && let Some(scheme) =
                global_exports.get_scheme(&binding.source_module, &binding.source_name)
        {
            env.insert(local_name.clone(), scheme.clone());
        } else {
            // No function scheme — check if the name is public in either namespace (a public
            // struct/enum/aspect). A name
            // imported in both namespaces is importable as long as one of them is public.
            let is_pub_type =
                names
                    .pub_surface
                    .get(&binding.source_module)
                    .is_some_and(|surface| {
                        [Namespace::Type, Namespace::Value]
                            .into_iter()
                            .any(|ns| surface.contains(&(ns, binding.source_name.clone())))
                    });
            if is_pub_type {
                // Valid public struct/enum/aspect import — no scheme needed; type registry
                // handles these via type_context. Skip silently.
                continue;
            }
            // Check if the source module is in the graph (not std, which is not file-loaded).
            let src_in_graph = graph
                .modules()
                .iter()
                .any(|m| m.module_path == binding.source_module);
            if src_in_graph {
                let span = find_import_span(loaded, &binding.source_module, &binding.source_name);
                let name_exists = names
                    .declared_names
                    .get(&binding.source_module)
                    .is_some_and(|s| {
                        [Namespace::Type, Namespace::Value]
                            .into_iter()
                            .any(|ns| s.contains(&(ns, binding.source_name.clone())))
                    });
                if name_exists {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0009,
                        format!(
                            "visibility error: `{}` is not public in module `{}`",
                            binding.source_name,
                            binding.source_module.join("::")
                        ),
                        &span,
                    ));
                }
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!(
                        "cannot import `{}` from module `{}`: name does not exist{}",
                        binding.source_name,
                        binding.source_module.join("::"),
                        renamed_core_type(&binding.source_name)
                            .filter(|_| binding.source_module == ["std", "core"])
                            .map_or_else(String::new, |new| rename_hint(&binding.source_name, new))
                    ),
                    &span,
                ));
            }
            // Source not in graph (std or future external crate) — skip silently.
        }
    }

    Ok((env, deferred_conflicts))
}

/// Find the span of the import declaration in `loaded` that references `source_name`
/// from `source_module`. Falls back to a file-level span if no match is found.
fn find_import_span(
    loaded: &LoadedModule,
    source_module: &[String],
    source_name: &str,
) -> crate::data::ast::Span {
    use crate::data::ast::{ImportTree, PathRoot};

    fn tree_contains(tree: &ImportTree, name: &str) -> bool {
        match tree {
            ImportTree::Name { name: n, alias } => n == name || alias.as_deref() == Some(name),
            ImportTree::Path { tree, .. } => tree_contains(tree, name),
            ImportTree::Group(items) => items.iter().any(|t| tree_contains(t, name)),
            ImportTree::Glob => false,
        }
    }

    for import in &loaded.program.imports {
        let root_matches = match &import.path.root {
            PathRoot::Name(n) => source_module.first().is_some_and(|s| s == n),
            PathRoot::Self_ => source_module == loaded.module_path,
            PathRoot::Root | PathRoot::Super => true,
            PathRoot::Std => false,
        };
        if root_matches && tree_contains(&import.path.tree, source_name) {
            return import.span.clone();
        }
    }
    crate::data::ast::Span::new(0, 0, loaded.file_path.display().to_string())
}

/// Build the public scheme export for a module: pub-declared names from its
/// own `scheme_env`, plus any re-exported names pulled from `global_exports`.
fn filter_pub_schemes(
    scheme_env: &SchemeEnv,
    loaded: &LoadedModule,
    names: &ResolvedNames,
    global_exports: &GlobalExports,
) -> SchemeEnv {
    let Some(pub_names) = names.pub_surface.get(&loaded.module_path) else {
        return HashMap::new();
    };

    // Locally-declared pub names from this module's inference output.
    let mut result: SchemeEnv = scheme_env
        .iter()
        .filter(|(name, _)| pub_names.contains(&(Namespace::Value, (*name).clone())))
        .map(|(name, scheme)| (name.clone(), scheme.clone()))
        .collect();

    // Re-exported names: present in pub_surface but not in scheme_env.
    // Pull their schemes from the source module's GlobalExports entry.
    if let Some(scope) = names.scopes.get(&loaded.module_path) {
        for ((namespace, local_name), binding) in &scope.re_exports {
            if *namespace == Namespace::Value
                && pub_names.contains(&(Namespace::Value, local_name.clone()))
                && !result.contains_key(local_name)
                && let Some(scheme) =
                    global_exports.get_scheme(&binding.source_module, &binding.source_name)
            {
                result.insert(local_name.clone(), scheme.clone());
            }
        }
    }

    result
}

/// Run the type checker over an untyped AST, producing a fully typed AST.
/// `native` declarations may appear only in standard-library modules (those
/// whose path begins with `std`). Reject them anywhere else (METEL-182).
fn enforce_native_stdlib_only(program: &Program, module_path: &[String]) -> Result<(), MetelError> {
    fn check_fun(fun: &crate::data::ast::FunDecl) -> Result<(), MetelError> {
        match &fun.native {
            Some(binding) => Err(MetelError::type_error(
                TypeErrorCode::T0003,
                "`native` functions are only allowed in standard-library modules",
                &binding.span,
            )),
            None => Ok(()),
        }
    }
    if module_path.first().map(String::as_str) == Some("std") {
        return Ok(());
    }
    for decl in &program.decls {
        match decl {
            crate::data::ast::Decl::Fun(fun) => check_fun(fun)?,
            // The impl a `derives` clause stands for binds the host `Clone` (RFC-0207).
            crate::data::ast::Decl::Impl(ib) if !ib.from_clause => {
                for m in &ib.methods {
                    check_fun(m)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Construct a `TypedBlock` for a generic (polymorphic) function body at call time.
/// The nominal head of an `extend` block's target, or `None` when the target is
/// structural — `T[]`, a tuple, a `fun` type, an anonymous record (RFC-0061,
/// RFC-0116 §3).
///
/// Both the inference and construction passes need this decision, and both used
/// to make it inline. They disagreed: construction kept the whole path while
/// inference took the last segment, and each carried its own copy of the
/// "is this structural" test. Only the *classification* is shared here — how a
/// pass spells the name it gets back is still its own business, because
/// collapsing that difference would silently change what the registries are
/// keyed on.
pub(crate) fn impl_target_head(target: &crate::data::ast::TypeExpr) -> Option<&str> {
    match target {
        crate::data::ast::TypeExpr::Named(name, _, _) => Some(name),
        _ => None,
    }
}

/// Whether an `extend` block has no single concrete `self` type to construct its
/// method bodies against, so they must be deferred to `FunBody::Generic` and
/// checked per instantiation instead.
///
/// True for two reasons that are really one: the impl declares its own generics
/// (`extend<T> Box<T>: …`), or the target is structural and so has no nominal
/// type to resolve `self` to (`extend i64[]: …`). Treating only the first as a
/// reason is what made a structural target with no generics reach an internal
/// error — it fell through to eager construction against a type named `""`
/// (metel-core#581).
pub(crate) fn impl_defers_method_bodies(ib: &crate::data::ast::ImplBlock) -> bool {
    !ib.generics.is_empty() || impl_target_head(&ib.target_type).is_none()
}

/// RFC-0123: a `where ..R: ..` on an `extend` must name the row tail of a record
/// target (`extend<R> { ..R }: A where ..R: B`), the only impl shape with a row to
/// walk; anywhere else it would be silently ignored.
fn check_impl_field_wise_constraints(
    ib: &crate::data::ast::ImplBlock,
) -> Result<(), crate::data::error::MetelError> {
    let Some(wc) = &ib.where_clause else {
        return Ok(());
    };
    let tail = match &ib.target_type {
        crate::data::ast::TypeExpr::OpenRecord(_, tail) => tail.var.as_deref(),
        _ => None,
    };
    for constraint in &wc.field_wise {
        if tail != Some(constraint.var.as_str()) && !impl_target_row_arg_names(ib, &constraint.var)
        {
            return Err(crate::data::error::MetelError::type_error(
                crate::data::error::TypeErrorCode::T0012,
                format!(
                    "`..{}` on an `extend` must name the row tail of its record target \
                     (`extend<record {}> {{ ..{} }}: Aspect`)",
                    constraint.var, constraint.var, constraint.var
                ),
                &constraint.span,
            ));
        }
        if constraint.bounds.iter().any(|b| {
            b.polarity != crate::data::ast::Polarity::Positive || b.aspect_name().is_none()
        }) {
            return Err(crate::data::error::MetelError::type_error(
                crate::data::error::TypeErrorCode::T0012,
                format!(
                    "`..{}` takes aspect bounds only -- a row bound or a negative bound \
                     does not apply field by field (RFC-0123 §1)",
                    constraint.var
                ),
                &constraint.span,
            ));
        }
    }
    Ok(())
}

/// Whether `ib`'s target is a nominal type taking the declared `row` generic `var` as a row
/// argument (`extend<R> Packet<..R>: A`), the other impl shape with a row for
/// `where ..R: ..` to walk (metel-core#1444).
fn impl_target_row_arg_names(ib: &crate::data::ast::ImplBlock, var: &str) -> bool {
    use crate::data::ast::TypeExpr;
    ib.generics.iter().any(|g| g.is_row && g.name == var)
        && matches!(&ib.target_type, TypeExpr::Named(_, args, _)
            if args.iter().any(|arg| matches!(arg, TypeExpr::RowArg(tail) if tail.var.as_deref() == Some(var))))
}

/// Whether a record target's written field types name one of the impl's own (non-`row`)
/// type parameters.
fn record_target_mentions_type_param(ib: &crate::data::ast::ImplBlock) -> bool {
    use crate::data::ast::TypeExpr;
    fn mentions(ty: &TypeExpr, params: &std::collections::HashSet<&str>) -> bool {
        match ty {
            TypeExpr::Named(name, args, _) => {
                params.contains(name.as_str()) || args.iter().any(|a| mentions(a, params))
            }
            TypeExpr::Record(fields) | TypeExpr::OpenRecord(fields, _) => {
                fields.iter().any(|(_, t)| mentions(t, params))
            }
            TypeExpr::Array(inner)
            | TypeExpr::SizedArray(inner, _)
            | TypeExpr::Reference(inner)
            | TypeExpr::MutReference(inner) => mentions(inner, params),
            TypeExpr::Fun {
                params: ps,
                return_type,
                ..
            } => {
                ps.iter().any(|t| mentions(t, params))
                    || return_type.as_deref().is_some_and(|t| mentions(t, params))
            }
            _ => false,
        }
    }
    let params: std::collections::HashSet<&str> = ib
        .generics
        .iter()
        .filter(|g| !g.is_row)
        .map(|g| g.name.as_str())
        .collect();
    match &ib.target_type {
        TypeExpr::Record(fields) | TypeExpr::OpenRecord(fields, _) => {
            fields.iter().any(|(_, t)| mentions(t, &params))
        }
        _ => false,
    }
}

/// Reject an `extend` on a structural target that has nowhere to register
/// (metel-core#581, metel-core#239).
///
/// RFC-0061 grants aspect impls for structural types and RFC-0116 §3 relies on
/// it for records, but only one form is actually implemented:
/// `extend<T> T[]: Display` registers via `array_target_generic_name` and
/// dispatches. Everything else — a concrete array, and a tuple, record or `fun`
/// target in *either* form — is accepted by the parser and then invisible to
/// both method dispatch and bound satisfaction.
///
/// All of it is an error rather than silent acceptance. A declaration that
/// compiles and does nothing is the failure mode RFC-0071 §9c exists to prevent,
/// and the same judgement was applied to inert `Deinit` impls in metel-core#601.
/// Rejecting the generic tuple/record form costs nothing: nobody can depend on
/// the current behaviour, because the current behaviour is that the impl has no
/// effect.
///
/// # Errors
/// Returns `T0003` naming the target kind and the way forward for it.
pub(crate) fn reject_unregisterable_impl_target(
    ib: &crate::data::ast::ImplBlock,
) -> Result<(), crate::data::error::MetelError> {
    use crate::data::ast::TypeExpr;
    check_impl_field_wise_constraints(ib)?;
    // `extend<T: { x, .. }> T: A`: a blanket impl over a record-kinded type parameter
    // would never apply (its receiver is a bare type variable, which no method lookup
    // reaches), so it is rejected rather than accepted and inert (metel-core#1241). The
    // supported spelling of the same impl is a row target.
    if let TypeExpr::Named(name, args, _) = &ib.target_type
        && args.is_empty()
        && ib.generics.iter().any(|g| g.name == *name && g.is_record)
    {
        return Err(crate::data::error::MetelError::type_error(
            crate::data::error::TypeErrorCode::T0001,
            format!(
                "cannot `extend` the record-kinded type parameter `{name}`: this block's methods \
                 could never be found. To fix it, write the target as a row, \
                 `extend<R: {{ .. }}> {{ ..R }}: Aspect` (the bound moves onto `R`)"
            ),
            &ib.span,
        ));
    }
    if impl_target_head(&ib.target_type).is_some() {
        return Ok(());
    }
    // The one structural target that is genuinely implemented: a generic array
    // impl whose *element* is one of the impl's own type parameters —
    // `extend<T> T[]: Aspect`, which is what `registry::array_target_generic_name`
    // actually registers. `extend<T> i64[]: Aspect` also matches
    // `Array(_) && !generics.is_empty()` but has an unused `T` and a concrete
    // element, so it registers nothing and is exactly as inert as the targets
    // this function rejects — found by adversarial review of the first cut,
    // which checked only "is an array with generics" and not this.
    if registry::array_target_generic_name(ib).is_some() {
        return Ok(());
    }
    // A record target, closed or row-tailed (RFC-0121 §3): registered through
    // `registry::record_target_row`. A row tail must name one of the impl's own `row`
    // generics (or be the anonymous `..`).
    if let TypeExpr::OpenRecord(_, tail) = &ib.target_type
        && let Some(var) = tail.var.as_deref()
        && !ib.generics.iter().any(|g| g.is_row && g.name == var)
    {
        return Err(crate::data::error::MetelError::type_error(
            crate::data::error::TypeErrorCode::T0003,
            format!(
                "undefined row variable `{var}` -- declare it as a generic parameter \
                 (`extend<..{var}> .{{ {var} }}: Aspect`)"
            ),
            &tail.span,
        ));
    }
    // Its field types must be written out: one that names an impl type parameter
    // (`extend<T> { w: T }: A`) is a row condition no receiver's field type can equal,
    // so the impl would be accepted and never apply -- the failure mode this function
    // exists to refuse.
    if registry::record_target_row(ib).is_some() && !record_target_mentions_type_param(ib) {
        return Ok(());
    }
    let fix = match &ib.target_type {
        TypeExpr::Array(_) => {
            "write it as `extend<T> [T]: Aspect { … }`, where `T` is the \
             array's own element type, or use a named struct"
        }
        _ => "use a named struct",
    };
    let kind = match &ib.target_type {
        // Same message for "no generics" and "generics that do not name the
        // element" — both fail the one check that actually registers an array
        // impl (`registry::array_target_generic_name`), so the fix is the same.
        TypeExpr::Array(_) => {
            "an array type whose element is not one of the impl's own type parameters"
        }
        TypeExpr::Record(_) | TypeExpr::OpenRecord(..) => {
            "an anonymous record type whose field types name the impl's own type parameters"
        }
        TypeExpr::Fun { .. } => "a function type",
        TypeExpr::SizedArray(_, _) => "a fixed-size array type",
        TypeExpr::Reference(_) | TypeExpr::MutReference(_) => "a reference type",
        TypeExpr::Projection { .. } => "an associated-type projection",
        TypeExpr::ImplAspect { .. } => "an `extends Aspect` type",
        // RFC-0116's row projection (`Handle.{ fd }`) — a residual, not a fresh
        // nominal type, so it has no registry key of its own either.
        TypeExpr::RecordProjection { .. } => "a record projection",
        // `dyn Aspect` is existential -- there is no one concrete type to
        // register an impl against, the same reason `impl Aspect` can't be an
        // impl target either.
        TypeExpr::DynAspect { .. } => "a `dyn Aspect` type",
        TypeExpr::Named(_, _, _) => unreachable!("nominal targets returned early"),
        // RFC-0121 installment 2: same restriction as `OpenRecord` above.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!("OpenRecordProjection cannot appear as an impl block's target type")
        }
        // RFC-0121 item 2 (metel-core#1310): unlike `OpenRecord`/
        // `OpenRecordProjection`, a `RowArg` isn't excluded by grammar --
        // but it can only ever appear *nested* inside a `Named`'s own
        // args (`type_args`), never as a bare top-level type. Any target
        // whose top level is `Named` -- regardless of what's in its args --
        // already returned early above via `impl_target_head`, so this
        // match (which only ever sees the shapes `impl_target_head`
        // rejected) can never actually see one.
        TypeExpr::RowArg(_) | TypeExpr::RowArgLiteral(_) => {
            unreachable!("a RowArg can only appear nested inside a Named's own args")
        }
    };
    // T0001, not T0003 — T0003 is "undefined name", and nothing here is
    // undefined. T0001 is what `coherence.rs` already uses for the structurally
    // identical "anonymous records cannot implement `Deinit`" rejection, and what
    // metel-core#601 used for an inert `drop` body: this impl is not allowed.
    //
    // Deliberately no issue-number/tracking-link suffix in the message text
    // itself (only in this function's own doc comment, for maintainers): a
    // diagnostic a user pastes into a bug report or reads with no access to
    // this project's tracker should be fully actionable on its own, and an
    // embedded number is exactly the kind of thing that goes stale — this
    // function used to append " (metel-core#239)" here, which cited the wrong
    // repo's issue numbering for weeks after the Codeberg->GitHub migration
    // before anyone noticed, because nothing forces a diagnostic string to be
    // checked the way a doc comment or spec page would be.
    Err(crate::data::error::MetelError::type_error(
        crate::data::error::TypeErrorCode::T0001,
        format!(
            "cannot `extend` {kind}: this block's methods could never be found. To fix it, {fix}"
        ),
        &ib.span,
    ))
}

///
/// Called by the evaluator when it encounters `ClosureBody::Untyped` with a `type_ctx`.
/// Instantiates the function's `TypeScheme` using the runtime argument types, builds
/// a `ConstructCtx`, and runs the typechecker's construction pass on the raw block.
///
/// `expected_ret`, when available, is the call site's own already-resolved return type
/// (metel-core#716) — the only source of information for a type parameter that appears
/// solely in return position, since a no-argument generic call gives `arg_types` nothing
/// to recover it from.
///
/// # Errors
///
/// Returns a typechecking error when the body cannot be constructed for the supplied
/// runtime argument types.
pub fn construct_generic_body(
    scheme: &TypeScheme,
    params: &[crate::data::ast::Param],
    arg_types: &[crate::data::types::Type],
    body: &crate::data::ast::Block,
    span: &crate::data::ast::Span,
    type_ctx: &crate::pipeline::type_checking::type_engine::TypeCtx,
    options: GenericBodyOptions<'_>,
) -> Result<crate::data::typed_ast::TypedBlock, MetelError> {
    construction::construct_generic_body(scheme, params, arg_types, body, span, type_ctx, options)
}

/// Recover concrete type arguments for a generic struct/enum instance, given the
/// already-computed `Type` of each of its fields (issue #267).
///
/// Runtime `Value::Struct`/`Value::Enum` carry no type-argument info themselves —
/// `Wrapper { value: 5 }`'s runtime type tag is bare `Named("Wrapper", [])`, with no
/// record that `T = i64` for this particular instance. Left alone, that erasure
/// means `construct_generic_body`'s unification of a generic receiver's own type
/// against its (type-arg-erased) runtime-derived type always fails on an arity
/// mismatch (1 declared param vs. 0 recovered), silently defaulting the type
/// param to `Unit` — so any use of a `T`-typed field inside a reconstructed
/// generic method body (e.g. calling a `Display`-bounded method on it) sees `T`
/// as `Unit` instead, which has no such method.
///
/// This reconstructs the type arguments from the other direction: unify each
/// field's *declared* (possibly generic) type template against that field's
/// *actual* type (as the evaluator already computed it from the live value),
/// then read off each of the type's own quantified type variables from the
/// resulting substitution. Best-effort, matching `construct_generic_body`'s own
/// tolerance for the same underlying reason — a field that doesn't mention a
/// given type param at all (e.g. `Option::None`, no payload) leaves it
/// unresolved, defaulted to `Unit` exactly as before this fix for that case.
#[must_use]
#[allow(clippy::implicit_hasher)]
// arch-implements: ["arch.type-construction.requirement-12"]
pub fn infer_named_type_args(
    name: &str,
    declared: Option<crate::identity::symbols::SymbolId>,
    variant: Option<&str>,
    field_types: &HashMap<String, crate::data::types::Type>,
    registry: &TypeDefinitionRegistry,
    span: &crate::data::ast::Span,
) -> Vec<crate::data::types::Type> {
    use conversions::{infer_type_to_type, type_to_infer};

    let (type_params, field_templates): (
        &[TypeVar],
        &[crate::pipeline::type_checking::type_engine::FieldEntry],
    ) = match variant {
        Some(variant_name) => match registry.enum_info_by_decl_name(name) {
            Some(info) => match info.variants.iter().find(|v| v.name == variant_name) {
                Some(v) => (&info.type_params, &v.fields),
                None => return vec![],
            },
            None => return vec![],
        },
        // The value's own declaration when it has one (a block-local struct has no module-level name).
        None => match declared
            .or_else(|| registry.type_id_for_decl_name(name))
            .and_then(|id| {
                Some((
                    registry.struct_type_params_by_id(id)?,
                    registry.struct_fields_by_id(id)?,
                ))
            }) {
            Some((tp, f)) => (tp, f),
            _ => return vec![],
        },
    };

    if type_params.is_empty() {
        return vec![];
    }

    let mut subst = Substitution::new();
    for entry in field_templates {
        let Some(actual_ty) = field_types.get(&entry.name) else {
            continue;
        };
        let actual_it = type_to_infer(actual_ty);
        if let Ok(s) =
            type_engine::unify_expected_found(&subst.apply(&entry.ty), &actual_it, registry, &[])
        {
            subst = subst.compose(&s);
        }
    }

    type_params
        .iter()
        .map(|&tv| {
            let resolved = subst.apply(&InferType::Var(tv));
            infer_type_to_type(&resolved, span).unwrap_or(crate::data::types::Type::unit())
        })
        .collect()
}

/// Core typechecking pipeline.
///
/// - `imported_schemes`: type schemes from imported modules, seeded into the
///   inference context so imported names are visible.
/// - `base_registry`: resolved type definitions accumulated from already-checked
///   dependency modules. Merged into the freshly-built registry so that cross-module
///   type references in struct fields and method signatures are visible. See ADR-0032.
///
/// The report carries the typed declarations, the module's `scheme_env`, and the registry
/// (this module's type definitions merged with the base) for the next module to use.
/// The module's own schemes: `scheme_env` without the builtins from `CorePrelude`, which every
/// module sees through the auto-glob, unless the module declares a value of that name itself.
fn user_defined_schemes(
    scheme_env: SchemeEnv,
    std_prelude: &CorePrelude,
    program: &Program,
) -> SchemeEnv {
    let local_value_names = top_level_value_names(program);
    scheme_env
        .into_iter()
        .filter(|(name, _)| !std_prelude.contains(name) || local_value_names.contains(name))
        .collect()
}

/// Core types that were renamed, `(old, new)` (RFC-0184). `std::core` declares no type under the old
/// name, so a reference to it that resolves to nothing is `T0003`; the message says what it became
/// (`spec.types.perhaps-t.legality-2`).
const RENAMED_CORE_TYPES: &[(&str, &str)] = &[("Perhaps", "Option")];

/// What `old` was renamed to, if it is a renamed core type.
fn renamed_core_type(old: &str) -> Option<&'static str> {
    RENAMED_CORE_TYPES
        .iter()
        .find_map(|(from, to)| (*from == old).then_some(*to))
}

/// The clause that names the replacement of a renamed core type.
fn rename_hint(old: &str, new: &str) -> String {
    format!("; `{old}` is now `{new}`")
}

/// The subject (the first backticked name) of an "unresolved name" `T0003` message, for the message
/// shapes that report a name resolving to nothing.
fn unresolved_subject(message: &str) -> Option<&str> {
    const SHAPES: [&str; 5] = [
        "unknown type `",
        "unknown enum `",
        "undefined name `",
        "unresolved path `",
        "cannot import `",
    ];
    let rest = SHAPES
        .iter()
        .find_map(|shape| message.strip_prefix(shape))?;
    rest.split('`').next()
}

/// Add the replacement to a `T0003` that reports a renamed core type (written alone, as the first
/// segment of a path, or as `std::core::Old`) resolving to nothing. A module that declares its own
/// type of that name, at module level or in a block, gets no hint: the name does resolve there.
fn with_rename_hint(
    mut err: MetelError,
    registry: &TypeDefinitionRegistry,
    module: &[String],
) -> MetelError {
    let MetelError::TypeError {
        code: TypeErrorCode::T0003,
        message,
        ..
    } = &mut err
    else {
        return err;
    };
    let Some(subject) = unresolved_subject(message) else {
        return err;
    };
    let mut segments = subject.split("::");
    let first = segments.next().unwrap_or_default();
    let named = if first == "std" && segments.next() == Some("core") {
        segments.next().unwrap_or_default()
    } else {
        first
    };
    let Some(new) = renamed_core_type(named) else {
        return err;
    };
    if registry.resolve_type_id(module, named).is_some()
        || !registry.archived_local_type_ids(named).is_empty()
    {
        return err;
    }
    message.push_str(&rename_hint(named, new));
    err
}

#[allow(clippy::too_many_arguments)]
fn check_impl_with_report(
    program: &Program,
    imported_schemes: &SchemeEnv,
    deferred_conflicts: HashMap<String, Vec<Vec<String>>>,
    base_registry: &TypeDefinitionRegistry,
    std_prelude: &CorePrelude,
    current_module_path: &[String],
    symbols: Option<&crate::identity::symbols::SymbolMap>,
    scopes: Option<
        &HashMap<Vec<String>, crate::pipeline::name_resolution::name_resolver::ModuleScope>,
    >,
    identity: FrozenIdentity<'_>,
) -> Result<CheckImplReport, MetelError> {
    // `native` declarations are stdlib-only: reject them outside `std::…`.
    early_declaration_checks(program, current_module_path, identity)?;

    // Lowering passes, in order: desugar `impl Aspect` params to fresh anonymous type
    // params; recognize `T::AssocType` projections (RFC-0082 SS3) among known generic
    // parameter names; write inherited aspect defaults out into generic impls (#1329).
    let (program, snapshot_sites) =
        inference::lower_with_definition_sites(program, base_registry, current_module_path);
    let program = &program;

    let started = Instant::now();
    let mut type_var_gen = TypeVarGenerator::new();
    let mut reg = registry::build_registry(
        program,
        &mut type_var_gen,
        current_module_path,
        symbols,
        scopes,
    );
    // Merge dependency type definitions so cross-module struct/enum refs resolve.
    reg.merge_from(base_registry);
    // Stamp entries with their interned identity (#1068).
    reg.stamp_member_ids(identity.members);
    // Diagnose bad record projections (RFC-0116 §4) now that the registry is complete:
    // the conversion path is infallible and can only leave a stand-in behind, so precise
    // "unknown type / not a struct / no such field" reporting has to happen here.
    projections::check(program, &reg, current_module_path)
        .map_err(|e| with_rename_hint(e, &reg, current_module_path))?;
    let mut ctx = InferContext::new(
        reg,
        type_var_gen,
        imported_schemes,
        current_module_path.to_vec(),
    );
    ctx.set_definition_snapshot_sites(snapshot_sites);
    seed_identity(&mut ctx, program, identity);
    ctx.seed_glob_conflicts(deferred_conflicts);
    ctx.set_closure_rewrite_candidates(signature_advice::closure_rewrite_candidates(program));

    // Pre-pass: register built-in value bindings and hoist function names.
    registry::register_primitive_type_bindings(&mut ctx, std_prelude);
    inference::hoist_fun_decls(&program.decls, &mut ctx);
    let registry_ns = elapsed_ns(started);

    // Pass 1: walk AST, emit constraints, collect function generalizations.
    let started = Instant::now();
    let mut fun_generalizations: Vec<FunGeneralization> = vec![];
    inference::infer_program(program, &mut ctx, &mut fun_generalizations)
        .map_err(|e| with_rename_hint(e, ctx.registry(), current_module_path))
        .map_err(|e| name_inferred_capability(e, &ctx, identity.binding_spans))?;
    let infer_total_ns = elapsed_ns(started);
    let solve_after_inference = ctx.solve_stats();

    let started = Instant::now();
    let solved = ctx.solve()?;
    let final_solve_ns = elapsed_ns(started);
    // One-time, whole-program call (unlike the per-function ones this type
    // exists to speed up) -- downstream needs a real `&Substitution`, and
    // paying for that once here is fine.
    let subst = ctx.default_literal_vars(&solved).to_substitution();
    // metel-core#285: a bare variant that never resolved. Pass 2 only resolves these
    // where an expected type exists, so one still unresolved here is a name that means
    // nothing — reachable when it sits somewhere pass 2 never constructs, such as the
    // body of a closure that is never called.
    check_unresolved_variant_deferrals(&ctx, &subst)?;
    check_implicit_capture_copy_obligations(&ctx, &subst, current_module_path)?;
    check_deferred_closure_checks(&mut ctx, &subst, current_module_path);
    let solve_stats = ctx.solve_stats();
    let solve_ns = solve_after_inference.solve_ns + final_solve_ns;
    let inference_ns = infer_total_ns.saturating_sub(solve_after_inference.solve_ns);

    // Build SchemeEnv from user functions, then add all built-in schemes.
    let started = Instant::now();
    let type_var_gen = ctx.split_gen();
    let (scheme_env, scheme_ids) = build_module_scheme_env(
        fun_generalizations,
        imported_schemes,
        std_prelude,
        &SchemeOrigins::new(current_module_path, symbols, scopes, identity),
    );
    let scheme_env_ns = elapsed_ns(started);

    // Freeze decisions made by inference before construction starts. The typed-AST
    // pass receives concrete facts rather than mutable inference representation.
    let resolved_facts = handoff::ResolvedInferenceFacts::resolve(&ctx, &subst)?;

    // Pass 2: construct typed AST for the current module only.
    // The registry owns all type definitions; ConstructCtx derives concrete envs from it.
    let started = Instant::now();
    let typed_decls = construction::construct_program(
        program,
        &subst,
        &scheme_ids,
        ctx.registry(),
        type_var_gen,
        current_module_path,
        &resolved_facts,
        identity,
    )
    .map_err(|e| with_rename_hint(e, ctx.registry(), current_module_path))?;
    let construction_ns = elapsed_ns(started);

    // Return only user-defined names. Builtins (from CorePrelude) are available to
    // every module via the auto-glob and don't need to be in GlobalExports.
    let started = Instant::now();
    let user_scheme_env = user_defined_schemes(scheme_env, std_prelude, program);
    let finalize_ns = elapsed_ns(started);

    let final_registry = ctx.into_registry();
    Ok(CheckImplReport {
        typed_decls,
        scheme_env: user_scheme_env,
        scheme_ids,
        registry: final_registry,
        timings: TypecheckPhaseTimings {
            registry_ns,
            inference_ns,
            solve_ns,
            scheme_env_ns,
            construction_ns,
            finalize_ns,
            solve_calls: solve_stats.solve_calls,
            constraints_processed: solve_stats.constraints_processed,
        },
    })
}

/// Whether a still-generic captured type is `Copy` at the definition. A function
/// value is `Copy` by its real captured environment, which inference's provisional
/// use axis does not know (ADR-0063), so it is judged where that environment is
/// built, by construction, and never rejected here.
pub(super) fn capture_has_copy_grant(
    ctx: &InferContext,
    ty: &InferType,
    current_module: &[String],
    assumptions: &type_engine::AspectAssumptions,
) -> bool {
    match ty {
        // A `once` function is never `Copy`.
        InferType::Fun(_, _, crate::data::types::CallMultiplicity::Once, ..) => false,
        InferType::Fun(..) => true,
        _ => ctx
            .registry()
            .infer_type_is_copy(current_module, ty, assumptions),
    }
}

/// Aspect assumptions were keyed before later unification; re-key them on the solution so a grant
/// on a type parameter still applies to its aliases.
fn rekeyed_assumptions(
    assumptions: &type_engine::AspectAssumptions,
    subst: &Substitution,
) -> type_engine::AspectAssumptions {
    let mut rekeyed = type_engine::AspectAssumptions::new();
    for (var, aspects) in assumptions {
        if let InferType::Var(solved) = subst.apply(&InferType::Var(*var)) {
            rekeyed
                .entry(solved)
                .or_default()
                .extend(aspects.iter().cloned());
        }
    }
    rekeyed
}

/// A closure with no capture list may capture only `Copy` locals (spec
/// legality-6), and whether a type parameter is `Copy` is decided from the bounds in
/// scope at the definition, never per instantiation. A capture whose type is still
/// generic after solving therefore needs a `Copy` grant there; an unbounded
/// parameter or an unannotated (inferred) one has none. Fully concrete captures are
/// judged by construction, which sees the final type.
// arch-implements: ["arch.move-check.requirement-7"]
fn check_implicit_capture_copy_obligations(
    ctx: &InferContext,
    subst: &Substitution,
    current_module: &[String],
) -> Result<(), MetelError> {
    for obligation in ctx.implicit_capture_obligations() {
        let resolved = subst.apply(&obligation.ty);
        if type_engine::free_vars(&resolved).is_empty() {
            continue;
        }
        let assumptions = rekeyed_assumptions(&obligation.assumptions, subst);
        if !capture_has_copy_grant(ctx, &resolved, current_module, &assumptions) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0026,
                format!(
                    "closure captures non-`Copy` `{}`; add a capture list",
                    obligation.name
                ),
                &obligation.closure_span,
            ));
        }
    }
    Ok(())
}

/// Legality-8 and legality-25 for closures bound with no annotation, which have no expected function
/// type to take `once` or `var` from (metel-core#1684). They come after capture classification
/// (legality-19): a closure that captures a concrete non-`Copy` local with no capture list is `T0026`
/// first, and construction, which sees the final type, reports it. Within a closure the `once` check
/// precedes the `var` check, and a capture whose type is concrete is judged by construction too.
fn check_deferred_closure_checks(
    ctx: &mut InferContext,
    subst: &Substitution,
    current_module: &[String],
) {
    let mut inferred_once = Vec::new();
    for check in ctx.deferred_closure_checks() {
        // A closure passed where a function type is expected takes `once` and `var` from it, so the
        // checks below apply to the closure as written only where that type does not supply them.
        let (expected_once, expected_var) = match check.expected.as_ref().map(|ty| subst.apply(ty))
        {
            // `once` is above `var` on the capability chain, so a `once` slot permits a write too.
            Some(InferType::Fun(_, _, call, _, mutation)) => (
                call == crate::data::types::CallMultiplicity::Once,
                call == crate::data::types::CallMultiplicity::Once
                    || mutation == crate::data::types::CallMutation::Mutating,
            ),
            _ => (false, false),
        };
        let classified_first = ctx
            .implicit_capture_obligations()
            .iter()
            .filter(|obligation| obligation.closure_span == check.span)
            .any(|obligation| {
                let resolved = subst.apply(&obligation.ty);
                type_engine::free_vars(&resolved).is_empty()
                    && !capture_has_copy_grant(
                        ctx,
                        &resolved,
                        current_module,
                        &type_engine::AspectAssumptions::new(),
                    )
            });
        if classified_first {
            continue;
        }
        if let Some(obligation) = check.once.as_ref().filter(|_| !expected_once) {
            let resolved = subst.apply(&obligation.ty);
            let assumptions = rekeyed_assumptions(&obligation.assumptions, subst);
            if !type_engine::free_vars(&resolved).is_empty()
                && !capture_has_copy_grant(ctx, &resolved, current_module, &assumptions)
            {
                // The capture's type was not closed when the literal was checked, and it is not `Copy`
                // now: the literal consumes its environment, so it is `once` (legality-8). Where it
                // flows into a slot that asks for less, construction reports the mismatch.
                if matches!(
                    check.expected.as_ref().map(|ty| subst.apply(ty)),
                    Some(InferType::Fun(..))
                ) {
                    // A slot that asks for a reusable function decides the literal is one, so the
                    // consumption is the error (legality-18).
                    defer_capability_diagnostic(MetelError::type_error(
                        TypeErrorCode::T0027,
                        closure_uses::once_required_message(&obligation.name),
                        &check.span,
                    ));
                } else {
                    inferred_once.push((check.span.clone(), obligation.name.clone()));
                }
                continue;
            }
        }
        // A write to a `[&x]` capture asks for `&var` whatever the closure is passed to.
        if let Some(violation) = check
            .write
            .as_ref()
            .filter(|violation| violation.shared_ref || !expected_var)
        {
            defer_capability_diagnostic(MetelError::type_error(
                TypeErrorCode::T0028,
                violation.message(),
                &check.span,
            ));
        }
    }
    for (span, name) in inferred_once {
        ctx.record_closure_inferred_once(span.clone());
        ctx.record_closure_capability_reason(span, name, true);
    }
}

/// A function value that inference gave `once` or `var` flows into a slot that asks for less: the mismatch
/// names the capture that decided it and the two ways out (closures legality-8 and legality-25). The use is
/// found through the binding it names, so a shadowing `let` of the same name is not mistaken for it.
fn name_inferred_capability(
    mut err: MetelError,
    ctx: &InferContext,
    binding_spans: &crate::identity::BindingSpans,
) -> MetelError {
    let MetelError::TypeError {
        code: TypeErrorCode::T0001,
        message,
        start,
        end,
        filename,
        line,
        col,
    } = &mut err
    else {
        return err;
    };
    if !(message.contains("once fun") || message.contains("var fun")) {
        return err;
    }
    let used = crate::data::ast::Span {
        start: *start,
        end: *end,
        filename: filename.clone(),
        line: *line,
        col: *col,
    };
    // The mismatch is at the name that was used, or at the call it was passed to.
    let named = |site: &crate::data::ast::Span| {
        if let Some((capture, once)) = ctx.capability_reason_of_literal(site) {
            return Some(("this closure", capture, once));
        }
        let used_binding = binding_spans.get(site)?;
        ctx.let_literal_declarations()
            .find(|declaration| binding_spans.get(declaration) == Some(used_binding))
            .and_then(|declaration| ctx.inferred_capability_of_let(declaration))
    };
    let Some((name, capture, once)) =
        named(&used).or_else(|| ctx.call_ident_arguments_of(&used).find_map(named))
    else {
        return err;
    };
    let subject = if name == "this closure" {
        name.to_string()
    } else {
        format!("`{name}`")
    };
    let note = if once {
        format!(
            "{subject} is `once` because it consumes captured `{capture}`, and the type it flows into asks \
             for less; write that type as `once fun(..)`, or stop consuming `{capture}`"
        )
    } else {
        format!(
            "{subject} is `var` because it writes through captured `{capture}`, and the type it flows into asks \
             for less; write that type as `var fun(..)`, or stop writing `{capture}`"
        )
    };
    message.push_str(": ");
    message.push_str(&note);
    err
}

fn check_unresolved_variant_deferrals(
    ctx: &InferContext,
    subst: &Substitution,
) -> Result<(), MetelError> {
    if let Some((span, name)) = ctx.unresolved_variant_deferrals(subst).into_iter().next() {
        return Err(MetelError::type_error(
            crate::data::error::TypeErrorCode::T0002,
            format!(
                "cannot tell which enum `{name}` belongs to here; there is no expected \
                 type at this position — qualify it (`Enum::{name}`) or annotate the \
                 enclosing declaration"
            ),
            &span,
        ));
    }
    Ok(())
}

/// Build a module's `SchemeEnv` from its own generalized function types, plus
/// its imported schemes and the built-in prelude. Split out of
/// `check_impl_with_report` to keep that function under clippy's line-count
/// bar.
fn build_module_scheme_env(
    fun_generalizations: Vec<FunGeneralization>,
    imported_schemes: &SchemeEnv,
    std_prelude: &CorePrelude,
    origins: &SchemeOrigins<'_>,
) -> (SchemeEnv, SchemeIds) {
    let mut scheme_env: SchemeEnv = HashMap::new();
    let mut scheme_ids: SchemeIds = HashMap::new();
    for fg in fun_generalizations {
        // fg.fun_ty is already post-inline-solve (resolved_ty from infer_fun_decl).
        // Applying the final module-level subst would collapse generic TypeVars that
        // happened to appear in other functions' constraints. (METEL-137)
        let mut scheme = generalize_with_names(fg.fun_ty, &fg.env_fvs, &fg.name_map)
            .with_evidence_vars(&fg.evidence_vars)
            .with_row_remainders(&fg.row_remainders)
            .with_row_view_consumes(&fg.row_view_consumes)
            .with_bounds(&fg.bounds)
            .with_neg_bounds(&fg.neg_bounds)
            .with_record_kinds(&fg.record_kinds)
            .with_assoc_projections(&fg.assoc_projections)
            .with_assoc_eq_constraints(&fg.assoc_eq)
            .with_aspect_arguments(&fg.aspect_arguments)
            .with_opaque_returns(&fg.opaque_returns)
            .with_open_row_params(&fg.open_row_params);
        scheme.param_names = scheme
            .quantified_vars
            .iter()
            .map(|var| fg.name_map.get(var).cloned().unwrap_or_default())
            .collect();
        scheme.param_ids = scheme_param_ids(
            &scheme.param_names,
            origins.binding_spans.declared_type_params(&fg.span),
        );
        if let Some(binding) = origins.binding_spans.get(&fg.span) {
            scheme_ids.insert(binding, scheme.clone());
        }
        scheme_env.insert(fg.name, scheme);
    }
    // Imported schemes must be visible in the construction pass so calls to imported
    // functions can be constructed. Use or_insert so locally-defined names shadow imports.
    // INVARIANT: imported_schemes must be seeded into BOTH InferContext (above, via
    // bind_poly) AND scheme_env (here). Missing either breaks one of the two passes.
    // See ADR-0022.
    for (name, scheme) in imported_schemes {
        scheme_env
            .entry(name.clone())
            .or_insert_with(|| scheme.clone());
    }
    registry::register_builtin_schemes(&mut scheme_env, std_prelude);
    for (name, scheme) in &scheme_env {
        if let Some(symbol) = origins.value_symbol(name) {
            scheme_ids
                .entry(crate::identity::BindingId::Global(symbol))
                .or_insert_with(|| scheme.clone());
        }
    }
    (scheme_env, scheme_ids)
}

/// Declaration checks that need no inference: `native` is stdlib-only, and an impl method repeats its
/// aspect's parameter names.
fn early_declaration_checks(
    program: &Program,
    current_module_path: &[String],
    identity: FrozenIdentity<'_>,
) -> Result<(), MetelError> {
    enforce_native_stdlib_only(program, current_module_path)?;
    check_impl_parameter_names(program, &identity.binding_spans.method_params())?;
    check_impl_parameters_determined(program)
}

/// An `extend` block's type parameter must be one a use of the block can fix: the target or the implemented
/// aspect's arguments name it, or an associated-type equality, a bound's aspect arguments or a row equation on
/// a parameter so determined does (`C` in `extend<C, F> W<F> where F: Step<Out = C>`, metel-core#2376).
/// Anything else is a type no call can say (`T0002`).
fn check_impl_parameters_determined(program: &Program) -> Result<(), MetelError> {
    for decl in &program.decls {
        let Decl::Impl(block) = decl else { continue };
        if block.generics.is_empty() {
            continue;
        }
        // A target no method lookup reaches has its own, more specific diagnostic.
        reject_unregisterable_impl_target(block)?;
        let mut determined: std::collections::HashSet<String> = std::collections::HashSet::new();
        type_expr_names(&block.target_type, &mut determined);
        for argument in &block.aspect_type_args {
            type_expr_names(argument, &mut determined);
        }
        // A determined parameter determines what its bounds and row equations name, to a fixpoint.
        loop {
            let before = determined.len();
            for generic in &block.generics {
                if determined.contains(&generic.name) {
                    bounds_names(&generic.bounds, &mut determined);
                }
            }
            if let Some(clause) = &block.where_clause {
                for constraint in &clause.constraints {
                    if determined.contains(&constraint.name) {
                        bounds_names(&constraint.bounds, &mut determined);
                    }
                }
                for equation in &clause.row_equations {
                    if determined.contains(&equation.var) {
                        for (_, ty) in &equation.fields {
                            type_expr_names(ty, &mut determined);
                        }
                        determined.extend(equation.tail.var.iter().cloned());
                    }
                }
            }
            if determined.len() == before {
                break;
            }
        }
        if let Some(generic) = block
            .generics
            .iter()
            .find(|generic| !determined.contains(&generic.name))
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0002,
                format!(
                    "type parameter `{}` of this `extend` block is not determined by its uses: the \
                     target does not name it, and no associated-type equality or bound argument on a \
                     parameter the target names does, so no call can say what it is",
                    generic.name
                ),
                &block.span,
            ));
        }
    }
    Ok(())
}

/// The names a bound list writes: its aspects' arguments, associated-type equalities and row fields.
fn bounds_names(bounds: &[crate::data::ast::Bound], names: &mut std::collections::HashSet<String>) {
    for bound in bounds {
        match &bound.head {
            crate::data::ast::BoundHead::Aspect(aspect) => type_expr_names(aspect, names),
            crate::data::ast::BoundHead::Row(row) => {
                for field in &row.fields {
                    if let Some(ty) = &field.ty {
                        type_expr_names(ty, names);
                    }
                }
            }
        }
        for (_, ty) in &bound.assoc_bindings {
            type_expr_names(ty, names);
        }
    }
}

/// Every name a type expression writes as a type or a row variable.
fn type_expr_names(ty: &crate::data::ast::TypeExpr, names: &mut std::collections::HashSet<String>) {
    use crate::data::ast::TypeExpr;
    match ty {
        TypeExpr::Named(name, arguments, _) => {
            names.insert(name.clone());
            for argument in arguments {
                type_expr_names(argument, names);
            }
        }
        TypeExpr::Record(fields) => {
            for (_, field) in fields {
                type_expr_names(field, names);
            }
        }
        TypeExpr::OpenRecord(fields, tail) => {
            for (_, field) in fields {
                type_expr_names(field, names);
            }
            names.extend(tail.var.iter().cloned());
        }
        TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner)
        | TypeExpr::RowArgLiteral(inner) => type_expr_names(inner, names),
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            for param in params {
                type_expr_names(param, names);
            }
            if let Some(result) = return_type {
                type_expr_names(result, names);
            }
        }
        TypeExpr::ImplAspect { bound, .. } => type_expr_names(bound, names),
        TypeExpr::DynAspect { bound, markers, .. } => {
            type_expr_names(bound, names);
            for marker in markers {
                type_expr_names(marker, names);
            }
        }
        TypeExpr::Projection { base, .. } => type_expr_names(base, names),
        TypeExpr::RecordProjection { path, args, .. } => {
            names.extend(path.iter().cloned());
            for argument in args {
                type_expr_names(argument, names);
            }
        }
        TypeExpr::OpenRecordProjection {
            path, args, tail, ..
        } => {
            names.extend(path.iter().cloned());
            for argument in args {
                type_expr_names(argument, names);
            }
            names.extend(tail.var.iter().cloned());
        }
        TypeExpr::RowArg(tail) => names.extend(tail.var.iter().cloned()),
    }
}

/// RFC-0223 legality-4 (T0042): an aspect method has one set of parameter names, so every impl method
/// declares the same names, in the same order, as the aspect's declaration. Parameter names are how a
/// call through a bound, a `dyn` or the concrete type binds a keyword argument.
fn check_impl_parameter_names(
    program: &Program,
    methods: &HashMap<String, Vec<crate::identity::MethodParams>>,
) -> Result<(), MetelError> {
    use crate::identity::MethodOwner;
    for decl in &program.decls {
        let Decl::Impl(block) = decl else { continue };
        let Some(aspect) = &block.aspect_name else {
            continue;
        };
        for method in &block.methods {
            let declared: Vec<&crate::identity::MethodParams> = methods
                .get(&method.name)
                .into_iter()
                .flatten()
                .filter(|m| matches!(&m.owner, MethodOwner::Aspect(name) if name == aspect))
                // A different parameter count is a signature mismatch (T0012), reported by
                // conformance; T0042 is only for the same parameters under different names.
                .filter(|m| {
                    m.names.len()
                        == method
                            .params
                            .iter()
                            .filter(|p| p.receiver.is_none())
                            .count()
                })
                .collect();
            let written: Vec<&str> = method
                .params
                .iter()
                .filter(|param| param.receiver.is_none())
                .map(|param| param.name.as_str())
                .collect();
            let matches_some = declared.iter().any(|d| {
                d.names
                    .iter()
                    .map(String::as_str)
                    .eq(written.iter().copied())
            });
            if let Some(first) = declared.first()
                && !matches_some
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0042,
                    format!(
                        "`{}` in the impl of `{aspect}` declares parameters ({}), but the aspect \
                         declares ({}); an impl repeats the aspect's parameter names so a call \
                         binds the same keywords through a bound, a `dyn` or the concrete type",
                        method.name,
                        written.join(", "),
                        first.names.join(", ")
                    ),
                    &method.span,
                ));
            }
        }
    }
    Ok(())
}

/// Hand inference the frozen identity it reads: the block-local members, and the declared parameter
/// names of every function this module references, so a call
/// that names some of its arguments binds against them (RFC-0223, metel-core#1858).
fn seed_identity(ctx: &mut InferContext, program: &Program, identity: FrozenIdentity<'_>) {
    ctx.set_local_members(identity.members.local_members());
    let module_file = program.decls.iter().find_map(|decl| match decl {
        Decl::Fun(function) => Some(function.span.filename.as_str()),
        Decl::Let(binding) => Some(binding.span.filename.as_str()),
        _ => None,
    });
    ctx.set_method_params(identity.binding_spans.method_params());
    if let Some(filename) = module_file {
        ctx.set_callee_params(identity.binding_spans.callee_params_in_file(filename));
        ctx.set_callee_defaults(identity.binding_spans.callee_defaults_in_file(filename));
    }
}

/// The identity of each of a scheme's parameters, given the parameters its declaration introduces
/// (ADR-0067). This is the one place a parameter's spelling is paired with its identity: a scheme
/// is built from inference, which names its quantified variables, and the declaration list is the
/// identity pass's. An own parameter shadows a same-named header one, so the last match wins.
fn scheme_param_ids(
    param_names: &[String],
    declared: &[(String, crate::identity::TypeParamId)],
) -> Vec<Option<crate::identity::TypeParamId>> {
    param_names
        .iter()
        .map(|name| {
            declared
                .iter()
                .rev()
                .find(|(declared_name, _)| declared_name == name)
                .map(|(_, id)| *id)
        })
        .collect()
}

/// What a module's scheme names resolve through: its own declarations, its import scope, and
/// the binder spans the identity pass recorded.
struct SchemeOrigins<'a> {
    module: &'a [String],
    symbols: Option<&'a crate::identity::symbols::SymbolMap>,
    scopes: Option<
        &'a HashMap<Vec<String>, crate::pipeline::name_resolution::name_resolver::ModuleScope>,
    >,
    binding_spans: &'a crate::identity::BindingSpans,
}

impl<'a> SchemeOrigins<'a> {
    fn new(
        module: &'a [String],
        symbols: Option<&'a crate::identity::symbols::SymbolMap>,
        scopes: Option<
            &'a HashMap<Vec<String>, crate::pipeline::name_resolution::name_resolver::ModuleScope>,
        >,
        identity: FrozenIdentity<'a>,
    ) -> Self {
        Self {
            module,
            symbols,
            scopes,
            binding_spans: identity.binding_spans,
        }
    }

    /// The declaration a top-level value `name` denotes in this module: its own declaration, an
    /// explicit import, then a glob (user globs before the `std::core` auto-glob).
    fn value_symbol(&self, name: &str) -> Option<crate::identity::symbols::SymbolId> {
        let symbols = self.symbols?;
        if let Some(id) = symbols.get(&(self.module.to_vec(), Namespace::Value, name.to_string())) {
            return Some(*id);
        }
        let scope = self.scopes?.get(self.module)?;
        if let Some(binding) = scope.explicit.get(&(Namespace::Value, name.to_string())) {
            return Some(binding.symbol_id);
        }
        let mut std_hit = None;
        for (tier, glob_module) in &scope.globs {
            let Some(id) =
                crate::pipeline::name_resolution::name_resolver::resolve_name_provided_by_module(
                    glob_module,
                    name,
                    Namespace::Value,
                    symbols,
                    self.scopes?,
                )
            else {
                continue;
            };
            match tier {
                GlobTier::User => return Some(id),
                GlobTier::Std => std_hit = std_hit.or(Some(id)),
            }
        }
        std_hit
    }
}

fn accumulate_typecheck_timings(target: &mut TypecheckPhaseTimings, source: TypecheckPhaseTimings) {
    target.registry_ns += source.registry_ns;
    target.inference_ns += source.inference_ns;
    target.solve_ns += source.solve_ns;
    target.scheme_env_ns += source.scheme_env_ns;
    target.construction_ns += source.construction_ns;
    target.finalize_ns += source.finalize_ns;
    target.solve_calls += source.solve_calls;
    target.constraints_processed += source.constraints_processed;
}

fn elapsed_ns(started: Instant) -> u64 {
    started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64
}

fn top_level_value_names(program: &Program) -> HashSet<String> {
    program
        .decls
        .iter()
        .filter_map(|decl| match decl {
            Decl::Fun(d) => Some(d.name.clone()),
            Decl::Let(d) => Some(d.name.clone()),
            Decl::Mut(d) => Some(d.name.clone()),
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests;
