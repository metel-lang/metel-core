//! A parse-driven walk that assigns structural identities to the lexical
//! bindings and value references inside a module's function bodies.
//!
//! It walks free functions, impl methods, and aspect default-method bodies —
//! including their nested blocks, functions, closures, `let` / `mut`, loop
//! bindings, and match-arm patterns — and gives every binding a [`LocalId`] and
//! every value use a [`RefId`] and a [`Resolution`].
//!
//! The walk itself resolves only *lexically-bound* uses, to [`BindingId::Local`].
//! A post-pass ([`classify_globals`]) then promotes any still-`Unresolved` use
//! whose site the name resolver already bound to a global, reusing
//! [`ResolvedNames::references`] so no independent resolution decision is taken.
//! A use that is neither a lexical local nor a resolved global stays
//! [`UnresolvedCause::NotInScope`]; [`UnresolvedCause::VisibilityDenied`] needs
//! the typechecker's T0009 determination and is filled in at the post-inference
//! freeze (#1051).
//!
//! [`LocalId`]: super::LocalId
//! [`RefId`]: super::RefId

use std::collections::HashMap;

use crate::identity::symbols::Namespace;

use crate::data::ast::{
    AspectDecl, AspectMethod, AssignTarget, Block, Bound, BoundHead, CaptureSpec, Decl, Expr,
    ForInit, FunDecl, GenericParam, ImplBlock, MatchArm, Param, Pattern, RowTail, Span, Stmt,
    TypeExpr, WhereClause,
};
use crate::pipeline::name_resolution::name_resolver::{
    BindingKind, ModuleScope, ResolvedNames, canonical_path, impl_method_symbol_name,
    method_symbol_name,
};

use super::lexical_path::{LexicalPath, LexicalSeg};
use super::position::{PositionHit, PositionIndex};
use super::{
    BindingId, DefinitionInfo, DefinitionKind, GenericLevel, LocalId, ModuleId, ModuleTable,
    NameInterner, RefId, Resolution, ResolutionMap, TypeParamId, UnresolvedCause, UnresolvedRef,
    structural_hash,
};

/// Read-only context for turning a module-qualified path's prefix segments into
/// [`PositionHit::ModuleSegment`] hits (metel-core#1070). Assembled per module
/// so the current module's import scope is in hand.
#[derive(Clone, Copy)]
pub struct ModuleNav<'a> {
    /// Every interned module namespace.
    pub table: &'a ModuleTable,
    /// Diamond-dependency alias → canonical path map (`graph.path_aliases`).
    pub aliases: &'a HashMap<Vec<String>, Vec<String>>,
    /// The importing module's own resolved scope, for a leading segment that is
    /// a local module handle (`import std::math;` → `math::sin`).
    pub scope: Option<&'a ModuleScope>,
    /// The name resolver's canonical `(module path, name) -> SymbolId` table,
    /// for resolving a qualified path's own item segment (metel-core#1050).
    pub symbols: &'a crate::identity::symbols::SymbolMap,
}

/// Graph-wide inputs for module-segment resolution, from which
/// [`allocate_graph`] derives a per-module [`ModuleNav`].
#[derive(Clone, Copy)]
pub struct GraphModuleNav<'a> {
    /// Every interned module namespace.
    pub table: &'a ModuleTable,
    /// Diamond-dependency alias → canonical path map (`graph.path_aliases`).
    pub aliases: &'a HashMap<Vec<String>, Vec<String>>,
}

impl ModuleNav<'_> {
    /// The canonical path the first `len` segments of `segments` denote as a
    /// module namespace, if any — dereferencing a leading local module handle
    /// and diamond-dependency aliases. Keyword roots (`root` / `self` / `super`)
    /// are not resolved here.
    fn prefix_module_path(&self, segments: &[String], len: usize) -> Option<Vec<String>> {
        let (first, rest) = segments.split_first()?;
        if matches!(first.as_str(), "root" | "self" | "super") {
            return None;
        }
        // A leading segment bound as a whole-module handle in this scope.
        if let Some(binding) = self
            .scope
            .and_then(|s| s.explicit.get(&(Namespace::Type, first.clone())))
            && binding.kind == BindingKind::Module
        {
            let mut path = binding.source_module.clone();
            path.extend_from_slice(&rest[..len.saturating_sub(1)]);
            return Some(canonical_path(&path, self.aliases));
        }
        Some(canonical_path(&segments[..len], self.aliases))
    }

    /// `(segment index, ModuleId)` for every prefix of `segments` that names a
    /// known module — the click targets for module-segment go-to-definition.
    fn segment_hits(&self, segments: &[String]) -> Vec<(usize, ModuleId)> {
        let mut hits = Vec::new();
        // A path's last segment is the item, never a module target; only
        // proper prefixes can denote a namespace.
        for len in 1..segments.len() {
            if let Some(path) = self.prefix_module_path(segments, len)
                && let Some(id) = self.table.lookup(&path)
            {
                hits.push((len - 1, id));
            }
        }
        hits
    }

    /// The `SymbolId` a qualified path's own *item* segment (the last one)
    /// names, if its prefix resolves to a known module — the click target for
    /// value-level go-to-definition/find-references on `foo::bar`
    /// (metel-core#1050), complementing `segment_hits`'s module-prefix hits.
    /// `None` for a single-segment path (nothing qualified to resolve here;
    /// `Expr::Ident` covers that) or a prefix that isn't a known module (a
    /// type/member-position path, e.g. `Type::method` -- that identity rides
    /// the typed IR via `type_id`/`variant_id` instead, metel-core#1093).
    fn item_ref(&self, segments: &[String]) -> Option<(usize, crate::identity::symbols::SymbolId)> {
        let prefix_len = segments.len().checked_sub(1).filter(|&n| n > 0)?;
        let module_path = self.prefix_module_path(segments, prefix_len)?;
        let item_name = segments.last()?;
        // A qualified path's item is a value (`m::f`) or, failing that, a type (`m::Unit`).
        let sym = [Namespace::Value, Namespace::Type]
            .into_iter()
            .find_map(|ns| {
                self.symbols
                    .get(&(module_path.clone(), ns, item_name.clone()))
            })?;
        let sym = *sym;
        Some((segments.len() - 1, sym))
    }
}

/// The identity artefacts produced for one module: the durable identity-keyed
/// [`ResolutionMap`] and the volatile position lookup rebuilt alongside it.
#[derive(Debug, Clone, Default)]
pub struct Allocation {
    /// Identity-keyed resolved facts. Durable.
    pub resolution: ResolutionMap,
    /// Byte-offset → identity. Rebuilt per snapshot; never a semantic input.
    pub positions: PositionIndex,
    /// The transient span → [`BindingId`] bridge for the typed-AST pass.
    pub binding_spans: BindingSpans,
}

/// The generic lists and return type of the declaration whose body [`walk_body`] walks: what the
/// written types in its signature and body can denote.
#[derive(Default)]
struct SigTypes<'a> {
    generics: Vec<(GenericLevel, Vec<&'a str>)>,
    return_type: Option<&'a TypeExpr>,
    /// The declaration's own span: the key its generic parameters are filed under.
    decl_span: Option<&'a Span>,
    /// The function's own `<T: Bound>` lists and `where` clause: written types in them name its
    /// parameters too.
    own_generics: &'a [GenericParam],
    where_clause: Option<&'a WhereClause>,
}

impl<'a> SigTypes<'a> {
    fn of_function(fun: &'a FunDecl) -> Self {
        Self {
            generics: vec![(GenericLevel::Own, generic_names(&fun.generics))],
            return_type: fun.return_type.as_ref(),
            decl_span: Some(&fun.span),
            own_generics: &fun.generics,
            where_clause: fun.where_clause.as_ref(),
        }
    }

    fn of_method(container: &'a [GenericParam], method: &'a FunDecl) -> Self {
        Self {
            generics: vec![
                (GenericLevel::Container, generic_names(container)),
                (GenericLevel::Own, generic_names(&method.generics)),
            ],
            return_type: method.return_type.as_ref(),
            decl_span: Some(&method.span),
            own_generics: &method.generics,
            where_clause: method.where_clause.as_ref(),
        }
    }

    fn of_aspect_method(container: &'a [String], method: &'a AspectMethod) -> Self {
        Self {
            generics: vec![
                (
                    GenericLevel::Container,
                    container.iter().map(String::as_str).collect(),
                ),
                (GenericLevel::Own, generic_names(&method.generics)),
            ],
            return_type: method.return_type.as_ref(),
            decl_span: Some(&method.span),
            own_generics: &method.generics,
            where_clause: None,
        }
    }
}

/// Record each method of an `extend` block under its method name (RFC-0223).
fn record_impl_method_params(impl_block: &ImplBlock, acc: &mut ModuleAlloc) {
    let target = match &impl_block.target_type {
        crate::data::ast::TypeExpr::Named(name, _, _) => Some(name.clone()),
        _ => None,
    };
    for method in &impl_block.methods {
        acc.method_params.push((
            method.name.clone(),
            MethodParams {
                owner: MethodOwner::Impl {
                    target: target.clone(),
                    aspect: impl_block.aspect_name.clone(),
                },
                names: declared_param_names(method),
                defaults: declared_param_defaults(&method.params),
                span: method.span.clone(),
            },
        ));
    }
}

/// Record each method an aspect declares under its method name (RFC-0223).
fn record_aspect_method_params(aspect: &AspectDecl, acc: &mut ModuleAlloc) {
    for method in &aspect.methods {
        acc.method_params.push((
            method.name.clone(),
            MethodParams {
                owner: MethodOwner::Aspect(aspect.name.clone()),
                names: method
                    .params
                    .iter()
                    .filter(|param| param.receiver.is_none())
                    .map(|param| param.name.clone())
                    .collect(),
                defaults: declared_param_defaults(&method.params),
                span: method.span.clone(),
            },
        ));
    }
}

/// The value-parameter names a function declares, receiver excluded (RFC-0223).
fn declared_param_names(fun: &FunDecl) -> std::rc::Rc<[String]> {
    fun.params
        .iter()
        .filter(|param| param.receiver.is_none())
        .map(|param| param.name.clone())
        .collect()
}

/// Which value parameters declare a default (RFC-0248), receiver excluded, aligned with the names.
fn declared_param_defaults(params: &[crate::data::ast::Param]) -> std::rc::Rc<[bool]> {
    params
        .iter()
        .filter(|param| param.receiver.is_none())
        .map(|param| param.default.is_some())
        .collect()
}

fn generic_names(generics: &[GenericParam]) -> Vec<&str> {
    generics.iter().map(|g| g.name.as_str()).collect()
}

/// Where a method's declared parameter names come from (RFC-0223): an aspect's own declaration, which
/// is the one set of names every impl must repeat, or an impl method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MethodOwner {
    /// The aspect's declaration of the method.
    Aspect(String),
    /// A method of an `extend` block: its target's head type (`None` for a structural target such as
    /// `i64[]`) and the aspect it implements, if any.
    Impl {
        target: Option<String>,
        aspect: Option<String>,
    },
}

/// One declared method's value-parameter names, receiver excluded.
#[derive(Debug, Clone)]
pub struct MethodParams {
    pub owner: MethodOwner,
    pub names: std::rc::Rc<[String]>,
    /// Which of `names` declare a default (RFC-0248), aligned with them.
    pub defaults: std::rc::Rc<[bool]>,
    /// Where the method is declared, for diagnostics.
    pub span: Span,
}

/// Declared-name spans, resolved value-reference spans, and whole impl-method
/// declaration spans → their [`BindingId`]. Whole declarations join body facts
/// only; they are not name sites in the editor position index.
///
/// A **transient construction-time bridge** (metel-core#1052): the typed-AST
/// pass stamps a node's `BindingId` by looking its span up here, then discards
/// the table — only the `BindingId` is frozen onto the node. It is not a
/// durable artifact and never a runtime input. `path_normalizer` and the
/// lowering passes leave `Expr::Ident` and binding-name spans untouched, so
/// parse-time spans match what construction sees.
#[derive(Debug, Clone, Default)]
pub struct BindingSpans {
    bindings: HashMap<Span, BindingId>,
    /// The span of each written type name that denotes a generic parameter → that parameter
    /// (ADR-0067). Read off a [`crate::data::ast::TypeExpr::Named`]'s span; only the id is kept.
    type_params: HashMap<Span, TypeParamId>,
    /// A function or method declaration's span → the generic parameters it declares, outermost
    /// list first. The one place a parameter's spelling is paired with its identity: a scheme's
    /// `param_names` are joined to ids here, once, where the scheme is built.
    declared_type_params: HashMap<Span, Vec<(String, TypeParamId)>>,
    /// A `struct` or `enum` declaration → the generic parameters it declares, in order. A literal
    /// or pattern of the type pairs them with its type arguments by position.
    type_decl_params: HashMap<super::SymbolId, Vec<(String, TypeParamId)>>,
    /// A function's declared value-parameter names, receiver excluded, in declaration order, keyed by
    /// the function's symbol (RFC-0223, metel-core#1858). A call binds keyword arguments against
    /// these; a type carries no names, so this is the one place a callee's parameter names live.
    callee_params: HashMap<BindingId, std::rc::Rc<[String]>>,
    /// Which of each function's value parameters declare a default (RFC-0248), aligned with
    /// `callee_params`.
    callee_defaults: HashMap<BindingId, std::rc::Rc<[bool]>>,
    /// Every aspect and impl method's declared parameter names by method name, graph-wide. A method
    /// call resolves its receiver only during checking, so it finds the names here by the method's
    /// name and narrows by owner (RFC-0223, metel-core#1858). Shared, so each module's inference pass
    /// takes a cheap handle.
    method_params: std::rc::Rc<HashMap<String, Vec<MethodParams>>>,
}

impl BindingSpans {
    /// The binding whose definition, method declaration or resolved-reference
    /// span is exactly `span`.
    #[must_use]
    pub fn get(&self, span: &Span) -> Option<BindingId> {
        self.bindings.get(span).copied()
    }

    /// The generic parameter the type name written at `span` denotes, if it denotes one.
    #[must_use]
    pub fn type_param_at(&self, span: &Span) -> Option<TypeParamId> {
        self.type_params.get(span).copied()
    }

    /// The generic parameters the function or method declared at `span` introduces, the
    /// enclosing `extend` or aspect header's first.
    #[must_use]
    pub fn declared_type_params(&self, span: &Span) -> &[(String, TypeParamId)] {
        self.declared_type_params
            .get(span)
            .map_or(&[], Vec::as_slice)
    }

    /// The value-parameter names declared by the function `symbol`, receiver excluded, in order, or
    /// `None` when `symbol` is not a function the identity walk recorded (a builtin, a native with no
    /// declaration here).
    #[must_use]
    pub fn callee_params(&self, binding: BindingId) -> Option<&[String]> {
        self.callee_params.get(&binding).map(|names| &**names)
    }

    /// Which of the function's value parameters declare a default (RFC-0248), aligned with
    /// [`Self::callee_params`].
    #[must_use]
    pub fn callee_defaults(&self, binding: BindingId) -> Option<&[bool]> {
        self.callee_defaults
            .get(&binding)
            .map(|defaults| &**defaults)
    }

    /// A shared handle on every declared method's parameter names, by method name.
    #[must_use]
    pub fn method_params(&self) -> std::rc::Rc<HashMap<String, Vec<MethodParams>>> {
        std::rc::Rc::clone(&self.method_params)
    }

    /// Every reference in `filename` that resolves to a function with recorded parameter names, with
    /// those names. The inference pass has no handle on the frozen identity, so it is handed this
    /// slice once per module (RFC-0223, metel-core#1858).
    #[must_use]
    pub fn callee_params_in_file(&self, filename: &str) -> HashMap<Span, std::rc::Rc<[String]>> {
        self.bindings
            .iter()
            .filter(|(span, _)| span.filename == filename)
            .filter_map(|(span, binding)| {
                let names = self.callee_params.get(binding)?;
                Some((span.clone(), std::rc::Rc::clone(names)))
            })
            .collect()
    }

    /// As [`Self::callee_params_in_file`], for which parameters declare a default (RFC-0248).
    #[must_use]
    pub fn callee_defaults_in_file(&self, filename: &str) -> HashMap<Span, std::rc::Rc<[bool]>> {
        self.bindings
            .iter()
            .filter(|(span, _)| span.filename == filename)
            .filter_map(|(span, binding)| {
                let defaults = self.callee_defaults.get(binding)?;
                Some((span.clone(), std::rc::Rc::clone(defaults)))
            })
            .collect()
    }

    /// The generic parameters the `struct` or `enum` declared as `symbol` introduces, in order.
    #[must_use]
    pub fn type_decl_params(&self, symbol: super::SymbolId) -> &[(String, TypeParamId)] {
        self.type_decl_params
            .get(&symbol)
            .map_or(&[], Vec::as_slice)
    }

    /// Number of recorded binding spans.
    #[must_use]
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Whether no binding span is recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }
}

/// Assign structural identities to every binding and value reference in
/// `decls`, the top-level declarations of the module at `module_path`.
///
/// `names` is read-only: it maps an owning function's spelling to its
/// [`SymbolId`], and its span-keyed reference table drives the global-use
/// post-pass ([`classify_globals`]).
#[must_use]
// arch-implements: ["arch.resolution.requirement-1"]
// arch-implements: ["arch.resolution.requirement-2"]
// arch-implements: ["arch.resolution.requirement-5"]
pub fn allocate_module(
    module_path: &[String],
    decls: &[Decl],
    names: &ResolvedNames,
    interner: &mut NameInterner,
    nav: ModuleNav<'_>,
) -> Allocation {
    let mut acc = ModuleAlloc::default();
    let mut method_ordinals = HashMap::<super::SymbolId, u32>::new();

    for decl in decls {
        match decl {
            Decl::Fun(fun) => {
                let key = (module_path.to_vec(), Namespace::Value, fun.name.clone());
                if let Some(&sym) = names.symbols.get(&key) {
                    // The declaration's own span names its symbol, so construction reads a
                    // top-level function's identity off the span like any other binding.
                    acc.method_body_spans
                        .insert(fun.span.clone(), BindingId::Global(sym));
                    acc.callee_params
                        .insert(BindingId::Global(sym), declared_param_names(fun));
                    acc.callee_defaults
                        .insert(BindingId::Global(sym), declared_param_defaults(&fun.params));
                    walk_body(
                        BindingId::Global(sym),
                        &fun.params,
                        &fun.body,
                        &SigTypes::of_function(fun),
                        interner,
                        &mut acc,
                        nav,
                    );
                }
            }
            Decl::Let(d) => {
                let key = (module_path.to_vec(), Namespace::Value, d.name.clone());
                if let Some(&sym) = names.symbols.get(&key) {
                    acc.method_body_spans
                        .insert(d.span.clone(), BindingId::Global(sym));
                    walk_value_body(BindingId::Global(sym), &d.value, interner, &mut acc, nav);
                }
            }
            Decl::Mut(d) => {
                let key = (module_path.to_vec(), Namespace::Value, d.name.clone());
                if let Some(&sym) = names.symbols.get(&key) {
                    acc.method_body_spans
                        .insert(d.span.clone(), BindingId::Global(sym));
                    walk_value_body(BindingId::Global(sym), &d.value, interner, &mut acc, nav);
                }
            }
            Decl::Impl(impl_block) => {
                record_impl_method_params(impl_block, &mut acc);
                walk_impl_methods(
                    module_path,
                    impl_block,
                    names,
                    &mut method_ordinals,
                    interner,
                    &mut acc,
                    nav,
                );
            }
            Decl::Struct(_) | Decl::Enum(_) => {
                walk_type_decl_item(module_path, decl, names, interner, &mut acc, nav);
            }
            Decl::Aspect(aspect) => {
                record_aspect_method_params(aspect, &mut acc);
                walk_aspect_methods(module_path, aspect, names, interner, &mut acc, nav);
            }
            _ => {}
        }
    }

    // The module's bare top-level statements (a script-style `for`, `match` or block) are code
    // too: a binding inside one needs a lexical identity like any other (metel-core#1570).
    let statements: Vec<Decl> = decls
        .iter()
        .filter(|decl| matches!(decl, Decl::Stmt(_)))
        .cloned()
        .collect();
    if !statements.is_empty() {
        walk_module_statements(
            module_body_owner(module_path),
            statements,
            interner,
            &mut acc,
            nav,
        );
    }

    // The lexical walk resolves only lexically-bound uses. Reclassify each
    // still-`Unresolved` use whose site the name resolver already bound to a
    // global (`ResolvedNames::references`, keyed by reference-site span). A
    // use that is neither a lexical local nor a resolved global stays
    // `Unresolved { NotInScope }`; `VisibilityDenied` needs the typechecker's
    // T0009 determination and is populated at the post-inference freeze (#1051).
    classify_globals(&mut acc.out, &acc.positions, names);

    let mut binding_spans = binding_spans_from(&acc.positions, &acc.out);
    binding_spans.bindings.extend(acc.method_body_spans);
    binding_spans.type_params = acc.type_param_spans;
    binding_spans.declared_type_params = acc.declared_type_params;
    binding_spans.type_decl_params = acc.type_decl_params;
    binding_spans.callee_params = acc.callee_params;
    binding_spans.callee_defaults = acc.callee_defaults;
    for (method, params) in acc.method_params {
        std::rc::Rc::make_mut(&mut binding_spans.method_params)
            .entry(method)
            .or_default()
            .push(params);
    }
    Allocation {
        resolution: acc.out,
        positions: PositionIndex::from_entries(acc.positions),
        binding_spans,
    }
}

/// Build the span → [`BindingId`] bridge (see [`Allocation::binding_spans`])
/// from the walk's raw position entries: every definition site, plus every
/// reference site whose resolution is `Resolved`. Run after `classify_globals`.
fn binding_spans_from(positions: &[(Span, PositionHit)], map: &ResolutionMap) -> BindingSpans {
    let mut out = HashMap::new();
    for (span, hit) in positions {
        let binding = match hit {
            PositionHit::Definition(b) => Some(*b),
            PositionHit::Reference(rid) => map.references.get(rid).and_then(Resolution::binding),
            PositionHit::ModuleSegment(_) => None,
        };
        if let Some(b) = binding {
            out.insert(span.clone(), b);
        }
    }
    BindingSpans {
        bindings: out,
        ..BindingSpans::default()
    }
}

/// The three per-module accumulators the identity walk fills, bundled so
/// [`walk_body`] takes one `&mut` handle instead of three.
#[derive(Default)]
struct ModuleAlloc {
    out: ResolutionMap,
    positions: Vec<(Span, PositionHit)>,
    collision: CollisionGuard,
    // Whole declaration spans join construction facts but must not turn
    // literals or whitespace into name sites in the editor position index.
    method_body_spans: HashMap<Span, BindingId>,
    type_param_spans: HashMap<Span, TypeParamId>,
    declared_type_params: HashMap<Span, Vec<(String, TypeParamId)>>,
    type_decl_params: HashMap<super::SymbolId, Vec<(String, TypeParamId)>>,
    callee_params: HashMap<BindingId, std::rc::Rc<[String]>>,
    callee_defaults: HashMap<BindingId, std::rc::Rc<[bool]>>,
    method_params: Vec<(String, MethodParams)>,
}

/// Promote `Unresolved` references that the name resolver bound to a global
/// declaration to `Resolved(BindingId::Global(_))`, using the resolver's own
/// span-keyed reference table so this takes no independent resolution decision.
fn classify_globals(
    map: &mut ResolutionMap,
    positions: &[(Span, PositionHit)],
    names: &ResolvedNames,
) {
    for (span, hit) in positions {
        let PositionHit::Reference(rid) = hit else {
            continue;
        };
        let Some(Resolution::Unresolved(_)) = map.references.get(rid) else {
            continue;
        };
        if let Some(&sym) = names.references.get(span) {
            map.references
                .insert(*rid, Resolution::Resolved(BindingId::Global(sym)));
        }
    }
}

/// Allocate every module in a graph-shaped declaration collection.
///
/// Module-local allocations are merged by identity. Owners are global symbols,
/// whose module path is part of their identity, so structurally identical
/// function bodies in different modules remain distinct.
#[must_use]
pub fn allocate_graph(
    modules: &[(Vec<String>, &[Decl])],
    names: &ResolvedNames,
    interner: &mut NameInterner,
    graph_nav: GraphModuleNav<'_>,
) -> Allocation {
    let mut resolution = ResolutionMap::default();
    let mut positions = Vec::with_capacity(modules.len());
    let mut binding_spans = BindingSpans::default();
    for (module_path, decls) in modules {
        let nav = ModuleNav {
            table: graph_nav.table,
            aliases: graph_nav.aliases,
            scope: names.scopes.get(module_path.as_slice()),
            symbols: &names.symbols,
        };
        let allocation = allocate_module(module_path, decls, names, interner, nav);
        resolution.extend_from(allocation.resolution);
        positions.push(allocation.positions);
        binding_spans
            .bindings
            .extend(allocation.binding_spans.bindings);
        binding_spans
            .type_params
            .extend(allocation.binding_spans.type_params);
        binding_spans
            .declared_type_params
            .extend(allocation.binding_spans.declared_type_params);
        binding_spans
            .type_decl_params
            .extend(allocation.binding_spans.type_decl_params);
        binding_spans
            .callee_params
            .extend(allocation.binding_spans.callee_params);
        binding_spans
            .callee_defaults
            .extend(allocation.binding_spans.callee_defaults);
        for (method, entries) in allocation.binding_spans.method_params.iter() {
            std::rc::Rc::make_mut(&mut binding_spans.method_params)
                .entry(method.clone())
                .or_default()
                .extend(entries.iter().cloned());
        }
    }
    Allocation {
        resolution,
        positions: PositionIndex::from_indices(positions),
        binding_spans,
    }
}

/// Convenience wrapper: run [`allocate_graph`] straight off a loaded
/// (pre-normalization) [`ModuleGraph`], mirroring `analyze_graph`'s setup. The
/// interpreter pipeline calls this for the span → [`BindingId`] bridge
/// ([`Allocation::binding_spans`], metel-core#1052); it has no `Analysis` to
/// hang the tables on and does not need module-segment navigation, so a
/// throwaway [`ModuleTable`] backs `GraphModuleNav`.
///
/// [`ModuleGraph`]: crate::pipeline::parsing::module_loader::ModuleGraph
#[must_use]
pub fn allocate_for_graph(
    graph: &crate::pipeline::parsing::module_loader::ModuleGraph,
    names: &ResolvedNames,
) -> Allocation {
    let modules: Vec<(Vec<String>, &[Decl])> = graph
        .modules
        .iter()
        .map(|m| (m.module_path.clone(), m.program.decls.as_slice()))
        .collect();
    // Sorted, not `graph.modules`'s own load order -- see the matching comment
    // in `analysis::analyze_graph` (metel-core#1048).
    let mut sorted_modules: Vec<&crate::pipeline::parsing::module_loader::LoadedModule> =
        graph.modules.iter().collect();
    sorted_modules.sort_by(|a, b| a.module_path.cmp(&b.module_path));
    let mut module_table = ModuleTable::new();
    for m in sorted_modules {
        module_table.intern(&m.module_path, None);
    }
    allocate_graph(
        &modules,
        names,
        &mut NameInterner::new(),
        GraphModuleNav {
            table: &module_table,
            aliases: &graph.path_aliases,
        },
    )
}

fn allocate_method_body(
    symbol: super::SymbolId,
    ordinal: u32,
    method: &crate::data::ast::FunDecl,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
) -> BindingId {
    let group = BindingId::Global(symbol);
    let path = LexicalPath::root().child(LexicalSeg::MethodBody(ordinal));
    let id = LocalId(structural_hash(group, &path));
    acc.collision.check_local(id, group, &path);
    let binder = BindingId::Local(id);
    acc.out.definitions.insert(
        binder,
        DefinitionInfo {
            kind: DefinitionKind::MethodBody,
            name: interner.name(&method.name),
            span: method.span.clone(),
        },
    );
    acc.method_body_spans.insert(method.span.clone(), binder);
    binder
}

pub(crate) fn allocate_inherited_body(
    source_method: super::SymbolId,
    target: super::InheritedMethodTarget,
    implementation_module: &[String],
    ordinal: u32,
    method: &crate::data::ast::FunDecl,
    source: &BindingSpans,
) -> (BindingId, BindingSpans) {
    let path = LexicalPath::root().child(LexicalSeg::InheritedMethod {
        target,
        module: implementation_module.to_vec(),
        ordinal,
    });
    let binder = BindingId::Local(LocalId(structural_hash(
        BindingId::Global(source_method),
        &path,
    )));
    let mut acc = ModuleAlloc::default();
    let table = ModuleTable::new();
    let aliases = HashMap::new();
    let symbols = HashMap::new();
    walk_body(
        binder,
        &method.params,
        &method.body,
        &SigTypes::default(),
        &mut NameInterner::new(),
        &mut acc,
        ModuleNav {
            table: &table,
            aliases: &aliases,
            scope: None,
            symbols: &symbols,
        },
    );
    // Global references retain the source aspect's resolution. Locals belong
    // to the inherited body, so copying the source LocalIds would conflate impls.
    let mut spans = BindingSpans {
        bindings: source
            .bindings
            .iter()
            .filter(|(_, binding)| matches!(binding, BindingId::Global(_)))
            .map(|(span, binding)| (span.clone(), *binding))
            .collect(),
        // Keyed by method name, not by position: a keyword call in the inherited body binds
        // against the same declarations the source body's does (RFC-0223, RFC-0282).
        method_params: source.method_params(),
        ..BindingSpans::default()
    };
    spans
        .bindings
        .extend(binding_spans_from(&acc.positions, &acc.out).bindings);
    spans.bindings.insert(method.span.clone(), binder);
    (binder, spans)
}

/// Walk each method of one `extend` block under its method symbol's owner.
fn walk_impl_methods(
    module_path: &[String],
    impl_block: &ImplBlock,
    names: &ResolvedNames,
    method_ordinals: &mut HashMap<super::SymbolId, u32>,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    for method in &impl_block.methods {
        let Some(method_name) = impl_method_symbol_name(impl_block, &method.name) else {
            continue;
        };
        let key = (module_path.to_vec(), Namespace::Value, method_name);
        if let Some(&sym) = names.symbols.get(&key) {
            let ordinal = method_ordinals.entry(sym).or_default();
            let owner = allocate_method_body(sym, *ordinal, method, interner, acc);
            *ordinal += 1;
            let sig = SigTypes::of_method(&impl_block.generics, method);
            walk_body(
                owner,
                &method.params,
                &method.body,
                &sig,
                interner,
                acc,
                nav,
            );
        }
    }
}

/// Walk one function-shaped body (a free function, an impl method, or an aspect
/// default method): bind its parameters, then walk its block.
fn walk_body(
    owner: BindingId,
    params: &[Param],
    body: &Block,
    sig: &SigTypes<'_>,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    let mut walker = Walker::new(owner, interner, acc, nav);
    walker.declare_signature(sig, params);
    for (i, param) in params.iter().enumerate() {
        walker.bind(
            &param.name,
            &param.span,
            DefinitionKind::Param,
            LexicalSeg::Param(u32::try_from(i).unwrap_or(u32::MAX)),
        );
    }
    walker.walk_block(body);
}

/// The owner of a module's bare top-level statements: not a declaration, so not a `SymbolId`, but
/// a stable key per module so the structural hash of a binding inside one stays distinct from every
/// function body's.
fn module_body_owner(module_path: &[String]) -> BindingId {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    "metel.identity.module-body".hash(&mut hasher);
    module_path.hash(&mut hasher);
    BindingId::Local(LocalId(hasher.finish()))
}

/// Walk a module's bare top-level statements as one block under [`module_body_owner`].
fn walk_module_statements(
    owner: BindingId,
    statements: Vec<Decl>,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    let block = Block {
        stmts: statements,
        tail: None,
        span: Span::new(0, 0, ""),
    };
    walk_body(owner, &[], &block, &SigTypes::default(), interner, acc, nav);
}

/// Walk a top-level `let`/`mut`'s own initializer expression (metel-core#1100)
/// — no parameters, no enclosing block, just the expression itself, owned by
/// the declaration's own `SymbolId`. Without this, any reference *inside*
/// such an initializer (e.g. `let apply_fn := add_one;`) is never visited by
/// the identity walk at all: `allocate_module`'s top-level loop previously
/// only descended into `Decl::Fun`/`Impl`/`Aspect` bodies, so a name used
/// only here got no `PositionHit::Reference` entry to promote and stayed
/// `BindingId`-less on the typed IR, forcing a name-map lookup at runtime.
/// Walk the methods of an aspect: a default body as code, a bodiless signature for the parameters
/// it names.
fn walk_aspect_methods(
    module_path: &[String],
    aspect: &AspectDecl,
    names: &ResolvedNames,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    // Only default method bodies have code to walk; a bodiless
    // `fun name(...);` declaration binds nothing, but its signature still
    // names the aspect's parameters.
    let aspect_key = (module_path.to_vec(), Namespace::Type, aspect.name.clone());
    for method in &aspect.methods {
        let Some(body) = &method.default_body else {
            if let Some(&aspect_symbol) = names.symbols.get(&aspect_key) {
                declare_abstract_aspect_method(
                    aspect_symbol,
                    &aspect.generics,
                    method,
                    interner,
                    acc,
                    nav,
                );
            }
            continue;
        };
        let method_name = method_symbol_name(&aspect.name, None, &method.name);
        let key = (module_path.to_vec(), Namespace::Value, method_name);
        if let Some(&sym) = names.symbols.get(&key) {
            let sig = SigTypes::of_aspect_method(&aspect.generics, method);
            walk_body(
                BindingId::Global(sym),
                &method.params,
                body,
                &sig,
                interner,
                acc,
                nav,
            );
        }
    }
}

/// Walk a module-level `struct` or `enum` declaration.
fn walk_type_decl_item(
    module_path: &[String],
    decl: &Decl,
    names: &ResolvedNames,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    match decl {
        Decl::Struct(decl) => {
            let fields = decl.fields.iter().map(|field| &field.type_ann).collect();
            walk_named_type_decl(
                module_path,
                &decl.name,
                (&decl.generics, decl.where_clause.as_ref(), fields),
                names,
                interner,
                acc,
                nav,
            );
        }
        Decl::Enum(decl) => {
            let fields = decl
                .variants
                .iter()
                .flat_map(|variant| variant.fields.iter().map(|field| &field.type_ann))
                .collect();
            walk_named_type_decl(
                module_path,
                &decl.name,
                (&decl.generics, decl.where_clause.as_ref(), fields),
                names,
                interner,
                acc,
                nav,
            );
        }
        _ => {}
    }
}

/// Find the module-level `struct` or `enum` `name` and walk its declaration.
fn walk_named_type_decl(
    module_path: &[String],
    name: &str,
    (generics, where_clause, field_types): (&[GenericParam], Option<&WhereClause>, Vec<&TypeExpr>),
    names: &ResolvedNames,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    let key = (module_path.to_vec(), Namespace::Type, name.to_string());
    if let Some(&symbol) = names.symbols.get(&key) {
        walk_type_decl(
            symbol,
            generics,
            where_clause,
            field_types,
            interner,
            acc,
            nav,
        );
    }
}

/// Declare the generic parameters of a `struct` or `enum`, and record the written types in its
/// bounds, `where` clause and field types against them.
fn walk_type_decl(
    symbol: super::SymbolId,
    generics: &[GenericParam],
    where_clause: Option<&WhereClause>,
    field_types: Vec<&TypeExpr>,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    let owner = BindingId::Global(symbol);
    let mut walker = Walker::new(owner, interner, acc, nav);
    let sig = SigTypes {
        generics: vec![(GenericLevel::Own, generic_names(generics))],
        return_type: None,
        decl_span: None,
        own_generics: generics,
        where_clause,
    };
    walker.declare_signature(&sig, &[]);
    for ty in field_types {
        walker.record_type_expr(ty);
    }
    let declared = generics
        .iter()
        .enumerate()
        .map(|(ordinal, generic)| {
            let ordinal = u32::try_from(ordinal).unwrap_or(u32::MAX);
            (
                generic.name.clone(),
                TypeParamId::new(owner, &LexicalPath::root(), GenericLevel::Own, ordinal),
            )
        })
        .collect();
    acc.type_decl_params.insert(symbol, declared);
}

/// Declare the parameters a method of an aspect names in its signature when it has no default body
/// to walk: the aspect's own, then the method's.
fn declare_abstract_aspect_method(
    aspect: super::SymbolId,
    aspect_generics: &[String],
    method: &AspectMethod,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    let mut walker = Walker::new(BindingId::Global(aspect), interner, acc, nav);
    walker.path = LexicalPath::root().child(LexicalSeg::NestedFn(method.name.clone()));
    walker.declare_signature(
        &SigTypes::of_aspect_method(aspect_generics, method),
        &method.params,
    );
}

fn walk_value_body(
    owner: BindingId,
    value: &Expr,
    interner: &mut NameInterner,
    acc: &mut ModuleAlloc,
    nav: ModuleNav<'_>,
) {
    let mut walker = Walker::new(owner, interner, acc, nav);
    walker.walk_expr(value);
}

/// One lexical scope: spelling → the binding it currently denotes.
#[derive(Default)]
struct Scope {
    names: HashMap<String, LocalId>,
}

struct Walker<'a> {
    owner: BindingId,
    interner: &'a mut NameInterner,
    /// The per-module `out` / `positions` / `collision` accumulators.
    acc: &'a mut ModuleAlloc,
    /// Module-namespace resolution context for `Expr::Path` prefix segments.
    nav: ModuleNav<'a>,
    scopes: Vec<Scope>,
    /// The structural path to the *current* scope, relative to `owner`.
    path: LexicalPath,
    /// Per-nesting-level counter of blocks entered, so [`LexicalSeg::Block`] is
    /// an ordinal among blocks rather than among all statements.
    block_counter: Vec<u32>,
    closure_counter: Vec<u32>,
    propagate_counter: Vec<u32>,
    /// `(scope path, name)` → uses seen, for [`LexicalSeg::Use`] disambiguation.
    use_counter: HashMap<(Vec<LexicalSeg>, String), u32>,
    /// The generic parameters in scope for the written types of this body, by the spelling they
    /// were declared with. Used only here, to attach each written name its [`TypeParamId`].
    type_params: HashMap<String, TypeParamId>,
    /// Counts the `impl Aspect` parameter types seen so far in the signature being declared, and
    /// is `None` outside a signature's parameter types, where such a type is not a parameter.
    impl_aspects: Option<u32>,
    /// Parameters the signature being declared adds for its `impl Aspect` parameter types.
    synthesised: Vec<(String, TypeParamId)>,
    /// The path of the function whose signature is being declared: the scope its parameters' ids are
    /// taken in.
    sig_scope: LexicalPath,
}

impl<'a> Walker<'a> {
    fn new(
        owner: BindingId,
        interner: &'a mut NameInterner,
        acc: &'a mut ModuleAlloc,
        nav: ModuleNav<'a>,
    ) -> Self {
        Self {
            owner,
            interner,
            acc,
            nav,
            scopes: vec![Scope::default()],
            path: LexicalPath::root(),
            block_counter: vec![0],
            closure_counter: vec![0],
            propagate_counter: vec![0],
            use_counter: HashMap::new(),
            type_params: HashMap::new(),
            impl_aspects: None,
            synthesised: Vec::new(),
            sig_scope: LexicalPath::root(),
        }
    }
}

impl Walker<'_> {
    // ── scope plumbing ──────────────────────────────────────────────────────

    fn enter(&mut self, seg: LexicalSeg) {
        self.path.push(seg);
        self.scopes.push(Scope::default());
        self.block_counter.push(0);
        self.closure_counter.push(0);
        self.propagate_counter.push(0);
    }

    fn leave(&mut self) {
        self.path.pop();
        self.scopes.pop();
        self.block_counter.pop();
        self.closure_counter.pop();
        self.propagate_counter.pop();
    }

    fn bind(&mut self, name: &str, span: &Span, kind: DefinitionKind, seg: LexicalSeg) {
        let name_id = self.interner.name(name);
        let key_path = self.path.child(seg);
        let raw = structural_hash(self.owner, &key_path);
        let id = LocalId(raw);
        self.acc.collision.check_local(id, self.owner, &key_path);
        self.acc.out.definitions.insert(
            BindingId::Local(id),
            DefinitionInfo {
                kind,
                name: name_id,
                span: span.clone(),
            },
        );
        self.acc
            .positions
            .push((span.clone(), PositionHit::Definition(BindingId::Local(id))));
        if let Some(scope) = self.scopes.last_mut() {
            scope.names.insert(name.to_string(), id);
        }
    }

    fn lookup(&self, name: &str) -> Option<LocalId> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.names.get(name).copied())
    }

    fn record_use(&mut self, name: &str, span: &Span) {
        let name_id = self.interner.name(name);
        let counter_key = (self.path.0.clone(), name.to_string());
        let occ = self.use_counter.entry(counter_key).or_insert(0);
        let occurrence = *occ;
        *occ += 1;

        let key_path = self.path.child(LexicalSeg::Use {
            name: name.to_string(),
            occurrence,
        });
        let raw = structural_hash(self.owner, &key_path);
        let rid = RefId(raw);
        self.acc.collision.check_ref(rid, self.owner, &key_path);

        let resolution = match self.lookup(name) {
            Some(local) => Resolution::Resolved(BindingId::Local(local)),
            None => Resolution::Unresolved(UnresolvedRef {
                spelling: name_id,
                // #1049 reclassifies: Global | VisibilityDenied | (real) NotInScope.
                cause: UnresolvedCause::NotInScope,
            }),
        };
        self.acc.out.references.insert(rid, resolution);
        self.acc
            .positions
            .push((span.clone(), PositionHit::Reference(rid)));
    }

    /// Record a qualified path's own item-segment reference (metel-core#1050),
    /// already resolved to `sym` by `ModuleNav::item_ref` -- no lexical lookup
    /// needed, unlike `record_use`. `joined_name` disambiguates this use's
    /// `LexicalSeg::Use` key from an unrelated bare `Expr::Ident` use of the
    /// same final-segment spelling in the same scope.
    fn record_qualified_use(
        &mut self,
        joined_name: &str,
        span: &Span,
        sym: crate::identity::symbols::SymbolId,
    ) {
        let counter_key = (self.path.0.clone(), joined_name.to_string());
        let occ = self.use_counter.entry(counter_key).or_insert(0);
        let occurrence = *occ;
        *occ += 1;

        let key_path = self.path.child(LexicalSeg::Use {
            name: joined_name.to_string(),
            occurrence,
        });
        let raw = structural_hash(self.owner, &key_path);
        let rid = RefId(raw);
        self.acc.collision.check_ref(rid, self.owner, &key_path);

        self.acc
            .out
            .references
            .insert(rid, Resolution::Resolved(BindingId::Global(sym)));
        self.acc
            .positions
            .push((span.clone(), PositionHit::Reference(rid)));
    }

    // ── AST walk ────────────────────────────────────────────────────────────

    fn walk_block(&mut self, block: &Block) {
        let n = self.next_block();
        self.enter(LexicalSeg::Block(n));
        // Nested `fun`s hoist: a call earlier in the block (e.g. in a `let`
        // initializer) resolves to a function declared further down
        // (metel-core#712). Bind every nested `fun` name before the ordered
        // walk so those forward references get the function's `LocalId`.
        for decl in &block.stmts {
            if let Decl::Fun(f) = decl {
                self.bind(
                    &f.name,
                    &f.span,
                    DefinitionKind::NestedFn,
                    LexicalSeg::NestedFn(f.name.clone()),
                );
                // A local function binds keyword arguments and `..` by its declared parameters
                // too (RFC-0223, RFC-0248).
                if let Some(&id) = self.scopes.last().and_then(|s| s.names.get(&f.name)) {
                    let binding = BindingId::Local(id);
                    self.acc
                        .callee_params
                        .insert(binding, declared_param_names(f));
                    self.acc
                        .callee_defaults
                        .insert(binding, declared_param_defaults(&f.params));
                }
            }
        }
        for decl in &block.stmts {
            self.walk_decl(decl);
        }
        if let Some(tail) = &block.tail {
            self.walk_expr(tail);
        }
        self.leave();
    }

    /// Open the generic scope of the function whose signature is `sig`, and record the written
    /// types of its parameters and return type. An own parameter shadows a header one of the same
    /// name, so the lists are declared outermost first. Returns the scope it replaced.
    fn declare_signature(
        &mut self,
        sig: &SigTypes<'_>,
        params: &[Param],
    ) -> HashMap<String, TypeParamId> {
        let outer = std::mem::take(&mut self.type_params);
        self.sig_scope = self.path.clone();
        let mut declared = Vec::new();
        for (level, names) in &sig.generics {
            for (ordinal, name) in names.iter().enumerate() {
                let ordinal = u32::try_from(ordinal).unwrap_or(u32::MAX);
                let id = TypeParamId::new(self.owner, &self.sig_scope, *level, ordinal);
                self.type_params.insert((*name).to_string(), id);
                declared.push(((*name).to_string(), id));
            }
        }
        self.synthesised.clear();
        self.impl_aspects = Some(0);
        for param in params {
            if let Some(ann) = &param.type_ann {
                self.record_type_expr(ann);
            }
        }
        self.impl_aspects = None;
        declared.append(&mut self.synthesised);
        if let Some(span) = sig.decl_span {
            self.acc.declared_type_params.insert(span.clone(), declared);
        }
        if let Some(ret) = sig.return_type {
            self.record_type_expr(ret);
        }
        for generic in sig.own_generics {
            for bound in &generic.bounds {
                self.record_bound(bound);
            }
        }
        if let Some(clause) = sig.where_clause {
            for constraint in &clause.constraints {
                for bound in &constraint.bounds {
                    self.record_bound(bound);
                }
            }
            for equation in &clause.row_equations {
                for (_, ty) in &equation.fields {
                    self.record_type_expr(ty);
                }
                self.record_row_tail(&equation.tail);
            }
            for constraint in &clause.field_wise {
                for bound in &constraint.bounds {
                    self.record_bound(bound);
                }
            }
        }
        outer
    }

    fn record_bound(&mut self, bound: &Bound) {
        match &bound.head {
            BoundHead::Aspect(te) => self.record_type_expr(te),
            BoundHead::Row(row) => {
                for ty in row.fields.iter().filter_map(|field| field.ty.as_ref()) {
                    self.record_type_expr(ty);
                }
            }
        }
        for (_, ty) in &bound.assoc_bindings {
            self.record_type_expr(ty);
        }
    }

    /// A `..R` tail names a row-kinded parameter by the span of the tail.
    fn record_row_tail(&mut self, tail: &RowTail) {
        if let Some(name) = &tail.var
            && let Some(&id) = self.type_params.get(name)
        {
            self.acc.type_param_spans.insert(tail.span.clone(), id);
        }
    }

    /// Record, for each written name in `te` that denotes a generic parameter in scope, the
    /// parameter it denotes. A block-local type of the same spelling is not yet considered (#1612,
    /// step 3).
    fn record_type_expr(&mut self, te: &TypeExpr) {
        match te {
            TypeExpr::Named(name, args, span) => {
                if args.is_empty()
                    && let Some(&id) = self.type_params.get(name)
                {
                    self.acc.type_param_spans.insert(span.0.clone(), id);
                }
                for arg in args {
                    self.record_type_expr(arg);
                }
            }
            TypeExpr::OpenRecord(fields, tail) => {
                for (_, field) in fields {
                    self.record_type_expr(field);
                }
                self.record_row_tail(tail);
            }
            TypeExpr::RowArg(tail) => self.record_row_tail(tail),
            TypeExpr::Record(fields) => {
                for (_, field) in fields {
                    self.record_type_expr(field);
                }
            }
            TypeExpr::Array(inner)
            | TypeExpr::SizedArray(inner, _)
            | TypeExpr::Reference(inner)
            | TypeExpr::MutReference(inner)
            | TypeExpr::RowArgLiteral(inner) => self.record_type_expr(inner),
            TypeExpr::Fun {
                params,
                return_type,
                ..
            } => {
                for item in params {
                    self.record_type_expr(item);
                }
                if let Some(ret) = return_type {
                    self.record_type_expr(ret);
                }
            }
            TypeExpr::ImplAspect { span, .. } if self.impl_aspects.is_some() => {
                // Lowering turns this type into a generic parameter named by its position among
                // the signature's `impl Aspect` parameter types, and gives it this span.
                let index = self.impl_aspects.unwrap_or(0);
                self.impl_aspects = Some(index + 1);
                let id = TypeParamId::new(
                    self.owner,
                    &self.sig_scope,
                    GenericLevel::Synthesised,
                    index,
                );
                self.synthesised.push((
                    crate::pipeline::type_checking::impl_aspect_param_name(index as usize),
                    id,
                ));
                self.acc.type_param_spans.insert(span.clone(), id);
            }
            TypeExpr::ImplAspect { bound, .. } | TypeExpr::DynAspect { bound, .. } => {
                self.record_type_expr(bound);
            }
            TypeExpr::Projection { base, .. } => self.record_type_expr(base),
            _ => {}
        }
    }

    fn record_expr_types(&mut self, expr: &Expr) {
        match expr {
            Expr::Cast { target_type, .. } => self.record_type_expr(target_type),
            Expr::Ascribe { ann, .. } => self.record_type_expr(ann),
            Expr::Call { type_args, .. } | Expr::MethodCall { type_args, .. } => {
                for item in type_args {
                    self.record_type_expr(item);
                }
            }
            Expr::Closure {
                params,
                return_type,
                ..
            } => {
                for ann in params.iter().filter_map(|p| p.type_ann.as_ref()) {
                    self.record_type_expr(ann);
                }
                if let Some(ret) = return_type {
                    self.record_type_expr(ret);
                }
            }
            _ => {}
        }
    }

    fn walk_decl(&mut self, decl: &Decl) {
        let annotation = match decl {
            Decl::Let(d) => d.type_ann.as_ref(),
            Decl::Mut(d) => d.type_ann.as_ref(),
            _ => None,
        };
        if let Some(ann) = annotation {
            self.record_type_expr(ann);
        }
        match decl {
            Decl::Let(d) => {
                self.walk_expr(&d.value);
                self.bind(
                    &d.name,
                    &d.span,
                    DefinitionKind::Let,
                    LexicalSeg::Let(d.name.clone()),
                );
            }
            Decl::LetPattern(d) => {
                self.walk_expr(&d.value);
                self.bind_pattern(&d.pattern);
            }
            Decl::Mut(d) => {
                self.walk_expr(&d.value);
                self.bind(
                    &d.name,
                    &d.span,
                    DefinitionKind::Mut,
                    LexicalSeg::Mut(d.name.clone()),
                );
            }
            Decl::Fun(f) => {
                // The name is already bound by `walk_block`'s hoist pre-pass;
                // here we only descend into the body under a NestedFn step with
                // its own fresh parameter scope.
                self.enter(LexicalSeg::NestedFn(f.name.clone()));
                // A nested function sees only its own generics (RFC-0195).
                let outer_params = self.declare_signature(&SigTypes::of_function(f), &f.params);
                for (i, param) in f.params.iter().enumerate() {
                    self.bind(
                        &param.name,
                        &param.span,
                        DefinitionKind::Param,
                        LexicalSeg::Param(u32::try_from(i).unwrap_or(u32::MAX)),
                    );
                }
                self.walk_block(&f.body);
                self.type_params = outer_params;
                self.leave();
            }
            Decl::Stmt(stmt) => self.walk_stmt(stmt),
            // An impl written in a body (metel-core#1973): each method is a function-shaped scope of
            // its own, like a nested `fun`, and sees none of the enclosing bindings.
            Decl::Impl(ib) => {
                for method in &ib.methods {
                    // The method is a definition of its own, so it has a binder at its span (the abstract
                    // body of a generic one is prepared against it). The name cannot be written in source,
                    // so it binds nothing a body could refer to.
                    let definition = format!("extend::{}", method.name);
                    self.bind(
                        &definition,
                        &method.span,
                        DefinitionKind::NestedFn,
                        LexicalSeg::NestedFn(definition.clone()),
                    );
                    self.enter(LexicalSeg::NestedFn(definition));
                    let outer_params = self.declare_signature(
                        &SigTypes::of_method(&ib.generics, method),
                        &method.params,
                    );
                    for (i, param) in method.params.iter().enumerate() {
                        self.bind(
                            &param.name,
                            &param.span,
                            DefinitionKind::Param,
                            LexicalSeg::Param(u32::try_from(i).unwrap_or(u32::MAX)),
                        );
                    }
                    self.walk_block(&method.body);
                    self.type_params = outer_params;
                    self.leave();
                }
            }
            // Types, aspects, aliases inside a body are out of scope for #1048's value-binding walk.
            Decl::Struct(_) | Decl::Enum(_) | Decl::Aspect(_) | Decl::TypeAlias(_) => {}
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Expr(e) => self.walk_expr(e),
            Stmt::While(w) => {
                self.walk_expr(&w.condition);
                self.walk_block(&w.body);
            }
            Stmt::For(f) => {
                let n = self.next_block();
                self.enter(LexicalSeg::Block(n));
                // clippy-allow: ForInit::Let(LetDecl) and ForInit::Mut(MutDecl)
                // wrap distinct types, so the two arms cannot be merged into one
                // or-pattern even though their bodies read the same fields.
                #[allow(clippy::match_same_arms)]
                match &f.init {
                    Some(ForInit::Let(d)) => {
                        self.walk_expr(&d.value);
                        self.bind(
                            &d.name,
                            &d.span,
                            DefinitionKind::LoopBinding,
                            LexicalSeg::LoopBinding(d.name.clone()),
                        );
                    }
                    Some(ForInit::Mut(d)) => {
                        self.walk_expr(&d.value);
                        self.bind(
                            &d.name,
                            &d.span,
                            DefinitionKind::LoopBinding,
                            LexicalSeg::LoopBinding(d.name.clone()),
                        );
                    }
                    Some(ForInit::Expr(e)) => self.walk_expr(e),
                    None => {}
                }
                if let Some(c) = &f.condition {
                    self.walk_expr(c);
                }
                if let Some(s) = &f.step {
                    self.walk_expr(s);
                }
                self.walk_block(&f.body);
                self.leave();
            }
            Stmt::ForIn(f) => {
                self.walk_expr(&f.iterable);
                let n = self.next_block();
                self.enter(LexicalSeg::Block(n));
                self.bind(
                    &f.binding,
                    &f.span,
                    DefinitionKind::LoopBinding,
                    LexicalSeg::LoopBinding(f.binding.clone()),
                );
                self.walk_block(&f.body);
                self.leave();
            }
        }
    }

    // clippy-allow: one exhaustive match over every `Expr` variant; splitting
    // it scatters the walk with no clarity gain (same precedent as
    // `move_check::Checker::observe_expr`, `path_normalizer::normalize_expr`).
    #[allow(clippy::too_many_lines)]
    fn walk_expr(&mut self, expr: &Expr) {
        self.record_expr_types(expr);
        match expr {
            Expr::Ident(name, span) => self.record_use(name, span),
            // A module-qualified path: its module-prefix segments each get a
            // `ModuleSegment` position hit so an editor can jump from `foo` in
            // `foo::Bar` to module `foo` (metel-core#1070). Its own item
            // segment (the last one) additionally gets a `Reference` hit when
            // the prefix resolves to a known module and the name resolver
            // already has a `SymbolId` for it (metel-core#1050) -- a
            // type/member-position path (`Type::method`, no known-module
            // prefix) carries that identity on the typed IR instead
            // (`type_id`/`variant_id`, metel-core#1093), so `item_ref` simply
            // finds nothing there and this is a no-op.
            Expr::Path(segments, seg_spans, _) if seg_spans.len() == segments.len() => {
                for (idx, id) in self.nav.segment_hits(segments) {
                    self.acc
                        .positions
                        .push((seg_spans[idx].clone(), PositionHit::ModuleSegment(id)));
                }
                if let Some((idx, sym)) = self.nav.item_ref(segments) {
                    self.record_qualified_use(&segments.join("::"), &seg_spans[idx], sym);
                }
            }
            // No value references to record:
            // - `Path` without aligned segment spans (parser-synthesised),
            //   `ResolvedPath`: value identity is threaded by #1050;
            // - `Literal`, `Continue`: no operand names.
            Expr::Path(..)
            | Expr::ResolvedPath { .. }
            | Expr::Literal(_, _)
            | Expr::UseDefaults(_)
            | Expr::Continue(_) => {}
            // `P.{ f }`'s base (metel-core#1054): a single-segment path is a
            // lexical local (`self`, a `let`-bound value) and gets recorded as
            // a use at `path_span`, the same span construction re-types it at
            // -- otherwise `binding_spans` never has an entry for it and
            // construction's synthesised `Expr::Ident` resolves to nothing. A
            // multi-segment path is a qualified value path, not a lexical
            // local; nothing to record here, same as a bare `Expr::Path`.
            Expr::RecordProjection {
                path, path_span, ..
            } => {
                if let [name] = path.as_slice() {
                    self.record_use(name, path_span);
                }
            }
            Expr::Array(xs, _) => {
                for x in xs {
                    self.walk_expr(x);
                }
            }
            Expr::RepeatArray(x, _, _)
            | Expr::UnaryOp(_, x, _)
            | Expr::NamedArg { value: x, .. }
            | Expr::ParamAbsent { operand: x, .. }
            | Expr::FieldAccess { object: x, .. }
            | Expr::Cast { expr: x, .. }
            | Expr::Ascribe { expr: x, .. } => self.walk_expr(x),
            Expr::PropagateError { expr: x, span } => {
                // Construction desugars `x?` into a synthesized match with an
                // `Ok`-arm `value` binding and an `Err`-arm `error` binding
                // (metel-core#1098) — no source pattern for either to hang an
                // id off, so bind one synthetic id here, at the `?`'s own
                // span, ordinal-disambiguated among sibling `?`s in this
                // scope. Construction looks it up by this same span and
                // shares it between both arms (mutually exclusive at
                // runtime, so one frame slot is sound for both).
                let n = self.propagate_counter.last().copied().unwrap_or(0);
                if let Some(c) = self.propagate_counter.last_mut() {
                    *c += 1;
                }
                self.bind(
                    "?",
                    span,
                    DefinitionKind::PatternBinding,
                    LexicalSeg::PropagateError(n),
                );
                self.walk_expr(x);
            }
            Expr::RecordLiteral { fields, spread, .. } => {
                for (_, v) in fields {
                    self.walk_expr(v);
                }
                if let Some((value, _, _)) = spread {
                    self.walk_expr(value);
                }
            }
            Expr::StructLiteral { fields, .. } => {
                for (_, v) in fields {
                    self.walk_expr(v);
                }
            }
            Expr::BinOp(a, _, b, _) => {
                self.walk_expr(a);
                self.walk_expr(b);
            }
            Expr::Assign { target, value, .. } => {
                self.walk_assign_target(target);
                self.walk_expr(value);
            }
            Expr::Call {
                callee: head, args, ..
            }
            | Expr::MethodCall {
                receiver: head,
                args,
                ..
            } => {
                self.walk_expr(head);
                for a in args {
                    self.walk_expr(a);
                }
            }
            Expr::Index { object, index, .. } => {
                self.walk_expr(object);
                self.walk_expr(index);
            }
            Expr::Closure {
                captures,
                params,
                body,
                ..
            } => self.walk_closure(captures, params, body),
            Expr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.walk_expr(condition);
                self.walk_block(then_branch);
                if let Some(b) = else_branch {
                    self.walk_block(b);
                }
            }
            Expr::Match(m) => {
                self.walk_expr(&m.scrutinee);
                for arm in &m.arms {
                    self.walk_match_arm(arm);
                }
            }
            Expr::Loop { body, .. } => self.walk_block(body),
            Expr::Return(r) => self.walk_opt(r.value.as_deref()),
            Expr::Break(b) => self.walk_opt(b.value.as_deref()),
        }
    }

    fn walk_opt(&mut self, expr: Option<&Expr>) {
        if let Some(expr) = expr {
            self.walk_expr(expr);
        }
    }

    fn walk_closure(&mut self, captures: &[CaptureSpec], params: &[Param], body: &Block) {
        // Captures name bindings in the *enclosing* scope: record them as uses
        // before descending into the closure body.
        // An initializer (RFC-0273) is an expression of the enclosing scope too, and every one is resolved before
        // any name the list introduces is bound.
        for cap in captures {
            if let CaptureSpec::Init { value, .. } = cap {
                self.walk_expr(value);
            } else {
                let (name, span) = capture_name(cap);
                self.record_use(name, span);
            }
        }
        let n = self.closure_counter.last().copied().unwrap_or(0);
        if let Some(c) = self.closure_counter.last_mut() {
            *c += 1;
        }
        self.enter(LexicalSeg::Closure(n));
        for cap in captures {
            if let CaptureSpec::Init { name, span, .. } = cap {
                self.bind(
                    name,
                    span,
                    DefinitionKind::CaptureInit,
                    LexicalSeg::CaptureInit(name.clone()),
                );
            }
        }
        for (i, p) in params.iter().enumerate() {
            self.bind(
                &p.name,
                &p.span,
                DefinitionKind::ClosureParam,
                LexicalSeg::ClosureParam(u32::try_from(i).unwrap_or(u32::MAX)),
            );
        }
        self.walk_block(body);
        self.leave();
    }

    fn walk_assign_target(&mut self, target: &AssignTarget) {
        match target {
            AssignTarget::Ident(name, span) => self.record_use(name, span),
            AssignTarget::FieldAccess { object, .. } | AssignTarget::Deref { object, .. } => {
                self.walk_expr(object);
            }
            AssignTarget::Index { object, index, .. } => {
                self.walk_expr(object);
                self.walk_expr(index);
            }
        }
    }

    fn walk_match_arm(&mut self, arm: &MatchArm) {
        let n = self.next_block();
        self.enter(LexicalSeg::Block(n));
        self.bind_pattern(&arm.pattern);
        if let Some(guard) = &arm.guard {
            self.walk_expr(guard);
        }
        self.walk_block(&arm.body);
        self.leave();
    }

    fn bind_pattern(&mut self, pat: &Pattern) {
        match pat {
            Pattern::Binding(name, span) => {
                self.bind(
                    name,
                    span,
                    DefinitionKind::PatternBinding,
                    LexicalSeg::PatternField(name.clone()),
                );
            }
            Pattern::EnumVariant {
                fields,
                field_spans,
                ..
            }
            | Pattern::Struct {
                fields,
                field_spans,
                ..
            } => {
                for (i, f) in fields.iter().enumerate() {
                    // Real per-field spans since metel-core#1052; the sentinel is
                    // only a fallback for a pattern the parser never produced.
                    let span = field_spans
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Span::new(0, 0, "<pattern>"));
                    self.bind(
                        f,
                        &span,
                        DefinitionKind::PatternBinding,
                        LexicalSeg::PatternField(f.clone()),
                    );
                }
            }
            Pattern::Record {
                fields,
                field_spans,
                rest_binding,
                nested,
                ..
            } => {
                for (i, (_, sub_pattern)) in nested.iter().enumerate() {
                    self.path.push(LexicalSeg::PatternElem(
                        u32::try_from(i).unwrap_or(u32::MAX),
                    ));
                    self.bind_pattern(sub_pattern);
                    self.path.pop();
                }
                for (i, f) in fields.iter().enumerate() {
                    let span = field_spans
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Span::new(0, 0, "<pattern>"));
                    self.bind(
                        f,
                        &span,
                        DefinitionKind::PatternBinding,
                        LexicalSeg::PatternField(f.clone()),
                    );
                }
                if let Some((name, rest_span)) = rest_binding {
                    self.bind(
                        name,
                        rest_span,
                        DefinitionKind::PatternBinding,
                        LexicalSeg::PatternField(name.clone()),
                    );
                }
            }
            Pattern::Array { elems, rest, .. } => {
                for (i, e) in elems.iter().enumerate() {
                    self.path.push(LexicalSeg::PatternElem(
                        u32::try_from(i).unwrap_or(u32::MAX),
                    ));
                    self.bind_pattern(e);
                    self.path.pop();
                }
                if let Some((name, rest_span)) = rest {
                    self.bind(
                        name,
                        rest_span,
                        DefinitionKind::PatternBinding,
                        LexicalSeg::PatternField(name.clone()),
                    );
                }
            }
            Pattern::Wildcard(_) | Pattern::Literal(_, _) => {}
        }
    }

    fn next_block(&mut self) -> u32 {
        let n = self.block_counter.last().copied().unwrap_or(0);
        if let Some(c) = self.block_counter.last_mut() {
            *c += 1;
        }
        n
    }
}

/// The captured binding's spelling and span, regardless of capture mode
/// (`[x]`, `[&x]`, `[&var x]`, `[x.clone()]` — RFC-0050).
fn capture_name(cap: &CaptureSpec) -> (&str, &Span) {
    match cap {
        CaptureSpec::Owned { name, span }
        | CaptureSpec::SharedRef { name, span }
        | CaptureSpec::MutRef { name, span }
        | CaptureSpec::Init { name, span, .. }
        | CaptureSpec::Clone { name, span } => (name, span),
    }
}

/// Reverse table that turns a genuine structural-hash collision into a loud
/// panic instead of a silently merged identity. Collisions on a 64-bit
/// [`DefaultHasher`] over one module's keys are astronomically unlikely; this
/// exists so that "unlikely" is enforced, not assumed.
#[derive(Default)]
struct CollisionGuard {
    locals: HashMap<u64, (BindingId, LexicalPath)>,
    refs: HashMap<u64, (BindingId, LexicalPath)>,
}

impl CollisionGuard {
    fn check_local(&mut self, id: LocalId, owner: BindingId, path: &LexicalPath) {
        if let Some(prev) = self.locals.get(&id.0) {
            assert!(
                prev == &(owner, path.clone()),
                "LocalId structural-hash collision: {prev:?} vs {:?}",
                (owner, path)
            );
        } else {
            self.locals.insert(id.0, (owner, path.clone()));
        }
    }

    fn check_ref(&mut self, id: RefId, owner: BindingId, path: &LexicalPath) {
        if let Some(prev) = self.refs.get(&id.0) {
            assert!(
                prev == &(owner, path.clone()),
                "RefId structural-hash collision: {prev:?} vs {:?}",
                (owner, path)
            );
        } else {
            self.refs.insert(id.0, (owner, path.clone()));
        }
    }
}
