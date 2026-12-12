use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::conversions::{
    AssocResolveCtx, type_expr_to_infer, type_expr_to_infer_with_assoc_ctx,
    type_expr_to_infer_with_generics, type_expr_to_infer_with_self,
};
use crate::data::ast::{
    AspectDecl, AspectMethod, Decl, EnumDecl, GenericParam, Polarity, Program, Span, StructDecl,
    TypeExpr, WhereClause,
};
use crate::identity::symbols::SymbolId;
use crate::pipeline::name_resolution::name_resolver::ModuleScope;
use crate::pipeline::type_checking::type_engine::{
    EnumInfo, FieldEntry, GenericBound, InferContext, InferType, RowConstraint, RowConstraintField,
    Substitution, TypeDefinitionRegistry, TypeScheme, TypeVar, TypeVarGenerator, VariantInfo,
};

/// Collect merged aspect-name bounds per type param from inline bounds + where clause.
/// Returns one Vec<String> per param (same order as `generics`), containing all
/// required aspect names for that param (deduped).
pub(super) fn collect_type_param_bounds(
    generics: &[GenericParam],
    where_clause: Option<&WhereClause>,
) -> Vec<Vec<GenericBound>> {
    generics
        .iter()
        .map(|gp| {
            // Negative bounds (`T: !Drop`) are dropped from this positive aspect-name
            // list for now — their satisfaction checking is issue #243's job.
            let mut names: Vec<GenericBound> = gp
                .bounds
                .iter()
                .filter(|b| b.polarity == Polarity::Positive)
                .filter_map(GenericBound::from_ast)
                .collect();
            if let Some(wc) = where_clause {
                for constraint in &wc.constraints {
                    if constraint.name != gp.name {
                        continue;
                    }
                    for b in constraint
                        .bounds
                        .iter()
                        .filter(|b| b.polarity == Polarity::Positive)
                    {
                        if let Some(n) = GenericBound::from_ast(b)
                            && !names.iter().any(|existing| matches!((existing, &n), (GenericBound::Aspect(a), GenericBound::Aspect(b)) if a == b)) {
                                names.push(n);
                            }
                    }
                }
            }
            names
        })
        .collect()
}

/// Collect **negative** aspect-name bounds per type param (RFC-0072, issue #243).
/// Mirrors `collect_type_param_bounds` but filters for `Polarity::Negative`.
pub(super) fn collect_negative_type_param_bounds(
    generics: &[GenericParam],
    where_clause: Option<&WhereClause>,
) -> Vec<Vec<GenericBound>> {
    generics
        .iter()
        .map(|gp| {
            let mut names: Vec<GenericBound> = gp
                .bounds
                .iter()
                .filter(|b| b.polarity == Polarity::Negative)
                .filter_map(GenericBound::from_ast)
                .collect();
            if let Some(wc) = where_clause {
                for constraint in &wc.constraints {
                    if constraint.name != gp.name {
                        continue;
                    }
                    for b in constraint
                        .bounds
                        .iter()
                        .filter(|b| b.polarity == Polarity::Negative)
                    {
                        if let Some(n) = GenericBound::from_ast(b)
                            && !names.iter().any(|existing| matches!((existing, &n), (GenericBound::Aspect(a), GenericBound::Aspect(b)) if a == b)) {
                                names.push(n);
                            }
                    }
                }
            }
            names
        })
        .collect()
}

pub(super) fn collect_type_param_record_kinds(
    generics: &[GenericParam],
    where_clause: Option<&WhereClause>,
) -> Vec<bool> {
    generics
        .iter()
        .map(|gp| {
            // RFC-0121: a `row` parameter's argument is a (closed) record type,
            // so it is record-kinded like `record T` -- which is also what lets
            // a record argument satisfy its row bound.
            gp.is_record
                || gp.is_row
                || where_clause
                    .and_then(|wc| wc.constraint_for(&gp.name))
                    .is_some_and(|constraint| constraint.is_record)
        })
        .collect()
}

/// Synthesize a `Vec<GenericParam>` from the struct's own canonical generic names
/// merged with the impl block's own `ib.generics`. This lets the bound-collection
/// helpers work uniformly for both inline (`impl<T: Bound>`) and where-clause
/// (`impl for Type<T> where T: Bound`) forms.
pub(super) fn synth_generics_for_impl(
    struct_generic_names: &[String],
    ib_generics: &[GenericParam],
) -> Vec<GenericParam> {
    struct_generic_names
        .iter()
        .map(|n| GenericParam {
            name: n.clone(),
            is_record: ib_generics
                .iter()
                .find(|g| &g.name == n)
                .is_some_and(|g| g.is_record),
            row_binder: ib_generics
                .iter()
                .find(|g| &g.name == n)
                .is_some_and(|g| g.row_binder),
            is_row: ib_generics
                .iter()
                .find(|g| &g.name == n)
                .is_some_and(|g| g.is_row),
            bounds: ib_generics
                .iter()
                .find(|g| &g.name == n)
                .map(|g| g.bounds.clone())
                .unwrap_or_default(),
        })
        .collect()
}

/// The explicit impl binder used as a whole nominal target argument.
pub(super) fn impl_target_param_name<'a>(
    ib: &crate::data::ast::ImplBlock,
    argument: &'a TypeExpr,
) -> Option<&'a str> {
    let (name, is_row) = match argument {
        TypeExpr::Named(name, arguments, _) if arguments.is_empty() => (name.as_str(), false),
        TypeExpr::RowArg(tail) => (tail.var.as_deref()?, true),
        _ => return None,
    };
    ib.generics
        .iter()
        .any(|generic| generic.name == name && generic.is_row == is_row)
        .then_some(name)
}

/// Enclosing names for the nominal receiver's argument positions.
pub(super) fn impl_target_param_names(
    ib: &crate::data::ast::ImplBlock,
    declared_names: &[String],
) -> Vec<String> {
    let arguments = match &ib.target_type {
        TypeExpr::Named(_, arguments, _) => arguments.as_slice(),
        _ => &[],
    };
    declared_names
        .iter()
        .enumerate()
        .map(|(index, declared)| {
            arguments
                .get(index)
                .and_then(|argument| impl_target_param_name(ib, argument))
                .unwrap_or(declared)
                .to_string()
        })
        .collect()
}

/// RFC-0121 item 5: an impl's own generics, with each row generic that the target
/// splices (`extend<Q: { .. }> Session<..Q>`) renamed to the struct's own
/// parameter at that position, so `synth_generics_for_impl`'s by-name lookup finds
/// its bounds whatever the impl calls it. A rename that would collide with another
/// impl generic is skipped.
pub(super) fn impl_generics_with_row_aliases(
    ib: &crate::data::ast::ImplBlock,
    struct_generic_names: &[String],
) -> Vec<GenericParam> {
    let mut generics = ib.generics.clone();
    let TypeExpr::Named(_, args, _) = &ib.target_type else {
        return generics;
    };
    for (arg, struct_name) in args.iter().zip(struct_generic_names) {
        let TypeExpr::RowArg(tail) = arg else {
            continue;
        };
        let Some(written) = tail.var.as_deref() else {
            continue;
        };
        if written == struct_name || generics.iter().any(|g| &g.name == struct_name) {
            continue;
        }
        if let Some(g) = generics.iter_mut().find(|g| g.is_row && g.name == written) {
            g.name.clone_from(struct_name);
        }
    }
    generics
}

fn bare_target_generic_name(ib: &crate::data::ast::ImplBlock) -> Option<&str> {
    let TypeExpr::Named(name, args, _) = &ib.target_type else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    ib.generics
        .iter()
        .find(|gp| gp.name == *name)
        .map(|gp| gp.name.as_str())
}

/// The row condition an `extend` on a record target imposes on its receiver
/// (RFC-0121 §3, `spec.types.generics.row-conditional-impls`): a closed record target
/// (`extend { x: f64, y: f64 }: A`) matches exactly that row, a row-tailed one
/// (`extend<R: { x: f64, .. }> { ..R }: A`) every row carrying its named fields plus
/// whatever the tail variable's own bound, `where` bound or `where R = { .. }`
/// decomposition requires. `None` for any other target.
pub(crate) fn record_target_row(ib: &crate::data::ast::ImplBlock) -> Option<RowConstraint> {
    match &ib.target_type {
        TypeExpr::Record(fields) => Some(RowConstraint {
            fields: fields
                .iter()
                .map(|(label, ty)| RowConstraintField {
                    label: label.clone(),
                    ty: Some(ty.clone()),
                })
                .collect(),
            open: false,
            anonymous: false,
        }),
        TypeExpr::OpenRecord(fields, tail) => {
            let mut row_fields: Vec<RowConstraintField> = fields
                .iter()
                .map(|(label, ty)| RowConstraintField {
                    label: label.clone(),
                    ty: Some(ty.clone()),
                })
                .collect();
            if let Some(var) = tail.var.as_deref() {
                let from_bounds = |bounds: &[crate::data::ast::Bound]| -> Vec<RowConstraintField> {
                    bounds
                        .iter()
                        .filter(|b| b.polarity == Polarity::Positive)
                        .filter_map(GenericBound::from_ast)
                        .filter_map(|b| match b {
                            GenericBound::Row(row) => Some(row.fields),
                            _ => None,
                        })
                        .flatten()
                        .collect()
                };
                for gp in ib.generics.iter().filter(|gp| gp.name == var) {
                    row_fields.extend(from_bounds(&gp.bounds));
                }
                if let Some(wc) = &ib.where_clause {
                    for constraint in wc.constraints.iter().filter(|c| c.name == var) {
                        row_fields.extend(from_bounds(&constraint.bounds));
                    }
                    if let Some(equation) = wc.row_equation_for(var) {
                        row_fields.extend(equation.fields.iter().map(|(label, ty)| {
                            RowConstraintField {
                                label: label.clone(),
                                ty: Some(ty.clone()),
                            }
                        }));
                    }
                }
            }
            Some(RowConstraint {
                fields: row_fields,
                open: true,
                anonymous: false,
            })
        }
        _ => None,
    }
}

/// RFC-0123 `where ..R: Aspect` on an `extend` whose target is a nominal type taking the
/// declared `row` generic `R` as a row argument (`extend<R> Packet<..R>: A`): every
/// field of that row satisfies each aspect (metel-core#1444). Pairs each constrained row
/// variable with its bound.
pub(crate) fn impl_nominal_row_arg_all_fields(
    ib: &crate::data::ast::ImplBlock,
) -> Vec<(String, GenericBound)> {
    let (TypeExpr::Named(_, args, _), Some(wc)) = (&ib.target_type, &ib.where_clause) else {
        return vec![];
    };
    wc.field_wise
        .iter()
        .filter(|c| {
            ib.generics.iter().any(|g| g.is_row && g.name == c.var)
                && args
                    .iter()
                    .any(|a| matches!(a, TypeExpr::RowArg(t) if t.var.as_deref() == Some(c.var.as_str())))
        })
        .map(|c| {
            (
                c.var.clone(),
                GenericBound::AllFields {
                    aspects: c
                        .bounds
                        .iter()
                        .filter(|b| b.polarity == Polarity::Positive)
                        .filter_map(|b| b.aspect_name().map(str::to_string))
                        .collect(),
                    except: vec![],
                    interface: false,
                },
            )
        })
        .collect()
}

/// RFC-0123 `where ..R: Aspect` on an `extend` whose target is `{ .., ..R }`: every
/// field of the receiver beyond the target's own named ones satisfies each aspect.
pub(crate) fn record_target_all_fields(ib: &crate::data::ast::ImplBlock) -> Vec<GenericBound> {
    let TypeExpr::OpenRecord(fields, tail) = &ib.target_type else {
        return vec![];
    };
    let (Some(var), Some(wc)) = (tail.var.as_deref(), &ib.where_clause) else {
        return vec![];
    };
    wc.field_wise
        .iter()
        .filter(|c| c.var == var)
        .map(|c| GenericBound::AllFields {
            aspects: c
                .bounds
                .iter()
                .filter(|b| b.polarity == Polarity::Positive)
                .filter_map(|b| b.aspect_name().map(str::to_string))
                .collect(),
            except: fields.iter().map(|(label, _)| label.clone()).collect(),
            interface: false,
        })
        .collect()
}

pub(super) fn array_target_generic_name(ib: &crate::data::ast::ImplBlock) -> Option<&str> {
    let TypeExpr::Array(inner) = &ib.target_type else {
        return None;
    };
    let TypeExpr::Named(name, args, _) = inner.as_ref() else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    ib.generics
        .iter()
        .find(|gp| gp.name == *name)
        .map(|gp| gp.name.as_str())
}

/// Derive the prelude schemes by parsing the embedded `std::core` source:
/// free `native` functions by name, plus static native methods on generic
/// structs as joined-key schemes (`List::new`) quantified over the struct's
/// type params (METEL-181). `stdlib/core.mtl` + the `NativeKey` enum are the
/// single source of truth — there is no hand-maintained scheme list to keep in
/// sync. Used by `CorePrelude::default()` so the single-program pipeline (which
/// performs no module loading) sees the same surface as the module graph path.
fn populate_schemes_from_embedded_core(
    map: &mut HashMap<String, TypeScheme>,
    type_var_gen: &mut TypeVarGenerator,
) {
    let program = crate::stdlib::core_program();
    for decl in &program.decls {
        match decl {
            Decl::Fun(fun) => {
                if fun.native.is_none() {
                    continue;
                }
                map.insert(
                    fun.name.clone(),
                    embedded_native_fun_scheme(fun, type_var_gen),
                );
            }
            Decl::Impl(ib) => {
                // Static native methods on generic structs become joined-key
                // schemes ("List::new") quantified over the struct's params.
                let TypeExpr::Named(target_name, target_args, _) = &ib.target_type else {
                    continue;
                };
                let generic_map: HashMap<String, TypeVar> = target_args
                    .iter()
                    .filter_map(|te| match te {
                        TypeExpr::Named(n, args, _) if args.is_empty() => {
                            Some((n.clone(), type_var_gen.fresh()))
                        }
                        _ => None,
                    })
                    .collect();
                if generic_map.is_empty() {
                    continue;
                }
                for method in &ib.methods {
                    if method.native.is_none()
                        || method.params.first().is_some_and(|p| p.receiver.is_some())
                    {
                        continue;
                    }
                    let params: Vec<InferType> = method
                        .params
                        .iter()
                        .map(|p| {
                            p.type_ann
                                .as_ref()
                                .map(|ann| type_expr_to_infer_with_generics(ann, &generic_map))
                                .expect(
                                "native declarations are fully annotated (enforced by native_fun_ty)",
                            )
                        })
                        .collect();
                    let ret = method
                        .return_type
                        .as_ref()
                        .map_or_else(InferType::unit, |ann| {
                            type_expr_to_infer_with_generics(ann, &generic_map)
                        });
                    let fun_ty = InferType::fun(params, ret);
                    let scheme = crate::pipeline::type_checking::type_engine::generalize(
                        fun_ty,
                        &HashSet::default(),
                    );
                    map.insert(format!("{target_name}::{}", method.name), scheme);
                }
            }
            _ => {}
        }
    }
}

fn embedded_native_fun_scheme(
    fun: &crate::data::ast::FunDecl,
    type_var_gen: &mut TypeVarGenerator,
) -> TypeScheme {
    let generic_map: HashMap<String, TypeVar> = fun
        .generics
        .iter()
        .map(|g| (g.name.clone(), type_var_gen.fresh()))
        .collect();
    let te = |t: &TypeExpr| -> InferType {
        if generic_map.is_empty() {
            type_expr_to_infer(t)
        } else {
            type_expr_to_infer_with_generics(t, &generic_map)
        }
    };
    let (open_row_param_vars, open_row_bounds, open_row_record_kinds, _tails) =
        super::inference::collect_open_record_param_vars_with(fun, &[], || type_var_gen.fresh())
            .unwrap_or_default();
    let params = fun
        .params
        .iter()
        .enumerate()
        .map(|(index, p)| {
            open_row_param_vars.get(&index).map_or_else(
                || {
                    p.type_ann.as_ref().map(te).expect(
                        "native declarations are fully annotated (enforced by native_fun_ty)",
                    )
                },
                |tv| InferType::Var(*tv),
            )
        })
        .collect();
    let ret = fun.return_type.as_ref().map_or_else(InferType::unit, te);
    let mut bounds = super::inference::collect_fun_type_var_bounds(fun, &generic_map);
    bounds.extend(open_row_bounds);
    let neg_bounds = super::inference::collect_negative_fun_type_var_bounds(fun, &generic_map);
    let mut record_kinds = super::inference::collect_fun_type_var_record_kinds(fun, &generic_map);
    record_kinds.extend(open_row_record_kinds);
    let open_row_params = open_row_param_vars.values().copied().collect();
    crate::pipeline::type_checking::type_engine::generalize(
        InferType::fun(params, ret),
        &HashSet::default(),
    )
    .with_bounds(&bounds)
    .with_neg_bounds(&neg_bounds)
    .with_record_kinds(&record_kinds)
    .with_open_row_params(&open_row_params)
}

pub(super) fn type_expr_to_infer_for_registry(
    te: &TypeExpr,
    generics: &HashMap<String, TypeVar>,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> InferType {
    let assoc_ctx = AssocResolveCtx {
        registry,
        current_module,
        current_aspect: None,
        local_types: &[],
    };
    type_expr_to_infer_with_assoc_ctx(te, generics, None, &assoc_ctx)
}

fn register_builtin_aspect_impls(registry: &mut TypeDefinitionRegistry) {
    use crate::data::types::Type;
    use crate::identity::symbols::{SYM_TYPE_RANGE, SYM_TYPE_RANGE_INCLUSIVE};
    // Iterable impls for built-in sequence types. Runtime ranges are intrinsic,
    // so these stay hand-registered; the primitive Display impls and the
    // numeric From cross-product are declared in the embedded std::core source
    // and registered through the normal impl-decl pass (METEL-181). Target
    // registered directly by id — Range/RangeInclusive are fixed builtin type ids,
    // not names needing scope resolution (ADR-0042); the aspect half stays the
    // literal name "Iterable" (see `impl_aspect_env`'s doc for why).
    registry.register_aspect_impl_by_id(SYM_TYPE_RANGE, "Iterable", vec![Type::I64]);
    registry.register_aspect_impl_by_id(SYM_TYPE_RANGE_INCLUSIVE, "Iterable", vec![Type::I64]);
}

/// Build the `TypeDefinitionRegistry` from the program's declarations and built-in types.
/// Allocates `TypeVars` from `gen`; the caller must pass the same `gen` to
/// `InferContext::new` so that all `TypeVar` IDs are globally unique.
pub(super) fn build_registry(
    program: &Program,
    type_var_gen: &mut TypeVarGenerator,
    current_module_path: &[String],
    symbols: Option<&crate::identity::symbols::SymbolMap>,
    scopes: Option<&HashMap<Vec<String>, ModuleScope>>,
) -> TypeDefinitionRegistry {
    let mut registry = TypeDefinitionRegistry::new();
    if let (Some(symbols), Some(scopes)) = (symbols, scopes) {
        // Cloned once per module here, not per lookup — `impl_aspect_env`'s
        // resolution needs its own `Rc` handle to share cheaply as this registry
        // gets merged across modules (`merge_from`), but `ResolvedNames` itself
        // doesn't carry these as `Rc`, so the one clone happens at the boundary.
        registry.set_symbol_resolution(Rc::new(symbols.clone()), Rc::new(scopes.clone()));
    }
    register_builtin_aspect_impls(&mut registry);

    // Builtin types and aspects (Option, Result, List, Display, From,
    // Iterable) are declared in the embedded std::core source and registered
    // through the same machinery as user declarations (METEL-181). When the
    // module being checked IS std::core, its own decl pass below covers them;
    // deriving again here would double-register.
    let std_core_path = ["std".to_string(), "core".to_string()];
    if current_module_path != std_core_path {
        register_program_decls(
            &crate::stdlib::core_program().decls,
            &std_core_path,
            type_var_gen,
            &mut registry,
        );
    }

    register_program_decls(
        &program.decls,
        current_module_path,
        type_var_gen,
        &mut registry,
    );

    registry
}

/// A fresh type variable for each generic parameter of a type declaration, by name and in order.
pub(super) fn fresh_generic_params(
    type_var_gen: &mut TypeVarGenerator,
    generics: &[GenericParam],
) -> (HashMap<String, TypeVar>, Vec<TypeVar>) {
    let mut by_name = HashMap::new();
    let mut in_order = Vec::new();
    for gp in generics {
        let tv = type_var_gen.fresh();
        by_name.insert(gp.name.clone(), tv);
        in_order.push(tv);
    }
    (by_name, in_order)
}

/// Everything the registry records about a generic struct beyond its fields, keyed by the
/// declaration's `SymbolId`: type parameters, their names, aspect arguments, record and record kinds,
/// and bounds. Shared by module-level structs and block-local ones (metel-core#1556).
pub(super) fn register_struct_generic_metadata(
    registry: &mut TypeDefinitionRegistry,
    sym: SymbolId,
    sd: &StructDecl,
    gen_map: &HashMap<String, TypeVar>,
    type_params: Vec<TypeVar>,
) {
    registry.register_struct_type_params(sym, type_params);
    registry.register_type_param_aspect_arguments(
        sym,
        super::inference::collect_aspect_type_arguments(
            sd.generics.iter(),
            sd.where_clause.iter(),
            gen_map,
        ),
    );
    registry
        .register_struct_generic_names(sym, sd.generics.iter().map(|g| g.name.clone()).collect());
    let row_kinds: Vec<bool> = sd.generics.iter().map(|g| g.is_row).collect();
    if row_kinds.iter().any(|flag| *flag) {
        registry.register_type_param_row_kinds(sym, row_kinds);
    }
    let record_kinds = collect_type_param_record_kinds(&sd.generics, sd.where_clause.as_ref());
    if record_kinds.iter().any(|flag| *flag) {
        registry.register_type_param_record_kinds(sym, record_kinds);
    }
    let bounds = collect_type_param_bounds(&sd.generics, sd.where_clause.as_ref());
    if bounds.iter().any(|b| !b.is_empty()) {
        registry.register_type_param_bounds(sym, bounds);
    }
    let neg_bounds = collect_negative_type_param_bounds(&sd.generics, sd.where_clause.as_ref());
    if neg_bounds.iter().any(|b| !b.is_empty()) {
        registry.register_neg_type_param_bounds(sym, neg_bounds);
    }
}

/// The enum counterpart of [`register_struct_generic_metadata`]. The type parameters themselves
/// live in the enum's `EnumInfo`, so they are not passed here.
pub(super) fn register_enum_generic_metadata(
    registry: &mut TypeDefinitionRegistry,
    sym: SymbolId,
    ed: &EnumDecl,
    gen_map: &HashMap<String, TypeVar>,
) {
    registry
        .register_struct_generic_names(sym, ed.generics.iter().map(|g| g.name.clone()).collect());
    registry.register_type_param_aspect_arguments(
        sym,
        super::inference::collect_aspect_type_arguments(
            ed.generics.iter(),
            ed.where_clause.iter(),
            gen_map,
        ),
    );
    let row_kinds: Vec<bool> = ed.generics.iter().map(|g| g.is_row).collect();
    if row_kinds.iter().any(|flag| *flag) {
        registry.register_type_param_row_kinds(sym, row_kinds);
    }
    let record_kinds = collect_type_param_record_kinds(&ed.generics, ed.where_clause.as_ref());
    if record_kinds.iter().any(|flag| *flag) {
        registry.register_type_param_record_kinds(sym, record_kinds);
    }
    let bounds = collect_type_param_bounds(&ed.generics, ed.where_clause.as_ref());
    if bounds.iter().any(|b| !b.is_empty()) {
        registry.register_type_param_bounds(sym, bounds);
    }
    let neg_bounds = collect_negative_type_param_bounds(&ed.generics, ed.where_clause.as_ref());
    if neg_bounds.iter().any(|b| !b.is_empty()) {
        registry.register_neg_type_param_bounds(sym, neg_bounds);
    }
}

/// Register a program's type-level declarations (structs, enums, aspects, impl
/// signatures) into the registry. Used both for the module being checked and
/// for the embedded `std::core` decls, which seed every module's registry.
// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn register_program_decls(
    decls: &[Decl],
    current_module_path: &[String],
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) {
    // Pass 1: register structs, enums, and aspects.
    for decl in decls {
        match decl {
            Decl::Struct(sd) if sd.generics.is_empty() => {
                // A struct with no declaring symbol is a broken resolution state;
                // skip it rather than fabricate an id (metel-core#1060).
                let Some(sym) = registry.resolve_type_id(current_module_path, &sd.name) else {
                    continue;
                };
                let empty_generics = HashMap::new();
                let fields: Vec<FieldEntry> = sd
                    .fields
                    .iter()
                    .map(|f| FieldEntry {
                        name: f.name.clone(),
                        ty: type_expr_to_infer_for_registry(
                            &f.type_ann,
                            &empty_generics,
                            registry,
                            current_module_path,
                        ),
                        span: f.span.clone(),
                        visibility: f.visibility.clone(),
                        id: None,
                    })
                    .collect();
                registry.register_struct_fields(
                    sym,
                    sd.name.clone(),
                    fields,
                    current_module_path.to_vec(),
                    sd.visibility.clone(),
                );
            }
            Decl::Struct(sd) => {
                let Some(sym) = registry.resolve_type_id(current_module_path, &sd.name) else {
                    continue;
                };
                let (gen_map, type_params) = fresh_generic_params(type_var_gen, &sd.generics);
                let fields: Vec<FieldEntry> = sd
                    .fields
                    .iter()
                    .map(|f| FieldEntry {
                        name: f.name.clone(),
                        ty: type_expr_to_infer_for_registry(
                            &f.type_ann,
                            &gen_map,
                            registry,
                            current_module_path,
                        ),
                        span: f.span.clone(),
                        visibility: f.visibility.clone(),
                        id: None,
                    })
                    .collect();
                registry.register_struct_fields(
                    sym,
                    sd.name.clone(),
                    fields,
                    current_module_path.to_vec(),
                    sd.visibility.clone(),
                );
                register_struct_generic_metadata(registry, sym, sd, &gen_map, type_params);
            }
            Decl::Enum(ed) => {
                let enum_sym = registry.resolve_type_id(current_module_path, &ed.name);
                let (gen_map, type_params) = fresh_generic_params(type_var_gen, &ed.generics);
                let variants = ed
                    .variants
                    .iter()
                    .map(|v| VariantInfo {
                        name: v.name.clone(),
                        fields: v
                            .fields
                            .iter()
                            .map(|f| FieldEntry {
                                name: f.name.clone(),
                                ty: type_expr_to_infer_with_generics(&f.type_ann, &gen_map),
                                span: f.span.clone(),
                                visibility: f.visibility.clone(),
                                id: None,
                            })
                            .collect(),
                        id: None,
                    })
                    .collect();
                if let Some(sym) = enum_sym {
                    registry.register_enum(
                        sym,
                        ed.name.clone(),
                        EnumInfo {
                            type_params,
                            variants,
                        },
                        current_module_path.to_vec(),
                    );
                    register_enum_generic_metadata(registry, sym, ed, &gen_map);
                }
            }
            Decl::Aspect(ad) => {
                register_aspect_decl(ad, current_module_path, registry);
            }
            _ => {}
        }
    }

    // Pass 2: register impl method signatures once all aspect definitions are known.
    // Methods on generic structs (where the target type has registered type params) are
    // skipped here — they contain T-typed params that need TypeVars, not Named("T",[]).
    // infer_impl_method in inference.rs registers them correctly as polymorphic schemes.
    for decl in decls {
        if let Decl::Impl(ib) = decl {
            registry.register_nominal_ownership_candidate(current_module_path, ib);
            registry.register_erased_impl(current_module_path, ib);
            let nominal_target_name = match &ib.target_type {
                TypeExpr::Named(name, _, _) => Some(name.clone()),
                _ => None,
            };
            let is_array_generic_target = array_target_generic_name(ib).is_some();
            if let Some(row) = record_target_row(ib) {
                register_record_target_impl(ib, &row, current_module_path, type_var_gen, registry);
                let aspect = ib
                    .aspect_name
                    .as_ref()
                    .and_then(|name| registry.resolve_type_id(current_module_path, name));
                for method in &ib.methods {
                    if let Some(receiver) = method
                        .params
                        .first()
                        .and_then(|parameter| parameter.receiver.clone())
                    {
                        registry.register_definition_receiver(method.span.clone(), receiver);
                    }
                    if let Some(aspect) = aspect {
                        registry.register_definition_aspect(method.span.clone(), aspect);
                    }
                }
                continue;
            }
            if nominal_target_name.is_none() && !is_array_generic_target {
                continue;
            }

            // #746: a method with its *own* generics (e.g. `fun describe<U:
            // Aspect>` inside `extend Foo { ... }`, where `Foo` itself has no
            // generics and neither does the impl block) needs the same
            // polymorphic-scheme treatment as an impl-level generic -- it also
            // has T-typed params that need TypeVars, not Named("U",[]).
            // Missing this case used to route such methods through
            // `register_impl_methods` (the concrete/fast path), which has no
            // way to represent the method's own generic parameter, so nothing
            // usable for call-time dispatch ever got registered for it.
            let has_method_own_generics = ib.methods.iter().any(|m| !m.generics.is_empty());
            let has_method_row_args = ib.methods.iter().any(|m| {
                m.params
                    .iter()
                    .filter_map(|p| p.type_ann.as_ref())
                    .any(type_expr_contains_row_arg)
                    || m.return_type
                        .as_ref()
                        .is_some_and(type_expr_contains_row_arg)
            });
            let is_generic_target = is_array_generic_target
                || !ib.generics.is_empty()
                || has_method_own_generics
                || has_method_row_args
                || nominal_target_name.as_ref().is_some_and(|target_name| {
                    registry
                        .struct_generic_names_for(current_module_path, target_name.as_str())
                        .is_some_and(|names| !names.is_empty())
                });

            if is_array_generic_target {
                register_array_impl_method_schemes(ib, type_var_gen, registry);
            } else if let Some(target_name) = nominal_target_name.as_ref() {
                if is_generic_target {
                    register_generic_impl_method_schemes(
                        ib,
                        target_name,
                        current_module_path,
                        type_var_gen,
                        registry,
                    );
                } else {
                    let method_types = register_impl_methods(
                        ib.methods.iter(),
                        ib.aspect_name.is_none(),
                        target_name,
                        current_module_path,
                        type_var_gen,
                        registry,
                    );
                    register_aspect_method_variants(
                        ib,
                        target_name,
                        current_module_path,
                        registry,
                        &method_types,
                    );
                    if ib.polarity == Polarity::Positive {
                        register_default_aspect_methods(
                            ib,
                            target_name,
                            type_var_gen,
                            registry,
                            current_module_path,
                        );
                    }
                }
            }

            if ib.polarity == Polarity::Positive {
                if let Some(aspect_name) = &ib.aspect_name {
                    if let Some(target_name) = nominal_target_name.as_ref() {
                        registry.register_impl_origin(
                            current_module_path,
                            target_name,
                            aspect_name,
                            if ib.from_clause {
                                crate::pipeline::type_checking::type_engine::ImplOrigin::Derived
                            } else {
                                crate::pipeline::type_checking::type_engine::ImplOrigin::Written(
                                    ib.span.clone(),
                                )
                            },
                        );
                    }
                    let type_args = impl_aspect_arguments(ib, current_module_path, registry)
                        .unwrap_or_default();
                    if is_generic_target {
                        if bare_target_generic_name(ib).is_some() {
                            let pos_bounds =
                                collect_type_param_bounds(&ib.generics, ib.where_clause.as_ref());
                            let neg_bounds = collect_negative_type_param_bounds(
                                &ib.generics,
                                ib.where_clause.as_ref(),
                            );
                            registry.register_bare_impl_bounds(aspect_name, pos_bounds, neg_bounds);
                        } else if is_array_generic_target {
                            let pos_bounds =
                                collect_type_param_bounds(&ib.generics, ib.where_clause.as_ref());
                            let neg_bounds = collect_negative_type_param_bounds(
                                &ib.generics,
                                ib.where_clause.as_ref(),
                            );
                            registry.register_array_impl_bounds(
                                aspect_name,
                                pos_bounds,
                                neg_bounds,
                            );
                        } else if let Some(target_name) = nominal_target_name.as_ref() {
                            let generic_names = registry
                                .struct_generic_names_for(current_module_path, target_name.as_str())
                                .cloned()
                                .unwrap_or_default();
                            let synth = synth_generics_for_impl(
                                &generic_names,
                                &impl_generics_with_row_aliases(ib, &generic_names),
                            );
                            let pos_bounds =
                                collect_type_param_bounds(&synth, ib.where_clause.as_ref());
                            let neg_bounds = collect_negative_type_param_bounds(
                                &synth,
                                ib.where_clause.as_ref(),
                            );
                            if pos_bounds.iter().any(|b| !b.is_empty())
                                || neg_bounds.iter().any(|b| !b.is_empty())
                            {
                                registry.register_conditional_impl_bounds(
                                    current_module_path,
                                    target_name,
                                    aspect_name,
                                    pos_bounds,
                                    neg_bounds,
                                );
                            } else {
                                registry.register_aspect_impl(
                                    current_module_path,
                                    target_name,
                                    aspect_name,
                                    type_args,
                                );
                            }
                        }
                    } else if let Some(target_name) = nominal_target_name.as_ref() {
                        registry.register_aspect_impl(
                            current_module_path,
                            target_name,
                            aspect_name,
                            type_args,
                        );
                    }
                    if let Some(target_name) = nominal_target_name.as_ref()
                        && is_generic_target
                        && !ib.assoc_type_defs.is_empty()
                    {
                        register_generic_impl_assoc_types(
                            ib,
                            target_name,
                            aspect_name,
                            current_module_path,
                            type_var_gen,
                            registry,
                        );
                    }
                    if let Some(target_name) = nominal_target_name.as_ref()
                        && !is_generic_target
                        && !ib.assoc_type_defs.is_empty()
                    {
                        let mut bindings = HashMap::new();
                        for def in &ib.assoc_type_defs {
                            let infer_ty = super::conversions::type_expr_to_infer_with_self(
                                &def.ty,
                                target_name,
                            );
                            let dummy = Span::new(0, 0, "");
                            if let Ok(concrete_ty) =
                                super::conversions::infer_type_to_type(&infer_ty, &dummy)
                            {
                                bindings.insert(def.name.clone(), concrete_ty);
                            }
                        }
                        if !bindings.is_empty() {
                            registry.register_impl_assoc_types(
                                current_module_path,
                                target_name,
                                aspect_name,
                                impl_aspect_arguments(ib, current_module_path, registry)
                                    .unwrap_or_default(),
                                bindings,
                            );
                        }
                    }
                }
            } else if ib.polarity == Polarity::Negative
                // A negative impl that names the aspect's arguments removes one identity, not the
                // aspect: the instance tables hold it (`erased_negatives`, metel-core#2061).
                && ib.aspect_type_args.is_empty()
                && let Some(aspect_name) = &ib.aspect_name
            {
                if !ib.generics.is_empty() {
                    if bare_target_generic_name(ib).is_some() {
                        let pos_bounds =
                            collect_type_param_bounds(&ib.generics, ib.where_clause.as_ref());
                        let neg_bounds = collect_negative_type_param_bounds(
                            &ib.generics,
                            ib.where_clause.as_ref(),
                        );
                        registry.register_neg_bare_impl_bounds(aspect_name, pos_bounds, neg_bounds);
                    } else if is_array_generic_target {
                        let pos_bounds =
                            collect_type_param_bounds(&ib.generics, ib.where_clause.as_ref());
                        let neg_bounds = collect_negative_type_param_bounds(
                            &ib.generics,
                            ib.where_clause.as_ref(),
                        );
                        registry.register_neg_array_impl_bounds(
                            aspect_name,
                            pos_bounds,
                            neg_bounds,
                        );
                    } else if let Some(target_name) = nominal_target_name.as_ref() {
                        let generic_names = registry
                            .struct_generic_names_for(current_module_path, target_name.as_str())
                            .cloned()
                            .unwrap_or_default();
                        let synth = synth_generics_for_impl(
                            &generic_names,
                            &impl_generics_with_row_aliases(ib, &generic_names),
                        );
                        let pos_bounds =
                            collect_type_param_bounds(&synth, ib.where_clause.as_ref());
                        let neg_bounds =
                            collect_negative_type_param_bounds(&synth, ib.where_clause.as_ref());
                        registry.register_neg_conditional_impl_bounds(
                            current_module_path,
                            target_name,
                            aspect_name,
                            pos_bounds,
                            neg_bounds,
                        );
                    }
                } else if let (Some(target_name), TypeExpr::Named(_, target_type_args, _)) =
                    (nominal_target_name.as_ref(), &ib.target_type)
                {
                    let concrete_target_args: Vec<crate::data::types::Type> = target_type_args
                        .iter()
                        .filter_map(|te| match type_expr_to_infer(te) {
                            InferType::Concrete(t) => Some(t),
                            InferType::Named(n, ..) => Some(crate::data::types::Type::Named(
                                n,
                                vec![],
                                crate::data::types::NominalId::NONE,
                            )),
                            _ => None,
                        })
                        .collect();
                    registry.register_neg_impl(
                        current_module_path,
                        target_name,
                        aspect_name,
                        concrete_target_args,
                    );
                }
            }
        }
    }
}

fn type_expr_contains_row_arg(ty: &crate::data::ast::TypeExpr) -> bool {
    use crate::data::ast::TypeExpr;
    match ty {
        TypeExpr::Named(_, args, _) => args.iter().any(type_expr_contains_row_arg),
        TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner)
        | TypeExpr::ImplAspect { bound: inner, .. }
        | TypeExpr::DynAspect { bound: inner, .. } => type_expr_contains_row_arg(inner),
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            params.iter().any(type_expr_contains_row_arg)
                || return_type
                    .as_deref()
                    .is_some_and(type_expr_contains_row_arg)
        }
        TypeExpr::Projection { base, .. } => type_expr_contains_row_arg(base),
        TypeExpr::RowArg(_) | TypeExpr::RowArgLiteral(_) => true,
        TypeExpr::Record(_)
        | TypeExpr::OpenRecord(..)
        | TypeExpr::RecordProjection { .. }
        | TypeExpr::OpenRecordProjection { .. } => false,
    }
}

fn register_aspect_decl(
    ad: &AspectDecl,
    declaring_module: &[String],
    registry: &mut TypeDefinitionRegistry,
) {
    let entry = super::type_engine::AspectEntry {
        declaring_module: declaring_module.to_vec(),
        method_names: ad.methods.iter().map(|m| m.name.clone()).collect(),
        generics: ad.generics.clone(),
        row_binders: ad.row_binders.clone(),
        method_defs: ad.methods.clone(),
        assoc_type_decls: ad.assoc_types.clone(),
        supers: ad
            .supers
            .iter()
            .filter(|entry| !entry.negative)
            .map(|entry| entry.name.clone())
            .collect(),
        super_arguments: ad
            .supers
            .iter()
            .filter(|entry| !entry.negative && !entry.args.is_empty())
            .map(|entry| (entry.name.clone(), entry.args.clone()))
            .collect(),
        excludes: ad
            .supers
            .iter()
            .filter(|entry| entry.negative)
            .map(|entry| entry.name.clone())
            .collect(),
        implicit: ad
            .properties
            .iter()
            .any(|(property, _)| *property == crate::data::ast::AspectProperty::Implicit),
    };
    registry.register_aspect_decl(ad.name.clone(), entry);
}

/// The associated-type equalities a method of a generic impl is called under: the impl's own
/// (`extend<F> W<F> where F: Step<Out = i64>`) and the method's, by type variable, so a direct call checks
/// them as a call of a generic function does (metel-core#2288).
fn impl_method_assoc_eq(
    ib: &crate::data::ast::ImplBlock,
    method: &crate::data::ast::FunDecl,
    impl_generics: &HashMap<String, TypeVar>,
    method_generics: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<(String, String, InferType)>> {
    let mut by_var = super::inference::collect_assoc_eq_constraints(
        &ib.generics,
        ib.where_clause.as_ref(),
        impl_generics,
    );
    for (tv, equalities) in
        super::inference::collect_fun_assoc_eq_constraints(method, method_generics)
    {
        by_var.entry(tv).or_default().extend(equalities);
    }
    by_var
}

/// A generic impl's associated types, kept over fresh variables for the impl's parameters so a lookup
/// at a concrete target instantiates them (metel-core#2376).
fn register_generic_impl_assoc_types(
    ib: &crate::data::ast::ImplBlock,
    target_name: &str,
    aspect_name: &str,
    current_module_path: &[String],
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) {
    let crate::data::ast::TypeExpr::Named(_, written_args, _) = &ib.target_type else {
        return;
    };
    let generic_map: HashMap<String, TypeVar> = ib
        .generics
        .iter()
        .map(|generic| (generic.name.clone(), type_var_gen.fresh()))
        .collect();
    let target_args = written_args
        .iter()
        .map(|arg| super::conversions::type_expr_to_infer_with_generics(arg, &generic_map))
        .collect();
    let bindings = ib
        .assoc_type_defs
        .iter()
        .map(|def| {
            (
                def.name.clone(),
                super::conversions::type_expr_to_infer_with_generics_and_self(
                    &def.ty,
                    &generic_map,
                    target_name,
                ),
            )
        })
        .collect();
    let equalities = super::inference::collect_assoc_eq_constraints(
        &ib.generics,
        ib.where_clause.as_ref(),
        &generic_map,
    )
    .into_iter()
    .flat_map(|(base, list)| {
        list.into_iter()
            .map(move |(aspect, assoc, expected)| (base, aspect, assoc, expected))
    })
    .collect();
    registry.register_generic_impl_assoc_types(
        current_module_path,
        target_name,
        aspect_name,
        super::type_engine::GenericAssocTemplate {
            target_args,
            bindings,
            equalities,
        },
    );
}

/// Register the annotated signatures of NATIVE methods in an impl block on a
/// generic struct (e.g. `impl List<T>` in `std::core`) as polymorphic schemes
/// over the struct's registered type params. Metel-bodied methods are handled
/// by `infer_impl_method` instead; static native methods (no receiver) are
/// exposed as joined-key prelude schemes (`List::new`), not method schemes.
/// Register polymorphic method schemes for instance methods on a generic struct
/// or enum, derived from their (fully required) parameter/return annotations.
///
/// This covers both native methods (which have no body to infer) and Metel-bodied
/// methods. Deriving the scheme from annotations is what lets the single-program
/// path (`check_with_ctx`, no module loading) resolve `std::core`'s bodied generic
/// methods like `Option::map` / `List::filter` — there is no separate `std::core`
/// module check there to run `infer_impl_method`. In the graph path the inferred
/// scheme later overwrites this one for `std::core`'s own module; downstream modules
/// use this annotation-derived scheme directly. Static methods (no receiver) are
/// handled as joined-key schemes elsewhere and skipped here.
#[allow(clippy::too_many_lines)]
fn register_generic_impl_method_schemes(
    ib: &crate::data::ast::ImplBlock,
    target_name: &str,
    current_module_path: &[String],
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) {
    let target_id = registry.resolve_type_id(current_module_path, target_name);
    // Type params for the generic target — a struct or an enum. A non-generic
    // struct has no entry in `raw_struct_type_params` at all (registered only
    // for structs with `sd.generics` non-empty -- an optimization elsewhere,
    // not a "this isn't a struct" signal); fall back to `raw_struct_env`,
    // which every struct is unconditionally registered into regardless of its
    // own generics, before concluding `target_name` isn't a struct/enum at
    // all (#746 -- needed so a method with its own generics on an otherwise
    // non-generic target, e.g. `extend Foo { fun describe<U: Aspect>(...) }`,
    // still resolves here instead of bailing).
    let type_params: Vec<TypeVar> = if let Some(tps) = target_id
        .and_then(|id| registry.raw_struct_type_params().get(&id))
        .cloned()
    {
        tps
    } else if let Some(info) = registry.enum_info(current_module_path, target_name) {
        info.type_params.clone()
    } else if target_id.is_some_and(|id| registry.raw_struct_env().contains_key(&id)) {
        Vec::new()
    } else {
        return;
    };
    // #746: `type_params` (the *struct's* own params) may legitimately be
    // empty here -- this function is also the registration path for a method
    // that declares its own generics on an otherwise concrete target
    // (`extend Foo { fun describe<U: Aspect>(...) }`). Do not bail just
    // because the struct itself isn't generic; the per-method loop below
    // already folds each method's own `generics` into `quantified`/
    // `param_names` on top of whatever's here, empty or not.
    let generic_names = registry
        .struct_generic_names_for(current_module_path, target_name)
        .cloned()
        .unwrap_or_default();
    let mut type_gen_map: HashMap<String, TypeVar> = generic_names
        .iter()
        .cloned()
        .zip(type_params.iter().copied())
        .collect();
    // RFC-0121 item 2: an `extend<R, Rest> Session<..R>` block names its own
    // row generics. A row splice in the target (`..R`) is the struct's param at that
    // position, whatever the impl calls it; a row generic the target doesn't splice
    // (`Rest`) is an extra quantified var, pinned later by its decomposition equation. So is any other impl
    // parameter the target does not name (`C` in `extend<C, F> W<F> where F: Step<Out = C>`): a call
    // instantiates it fresh, and the equality that names it is checked there (metel-core#2376).
    let mut impl_extra_vars: Vec<(String, TypeVar)> = Vec::new();
    if let crate::data::ast::TypeExpr::Named(_, target_args, _) = &ib.target_type {
        for (arg, &tv) in target_args.iter().zip(type_params.iter()) {
            if let Some(name) = impl_target_param_name(ib, arg) {
                type_gen_map.insert(name.to_string(), tv);
            }
        }
    }
    for g in &ib.generics {
        if !type_gen_map.contains_key(&g.name) {
            let tv = type_var_gen.fresh();
            type_gen_map.insert(g.name.clone(), tv);
            impl_extra_vars.push((g.name.clone(), tv));
        }
    }
    // The impl's `where R = { labels.., ..Rest }` equations: a Row bound on `R`
    // and a remainder for `Rest`, exactly as for a free function.
    let mut impl_row_bounds: HashMap<TypeVar, Vec<GenericBound>> = HashMap::new();
    let mut impl_row_remainders: HashMap<TypeVar, Vec<(TypeVar, Vec<String>)>> = HashMap::new();
    for eq in ib
        .where_clause
        .iter()
        .flat_map(|wc| wc.row_equations.iter())
    {
        let Some(&r_tv) = type_gen_map.get(eq.var.as_str()) else {
            continue;
        };
        impl_row_bounds
            .entry(r_tv)
            .or_default()
            .push(GenericBound::Row(
                crate::pipeline::type_checking::type_engine::RowConstraint {
                    fields: eq
                        .fields
                        .iter()
                        .map(|(label, ty)| {
                            crate::pipeline::type_checking::type_engine::RowConstraintField {
                                label: label.clone(),
                                ty: Some(ty.clone()),
                            }
                        })
                        .collect(),
                    open: true,
                    anonymous: false,
                },
            ));
        if let Some(&rest_tv) = eq
            .tail
            .var
            .as_deref()
            .and_then(|name| type_gen_map.get(name))
            && rest_tv != r_tv
        {
            impl_row_remainders
                .entry(rest_tv)
                .or_default()
                .push((r_tv, eq.fields.iter().map(|(l, _)| l.clone()).collect()));
        }
    }
    // metel-core#1444: `where ..R: A` on an impl whose target takes `R` as a row argument.
    for (var, bound) in impl_nominal_row_arg_all_fields(ib) {
        if let Some(&r_tv) = type_gen_map.get(var.as_str()) {
            impl_row_bounds.entry(r_tv).or_default().push(bound);
        }
    }
    // RFC-0036: compute impl-level bounds from the impl block's generics + where clause.
    let synth = synth_generics_for_impl(&impl_target_param_names(ib, &generic_names), &ib.generics);
    let impl_bounds = collect_type_param_bounds(&synth, ib.where_clause.as_ref());
    let impl_neg_bounds = collect_negative_type_param_bounds(&synth, ib.where_clause.as_ref());
    // RFC-0121 item 5: an impl-level `row R: { .. }` / `record T: { .. }` bound is only
    // checkable on a record-kinded param (`check_record_kind_requirement`), and that
    // kind must travel on each method's scheme, not just the method's own generics.
    let impl_record_kinds = collect_type_param_record_kinds(&synth, ib.where_clause.as_ref());
    let by_var: HashMap<TypeVar, Vec<GenericBound>> = type_params
        .iter()
        .zip(impl_bounds.iter())
        .filter(|(_, b)| !b.is_empty())
        .map(|(&tv, b)| (tv, b.clone()))
        .collect();
    let by_neg_var: HashMap<TypeVar, Vec<GenericBound>> = type_params
        .iter()
        .zip(impl_neg_bounds.iter())
        .filter(|(_, b)| !b.is_empty())
        .map(|(&tv, b)| (tv, b.clone()))
        .collect();
    let self_ty = InferType::Named(
        target_name.to_string(),
        type_params.iter().map(|tv| InferType::Var(*tv)).collect(),
        crate::data::types::NominalId(target_id),
    );
    // Lower written `Self` in a method's contract to the same instantiated
    // nominal type used for its receiver, including row arguments.
    let self_var = type_var_gen.fresh();
    let mut self_subst = Substitution::new();
    self_subst.bind(self_var, self_ty.clone());
    for method in &ib.methods {
        // Only instance methods (those with a receiver) dispatch through the
        // method scheme env; static methods become joined-key schemes elsewhere.
        let Some(receiver) = method.params.first().and_then(|p| p.receiver.clone()) else {
            continue;
        };
        // metel-core#1124: the method tables are keyed by the target's own
        // `SymbolId`. `target_id` was resolved once above; if the target
        // somehow isn't resolvable (shouldn't happen for a legitimate `extend`
        // whose target type-checked), there is no id to register these
        // methods under -- skip rather than inventing one.
        let Some(owner) = target_id else {
            continue;
        };
        // Method-level generics (e.g. `U` in `fun map<U>`) get their own fresh
        // quantified vars in addition to the type's params.
        let mut gen_map = type_gen_map.clone();
        gen_map.insert("Self".to_string(), self_var);
        let mut quantified = type_params.clone();
        let mut param_names = generic_names.clone();
        for (name, tv) in &impl_extra_vars {
            quantified.push(*tv);
            param_names.push(name.clone());
        }
        for g in &method.generics {
            let tv = type_var_gen.fresh();
            gen_map.insert(g.name.clone(), tv);
            quantified.push(tv);
            param_names.push(g.name.clone());
        }
        let mut method_row_remainders = impl_row_remainders.clone();
        for equation in method
            .where_clause
            .iter()
            .flat_map(|clause| &clause.row_equations)
        {
            if let Some((&source, &remainder)) = gen_map.get(&equation.var).zip(
                equation
                    .tail
                    .var
                    .as_ref()
                    .and_then(|name| gen_map.get(name)),
            ) && source != remainder
            {
                method_row_remainders.entry(remainder).or_default().push((
                    source,
                    equation
                        .fields
                        .iter()
                        .map(|(label, _)| label.clone())
                        .collect(),
                ));
            }
        }
        let mut anonymous_row_vars = Vec::new();
        // #746: the scheme's own `.bounds`/`.neg_bounds` (used for call-site
        // checking, e.g. `f.describe(bad_arg)`) previously only carried the
        // struct's/impl's bounds (`by_var`/`by_neg_var`, shared across every
        // method in this block) -- never a method's *own* bound. Merge this
        // method's own bounds in on a per-method copy; sharing the base maps
        // across methods but not mutating them keeps other methods in the
        // same impl block from seeing a bound that isn't theirs.
        let open_rows = desugar_method_open_row_params(method, &ib.generics, type_var_gen);
        for (remainder, source) in
            super::inference::open_record_param_remainders(method, &open_rows.param_vars, &gen_map)
        {
            method_row_remainders
                .entry(remainder)
                .or_default()
                .push(source);
        }
        let narrowing_rows = open_rows
            .param_vars
            .iter()
            .filter(|(index, _)| {
                super::inference::open_record_param_narrows(
                    method.params[**index].type_ann.as_ref(),
                )
            })
            .map(|(_, var)| *var)
            .collect();
        open_rows.quantify(&mut quantified, &mut param_names);
        let mut method_by_var = open_rows.merged_bounds(&by_var);
        for (tv, bounds) in &impl_row_bounds {
            method_by_var
                .entry(*tv)
                .or_default()
                .extend(bounds.iter().cloned());
        }
        for (tv, bounds) in
            super::inference::collect_fun_type_var_bounds_in_scope(method, &ib.generics, &gen_map)
        {
            method_by_var.entry(tv).or_default().extend(bounds);
        }
        let mut method_by_neg_var = by_neg_var.clone();
        for (tv, bounds) in super::inference::collect_negative_fun_type_var_bounds(method, &gen_map)
        {
            method_by_neg_var.entry(tv).or_default().extend(bounds);
        }
        let mut method_record_kinds =
            super::inference::collect_fun_type_var_record_kinds(method, &gen_map);
        method_record_kinds.extend(open_rows.record_kinds.iter().map(|(tv, k)| (*tv, *k)));
        for (tv, is_record) in type_params.iter().zip(&impl_record_kinds) {
            if *is_record {
                method_record_kinds.insert(*tv, true);
            }
        }
        // RFC-0121 §2: the impl's `where R = { .. }` bounds `R`, and a row bound
        // is only checkable on a record-kinded param (`check_record_kind_requirement`).
        for r_tv in impl_row_bounds.keys() {
            method_record_kinds.insert(*r_tv, true);
        }
        let mut param_types = vec![self_ty.clone()];
        for (i, p) in method
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.receiver.is_none())
        {
            if let (Some(ann), Some(&tv)) = (&p.type_ann, open_rows.param_vars.get(&i)) {
                param_types.push(super::inference::open_record_param_type(ann, tv));
                continue;
            }
            let ann = p
                .type_ann
                .as_ref()
                .expect("declarations on generic types are fully annotated");
            let lowered = self_subst.apply(&type_expr_to_infer_with_generics(ann, &gen_map));
            param_types.push(freshen_anonymous_row_args_for_method(
                &lowered,
                type_var_gen,
                &mut anonymous_row_vars,
            ));
        }
        let ret_ty = method
            .return_type
            .as_ref()
            .map_or_else(InferType::unit, |ann| {
                let lowered = self_subst.apply(&type_expr_to_infer_with_generics(ann, &gen_map));
                freshen_anonymous_row_args_for_method(
                    &lowered,
                    type_var_gen,
                    &mut anonymous_row_vars,
                )
            });
        quantified.extend(anonymous_row_vars.iter().copied());
        param_names.extend(
            anonymous_row_vars
                .iter()
                .map(|tv| format!("_OpenRow{}", tv.0)),
        );
        let scheme = TypeScheme {
            quantified_vars: quantified,
            param_names,
            param_ids: vec![],
            bounds: vec![],
            neg_bounds: vec![],
            record_kinds: vec![],
            assoc_projections: vec![],
            body_projections: vec![],
            assoc_eq_constraints: vec![],
            aspect_arguments: vec![],
            opaque_returns: vec![],
            open_row_params: vec![],
            row_remainders: vec![],
            row_view_consumes: vec![],
            ty: InferType::fun(param_types, ret_ty),
        }
        .with_bounds(&method_by_var)
        .with_aspect_arguments(&method_aspect_arguments(
            ib,
            method,
            &type_gen_map,
            &gen_map,
            type_var_gen,
        ))
        .with_neg_bounds(&method_by_neg_var)
        .with_assoc_eq_constraints(&impl_method_assoc_eq(ib, method, &type_gen_map, &gen_map))
        .with_record_kinds(&method_record_kinds)
        .with_open_row_params(&narrowing_rows)
        .with_row_remainders(&method_row_remainders);
        // Bind written nominals (`Result<T, E>`) to the declarations visible from
        // the declaring module, so a shadowing name at a call site cannot
        // redirect this signature by spelling.
        let mut scheme = scheme;
        resolve_declaring_nominals(&mut scheme.ty, registry, current_module_path);
        // struct_tvars: only the type's params are pinned from the receiver;
        // method-level generics are recovered from the arguments at the call site.
        let struct_tvars = type_params.clone();
        registry.register_method_scheme(
            owner,
            method.name.clone(),
            scheme.clone(),
            struct_tvars.clone(),
        );
        registry.register_method_scheme_variant(
            owner,
            method.name.clone(),
            scheme,
            struct_tvars,
            ib.aspect_name.clone(),
            method.span.clone(),
        );
        if ib.aspect_name.is_some() && !ib.aspect_type_args.is_empty() {
            let arguments = ib
                .aspect_type_args
                .iter()
                .map(|te| {
                    type_expr_to_infer_for_registry(
                        te,
                        &type_gen_map,
                        registry,
                        current_module_path,
                    )
                })
                .collect();
            registry.register_generic_method_aspect_arguments(method.span.clone(), arguments);
        }
        registry.register_definition_receiver(method.span.clone(), receiver.clone());
        registry.register_method_receiver(
            owner,
            method.name.clone(),
            receiver,
            ib.aspect_name.is_none(),
        );
    }
}

/// RFC-0121 item 6: desugar an instance method's open-row-tailed parameters for
/// its registry-built scheme exactly as `infer_impl_method` does for its
/// inferred one -- a fresh, record-kinded, row-bounded quantified var standing
/// for the whole parameter (decomposition equations folded in, same code path).
/// An ill-formed row variable surfaces again, deterministically, from
/// `infer_impl_method`; here the parameter just gets an unconstrained var so
/// building the scheme never reaches the (unconvertible) `OpenRecord` node.
struct MethodOpenRowParams {
    param_vars: HashMap<usize, TypeVar>,
    bounds: HashMap<TypeVar, Vec<GenericBound>>,
    record_kinds: HashMap<TypeVar, bool>,
    vars: std::collections::HashSet<TypeVar>,
}

impl MethodOpenRowParams {
    /// Append this method's open-row vars to its scheme's quantified vars (with
    /// synthetic names, kept index-aligned with `quantified`).
    fn quantify(&self, quantified: &mut Vec<TypeVar>, param_names: &mut Vec<String>) {
        let mut vars: Vec<TypeVar> = self.vars.iter().copied().collect();
        vars.sort();
        for tv in vars {
            quantified.push(tv);
            param_names.push(format!("_OpenRow{}", tv.0));
        }
    }

    /// `base` plus this method's open-row bounds, on a per-method copy.
    fn merged_bounds(
        &self,
        base: &HashMap<TypeVar, Vec<GenericBound>>,
    ) -> HashMap<TypeVar, Vec<GenericBound>> {
        let mut merged = base.clone();
        for (tv, bounds) in &self.bounds {
            merged
                .entry(*tv)
                .or_default()
                .extend(bounds.iter().cloned());
        }
        merged
    }
}

fn desugar_method_open_row_params(
    method: &crate::data::ast::FunDecl,
    enclosing_generics: &[GenericParam],
    type_var_gen: &mut TypeVarGenerator,
) -> MethodOpenRowParams {
    let (mut param_vars, bounds, record_kinds, _tails) =
        super::inference::collect_open_record_param_vars_with(method, enclosing_generics, || {
            type_var_gen.fresh()
        })
        .unwrap_or_default();
    for (i, param) in method.params.iter().enumerate() {
        if param
            .type_ann
            .as_ref()
            .and_then(super::inference::open_record_row_tail)
            .is_some()
        {
            param_vars.entry(i).or_insert_with(|| type_var_gen.fresh());
        }
    }
    let vars = param_vars.values().copied().collect();
    MethodOpenRowParams {
        param_vars,
        bounds,
        record_kinds,
        vars,
    }
}

fn freshen_anonymous_row_args_for_method(
    ty: &InferType,
    type_var_gen: &mut TypeVarGenerator,
    vars: &mut Vec<TypeVar>,
) -> InferType {
    match ty {
        InferType::Named(name, args, _)
            if args.is_empty() && name == super::conversions::ANONYMOUS_ROW_PLACEHOLDER =>
        {
            let var = type_var_gen.fresh();
            vars.push(var);
            InferType::Var(var)
        }
        InferType::Named(name, args, id) => InferType::Named(
            name.clone(),
            args.iter()
                .map(|arg| freshen_anonymous_row_args_for_method(arg, type_var_gen, vars))
                .collect(),
            id.clone(),
        ),
        InferType::Array(inner) => InferType::Array(Box::new(
            freshen_anonymous_row_args_for_method(inner, type_var_gen, vars),
        )),
        InferType::SizedArray(inner, size) => InferType::SizedArray(
            Box::new(freshen_anonymous_row_args_for_method(
                inner,
                type_var_gen,
                vars,
            )),
            *size,
        ),
        InferType::Reference(inner) => InferType::Reference(Box::new(
            freshen_anonymous_row_args_for_method(inner, type_var_gen, vars),
        )),
        InferType::MutReference(inner) => InferType::MutReference(Box::new(
            freshen_anonymous_row_args_for_method(inner, type_var_gen, vars),
        )),
        other => other.clone(),
    }
}

/// The aspect arguments the bounds of an `extend` block and of one of its methods name, for a scheme.
/// The block's names are read in the block's scope, which a method's generic may shadow.
fn method_aspect_arguments(
    ib: &crate::data::ast::ImplBlock,
    method: &crate::data::ast::FunDecl,
    block_scope: &HashMap<String, TypeVar>,
    method_scope: &HashMap<String, TypeVar>,
    type_var_gen: &mut TypeVarGenerator,
) -> super::type_engine::AspectTypeArguments {
    // A block parameter only the bounds mention has no variable in the scheme. It still has to be
    // read as a parameter, which no call determines, and not as a type of that name.
    let mut block_scope = block_scope.clone();
    let mut method_scope = method_scope.clone();
    for generic in &ib.generics {
        let var = *block_scope
            .entry(generic.name.clone())
            .or_insert_with(|| type_var_gen.fresh());
        method_scope.entry(generic.name.clone()).or_insert(var);
    }
    let mut arguments = super::inference::collect_aspect_type_arguments(
        ib.generics.iter(),
        ib.where_clause.iter(),
        &block_scope,
    );
    super::type_engine::merge_aspect_arguments(
        &mut arguments,
        super::inference::collect_aspect_type_arguments(
            method.generics.iter(),
            method.where_clause.iter(),
            &method_scope,
        ),
    );
    arguments
}

/// The bounds of an array impl's element parameter, its first.
fn element_bounds(
    element: TypeVar,
    bounds: Vec<Vec<GenericBound>>,
) -> HashMap<TypeVar, Vec<GenericBound>> {
    std::iter::once(element)
        .zip(bounds)
        .filter(|(_, bounds)| !bounds.is_empty())
        .collect()
}

fn register_array_impl_method_schemes(
    ib: &crate::data::ast::ImplBlock,
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) {
    let Some(element_name) = array_target_generic_name(ib) else {
        return;
    };
    let element_tv = type_var_gen.fresh();
    let mut type_gen_map = HashMap::new();
    type_gen_map.insert(element_name.to_string(), element_tv);
    let by_var = element_bounds(
        element_tv,
        collect_type_param_bounds(&ib.generics, ib.where_clause.as_ref()),
    );
    let by_neg_var = element_bounds(
        element_tv,
        collect_negative_type_param_bounds(&ib.generics, ib.where_clause.as_ref()),
    );
    let self_ty = InferType::Array(Box::new(InferType::Var(element_tv)));
    let self_var = type_var_gen.fresh();
    type_gen_map.insert("Self".to_string(), self_var);
    let mut self_subst = Substitution::new();
    self_subst.bind(self_var, self_ty.clone());
    for method in &ib.methods {
        let Some(receiver) = method.params.first().and_then(|p| p.receiver.clone()) else {
            continue;
        };
        let mut gen_map = type_gen_map.clone();
        let mut quantified = vec![element_tv];
        let mut param_names = vec![element_name.to_string()];
        for g in &method.generics {
            let tv = type_var_gen.fresh();
            gen_map.insert(g.name.clone(), tv);
            quantified.push(tv);
            param_names.push(g.name.clone());
        }
        let open_rows = desugar_method_open_row_params(method, &ib.generics, type_var_gen);
        open_rows.quantify(&mut quantified, &mut param_names);
        let method_by_var = open_rows.merged_bounds(&by_var);
        let mut param_types = vec![self_ty.clone()];
        for (i, p) in method
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.receiver.is_none())
        {
            if let (Some(ann), Some(&tv)) = (&p.type_ann, open_rows.param_vars.get(&i)) {
                param_types.push(super::inference::open_record_param_type(ann, tv));
                continue;
            }
            let ann = p
                .type_ann
                .as_ref()
                .expect("declarations on structural array impls are fully annotated");
            param_types.push(self_subst.apply(&type_expr_to_infer_with_generics(ann, &gen_map)));
        }
        let ret_ty = method
            .return_type
            .as_ref()
            .map_or_else(InferType::unit, |ann| {
                self_subst.apply(&type_expr_to_infer_with_generics(ann, &gen_map))
            });
        let scheme = TypeScheme {
            quantified_vars: quantified,
            param_names,
            param_ids: vec![],
            bounds: vec![],
            neg_bounds: vec![],
            record_kinds: vec![],
            assoc_projections: vec![],
            body_projections: vec![],
            assoc_eq_constraints: vec![],
            aspect_arguments: vec![],
            opaque_returns: vec![],
            open_row_params: vec![],
            row_remainders: vec![],
            row_view_consumes: vec![],
            ty: InferType::fun(param_types, ret_ty),
        }
        .with_bounds(&method_by_var)
        .with_aspect_arguments(&method_aspect_arguments(
            ib,
            method,
            &type_gen_map,
            &gen_map,
            type_var_gen,
        ))
        .with_neg_bounds(&by_neg_var)
        .with_record_kinds(&open_rows.record_kinds)
        .with_open_row_params(&open_rows.vars);
        registry.register_array_method_scheme(
            method.name.clone(),
            scheme.clone(),
            vec![element_tv],
        );
        registry.register_array_method_scheme_variant(
            method.name.clone(),
            scheme,
            vec![element_tv],
            ib.aspect_name.clone(),
            method.span.clone(),
        );
        registry.register_array_method_receiver(method.name.clone(), receiver);
    }
}

/// Register the method schemes of an `extend` on a record target. The receiver is one
/// quantified var carrying the impl's row condition as its bound and marked
/// record-kinded, so a call site matches a receiver through the ordinary bound check
/// and several impls of one aspect (disjoint rows) are separate candidates. Method
/// bodies are not inferred here: like every structural target, they are checked per
/// call against the concrete receiver (`impl_defers_method_bodies`).
fn register_record_impl_method_schemes(
    ib: &crate::data::ast::ImplBlock,
    row: &RowConstraint,
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) {
    let self_tv = type_var_gen.fresh();
    let mut type_gen_map = HashMap::new();
    type_gen_map.insert("Self".to_string(), self_tv);
    if let TypeExpr::OpenRecord(_, tail) = &ib.target_type
        && let Some(var) = tail.var.as_deref()
    {
        type_gen_map.insert(var.to_string(), self_tv);
    }
    let mut self_bounds = vec![GenericBound::Row(row.clone())];
    self_bounds.extend(record_target_all_fields(ib));
    let by_var: HashMap<TypeVar, Vec<GenericBound>> =
        std::iter::once((self_tv, self_bounds)).collect();
    let record_kinds: HashMap<TypeVar, bool> = std::iter::once((self_tv, true)).collect();
    let receiver_ty = InferType::Var(self_tv);
    for method in &ib.methods {
        let Some(receiver) = method.params.first().and_then(|p| p.receiver.clone()) else {
            continue;
        };
        let mut gen_map = type_gen_map.clone();
        let mut quantified = vec![self_tv];
        let mut param_names = vec!["Self".to_string()];
        for g in &method.generics {
            let tv = type_var_gen.fresh();
            gen_map.insert(g.name.clone(), tv);
            quantified.push(tv);
            param_names.push(g.name.clone());
        }
        let mut param_types = vec![receiver_ty.clone()];
        for p in method.params.iter().filter(|p| p.receiver.is_none()) {
            let ann = p
                .type_ann
                .as_ref()
                .expect("declarations on structural record impls are fully annotated");
            param_types.push(type_expr_to_infer_with_generics(ann, &gen_map));
        }
        let ret_ty = method
            .return_type
            .as_ref()
            .map_or_else(InferType::unit, |ann| {
                type_expr_to_infer_with_generics(ann, &gen_map)
            });
        let scheme = TypeScheme {
            quantified_vars: quantified,
            param_names,
            param_ids: vec![],
            bounds: vec![],
            neg_bounds: vec![],
            record_kinds: vec![],
            assoc_projections: vec![],
            body_projections: vec![],
            assoc_eq_constraints: vec![],
            aspect_arguments: vec![],
            opaque_returns: vec![],
            open_row_params: vec![],
            row_remainders: vec![],
            row_view_consumes: vec![],
            ty: InferType::fun(param_types, ret_ty),
        }
        .with_bounds(&by_var)
        .with_aspect_arguments(&method_aspect_arguments(
            ib,
            method,
            &type_gen_map,
            &gen_map,
            type_var_gen,
        ))
        .with_record_kinds(&record_kinds);
        registry.register_record_method_scheme_variant(
            method.name.clone(),
            scheme,
            vec![self_tv],
            ib.aspect_name.clone(),
            method.span.clone(),
        );
        registry.register_record_method_receiver(method.name.clone(), receiver);
    }
}

/// Register an `extend` on a record target: its methods as candidates, and (for a
/// positive impl) the row condition as a blanket impl so `T: Aspect` bounds hold for
/// exactly the records the condition accepts.
fn register_record_target_impl(
    ib: &crate::data::ast::ImplBlock,
    row: &RowConstraint,
    current_module_path: &[String],
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) {
    if ib.polarity != Polarity::Positive {
        return;
    }
    register_record_impl_method_schemes(ib, row, type_var_gen, registry);
    if !ib.aspect_type_args.is_empty()
        && let Some(arguments) = impl_aspect_arguments(ib, current_module_path, registry)
    {
        for method in &ib.methods {
            registry
                .register_record_method_aspect_arguments(method.span.clone(), arguments.clone());
        }
    }
    if let Some(aspect_name) = &ib.aspect_name {
        let mut pos = vec![GenericBound::Row(row.clone())];
        pos.extend(record_target_all_fields(ib));
        registry.register_record_impl_bounds(aspect_name, vec![pos], vec![vec![]]);
    }
}

/// The aspect arguments an `extend` header writes, as types: what tells two impls of one aspect apart
/// (metel-core#1987, metel-core#2308). Every argument is converted in full, records and generic types
/// included; an impl parameter stays a bare name. `None` if an argument has no type form here.
fn impl_aspect_arguments(
    ib: &crate::data::ast::ImplBlock,
    current_module_path: &[String],
    registry: &TypeDefinitionRegistry,
) -> Option<Vec<crate::data::types::Type>> {
    ib.aspect_type_args
        .iter()
        .map(|te| {
            let lowered =
                type_expr_to_infer_for_registry(te, &HashMap::new(), registry, current_module_path);
            super::conversions::infer_type_to_type(&lowered, &ib.span).ok()
        })
        .collect()
}

/// Keep the methods of an impl that applies an aspect to type arguments (`extend L: Conv<i64>`) beside the one
/// `(owner, name)` entry the method table holds, so two impls of one aspect for different arguments can be told
/// apart (metel-core#1987).
/// Record each method of an aspect implementation for a non-generic target as a variant of the
/// target's method of that name. Two impls of one aspect at different arguments are told apart by
/// them (metel-core#1987). An impl of an aspect without arguments is recorded too, so a call through
/// a bound reaches the aspect's method even where an inherent method of the same name is what a
/// direct call finds (metel-core#2479). `method_types` are the signatures `register_impl_methods`
/// computed from these methods' own declarations: the `method_env` slot may hold an inherent method.
fn register_aspect_method_variants(
    ib: &crate::data::ast::ImplBlock,
    target_name: &str,
    current_module_path: &[String],
    registry: &mut TypeDefinitionRegistry,
    method_types: &[(String, InferType)],
) {
    let Some(aspect) = &ib.aspect_name else {
        return;
    };
    if ib.polarity != Polarity::Positive {
        return;
    }
    let Some(owner) = registry.resolve_type_id(current_module_path, target_name) else {
        return;
    };
    let arguments = if ib.aspect_type_args.is_empty() {
        Vec::new()
    } else {
        let Some(arguments) = impl_aspect_arguments(ib, current_module_path, registry) else {
            return;
        };
        arguments
    };
    for method in &ib.methods {
        let Some(ty) = method_types
            .iter()
            .find(|(name, _)| *name == method.name)
            .and_then(|(_, ty)| super::conversions::infer_type_to_type(ty, &method.span).ok())
        else {
            continue;
        };
        registry.register_aspect_method_variant(
            owner,
            method.name.clone(),
            super::type_engine::AspectMethodVariant {
                aspect: aspect.clone(),
                arguments: arguments.clone(),
                ty,
                span: method.span.clone(),
            },
        );
    }
}

fn register_impl_methods<'a>(
    methods: impl Iterator<Item = &'a crate::data::ast::FunDecl>,
    inherent: bool,
    target_name: &str,
    current_module_path: &[String],
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
) -> Vec<(String, InferType)> {
    // `self` on a primitive target must be the concrete primitive type
    // (e.g. Concrete(I32), not Named("i32")) so call sites unify (METEL-181).
    let self_ty = || {
        super::inference::primitive_type_from_name(target_name).map_or_else(
            || {
                InferType::Named(
                    target_name.to_string(),
                    vec![],
                    crate::data::types::NominalId::NONE,
                )
            },
            InferType::Concrete,
        )
    };
    // metel-core#1124: the method tables are keyed by the target's own
    // `SymbolId` -- resolved once here (covers both nominal structs/enums and
    // std::core's pre-seeded primitive ids). If the target somehow isn't
    // resolvable, there is no id to register these methods under; skip
    // rather than inventing one.
    let Some(owner) = registry.resolve_type_id(current_module_path, target_name) else {
        return Vec::new();
    };
    let mut method_types = Vec::new();
    for method in methods {
        let mut param_types = vec![];
        for p in &method.params {
            let pt = if p.name == "self" {
                self_ty()
            } else if matches!(p.type_ann, Some(TypeExpr::OpenRecord(..))) {
                // RFC-0121 item 6: a record-tail parameter has no concrete
                // type to pre-register; `infer_impl_method` replaces this
                // provisional entry with the real, row-bounded scheme.
                InferType::Var(type_var_gen.fresh())
            } else if let Some(ann) = &p.type_ann {
                type_expr_to_infer_with_self(ann, target_name)
            } else {
                InferType::Var(type_var_gen.fresh())
            };
            param_types.push(pt);
        }
        let ret_ty = method
            .return_type
            .as_ref()
            .map_or_else(InferType::unit, |ann| {
                type_expr_to_infer_with_self(ann, target_name)
            });
        let method_ty = InferType::fun(param_types, ret_ty);
        method_types.push((method.name.clone(), method_ty.clone()));
        registry.register_method(owner, method.name.clone(), method_ty, inherent);
        if let Some(receiver) = method.params.first().and_then(|p| p.receiver.clone()) {
            registry.register_method_receiver(owner, method.name.clone(), receiver, inherent);
        }
    }
    method_types
}

fn register_default_aspect_methods(
    ib: &crate::data::ast::ImplBlock,
    target_name: &str,
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
    current_module_path: &[String],
) {
    let Some(aspect_name) = &ib.aspect_name else {
        return;
    };
    let Some(methods) = registry
        .aspect_method_defs_in(current_module_path, aspect_name)
        .cloned()
    else {
        return;
    };
    let provided: std::collections::HashSet<&str> =
        ib.methods.iter().map(|m| m.name.as_str()).collect();

    for method in methods {
        if method.default_body.is_none() || provided.contains(method.name.as_str()) {
            continue;
        }
        register_default_aspect_method(
            &method,
            target_name,
            aspect_name,
            type_var_gen,
            registry,
            current_module_path,
        );
    }
}

fn register_default_aspect_method(
    method: &AspectMethod,
    target_name: &str,
    aspect_name: &str,
    type_var_gen: &mut TypeVarGenerator,
    registry: &mut TypeDefinitionRegistry,
    current_module_path: &[String],
) {
    // RFC-0082 §1.2: bare associated-type names inside the aspect's own method
    // signatures (e.g. `Item` in `fun get_twice(self) -> Item { ... }`, sugar for
    // `Self::Item`) must resolve to the concrete binding this specific impl gave
    // for `Item`, not fall through to a dangling `Named("Item", [])`.
    // metel-core#1124: see `register_impl_methods`'s matching comment.
    let Some(owner) = registry.resolve_type_id(current_module_path, target_name) else {
        return;
    };
    let assoc_ctx = AssocResolveCtx {
        registry,
        current_module: current_module_path,
        current_aspect: Some(aspect_name),
        local_types: &[],
    };
    let empty_generics = std::collections::HashMap::new();
    let mut param_types = vec![];
    for p in &method.params {
        let pt = if p.name == "self" {
            super::inference::primitive_type_from_name(target_name).map_or_else(
                || {
                    InferType::Named(
                        target_name.to_string(),
                        vec![],
                        crate::data::types::NominalId::NONE,
                    )
                },
                InferType::Concrete,
            )
        } else if let Some(ann) = &p.type_ann {
            type_expr_to_infer_with_assoc_ctx(ann, &empty_generics, Some(target_name), &assoc_ctx)
        } else {
            InferType::Var(type_var_gen.fresh())
        };
        param_types.push(pt);
    }
    let ret_ty = method
        .return_type
        .as_ref()
        .map_or_else(InferType::unit, |ann| {
            type_expr_to_infer_with_assoc_ctx(ann, &empty_generics, Some(target_name), &assoc_ctx)
        });
    // Bind each written nominal to the declaration visible from the declaring
    // module now, so a caller that shadows the name (`Result`, `Option`)
    // cannot redirect a method's signature by spelling.
    let mut method_ty = InferType::fun(param_types, ret_ty);
    resolve_declaring_nominals(&mut method_ty, registry, current_module_path);
    registry.register_method(owner, method.name.clone(), method_ty, false);
    if let Some(receiver) = method.params.first().and_then(|p| p.receiver.clone()) {
        registry.register_method_receiver(owner, method.name.clone(), receiver, false);
    }
}

/// Seed `ctx` with all built-in free-function bindings from `CorePrelude`,
/// plus built-in method registrations and aspect declarations.
pub(super) fn register_primitive_type_bindings(
    ctx: &mut InferContext,
    prelude: &super::CorePrelude,
) {
    // Free-function builtins all come from CorePrelude — no separate list needed.
    for (name, scheme) in prelude.schemes() {
        let mut resolved = scheme.clone();
        // Prelude schemes were parsed before a declaration registry existed.
        // Preserve provenance in std::core, not a shadowing importing module.
        resolve_declaring_nominals(
            &mut resolved.ty,
            ctx.registry(),
            &["std".to_string(), "core".to_string()],
        );
        ctx.bind_poly_if_absent(name, resolved);
    }

    // The primitive Display/From impls (to_string, the numeric From
    // cross-product, Char ↔ u32) are declared in the embedded std::core source
    // and registered by build_registry's impl-decl pass (METEL-181).
    // String::len is declared in the embedded std::core source (`impl String`)
    // and registered by build_registry's impl-decl pass.
    // T[]::len — handled as a special case in the typechecker; no TypeVar needed here.

    // The core aspects (Display/Iterable/From) are declared in the embedded
    // std::core source and registered by build_registry's decl pass (METEL-181).
}

pub(super) fn resolve_declaring_nominals(
    ty: &mut InferType,
    registry: &TypeDefinitionRegistry,
    module: &[String],
) {
    match ty {
        InferType::Named(name, arguments, identity) => {
            if identity.get().is_none() {
                *identity = crate::data::types::NominalId(registry.resolve_type_id(module, name));
            }
            for argument in arguments {
                resolve_declaring_nominals(argument, registry, module);
            }
        }
        InferType::Fun(parameters, result, ..) => {
            for parameter in parameters {
                resolve_declaring_nominals(parameter, registry, module);
            }
            resolve_declaring_nominals(result, registry, module);
        }
        InferType::Dyn {
            aspect,
            aspect_id,
            type_args: items,
        } => {
            if aspect_id.is_none() {
                *aspect_id = registry.resolve_type_id(module, aspect);
            }
            for item in items {
                resolve_declaring_nominals(item, registry, module);
            }
        }
        InferType::Record(fields) => {
            for (_, field) in fields {
                resolve_declaring_nominals(field, registry, module);
            }
        }
        InferType::Residual { args, fields, .. } => {
            for field in args
                .iter_mut()
                .chain(fields.iter_mut().map(|(_, field)| field))
            {
                resolve_declaring_nominals(field, registry, module);
            }
        }
        InferType::RowExtend { fields, tail } => {
            for (_, field) in fields {
                resolve_declaring_nominals(field, registry, module);
            }
            resolve_declaring_nominals(tail, registry, module);
        }
        InferType::RowView(inner)
        | InferType::Array(inner)
        | InferType::SizedArray(inner, _)
        | InferType::Reference(inner)
        | InferType::MutReference(inner) => resolve_declaring_nominals(inner, registry, module),
        InferType::Concrete(_) | InferType::Var(_) | InferType::Never => {}
    }
}

/// Add all built-in function schemes from `CorePrelude` to `scheme_env`.
/// Used by the construction pass so builtin names are known during typed-AST building.
pub(super) fn register_builtin_schemes(
    scheme_env: &mut HashMap<String, TypeScheme>,
    prelude: &super::CorePrelude,
) {
    for (name, scheme) in prelude.schemes() {
        scheme_env
            .entry(name.clone())
            .or_insert_with(|| scheme.clone());
    }
}

/// Populate `map` with all built-in function schemes.
/// Called by `CorePrelude::default()` — this is the single canonical list.
pub(super) fn populate_std_schemes(
    map: &mut HashMap<String, TypeScheme>,
    type_var_gen: &mut TypeVarGenerator,
) {
    // All schemes — free functions and the List<T> static constructors — are
    // derived from the embedded std::core source (single source of truth,
    // METEL-181).
    populate_schemes_from_embedded_core(map, type_var_gen);
}
