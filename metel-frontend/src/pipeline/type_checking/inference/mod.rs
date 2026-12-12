use std::collections::{HashMap, HashSet};

use crate::data::ast::{
    AspectMethod, AssignOp, AssignTarget, BinOp, Block, Bound, BoundHead, Decl, Expr, ForInit,
    FunDecl, GenericParam, ImplBlock, Literal, MatchExpr, Param, Pattern, Polarity, Program,
    RowTail, Span, Stmt, TypeExpr, UnaryOp, Visibility, WhereClause,
};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::data::types::Type;
use crate::pipeline::type_checking::type_engine::{
    AspectAssumptions, FieldEntry, GenericBound, InferContext, InferType, RowConstraint,
    RowConstraintField, Substitution, TypeScheme, TypeVar, free_vars, generalize,
};

use super::FunGeneralization;
use super::conversions::{
    AssocResolveCtx, infer_type_to_type, type_expr_to_infer, type_expr_to_infer_with_assoc_ctx,
    type_expr_to_infer_with_generics, type_expr_to_infer_with_generics_and_self,
    type_expr_to_infer_with_self, type_to_infer,
};
use super::type_engine::contains_dyn_erasure;

/// A resolved struct field alongside the declaration metadata needed to
/// finish typing the access: the substitution-ready field entry, its
/// declaring module and visibility (for [`check_field_visibility`]), and the
/// struct's own type params (for a generic remap). See
/// [`resolve_struct_field_by_identity`].
pub(super) type ResolvedStructField = (
    FieldEntry,
    Option<Vec<String>>,
    Option<Visibility>,
    Option<Vec<TypeVar>>,
);

/// metel-core#1222: resolve a struct field by the value's own declaration
/// identity when available -- same-named structs declared in different
/// modules are otherwise conflated by a bare-name lookup. Shared by the read
/// side (`Expr::FieldAccess` in `inference/expressions.rs`) and the write
/// side (`infer_field_assign_type` below).
pub(super) fn resolve_struct_field_by_identity(
    ctx: &InferContext,
    nominal_struct_id: Option<crate::identity::symbols::SymbolId>,
    struct_name: &str,
    field: &str,
    span: &Span,
) -> Result<ResolvedStructField, MetelError> {
    if let Some(id) = nominal_struct_id
        && let Some(fields) = ctx.registry().struct_fields_by_id(id)
    {
        let entry = fields
            .iter()
            .find(|entry| entry.name == field)
            .cloned()
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field}` on `{struct_name}`"),
                    span,
                )
            })?;
        Ok((
            entry,
            ctx.registry().struct_declaring_module_by_id(id).cloned(),
            ctx.registry().struct_visibility_by_id(id).cloned(),
            ctx.registry().struct_type_params_by_id(id).cloned(),
        ))
    } else {
        let fields = ctx
            .get_struct_fields(struct_name)
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("unknown type `{struct_name}`"),
                    span,
                )
            })?
            .clone();
        let entry = fields
            .iter()
            .find(|entry| entry.name == field)
            .cloned()
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field}` on `{struct_name}`"),
                    span,
                )
            })?;
        Ok((
            entry,
            ctx.registry()
                .struct_declaring_module(ctx.current_module_path(), struct_name)
                .cloned(),
            ctx.registry()
                .struct_visibility_for(ctx.current_module_path(), struct_name)
                .cloned(),
            ctx.get_struct_type_params(struct_name).cloned(),
        ))
    }
}

fn type_expr_to_infer_with_ctx(
    te: &TypeExpr,
    generics: &HashMap<String, TypeVar>,
    ctx: &InferContext,
) -> InferType {
    let assoc_ctx = AssocResolveCtx {
        registry: ctx.registry(),
        current_module: ctx.current_module_path(),
        current_aspect: None,
        local_types: &[],
    };
    // In a default body checked for an implementation, `Self` in an annotation is the
    // implementing type, as it is in the body's own signature (RFC-0282 decision 4,
    // metel-core#2483).
    type_expr_to_infer_with_assoc_ctx(te, generics, ctx.current_self_type(), &assoc_ctx)
}

/// Build the per-quantified-var `assoc_projections` map from the body's recorded
/// projection log and the post-solve substitution. Each entry
/// `(base_tv, aspect, assoc, placeholder)` is resolved through `subst`; if
/// `base_tv` is still a free `Var` after resolution, it's a quantified var in
/// the scheme and gets its projection info attached.
fn build_assoc_projection_map(
    body_assoc_log: &[(TypeVar, String, String, TypeVar)],
    subst: &crate::pipeline::type_checking::type_engine::Substitution,
    scheme: &crate::pipeline::type_checking::type_engine::TypeScheme,
) -> std::collections::HashMap<TypeVar, (usize, String, String, TypeVar)> {
    use std::collections::HashMap;
    let mut map: HashMap<TypeVar, (usize, String, String, TypeVar)> = HashMap::new();
    for (base_tv, aspect, assoc, placeholder) in body_assoc_log {
        let InferType::Var(resolved) = subst.apply(&InferType::Var(*base_tv)) else {
            continue;
        };
        if let Some(pos) = scheme.quantified_vars.iter().position(|&v| v == resolved) {
            map.entry(resolved)
                .or_insert_with(|| (pos, aspect.clone(), assoc.clone(), *placeholder));
        }
    }
    map
}

/// Resolve a type annotation, substituting any name that matches the current
/// function's generic type params with the corresponding `TypeVar` rather than
/// producing a Named type.  Must be used for all annotations inside function
/// bodies; bare `type_expr_to_infer` ignores the param map.
///
/// Takes `&mut InferContext` (not `&`) so the abstract-case branch below can mint a
/// real `fresh_assoc_projection_var` directly, the same one `infer_fun_decl`'s and
/// `infer_impl_method`'s own signature-resolution closures already mint for a
/// `T::AssocType` (or, since #740/#774's revision, `Self::AssocType`) appearing in a
/// param or return-type position. Every call site already holds `&mut ctx` for other
/// reasons (`infer_expr`, `ctx.solve()`, `ctx.bind_mono`, ...), so this doesn't
/// restrict any of them -- it used to return an inert `Named` placeholder here
/// instead, correct only where *something else* backfilled it afterward, which is
/// true of the two signature call sites but not of a body-internal `let x:
/// T::AssocType = ...;`/`mut`/`Expr::Ascribe`/`Expr::Cast`/closure-param annotation,
/// none of which have any such backfill step. The type var minted here needs no
/// backfill of its own: unlike the *scheme's* `assoc_projections` map (resolved at
/// a later call site, once the caller's concrete argument pins the base type), this
/// is resolved by ordinary unification against whatever the body already
/// constrains that base type variable to, within the same inference pass.
fn ann_to_infer(te: &TypeExpr, ctx: &mut InferContext) -> InferType {
    // Check for abstract-case projection first.
    if let TypeExpr::Projection {
        base, assoc_name, ..
    } = te
        && let TypeExpr::Named(ref n, _, _) = **base
        && let Some(base_tv) = ctx.type_params().get(n.as_str()).copied()
    {
        let mut matching_aspect = None;
        if let Some(bounds) = ctx.bounds_for_type_var(base_tv) {
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                if let Some(decls) = ctx.aspect_assoc_type_decls(aspect)
                    && decls.iter().any(|d| d.name == *assoc_name)
                {
                    matching_aspect = Some(aspect.to_string());
                    break;
                }
            }
        }
        if let Some(aspect) = matching_aspect {
            return InferType::Var(ctx.fresh_assoc_projection_var(base_tv, &aspect, assoc_name));
        }
    }
    // #774 (revised): a record projection whose one-segment path names a type param
    // already bound to a concrete `Named` type (`Self`, always; an ordinary generic
    // only incidentally, if something upstream already pinned it) -- resolve it by
    // asking the solver what that type param currently stands for, rather than
    // needing a `self_ty_name` threaded in from a caller that (here, in body
    // position) has no such name to give. `type_expr_to_infer_with_ctx`'s own
    // `AssocResolveCtx` always carries `self_ty_name: None`, which is right for a
    // context with no enclosing `Self` at all -- this only fires when there
    // demonstrably is one.
    if let TypeExpr::RecordProjection { path, .. } = te
        && let [name] = path.as_slice()
        && let Some(base_tv) = ctx.type_params().get(name.as_str()).copied()
    {
        // Speculative: `solve()` now mutates `cached_subst` in place, so
        // checkpoint and roll back if this probe fails to solve.
        let checkpoint = ctx.solve_checkpoint();
        let solved = ctx.solve();
        if solved.is_err() {
            ctx.solve_restore(checkpoint);
        }
        if let Ok(solved) = solved
            && let InferType::Named(concrete_name, ..)
            | InferType::Concrete(Type::Named(concrete_name, ..)) =
                solved.apply(&InferType::Var(base_tv))
        {
            let assoc_ctx = AssocResolveCtx {
                registry: ctx.registry(),
                current_module: ctx.current_module_path(),
                current_aspect: None,
                local_types: &[],
            };
            return type_expr_to_infer_with_assoc_ctx(
                te,
                &HashMap::new(),
                Some(&concrete_name),
                &assoc_ctx,
            );
        }
    }
    let params = ctx.type_params().clone();
    freshen_anonymous_row_args(type_expr_to_infer_with_ctx(te, &params, ctx), ctx)
}

/// Give every anonymous row splice in a body annotation its own inference
/// variable.  Unlike a named `<R>` argument, `..` is intentionally fresh at
/// each occurrence, including return/local annotations and nested reusable types.
fn freshen_anonymous_row_args(ty: InferType, ctx: &mut InferContext) -> InferType {
    match ty {
        InferType::Named(name, args, _id)
            if args.is_empty() && name == super::conversions::ANONYMOUS_ROW_PLACEHOLDER =>
        {
            ctx.fresh_var()
        }
        InferType::Named(name, args, id) => InferType::Named(
            name,
            args.into_iter()
                .map(|arg| freshen_anonymous_row_args(arg, ctx))
                .collect(),
            id,
        ),
        InferType::Record(fields) => InferType::Record(
            fields
                .into_iter()
                .map(|(name, ty)| (name, freshen_anonymous_row_args(ty, ctx)))
                .collect(),
        ),
        InferType::RowExtend { fields, tail } => InferType::RowExtend {
            fields: fields
                .into_iter()
                .map(|(name, ty)| (name, freshen_anonymous_row_args(ty, ctx)))
                .collect(),
            tail: Box::new(freshen_anonymous_row_args(*tail, ctx)),
        },
        InferType::Array(inner) => {
            InferType::Array(Box::new(freshen_anonymous_row_args(*inner, ctx)))
        }
        InferType::SizedArray(inner, size) => {
            InferType::SizedArray(Box::new(freshen_anonymous_row_args(*inner, ctx)), size)
        }
        InferType::Reference(inner) => {
            InferType::Reference(Box::new(freshen_anonymous_row_args(*inner, ctx)))
        }
        InferType::MutReference(inner) => {
            InferType::MutReference(Box::new(freshen_anonymous_row_args(*inner, ctx)))
        }
        InferType::Fun(params, ret, call, use_, mutation) => InferType::Fun(
            params
                .into_iter()
                .map(|param| freshen_anonymous_row_args(param, ctx))
                .collect(),
            Box::new(freshen_anonymous_row_args(*ret, ctx)),
            call,
            use_,
            mutation,
        ),
        InferType::Dyn {
            aspect,
            type_args,
            aspect_id,
        } => InferType::Dyn {
            aspect_id,
            aspect,
            type_args: type_args
                .into_iter()
                .map(|arg| freshen_anonymous_row_args(arg, ctx))
                .collect(),
        },
        InferType::Residual {
            brand,
            args,
            fields,
        } => InferType::Residual {
            brand,
            args: args
                .into_iter()
                .map(|arg| freshen_anonymous_row_args(arg, ctx))
                .collect(),
            fields: fields
                .into_iter()
                .map(|(name, ty)| (name, freshen_anonymous_row_args(ty, ctx)))
                .collect(),
        },
        other => other,
    }
}

/// RFC-0008 §6 / metel-core#876: `ann` names an array (`T[]`) or sized-array
/// (`[T; N]`) whose element type is written as `dyn Aspect` — returns that
/// element bound. Purely syntactic on the *unconverted* annotation, no
/// `ctx` involved, so calling it costs nothing and allocates no fresh var,
/// unlike converting the whole annotation via `ann_to_infer`.
fn dyn_array_elem_ann(ann: &TypeExpr) -> Option<&TypeExpr> {
    let elem = match ann {
        TypeExpr::Array(elem) | TypeExpr::SizedArray(elem, _) => elem.as_ref(),
        _ => return None,
    };
    // RFC-0232 rule 5: a written function type is an object too, so its elements may be of different types.
    matches!(elem, TypeExpr::DynAspect { .. } | TypeExpr::Fun { .. }).then_some(elem)
}

/// RFC-0008 §6 / metel-core#876: infer a `dyn Aspect`-annotated array
/// literal's elements against the *known* declared element type directly,
/// instead of `infer_expr`'s ordinary `Expr::Array` handling, which unifies
/// every element against the first element's own inferred type — that would
/// reject two different concrete types in one literal outright, before
/// either ever gets a chance to coerce to the aspect, defeating the entire
/// point of a heterogeneous `dyn Aspect` array (`List<dyn Aspect>` covers
/// the same use case via `push`, one element at a time, so this is the
/// array-literal-specific gap).
///
/// Each literal element gets its own expected-type constraint so that erasure
/// can be checked and emitted for each value during construction.
///
/// Scoped narrowly to the two call sites that already have a genuine
/// annotation in hand (`Decl::Let`/`Decl::Mut`) — a heterogeneous array
/// literal used directly as a function argument or struct field, with no
/// annotated binding in between, is unaffected (Pass 1 doesn't thread an
/// expected type into any other sub-expression); bind it to a `let`/`var`
/// first if that's ever needed.
fn infer_dyn_array_literal(
    elems: &[Expr],
    elem_ty: &InferType,
    span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    for elem in elems {
        let ty = infer_expr(elem, ctx, fun_generalizations)?;
        ctx.add_expected_constraint(ty, elem_ty.clone(), span.clone());
    }
    // An owning `[T; N]`, as any array literal is, which coerces to `[T]` where one is expected. The literal bypasses
    // `infer_expr`, so it keeps its type fact here for a generic body's translation (metel-core#2306).
    let ty = InferType::SizedArray(Box::new(elem_ty.clone()), elems.len() as u64);
    if ctx.current_return_type().is_some() {
        ctx.record_definition_expression_type(span.clone(), ty.clone());
    }
    Ok(ty)
}

fn infer_annotated_dyn_fields(
    expr: &Expr,
    expected: &InferType,
    ctx: &mut InferContext,
    generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    if let (
        Expr::RecordLiteral {
            fields,
            spread: None,
            ..
        },
        InferType::Record(declared),
    ) = (expr, expected)
        && contains_dyn_erasure(expected)
    {
        let mut result = Vec::with_capacity(fields.len());
        for (name, value) in fields {
            let field = if let Some((_, hint)) = declared.iter().find(|(label, _)| label == name) {
                let found = infer_annotated_dyn_fields(value, hint, ctx, generalizations)?;
                constrain_at_declared_boundary(ctx, found, hint.clone(), value.span().clone())
            } else {
                infer_expr(value, ctx, generalizations)?
            };
            result.push((name.clone(), field));
        }
        result.sort_by(|(a, _), (b, _)| crate::data::types::label_cmp(a, b));
        return Ok(InferType::Record(result));
    }
    infer_expr(expr, ctx, generalizations)
}

/// Register the names of all direct `FunDecl`s in `decls` with fresh type
/// variables so that forward references and mutual recursion work.
/// The function type of a `native` declaration, built from its annotations,
/// plus the aspect bounds of its generic params keyed by their `TypeVars` (so
/// the caller can attach them to the generalized scheme).
struct NativeFunTyResult {
    fun_ty: InferType,
    bounds: HashMap<TypeVar, Vec<GenericBound>>,
    neg_bounds: HashMap<TypeVar, Vec<GenericBound>>,
    record_kinds: HashMap<TypeVar, bool>,
    assoc_eq: HashMap<TypeVar, Vec<(String, String, InferType)>>,
    open_row_params: HashSet<TypeVar>,
}

fn native_fun_ty(fun: &FunDecl, ctx: &mut InferContext) -> Result<NativeFunTyResult, MetelError> {
    // Generic native functions (e.g. `print<T: Display>`) map each type
    // parameter to a fresh TypeVar; the caller generalizes the result into a
    // polymorphic scheme carrying the bounds.
    let generic_map = fun_generic_map(fun, ctx);
    let (
        open_record_param_vars,
        open_record_bounds,
        open_record_record_kinds,
        _open_record_projection_tail_constraints,
    ) = collect_open_record_param_vars(fun, ctx)?;
    let mut bounds_by_var = collect_fun_type_var_bounds(fun, &generic_map);
    bounds_by_var.extend(open_record_bounds);
    let neg_bounds_by_var = collect_negative_fun_type_var_bounds(fun, &generic_map);
    let mut record_kinds_by_var = collect_fun_type_var_record_kinds(fun, &generic_map);
    record_kinds_by_var.extend(open_record_record_kinds);
    let assoc_eq_by_var = collect_fun_assoc_eq_constraints(fun, &generic_map);
    let te_to_infer =
        |te: &TypeExpr| -> InferType { type_expr_to_infer_with_ctx(te, &generic_map, ctx) };
    let mut param_types = Vec::with_capacity(fun.params.len());
    for (index, p) in fun.params.iter().enumerate() {
        let ann = p.type_ann.as_ref().ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0002,
                format!(
                    "native function `{}` requires a type annotation on every parameter",
                    fun.name
                ),
                &p.span,
            )
        })?;
        param_types.push(
            open_record_param_vars
                .get(&index)
                .map_or_else(|| te_to_infer(ann), |tv| open_record_param_type(ann, *tv)),
        );
    }
    let ret_ty = match &fun.return_type {
        Some(te) => te_to_infer(te),
        None => InferType::unit(),
    };
    Ok(NativeFunTyResult {
        fun_ty: InferType::fun(param_types, ret_ty),
        bounds: bounds_by_var,
        neg_bounds: neg_bounds_by_var,
        record_kinds: record_kinds_by_var,
        assoc_eq: assoc_eq_by_var,
        open_row_params: open_record_param_vars
            .iter()
            .filter(|(index, _)| {
                !matches!(
                    fun.params[**index].type_ann,
                    Some(TypeExpr::Reference(_) | TypeExpr::MutReference(_))
                )
            })
            .map(|(_, var)| *var)
            .collect(),
    })
}

/// A binding of one of an impl's own generic parameters: the type variable
/// that stands for it structurally, and the name it was written with.
///
/// Both are needed and they serve different jobs. The variable is what the
/// aspect query reasons about — a parameter is not a named type, so it must
/// not be *representable* as one. The name is only ever used to render a
/// diagnostic, which is a presentation concern and deliberately kept out of
/// the representation.
struct ImplParam {
    var: TypeVar,
    name: String,
}

/// Fresh variables for an impl's own generic parameters, paired with the
/// aspects each may be assumed to satisfy.
///
/// Every parameter gets an entry, including unbounded ones: an empty
/// assumption set says "abstract, and guarantees nothing", which is what makes
/// an unbounded `<T>` fail a `Copy` check rather than pass it.
fn impl_params(ib: &ImplBlock, ctx: &mut InferContext) -> (Vec<ImplParam>, AspectAssumptions) {
    let mut params = Vec::new();
    let mut assumptions = AspectAssumptions::new();
    for param in &ib.generics {
        let InferType::Var(var) = ctx.fresh_var() else {
            continue;
        };
        params.push(ImplParam {
            var,
            name: param.name.clone(),
        });
        let entry = assumptions.entry(var).or_default();
        for bound in &param.bounds {
            if bound.polarity == Polarity::Positive
                && let Some(aspect) = bound.aspect_name()
            {
                entry.insert(aspect.to_string());
            }
        }
    }
    if let Some(where_clause) = &ib.where_clause {
        for constraint in &where_clause.constraints {
            // A `where` subject that is not one of the impl's own parameters
            // constrains something else entirely; it says nothing about what
            // this impl may assume.
            let Some(param) = params.iter().find(|p| p.name == constraint.name) else {
                continue;
            };
            let entry = assumptions.entry(param.var).or_default();
            for bound in &constraint.bounds {
                if bound.polarity == Polarity::Positive
                    && let Some(aspect) = bound.aspect_name()
                {
                    entry.insert(aspect.to_string());
                }
            }
        }
    }
    (params, assumptions)
}

fn infer_type_to_concrete_if_closed(ty: &InferType) -> Option<Type> {
    match ty {
        InferType::Concrete(concrete) => Some(concrete.clone()),
        InferType::Array(item) => {
            infer_type_to_concrete_if_closed(item).map(|item| Type::Array(Box::new(item)))
        }
        InferType::SizedArray(item, size) => infer_type_to_concrete_if_closed(item)
            .map(|item| Type::SizedArray(Box::new(item), *size)),
        InferType::Reference(item) => {
            infer_type_to_concrete_if_closed(item).map(|item| Type::Reference(Box::new(item)))
        }
        InferType::MutReference(item) => {
            infer_type_to_concrete_if_closed(item).map(|item| Type::MutReference(Box::new(item)))
        }
        InferType::Named(name, args, ..) => args
            .iter()
            .map(infer_type_to_concrete_if_closed)
            .collect::<Option<Vec<_>>>()
            .map(|args| Type::Named(name.clone(), args, crate::data::types::NominalId::NONE)),
        InferType::Dyn {
            aspect,
            type_args,
            aspect_id,
        } => type_args
            .iter()
            .map(infer_type_to_concrete_if_closed)
            .collect::<Option<Vec<_>>>()
            .map(|type_args| Type::Dyn {
                aspect_id: *aspect_id,
                aspect: aspect.clone(),
                type_args,
            }),
        InferType::Never
        | InferType::Var(_)
        | InferType::Fun(..)
        | InferType::Record(_)
        | InferType::RowView(_)
        | InferType::RowExtend { .. }
        | InferType::Residual { .. } => None,
    }
}

/// Whether `ty` mentions any of `params` anywhere inside it.
fn mentions_type_param(ty: &TypeExpr, params: &std::collections::HashSet<&str>) -> bool {
    let go = |t: &TypeExpr| mentions_type_param(t, params);
    match ty {
        TypeExpr::Named(name, args, _) => params.contains(name.as_str()) || args.iter().any(go),
        TypeExpr::Record(fields) => fields.iter().any(|(_, t)| go(t)),
        TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner)
        // RFC-0180: a literal row's payload is an ordinary record type.
        | TypeExpr::RowArgLiteral(inner) => go(inner),
        TypeExpr::Fun {
            params: ps,
            return_type: ret,
            ..
        } => ps.iter().any(go) || ret.as_deref().is_some_and(go),
        TypeExpr::Projection { base, .. } => go(base),
        TypeExpr::DynAspect { bound, .. } => go(bound),
        TypeExpr::ImplAspect { .. } | TypeExpr::RecordProjection { .. } => false,
        // RFC-0121: an open record's fixed fields and row tail both participate
        // in generic-parameter mention analysis.
        TypeExpr::OpenRecord(fields, tail) => {
            fields.iter().any(|(_, t)| go(t))
                || tail.var.as_deref().is_some_and(|v| params.contains(v))
        }
        // RFC-0121 installment 2: same restriction as `OpenRecord` above.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!("OpenRecordProjection cannot appear in an impl block's target type")
        }
        // RFC-0121 item 2 (metel-core#1310), representation-only slice:
        // `Session<..R>` -- unlike `OpenRecord`/`OpenRecordProjection`, this
        // *can* appear in an impl block's target type (`impl<R>
        // Session<..R>: Aspect`), parsed before `projections::check` gets a
        // chance to reject it. Mirrors the `Named` case above: the spliced
        // row variable "mentions" a param exactly when it names one.
        TypeExpr::RowArg(tail) => tail.var.as_deref().is_some_and(|v| params.contains(v)),
    }
}

/// An impl's target type as a concrete `Type`, but only when the target is
/// *closed*: a nominal type mentioning none of the impl's own generic
/// parameters.
///
/// Closedness has to be tested against `ib.generics` explicitly rather than
/// left to `infer_type_to_concrete_if_closed`, which cannot see it. Given
/// `extend<T: !Copy> Foo<T>: Drop`, that function reduces `Foo<T>` to a
/// perfectly concrete `Foo` applied to a nominal type *literally named* `T` —
/// closed as far as it can tell. The RFC-0071 §4 checks below would then ask
/// whether that type implements the other aspect, and `type_satisfies_aspect`
/// would match any conditional impl of it while ignoring the bounds that
/// cannot be evaluated against a placeholder — rejecting valid pairs like
/// `extend<T: Copy> Foo<T>: Copy` alongside `extend<T: !Copy> Foo<T>: Drop`,
/// where no instantiation can satisfy both.
///
/// Open targets are not unchecked: `coherence`'s cross-aspect overlap check
/// handles them precisely, comparing the two impls' bounds instead of
/// discarding them (issue #302).
fn closed_nominal_target(ib: &ImplBlock, target_name: &str) -> Option<Type> {
    if !matches!(&ib.target_type, TypeExpr::Named(_, _, _)) {
        return None;
    }
    let params: std::collections::HashSet<&str> =
        ib.generics.iter().map(|g| g.name.as_str()).collect();
    if mentions_type_param(&ib.target_type, &params) {
        return None;
    }
    infer_type_to_concrete_if_closed(&type_expr_to_infer_with_self(&ib.target_type, target_name))
}

/// `ty` with the struct's or enum's own type variables replaced by the
/// corresponding arguments of the impl's target type.
///
/// An argument that *is* one of the impl's own generic parameters becomes that
/// parameter's type variable — structurally a variable, never a named type.
/// That is the whole distinction: a field type written in the struct's scope
/// keeps whatever that scope meant by it, while a position filled from the
/// impl's target takes the impl's meaning, so a parameter correctly shadows a
/// same-named type in exactly the positions where it should and nowhere else.
fn substitute_impl_params(
    ty: &InferType,
    type_param_args: &HashMap<TypeVar, &TypeExpr>,
    params: &[ImplParam],
) -> InferType {
    let go = |t: &InferType| substitute_impl_params(t, type_param_args, params);
    match ty {
        InferType::Var(var) => type_param_args
            .get(var)
            .map_or_else(|| ty.clone(), |arg| type_expr_as_infer(arg, params)),
        InferType::Record(fields) => InferType::Record(
            fields
                .iter()
                .map(|(label, field_ty)| (label.clone(), go(field_ty)))
                .collect(),
        ),
        InferType::RowExtend { fields, tail } => InferType::RowExtend {
            fields: fields
                .iter()
                .map(|(label, field_ty)| (label.clone(), go(field_ty)))
                .collect(),
            tail: Box::new(go(tail)),
        },
        InferType::RowView(item) => InferType::RowView(Box::new(go(item))),
        InferType::Array(item) => InferType::Array(Box::new(go(item))),
        InferType::SizedArray(item, size) => InferType::SizedArray(Box::new(go(item)), *size),
        InferType::Reference(item) => InferType::Reference(Box::new(go(item))),
        InferType::MutReference(item) => InferType::MutReference(Box::new(go(item))),
        InferType::Named(name, args, ..) => InferType::Named(
            name.clone(),
            args.iter().map(go).collect(),
            crate::data::types::NominalId::NONE,
        ),
        InferType::Fun(ps, ret, call_mult, use_mult, call_mutation) => InferType::Fun(
            ps.iter().map(go).collect(),
            Box::new(go(ret)),
            *call_mult,
            *use_mult,
            *call_mutation,
        ),
        InferType::Residual {
            brand,
            args,
            fields,
        } => InferType::Residual {
            brand: brand.clone(),
            args: args.iter().map(go).collect(),
            fields: fields
                .iter()
                .map(|(label, field_ty)| (label.clone(), go(field_ty)))
                .collect(),
        },
        InferType::Dyn {
            aspect,
            type_args,
            aspect_id,
        } => InferType::Dyn {
            aspect_id: *aspect_id,
            aspect: aspect.clone(),
            type_args: type_args.iter().map(go).collect(),
        },
        InferType::Concrete(_) | InferType::Never => ty.clone(),
    }
}

/// An impl target argument as an `InferType`, with any mention of the impl's
/// own generic parameters resolved to their type variables.
fn type_expr_as_infer(ty: &TypeExpr, params: &[ImplParam]) -> InferType {
    if let TypeExpr::Named(name, args, _) = ty
        && args.is_empty()
        && let Some(param) = params.iter().find(|p| &p.name == name)
    {
        return InferType::Var(param.var);
    }
    let go = |t: &TypeExpr| type_expr_as_infer(t, params);
    match ty {
        TypeExpr::RowArg(tail) => tail
            .var
            .as_ref()
            .and_then(|name| params.iter().find(|p| &p.name == name))
            .map_or_else(|| type_expr_to_infer(ty), |param| InferType::Var(param.var)),
        TypeExpr::Named(name, args, _) => InferType::Named(
            name.clone(),
            args.iter().map(go).collect(),
            crate::data::types::NominalId::NONE,
        ),
        TypeExpr::Record(fields) => InferType::Record(
            fields
                .iter()
                .map(|(label, field_ty)| (label.clone(), go(field_ty)))
                .collect(),
        ),
        TypeExpr::Array(inner) => InferType::Array(Box::new(go(inner))),
        TypeExpr::SizedArray(inner, size) => InferType::SizedArray(Box::new(go(inner)), *size),
        TypeExpr::Reference(inner) => InferType::Reference(Box::new(go(inner))),
        TypeExpr::MutReference(inner) => InferType::MutReference(Box::new(go(inner))),
        // Anything without a parameter to resolve keeps the ordinary lowering.
        _ => type_expr_to_infer(ty),
    }
}

/// A substituted type rendered the way it was written, with each parameter's
/// variable shown under its own name.
///
/// The names live here rather than in the type because they are a
/// presentation concern: printing `Inner<?t16>` was the diagnostic half of
/// issue #303, and the fix is to render variables properly, not to make the
/// representation carry a name it should not have.
fn display_type(ty: &InferType, params: &[ImplParam]) -> String {
    match ty {
        InferType::Var(var) => params
            .iter()
            .find(|p| p.var == *var)
            .map_or_else(|| ty.to_string(), |p| p.name.clone()),
        InferType::Named(name, args, ..) if !args.is_empty() => {
            let rendered: Vec<String> = args.iter().map(|a| display_type(a, params)).collect();
            format!("{name}<{}>", rendered.join(", "))
        }
        InferType::Array(item) => format!("[{}]", display_type(item, params)),
        InferType::SizedArray(item, size) => format!("[{}; {size}]", display_type(item, params)),
        InferType::Reference(item) => format!("&{}", display_type(item, params)),
        InferType::MutReference(item) => format!("&var {}", display_type(item, params)),
        _ => ty.to_string(),
    }
}

/// Whether a field or payload type, already substituted by
/// `substitute_impl_params`, is `Copy` under the impl's own bounds.
///
/// Defers entirely to the registry's query rather than walking the type. It
/// used to walk it, in two mutually recursive functions that re-stated the
/// `Copy` rules for tuples, fixed arrays and references — a third copy of
/// rules that already live in the query, and the copy that had drifted: it
/// answered `false` for any named type with an unresolved argument, which is
/// issue #303's wrong rejection.
fn substituted_type_has_aspect(
    ty: &InferType,
    aspect: &str,
    assumptions: &AspectAssumptions,
    registry: &crate::pipeline::type_checking::type_engine::TypeDefinitionRegistry,
    current_module: &[String],
) -> bool {
    registry.infer_type_satisfies_aspect(current_module, ty, aspect, assumptions)
}

fn check_copy_impl_eligibility(
    ib: &ImplBlock,
    target_name: &str,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    let implicit = ctx.registry().implicit_aspect_name().to_string();
    check_fields_have_aspect(ib, target_name, ctx, &implicit)
}

/// Every field (or payload) of `target_name` must have `aspect` under the impl's own bounds
/// (`Copy` for a `Copy` impl; `Clone` for a derived `Clone`, RFC-0207 section 2 rule 3). The
/// error is at the field.
pub(super) fn check_fields_have_aspect(
    ib: &ImplBlock,
    target_name: &str,
    ctx: &mut InferContext,
    aspect: &str,
) -> Result<(), MetelError> {
    let (params, assumptions) = impl_params(ib, ctx);
    let mut type_param_args: HashMap<TypeVar, &TypeExpr> = HashMap::new();
    if let TypeExpr::Named(_, target_args, _) = &ib.target_type {
        let target_id = ctx
            .registry()
            .resolve_type_id(ctx.current_module_path(), target_name);
        if let Some(struct_params) =
            target_id.and_then(|id| ctx.registry().raw_struct_type_params().get(&id))
        {
            for (param, arg) in struct_params.iter().zip(target_args.iter()) {
                type_param_args.insert(*param, arg);
            }
        } else if let Some(enum_info) = ctx
            .registry()
            .enum_info(ctx.current_module_path(), target_name)
        {
            for (param, arg) in enum_info.type_params.iter().zip(target_args.iter()) {
                type_param_args.insert(*param, arg);
            }
        }
    }

    if let Some(fields) = ctx.get_struct_fields(target_name) {
        for field in fields {
            let field_ty = substitute_impl_params(&field.ty, &type_param_args, &params);
            if !substituted_type_has_aspect(
                &field_ty,
                aspect,
                &assumptions,
                ctx.registry(),
                ctx.current_module_path(),
            ) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!(
                        "cannot implement `{aspect}` for `{target_name}`: field `{}` has type `{}` which is not `{aspect}`",
                        field.name,
                        display_type(&field_ty, &params)
                    ),
                    &field.span,
                ));
            }
        }
    } else if let Some(enum_info) = ctx.get_enum(target_name) {
        for variant in &enum_info.variants {
            for field in &variant.fields {
                let field_ty = substitute_impl_params(&field.ty, &type_param_args, &params);
                if !substituted_type_has_aspect(
                    &field_ty,
                    aspect,
                    &assumptions,
                    ctx.registry(),
                    ctx.current_module_path(),
                ) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        format!(
                            "cannot implement `{aspect}` for `{target_name}`: payload `{}` of variant `{}::{}` has type `{}` which is not `{aspect}`",
                            field.name,
                            target_name,
                            variant.name,
                            display_type(&field_ty, &params)
                        ),
                        &field.span,
                    ));
                }
            }
        }
    }

    Ok(())
}

/// T0037 for a block that declares two `fun`s of one name. Functions in a block are hoisted
/// and mutually visible, so the second one cannot shadow the first; free functions are not
/// overloaded either (metel-core#2344). The module level is checked by name resolution.
fn reject_duplicate_block_functions(decls: &[Decl]) -> Result<(), MetelError> {
    let mut seen: HashMap<&str, &crate::data::ast::Span> = HashMap::new();
    for decl in decls {
        if let Decl::Fun(fun) = decl
            && let Some(first) = seen.insert(fun.name.as_str(), &fun.span)
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0037,
                format!(
                    "duplicate declaration of value `{}`: already declared at {}:{}:{}",
                    fun.name, first.filename, first.line, first.col
                ),
                &fun.span,
            ));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_lines)]
pub(super) fn hoist_fun_decls(decls: &[Decl], ctx: &mut InferContext) {
    for decl in decls {
        if let Decl::Fun(fun) = decl {
            // RFC-0195: a hoisted local `fun` is an item, not a local value of the enclosing
            // function, so a nested function may still name it.
            ctx.mark_local_fun_item(&fun.name);
            // Native functions have a concrete annotated signature and no body;
            // bind it eagerly so forward references resolve. Errors here surface
            // again (deterministically) in infer_fun_decl.
            if fun.native.is_some() {
                if let Ok(result) = native_fun_ty(fun, ctx) {
                    let env_fvs = ctx.env_free_vars();
                    ctx.bind_poly(
                        &fun.name,
                        generalize(result.fun_ty, &env_fvs)
                            .with_bounds(&result.bounds)
                            .with_neg_bounds(&result.neg_bounds)
                            .with_record_kinds(&result.record_kinds)
                            .with_assoc_eq_constraints(&result.assoc_eq)
                            .with_open_row_params(&result.open_row_params),
                    );
                }
                continue;
            }
            if fun.generics.is_empty() {
                let fresh = ctx.fresh_var();
                ctx.bind_mono(&fun.name, fresh.clone(), false);
                // Also bind in poly_env so user declarations shadow any imported binding
                // (poly_env lookup takes precedence over mono_env regardless of scope level).
                ctx.bind_poly(&fun.name, TypeScheme::mono(fresh));
            } else {
                let generic_map = fun_generic_map(fun, ctx);
                // RFC-0121 installment 1: provisional forward-reference
                // registration must desugar an open-row-tailed parameter
                // (`{ x: f64, ..R }`) exactly as `infer_fun_decl`'s own real
                // pass does -- see `collect_open_record_param_vars`'s doc
                // comment. A malformed row variable reference surfaces again
                // (deterministically) in `infer_fun_decl`, same as any other
                // signature error during hoisting; this pass just skips
                // registering it on failure rather than erroring here.
                let (
                    open_record_param_vars,
                    open_record_bounds,
                    _open_record_record_kinds,
                    _open_record_projection_tail_constraints,
                ) = collect_open_record_param_vars(fun, ctx).unwrap_or_default();
                let mut type_var_bounds = collect_fun_type_var_bounds(fun, &generic_map);
                type_var_bounds.extend(open_record_bounds);
                let neg_type_var_bounds = collect_negative_fun_type_var_bounds(fun, &generic_map);
                if !type_var_bounds.is_empty() {
                    ctx.register_fun_bounds(fun.name.clone(), type_var_bounds.clone());
                }
                if !neg_type_var_bounds.is_empty() {
                    ctx.register_neg_fun_bounds(fun.name.clone(), neg_type_var_bounds.clone());
                }
                let assoc_eq_by_var = collect_fun_assoc_eq_constraints(fun, &generic_map);
                ctx.register_fun_aspect_arguments(
                    fun.name.clone(),
                    declarations::collect_aspect_type_arguments(
                        fun.generics.iter(),
                        fun.where_clause.iter(),
                        &generic_map,
                    ),
                );
                if !assoc_eq_by_var.is_empty() {
                    ctx.register_fun_assoc_eq_constraints(fun.name.clone(), assoc_eq_by_var);
                }

                let te_to_infer = |te: &TypeExpr, ctx: &mut InferContext| -> InferType {
                    if let TypeExpr::Projection {
                        base, assoc_name, ..
                    } = te
                        && let TypeExpr::Named(ref n, _, _) = **base
                        && let Some(&base_tv) = generic_map.get(n.as_str())
                    {
                        // NOTE: use the locally-computed `type_var_bounds` map, not
                        // `ctx.bounds_for_type_var` -- that reads `current_type_param_bounds`,
                        // which is only populated by `swap_type_param_bounds` during body
                        // inference (`infer_fun_decl`), which hasn't run yet at hoist time.
                        // Using it here always finds no bounds and silently produces a
                        // stale, unresolved `Named("T::Item", [])` that then fails to unify
                        // with the correctly-resolved type computed later.
                        if let Some(bounds) = type_var_bounds.get(&base_tv) {
                            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                                if let Some(decls) = ctx.aspect_assoc_type_decls(aspect)
                                    && decls.iter().any(|d| d.name == *assoc_name)
                                {
                                    return InferType::Var(
                                        ctx.fresh_assoc_projection_var(base_tv, aspect, assoc_name),
                                    );
                                }
                            }
                        }
                        return InferType::Named(
                            format!("{n}::{assoc_name}"),
                            vec![],
                            crate::data::types::NominalId::NONE,
                        );
                    }
                    type_expr_to_infer_with_ctx(te, &generic_map, ctx)
                };

                let param_types: Vec<InferType> = fun
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        if let Some(&tv) = open_record_param_vars.get(&i) {
                            p.type_ann.as_ref().map_or_else(
                                || InferType::Var(tv),
                                |ann| open_record_param_type(ann, tv),
                            )
                        } else if matches!(
                            p.type_ann,
                            Some(TypeExpr::OpenRecord(..) | TypeExpr::OpenRecordProjection { .. })
                        ) || p
                            .type_ann
                            .as_ref()
                            .is_some_and(|ann| open_record_row_tail(ann).is_some())
                        {
                            // `collect_open_record_param_vars` above failed (a
                            // malformed row variable reference) and its error
                            // was swallowed for this provisional pass -- never
                            // fall through to `te_to_infer` on the untouched
                            // `OpenRecord`/`OpenRecordProjection` annotation,
                            // neither of which has a general lowering and
                            // both of which panic. The real error surfaces
                            // (deterministically) when `infer_fun_decl` runs.
                            ctx.fresh_var()
                        } else if let Some(ann) = &p.type_ann {
                            te_to_infer(ann, ctx)
                        } else {
                            ctx.fresh_var()
                        }
                    })
                    .collect();

                let ret_ty = if let Some(ann) = &fun.return_type {
                    if type_expr_contains_impl_aspect(ann) {
                        // RFC-0037: use fresh marker vars for `impl Aspect`
                        // return positions in the provisional (hoist-time)
                        // scheme too, so forward references don't leak the
                        // aspect name as a concrete nominal type into the
                        // pre-registration constraint.
                        let mut rw_counter = 0usize;
                        let mut replacements: Vec<(String, String)> = Vec::new();
                        let rewritten =
                            rewrite_impl_aspect_returns(ann, &mut rw_counter, &mut replacements);
                        let mut extended_map = generic_map.clone();
                        for (placeholder, _) in &replacements {
                            let tv = ctx.fresh_type_var_raw();
                            extended_map.insert(placeholder.clone(), tv);
                        }
                        type_expr_to_infer_with_ctx(&rewritten, &extended_map, ctx)
                    } else {
                        te_to_infer(ann, ctx)
                    }
                } else {
                    ctx.fresh_var()
                };

                let env_fvs = ctx.env_free_vars();
                let provisional_fun_ty = InferType::fun(param_types, ret_ty);
                let mut provisional_scheme = generalize(provisional_fun_ty, &env_fvs);
                // A forward call names a type parameter that carries evidence with explicit type
                // arguments as a later one does, so the provisional scheme quantifies it too, with
                // the bound that makes it evidence (RFC-0282 decision 1, metel-core#2482).
                let evidence_bounds: HashMap<TypeVar, Vec<GenericBound>> = type_var_bounds
                    .iter()
                    .filter(|(var, bounds)| {
                        !env_fvs.contains(var)
                            && fun.generics.iter().any(|generic| {
                                !generic.is_row
                                    && !generic.is_record
                                    && generic_map.get(&generic.name) == Some(*var)
                            })
                            && !free_vars(&provisional_scheme.ty).contains(var)
                            && declarations::bounds_declare_receiverless_function(bounds, ctx)
                    })
                    .map(|(var, bounds)| (*var, bounds.clone()))
                    .collect();
                if !evidence_bounds.is_empty() {
                    let vars: Vec<TypeVar> = evidence_bounds.keys().copied().collect();
                    provisional_scheme = provisional_scheme
                        .with_evidence_vars(&vars)
                        .with_bounds(&evidence_bounds);
                }
                ctx.bind_poly(&fun.name, provisional_scheme);
            }
        }
    }
}

fn fun_generic_map(fun: &FunDecl, ctx: &mut InferContext) -> HashMap<String, TypeVar> {
    fun.generics
        .iter()
        .map(|g| (g.name.clone(), ctx.fresh_type_var_raw()))
        .collect()
}

pub(super) fn collect_fun_type_var_bounds(
    fun: &FunDecl,
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<GenericBound>> {
    collect_fun_type_var_bounds_in_scope(fun, &[], generic_map)
}

pub(super) fn collect_fun_type_var_bounds_in_scope(
    fun: &FunDecl,
    enclosing_generics: &[GenericParam],
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<GenericBound>> {
    let mut map: HashMap<TypeVar, Vec<GenericBound>> = HashMap::new();
    for gp in &fun.generics {
        if let Some(&tv) = generic_map.get(&gp.name) {
            let names: Vec<GenericBound> = gp
                .bounds
                .iter()
                .filter_map(|b| {
                    // Negative bounds (`T: !Drop`) are dropped from this positive
                    // aspect-name list for now — their satisfaction checking is
                    // issue #243's job, not this one's.
                    if b.polarity != crate::data::ast::Polarity::Positive {
                        return None;
                    }
                    GenericBound::from_ast(b)
                })
                .collect();
            if !names.is_empty() {
                map.entry(tv).or_default().extend(names);
            }
        }
    }
    if let Some(wc) = &fun.where_clause {
        let generics = SignatureGenerics::new(fun, enclosing_generics);
        // RFC-0121 §2: `where R = { token: Token, ..Rest }` subsumes the bound
        // `R: { token: Token, .. }` -- the row variable's own type var carries
        // it, so a `Session<..R>` parameter's row is checked at the call site
        // and its fields are reachable through the bound in the body.
        for equation in &wc.row_equations {
            if let Some(&tv) = generic_map.get(equation.var.as_str()) {
                map.entry(tv)
                    .or_default()
                    .push(GenericBound::Row(RowConstraint {
                        fields: equation
                            .fields
                            .iter()
                            .map(|(label, ty)| RowConstraintField {
                                label: label.clone(),
                                ty: Some(ty.clone()),
                            })
                            .collect(),
                        open: true,
                        anonymous: false,
                    }));
            }
        }
        // RFC-0123 / metel-core#1444: `where ..R: A` on a row generic that is the row
        // argument of a nominal type (`Packet<..R>`) constrains every field of that row.
        // The constraint rides on `R`'s own type variable, like the equation above; an
        // open-row parameter's tail (and a decomposition remainder) attaches through
        // `field_wise_bounds` instead and is skipped here.
        for (index, constraint) in wc.field_wise.iter().enumerate() {
            if !field_wise_names_nominal_row_arg(fun, generics, index) {
                continue;
            }
            let Some(&tv) = generic_map.get(constraint.var.as_str()) else {
                continue;
            };
            let aspects: Vec<String> = constraint
                .bounds
                .iter()
                .filter(|b| b.polarity == crate::data::ast::Polarity::Positive)
                .filter_map(|b| b.aspect_name().map(str::to_string))
                .collect();
            map.entry(tv).or_default().push(GenericBound::AllFields {
                aspects,
                except: vec![],
                // RFC-0254: on a type parameter used as a type, its extracted (public) row.
                interface: generic_used_as_type(fun, &constraint.var),
            });
        }
        for constraint in &wc.constraints {
            if let Some(&tv) = generic_map.get(constraint.name.as_str()) {
                let names: Vec<GenericBound> = constraint
                    .bounds
                    .iter()
                    .filter(|b| b.polarity == Polarity::Positive)
                    .filter_map(GenericBound::from_ast)
                    .collect();
                for name in names {
                    let entry = map.entry(tv).or_default();
                    if !entry.iter().any(|existing| matches!((existing, &name), (GenericBound::Aspect(a), GenericBound::Aspect(b)) if a == b)) {
                        entry.push(name);
                    }
                }
            }
        }
    }
    map
}

/// Collect **negative** aspect-name bounds per generic type variable (RFC-0072,
/// issue #243). Mirrors `collect_fun_type_var_bounds` but filters for
/// `Polarity::Negative`.
pub(super) fn collect_negative_fun_type_var_bounds(
    fun: &FunDecl,
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<GenericBound>> {
    let mut map: HashMap<TypeVar, Vec<GenericBound>> = HashMap::new();
    for gp in &fun.generics {
        if let Some(&tv) = generic_map.get(&gp.name) {
            let names: Vec<GenericBound> = gp
                .bounds
                .iter()
                .filter_map(|b| {
                    if b.polarity != crate::data::ast::Polarity::Negative {
                        return None;
                    }
                    GenericBound::from_ast(b)
                })
                .collect();
            if !names.is_empty() {
                map.entry(tv).or_default().extend(names);
            }
        }
    }
    if let Some(wc) = &fun.where_clause {
        for constraint in &wc.constraints {
            if let Some(&tv) = generic_map.get(constraint.name.as_str()) {
                let names: Vec<GenericBound> = constraint
                    .bounds
                    .iter()
                    .filter(|b| b.polarity == Polarity::Negative)
                    .filter_map(GenericBound::from_ast)
                    .collect();
                for name in names {
                    let entry = map.entry(tv).or_default();
                    if !entry.iter().any(|existing| matches!((existing, &name), (GenericBound::Aspect(a), GenericBound::Aspect(b)) if a == b)) {
                        entry.push(name);
                    }
                }
            }
        }
    }
    map
}

pub(super) fn collect_fun_type_var_record_kinds(
    fun: &FunDecl,
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, bool> {
    let mut map: HashMap<TypeVar, bool> = HashMap::new();
    for gp in &fun.generics {
        // A row binder, or a parameter only ever a row, stands for a row; a row bound asks for a
        // record (#2138 lets structs meet it). A whole `T` that is also written `..T` is neither:
        // `..T` extracts whatever `T` is.
        let row_kinded = gp.is_row && (gp.row_binder || !generic_used_as_type(fun, &gp.name))
            || gp.bounds.iter().any(|b| b.row_bound().is_some());
        if (gp.is_record || row_kinded)
            && let Some(&tv) = generic_map.get(&gp.name)
        {
            map.insert(tv, true);
        }
    }
    if let Some(wc) = &fun.where_clause {
        for constraint in &wc.constraints {
            if constraint.is_record
                && let Some(&tv) = generic_map.get(constraint.name.as_str())
            {
                map.insert(tv, true);
            }
        }
    }
    map
}

/// RFC-0121 installment 1: a `fun_decl` parameter typed `{ x: f64, ..R }` is
/// desugared to an anonymous, record-kinded type parameter with a positive
/// open row bound covering the named fields -- reusing RFC-0118/0120's
/// existing structural row-bound checking (`check_fun_call_bounds` /
/// `check_type_satisfies_bounds`, `construction/calls.rs`) entirely
/// unchanged, rather than teaching unification a new row-shaped `InferType`.
/// A named tail must resolve to a row parameter in the signature's generic
/// scope, including the enclosing extend block for a method. The connection
/// between the fresh whole-parameter type and the named tail is retained in
/// the scheme's row remainders.
///
/// Returns, per open-record parameter (keyed by its index into `fun.params`),
/// the fresh `TypeVar` standing in for that parameter's whole type, plus the
/// bound/record-kind entries the caller must merge into the function's own
/// bound tables *before* registering them (`ctx.register_fun_bounds`/
/// `register_fun_record_kinds`), so every call site checks them exactly as
/// it would a declared `<T: { x: f64, .. }>` parameter. Shared between
/// `infer_fun_decl`'s real inference pass and `hoist_fun_decls`'s provisional
/// forward-reference pre-registration, both of which build `param_types` from
/// `fun.params` directly and must agree on this desugaring.
///
/// The fourth element is RFC-0121 installment 2's parallel desugaring for
/// `Handle.{ fd, ..R }` (`TypeExpr::OpenRecordProjection`): also keyed by the
/// fresh per-parameter `TypeVar`, but merged by the caller into
/// `ctx.register_fun_projection_tail_constraints` instead -- deliberately
/// *not* folded into `bounds`/`record_kinds` above, since this mechanism is
/// RFC-0117/0137's existing residual-projection narrowing (already
/// `struct`-compatible) rather than a `record`-kind-eligible row bound; see
/// `check_projection_tail_constraint`.
pub(super) type OpenRecordParamVars = (
    HashMap<usize, TypeVar>,
    HashMap<TypeVar, Vec<GenericBound>>,
    HashMap<TypeVar, bool>,
    HashMap<TypeVar, (String, RowConstraint)>,
);

pub(super) fn collect_open_record_param_vars(
    fun: &FunDecl,
    ctx: &mut InferContext,
) -> Result<OpenRecordParamVars, MetelError> {
    collect_open_record_param_vars_with(fun, &[], || ctx.fresh_type_var_raw())
}

#[derive(Clone, Copy)]
struct SignatureGenerics<'a> {
    local: &'a [GenericParam],
    enclosing: &'a [GenericParam],
}

impl<'a> SignatureGenerics<'a> {
    fn new(fun: &'a FunDecl, enclosing: &'a [GenericParam]) -> Self {
        Self {
            local: &fun.generics,
            enclosing,
        }
    }

    fn get(self, name: &str) -> Option<&'a GenericParam> {
        self.local
            .iter()
            .chain(self.enclosing)
            .find(|g| g.name == name)
    }
}

/// The entries of the row bounds written on the generic parameter a row tail names.
fn declared_row_bound_fields(
    tail: &RowTail,
    generics: SignatureGenerics<'_>,
) -> Vec<RowConstraintField> {
    let Some(name) = &tail.var else {
        return Vec::new();
    };
    generics
        .get(name)
        .into_iter()
        .flat_map(|g| g.bounds.iter())
        .filter(|bound| bound.polarity == crate::data::ast::Polarity::Positive)
        .filter_map(|bound| match &bound.head {
            crate::data::ast::BoundHead::Row(row) => Some(row),
            crate::data::ast::BoundHead::Aspect(_) => None,
        })
        .flat_map(|row| row.fields.iter())
        .map(|field| RowConstraintField {
            label: field.label.clone(),
            ty: field.ty.clone(),
        })
        .collect()
}

fn check_row_var(tail: &RowTail, generics: SignatureGenerics<'_>) -> Result<(), MetelError> {
    let Some(name) = &tail.var else {
        return Ok(());
    };
    match generics.get(name) {
        None => Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!(
                "undefined row variable `{name}` -- declare it as a generic \
                 row parameter (`<..{name}>`)"
            ),
            &tail.span,
        )),
        Some(gp) if !gp.is_row => Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!("`..{name}` takes the row of a record parameter; declare `record {name}`"),
            &tail.span,
        )),
        Some(_) => Ok(()),
    }
}

// RFC-0121 §2's row decomposition (`where R = { extra: i64, ..Rest }`):
// when an open-row-tailed parameter's tail names a row variable that has
// a decomposition equation in scope, the equation's own named fields are
// additional requirements on that variable's row -- fold them into the
// tail's own literal fields before building the row bound. `Rest` (the
// equation's own tail) is validated the same way `R` itself is above,
// but carries no further value, mirroring `R`'s own "validated, no
// value elsewhere" treatment from installment 1.
fn resolve_decomposed_fields(
    tail: &RowTail,
    where_clause: Option<&WhereClause>,
    generics: SignatureGenerics<'_>,
) -> Result<Vec<(String, TypeExpr)>, MetelError> {
    let (Some(name), Some(where_clause)) = (&tail.var, where_clause) else {
        return Ok(vec![]);
    };
    let Some(equation) = where_clause.row_equation_for(name) else {
        return Ok(vec![]);
    };
    check_row_var(&equation.tail, generics)?;
    Ok(equation.fields.clone())
}

/// RFC-0123 `where ..R: Aspect` for an open-row parameter's tail: the aspects
/// every field of the argument must satisfy, outside the labels the parameter
/// already names. `R` itself (the tail) covers the argument's fields minus the
/// pattern's own; the tail of a `where R = { .. , ..Rest }` equation (`Rest`)
/// additionally excludes the decomposed labels. `consumed` records which
/// constraints found a parameter to attach to.
fn field_wise_bounds(
    tail: &RowTail,
    explicit: &[String],
    where_clause: Option<&WhereClause>,
    consumed: &mut Vec<usize>,
) -> Result<Vec<GenericBound>, MetelError> {
    let (Some(name), Some(where_clause)) = (&tail.var, where_clause) else {
        return Ok(vec![]);
    };
    // Every equation on the tail (`where R = .{ .a: T, ..A }, R = .{ .b: U, ..B }`) has its own
    // remainder, which excludes that equation's labels.
    let remainder_of = |var: &str| {
        where_clause
            .row_equations
            .iter()
            .filter(|equation| equation.var == *name)
            .find(|equation| equation.tail.var.as_deref() == Some(var))
    };
    let mut out = vec![];
    for (index, constraint) in where_clause.field_wise.iter().enumerate() {
        let mut except: Vec<String> = explicit.to_vec();
        if let Some(equation) = remainder_of(&constraint.var) {
            except.extend(equation.fields.iter().map(|(label, _)| label.clone()));
        } else if constraint.var != *name {
            continue;
        }
        let mut aspects = vec![];
        for bound in &constraint.bounds {
            match GenericBound::from_ast(bound) {
                Some(GenericBound::Aspect(aspect)) if bound.polarity == Polarity::Positive => {
                    aspects.push(aspect);
                }
                _ => {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!(
                            "`..{}` takes aspect bounds only -- a row bound or a negative \
                             bound does not apply field by field (RFC-0123 §1)",
                            constraint.var
                        ),
                        &constraint.span,
                    ));
                }
            }
        }
        consumed.push(index);
        out.push(GenericBound::AllFields {
            aspects,
            except,
            interface: false,
        });
    }
    Ok(out)
}

/// Whether `fun`'s `where ..R: ..` constraint number `index` names a declared `row`
/// generic that appears as the row argument of a nominal type in a parameter or the
/// return type (`Packet<..R>`), the shape that has a row to walk without being an
/// open-row parameter's tail (metel-core#1444).
fn field_wise_names_nominal_row_arg(
    fun: &FunDecl,
    generics: SignatureGenerics<'_>,
    index: usize,
) -> bool {
    let Some(constraint) = fun
        .where_clause
        .as_ref()
        .and_then(|wc| wc.field_wise.get(index))
    else {
        return false;
    };
    if !generics.get(&constraint.var).is_some_and(|g| g.is_row) {
        return false;
    }
    fun.params
        .iter()
        .filter_map(|param| param.type_ann.as_ref())
        .chain(fun.return_type.as_ref())
        .any(|ty| {
            type_names_row_arg(ty, &constraint.var)
                // RFC-0254: `where ..T: A` on a type parameter used as a type extracts its row.
                || crate::pipeline::parsing::row_binders::mentions_as_type(ty, &constraint.var)
        })
}

/// RFC-0254: whether a type parameter is used as a type in `fun`'s signature, so `..T` extracts
/// the row of whatever it is, rather than making `T` record-kinded.
pub(super) fn generic_used_as_type(fun: &FunDecl, name: &str) -> bool {
    fun.params
        .iter()
        .filter_map(|param| param.type_ann.as_ref())
        .chain(fun.return_type.as_ref())
        .any(|ty| crate::pipeline::parsing::row_binders::mentions_as_type(ty, name))
}

/// Whether `ty` contains `Nominal<.., ..R, ..>` for the row variable `var`.
fn type_names_row_arg(ty: &TypeExpr, var: &str) -> bool {
    match ty {
        TypeExpr::Named(_, args, _) => args.iter().any(|arg| {
            matches!(arg, TypeExpr::RowArg(tail) if tail.var.as_deref() == Some(var))
                || type_names_row_arg(arg, var)
        }),
        // RFC-0180: `Packet<..{ id: i64, ..R }>` -- the literal row's own tail is a row
        // argument of the nominal type just as `..R` is.
        TypeExpr::RowArgLiteral(inner) => {
            matches!(inner.as_ref(), TypeExpr::OpenRecord(_, tail) if tail.var.as_deref() == Some(var))
                || type_names_row_arg(inner, var)
        }
        TypeExpr::OpenRecord(fields, _) => fields.iter().any(|(_, t)| type_names_row_arg(t, var)),
        TypeExpr::Record(fields) => fields.iter().any(|(_, t)| type_names_row_arg(t, var)),
        TypeExpr::Reference(inner) | TypeExpr::MutReference(inner) | TypeExpr::Array(inner) => {
            type_names_row_arg(inner, var)
        }
        _ => false,
    }
}

/// Every `where ..R: ..` must name the row tail of some open-row parameter (or
/// a decomposition's remainder), or a row generic used as a nominal type's row argument.
fn check_field_wise_consumed(
    fun: &FunDecl,
    generics: SignatureGenerics<'_>,
    consumed: &[usize],
) -> Result<(), MetelError> {
    let Some(where_clause) = &fun.where_clause else {
        return Ok(());
    };
    for (index, constraint) in where_clause.field_wise.iter().enumerate() {
        check_row_var(
            &RowTail {
                var: Some(constraint.var.clone()),
                span: constraint.span.clone(),
                bare: false,
            },
            generics,
        )?;
        if !consumed.contains(&index) && !field_wise_names_nominal_row_arg(fun, generics, index) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "`..{}` must name the row tail of an open-row parameter \
                     (`{{ .., ..{}}}`) or the remainder of a `where` decomposition",
                    constraint.var, constraint.var
                ),
                &constraint.span,
            ));
        }
    }
    Ok(())
}

/// `collect_open_record_param_vars` over an arbitrary fresh-`TypeVar` source, so
/// the registry's method-scheme builders (which run before any `InferContext`
/// exists and only hold the `TypeVarGenerator`) desugar open-row parameters
/// identically to the inference pass.
pub(in crate::pipeline::type_checking) fn collect_open_record_param_vars_with(
    fun: &FunDecl,
    enclosing_generics: &[GenericParam],
    mut fresh_type_var: impl FnMut() -> TypeVar,
) -> Result<OpenRecordParamVars, MetelError> {
    let generics = SignatureGenerics::new(fun, enclosing_generics);
    let mut param_vars = HashMap::new();
    let mut bounds = HashMap::new();
    let mut record_kinds = HashMap::new();
    let mut projection_tail_constraints = HashMap::new();
    let mut consumed_field_wise = vec![];
    for (i, param) in fun.params.iter().enumerate() {
        let Some(annotation) = &param.type_ann else {
            continue;
        };
        if let Some((fields, tail)) = open_record_row_tail(annotation) {
            check_row_var(tail, generics)?;
            let decomposed = resolve_decomposed_fields(tail, fun.where_clause.as_ref(), generics)?;
            let tv = fresh_type_var();
            let mut row = RowConstraint {
                fields: fields
                    .iter()
                    .cloned()
                    .chain(decomposed.clone())
                    .map(|(label, ty)| RowConstraintField {
                        label,
                        ty: Some(ty),
                    })
                    .collect(),
                open: true,
                anonymous: true,
            };
            // The tail's own row bound (`record R: { .price: i64, .. }`) names fields the parameter
            // `{ ..R }` has too, so reading or replacing one through the parameter is allowed (RFC-0191).
            for declared in declared_row_bound_fields(tail, generics) {
                if !row.fields.iter().any(|f| f.label == declared.label) {
                    row.fields.push(declared);
                }
            }
            let explicit: Vec<String> = fields.iter().map(|(label, _)| label.clone()).collect();
            let mut param_bounds = vec![GenericBound::Row(row)];
            param_bounds.extend(field_wise_bounds(
                tail,
                &explicit,
                fun.where_clause.as_ref(),
                &mut consumed_field_wise,
            )?);
            bounds.insert(tv, param_bounds);
            record_kinds.insert(tv, true);
            param_vars.insert(i, tv);
        } else if let TypeExpr::OpenRecordProjection {
            path, fields, tail, ..
        } = annotation
        {
            check_row_var(tail, generics)?;
            // A `where R = { label: T, .. }` equation on this tail names fields the
            // residual must also carry, exactly as for a record tail above: fold
            // them in so they are required at the call and count as kept by the
            // width-subtyping check.
            let decomposed = resolve_decomposed_fields(tail, fun.where_clause.as_ref(), generics)?;
            let tv = fresh_type_var();
            let row = RowConstraint {
                fields: fields
                    .iter()
                    .map(|label| RowConstraintField {
                        label: label.clone(),
                        ty: None,
                    })
                    .chain(
                        decomposed
                            .into_iter()
                            .map(|(label, ty)| RowConstraintField {
                                label,
                                ty: Some(ty),
                            }),
                    )
                    .collect(),
                open: true,
                anonymous: false,
            };
            let brand = path.last().cloned().unwrap_or_default();
            let field_wise = field_wise_bounds(
                tail,
                fields,
                fun.where_clause.as_ref(),
                &mut consumed_field_wise,
            )?;
            if !field_wise.is_empty() {
                bounds.insert(tv, field_wise);
            }
            projection_tail_constraints.insert(tv, (brand, row));
            param_vars.insert(i, tv);
        }
    }
    check_field_wise_consumed(fun, generics, &consumed_field_wise)?;
    Ok((
        param_vars,
        bounds,
        record_kinds,
        projection_tail_constraints,
    ))
}

/// Return the structural open-row annotation beneath any shared or mutable
/// reference wrappers. The fresh parameter variable represents the referred-to
/// record; callers preserve the wrapper in the function's actual parameter type.
pub(super) fn open_record_row_tail(
    annotation: &TypeExpr,
) -> Option<(&[(String, TypeExpr)], &RowTail)> {
    match annotation {
        TypeExpr::OpenRecord(fields, tail) => Some((fields, tail)),
        TypeExpr::Reference(inner) | TypeExpr::MutReference(inner) => open_record_row_tail(inner),
        _ => None,
    }
}

/// A named tail binds the same row whether the parameter owns or borrows it.
pub(super) fn open_record_param_remainders<'a>(
    fun: &'a FunDecl,
    param_vars: &'a HashMap<usize, TypeVar>,
    generic_map: &'a HashMap<String, TypeVar>,
) -> impl Iterator<Item = (TypeVar, (TypeVar, Vec<String>))> + 'a {
    param_vars.iter().filter_map(|(&index, &source)| {
        let (fields, tail) = open_record_row_tail(fun.params[index].type_ann.as_ref()?)?;
        let &remainder = generic_map.get(tail.var.as_ref()?)?;
        Some((
            remainder,
            (
                source,
                fields.iter().map(|(label, _)| label.clone()).collect(),
            ),
        ))
    })
}

/// Only an owned parameter with explicit labels can forget fields at the call boundary.
pub(super) fn open_record_param_narrows(ann: Option<&TypeExpr>) -> bool {
    match ann {
        Some(TypeExpr::OpenRecord(fields, _)) => !fields.is_empty(),
        Some(TypeExpr::OpenRecordProjection { fields, .. }) => !fields.is_empty(),
        _ => false,
    }
}

/// Replace an open-row annotation by its fresh row-bounded parameter variable,
/// retaining reference wrappers around the underlying record.
pub(super) fn open_record_param_type(annotation: &TypeExpr, var: TypeVar) -> InferType {
    match annotation {
        TypeExpr::OpenRecord(..) | TypeExpr::OpenRecordProjection { .. } => InferType::Var(var),
        TypeExpr::Reference(inner) => {
            InferType::Reference(Box::new(open_record_param_type(inner, var)))
        }
        TypeExpr::MutReference(inner) => {
            InferType::MutReference(Box::new(open_record_param_type(inner, var)))
        }
        _ => unreachable!("only an open-row annotation has a desugared parameter variable"),
    }
}

/// Collect equality constraints (`Aspect<AssocType = ConcreteType>`, RFC-0082 §4)
/// per generic type variable. Mirrors `collect_fun_type_var_bounds`'s shape, but
/// reads `Bound.assoc_bindings` instead of just the bound's aspect name. Each
/// entry is `(aspect_name, assoc_name, expected_infer_type)` — `expected_infer_type`
/// is converted via `type_expr_to_infer_with_generics` so a sibling type param
/// (the `U` in `Deref<Target = U>`, RFC-0082 §3a's escape hatch) stays a `TypeVar`
/// rather than becoming a dangling `Named("U", [])`.
pub(super) fn collect_fun_assoc_eq_constraints(
    fun: &FunDecl,
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<(String, String, InferType)>> {
    collect_assoc_eq_constraints(&fun.generics, fun.where_clause.as_ref(), generic_map)
}

/// The associated-type equalities (`F: Step<Out = i64>`) that a declaration's generics and `where` clause
/// write, by the constrained parameter: a function's, or an impl's (metel-core#2288).
pub(super) fn collect_assoc_eq_constraints(
    generics: &[crate::data::ast::GenericParam],
    where_clause: Option<&crate::data::ast::WhereClause>,
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<(String, String, InferType)>> {
    let mut map: HashMap<TypeVar, Vec<(String, String, InferType)>> = HashMap::new();
    let mut collect_from_bounds = |tv: TypeVar, bounds: &[Bound]| {
        for b in bounds {
            if b.polarity != Polarity::Positive || b.assoc_bindings.is_empty() {
                continue;
            }
            let Some(aspect_name) = b.aspect_name() else {
                continue;
            };
            for (assoc_name, assoc_ty) in &b.assoc_bindings {
                let expected = type_expr_to_infer_with_generics(assoc_ty, generic_map);
                map.entry(tv).or_default().push((
                    aspect_name.to_string(),
                    assoc_name.clone(),
                    expected,
                ));
            }
        }
    };
    for gp in generics {
        if let Some(&tv) = generic_map.get(&gp.name) {
            collect_from_bounds(tv, &gp.bounds);
        }
    }
    if let Some(wc) = where_clause {
        for constraint in &wc.constraints {
            if let Some(&tv) = generic_map.get(constraint.name.as_str()) {
                collect_from_bounds(tv, &constraint.bounds);
            }
        }
    }
    map
}

/// RFC-0173 D1: the tail of a row equation is derived from the source row and
/// therefore lacks every label the equation removes.
pub(super) fn collect_fun_row_exclusions(
    fun: &FunDecl,
    generic_map: &HashMap<String, TypeVar>,
) -> HashMap<TypeVar, Vec<String>> {
    let mut exclusions: HashMap<TypeVar, Vec<String>> = HashMap::new();
    for param in &fun.generics {
        let Some(&tv) = generic_map.get(&param.name) else {
            continue;
        };
        for row in param
            .bounds
            .iter()
            .filter(|bound| bound.polarity == Polarity::Negative)
            .filter_map(Bound::row_bound)
        {
            exclusions.entry(tv).or_default().extend(
                row.fields
                    .iter()
                    .filter(|field| field.ty.is_none())
                    .map(|field| field.label.clone()),
            );
        }
    }
    if let Some(where_clause) = &fun.where_clause {
        for constraint in &where_clause.constraints {
            let Some(&tv) = generic_map.get(&constraint.name) else {
                continue;
            };
            for row in constraint
                .bounds
                .iter()
                .filter(|bound| bound.polarity == Polarity::Negative)
                .filter_map(Bound::row_bound)
            {
                exclusions.entry(tv).or_default().extend(
                    row.fields
                        .iter()
                        .filter(|field| field.ty.is_none())
                        .map(|field| field.label.clone()),
                );
            }
        }
    }
    for (tv, labels) in fun
        .where_clause
        .iter()
        .flat_map(|wc| wc.row_equations.iter())
        .filter_map(|equation| {
            let tail = equation.tail.var.as_ref()?;
            let &tv = generic_map.get(tail)?;
            Some((
                tv,
                equation
                    .fields
                    .iter()
                    .map(|(label, _)| label.clone())
                    .collect::<Vec<_>>(),
            ))
        })
    {
        exclusions.entry(tv).or_default().extend(labels);
    }
    exclusions
}

pub(super) fn infer_program(
    program: &Program,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<(), MetelError> {
    for decl in &program.decls {
        infer_decl(decl, ctx, fun_generalizations)?;
    }
    Ok(())
}

/// One aspect a bound proves, at the arguments it proves it.
pub(in crate::pipeline::type_checking) struct ProvenAspect {
    /// The module whose scope `name` is spelled in.
    pub module: Vec<String>,
    pub name: String,
    pub arguments: Vec<InferType>,
}

/// The bound `name<arguments>` and every super-aspect it proves. An entry that names arguments writes
/// them over its declaring aspect's parameters (`requires CallOnce<Args, Ret>`, RFC-0161), so they are
/// known only where that aspect's are (metel-core#2136). `Self` in them is `self_ty`.
pub(in crate::pipeline::type_checking) fn proven_aspects(
    registry: &super::type_engine::TypeDefinitionRegistry,
    module: &[String],
    name: &str,
    arguments: Vec<InferType>,
    self_ty: &InferType,
) -> Vec<ProvenAspect> {
    let mut proven = vec![ProvenAspect {
        module: module.to_vec(),
        name: name.to_string(),
        arguments,
    }];
    let mut next = 0;
    while next < proven.len() {
        let aspect = &proven[next];
        next += 1;
        let Some(entry) = registry.aspect_entry_in(&aspect.module, &aspect.name) else {
            continue;
        };
        let declaring = entry.declaring_module.clone();
        let mut found: Vec<(String, Vec<InferType>)> = entry
            .supers
            .iter()
            .filter(|sup| !entry.super_arguments.iter().any(|(named, _)| named == *sup))
            .map(|sup| (sup.clone(), Vec::new()))
            .collect();
        if !entry.super_arguments.is_empty() {
            let env = SignatureEnv {
                generic_vars: HashMap::new(),
                alias_types: entry
                    .generics
                    .iter()
                    .cloned()
                    .zip(aspect.arguments.iter().cloned())
                    .collect(),
                self_ty: self_ty.clone(),
            };
            // Without the declaring aspect's arguments the entry's cannot be written out.
            let known = aspect.arguments.len() == entry.generics.len();
            found.extend(entry.super_arguments.iter().map(|(sup, written)| {
                let arguments = written
                    .iter()
                    .filter(|_| known)
                    .map(|argument| {
                        let mut ty = signature_type_expr_to_infer(argument, &env);
                        super::registry::resolve_declaring_nominals(&mut ty, registry, &declaring);
                        ty
                    })
                    .collect();
                (sup.clone(), arguments)
            }));
        }
        for (name, arguments) in found {
            if !proven
                .iter()
                .any(|seen| seen.name == name && seen.arguments == arguments)
            {
                proven.push(ProvenAspect {
                    module: declaring.clone(),
                    name,
                    arguments,
                });
            }
        }
    }
    proven
}

/// The argument list at which a parameter's bounds, super-aspects included, prove `aspect`: empty when
/// they name none, `None` when they prove it at more than one.
fn bound_aspect_arguments(
    ctx: &InferContext,
    parameter: TypeVar,
    aspect: &str,
) -> Option<Vec<InferType>> {
    let mut found: Vec<Vec<InferType>> = Vec::new();
    let bounds = ctx.bounds_for_type_var(parameter).unwrap_or_default();
    for bound in bounds.iter().filter_map(GenericBound::aspect_name) {
        let mut written = ctx.aspect_type_arguments_for(parameter, bound);
        if written.is_empty() {
            written.push(Vec::new());
        }
        for arguments in written {
            for proven in proven_aspects(
                ctx.registry(),
                ctx.current_module_path(),
                bound,
                arguments,
                &InferType::Var(parameter),
            ) {
                if proven.name == aspect
                    && !proven.arguments.is_empty()
                    && !found.contains(&proven.arguments)
                {
                    found.push(proven.arguments);
                }
            }
        }
    }
    (found.len() < 2).then(|| found.pop().unwrap_or_default())
}

/// The shared reference that sibling values (branches, arms, elements) join at, when they are references
/// of both kinds.
fn join_siblings(
    ctx: &mut InferContext,
    types: &[InferType],
) -> Result<Option<InferType>, MetelError> {
    if types.len() < 2 {
        return Ok(None);
    }
    let solved = ctx.solve()?;
    let known: Vec<_> = types.iter().map(|ty| solved.apply(ty)).collect();
    Ok(super::type_engine::shared_reference_join(&known))
}

struct SignatureEnv {
    generic_vars: HashMap<String, TypeVar>,
    alias_types: HashMap<String, InferType>,
    self_ty: InferType,
}

fn signature_type_expr_to_infer(te: &TypeExpr, env: &SignatureEnv) -> InferType {
    let go = |ty: &TypeExpr| signature_type_expr_to_infer(ty, env);
    match te {
        TypeExpr::Named(name, args, _) if args.is_empty() => {
            if let Some(&var) = env.generic_vars.get(name) {
                InferType::Var(var)
            } else if let Some(ty) = env.alias_types.get(name) {
                ty.clone()
            } else if name == "Self" {
                env.self_ty.clone()
            } else if let Some(prim) = primitive_type_from_name(name) {
                InferType::Concrete(prim)
            } else {
                InferType::Named(name.clone(), vec![], crate::data::types::NominalId::NONE)
            }
        }
        TypeExpr::Named(name, args, _) => InferType::Named(
            name.clone(),
            args.iter().map(go).collect(),
            crate::data::types::NominalId::NONE,
        ),
        TypeExpr::Record(fields) => InferType::Record(
            fields
                .iter()
                .map(|(label, ty)| (label.clone(), go(ty)))
                .collect(),
        ),
        TypeExpr::Array(inner) => InferType::Array(Box::new(go(inner))),
        TypeExpr::SizedArray(inner, size) => InferType::SizedArray(Box::new(go(inner)), *size),
        TypeExpr::Reference(inner) => InferType::Reference(Box::new(go(inner))),
        TypeExpr::MutReference(inner) => InferType::MutReference(Box::new(go(inner))),
        TypeExpr::Fun {
            params,
            return_type: ret,
            call_multiplicity,
            call_mutation,
            use_multiplicity,
        } => InferType::Fun(
            params.iter().map(go).collect(),
            Box::new(ret.as_deref().map_or_else(InferType::unit, go)),
            *call_multiplicity,
            *use_multiplicity,
            *call_mutation,
        ),
        TypeExpr::ImplAspect { bound, .. } => go(bound),
        TypeExpr::RowArgLiteral(inner) => go(inner),
        TypeExpr::Projection {
            base, assoc_name, ..
        } => {
            if let TypeExpr::Named(base_name, args, _) = base.as_ref()
                && base_name == "Self"
                && args.is_empty()
                && let Some(ty) = env.alias_types.get(assoc_name)
            {
                return ty.clone();
            }
            let base_ty = go(base);
            InferType::Named(
                format!("{base_ty:?}::{assoc_name}"),
                vec![],
                crate::data::types::NominalId::NONE,
            )
        }
        TypeExpr::RecordProjection { path, fields, .. } => InferType::Named(
            format!("{}.{{ {} }}", path.join("::"), fields.join(", ")),
            vec![],
            crate::data::types::NominalId::NONE,
        ),
        TypeExpr::DynAspect { bound, .. } => {
            let TypeExpr::Named(aspect, args, _) = bound.as_ref() else {
                unreachable!("dyn_type grammar only ever produces a named_type bound")
            };
            InferType::Dyn {
                aspect: aspect.clone(),
                aspect_id: None,
                type_args: args.iter().map(go).collect(),
            }
        }
        // RFC-0121: grammar-legal on a method's parameter too (`fun_decl_param`,
        // via `extend_impl_braced`'s reuse of `fun_decl`), but `parse_fun_decl`
        // itself rejects it there at parse time (LIMIT-TYPES-001) -- a method's
        // `FunDecl.params` this function processes can therefore never actually
        // contain one.
        // RFC-0121 item 6: an instance method may carry a record-tail
        // parameter. This function only compares an impl method's signature
        // against an *aspect's* declaration, which can never declare one
        // (`aspect_method`'s own `param`/`type_expr` has no open-row
        // production) -- a placeholder that equals no declared type, so the
        // comparison reports a signature mismatch.
        TypeExpr::OpenRecord(..) => InferType::Named(
            "<open-row>".to_string(),
            vec![],
            crate::data::types::NominalId::NONE,
        ),
        // RFC-0121 installment 2: same restriction as `OpenRecord` above.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!("parse_fun_decl rejects OpenRecordProjection on a method's parameter")
        }
        // RFC-0121 item 2 (metel-core#1310), representation-only slice:
        // `Session<..R>` -- unlike `OpenRecord`/`OpenRecordProjection`, this
        // *can* appear in a method's own parameter type (ordinary `param`,
        // not `fun_decl_param`), parsed before `projections::check` gets a
        // chance to reject it -- a safe placeholder, not a panic.
        TypeExpr::RowArg(tail) => tail
            .var
            .as_deref()
            .and_then(|v| env.generic_vars.get(v))
            .map_or_else(
                || {
                    InferType::Named(
                        super::conversions::ANONYMOUS_ROW_PLACEHOLDER.to_string(),
                        vec![],
                        crate::data::types::NominalId::NONE,
                    )
                },
                |&tv| InferType::Var(tv),
            ),
    }
}

fn signature_param_type(param: &Param, env: &SignatureEnv) -> InferType {
    if param.name == "self" {
        env.self_ty.clone()
    } else {
        param
            .type_ann
            .as_ref()
            .map_or_else(InferType::unit, |ty| signature_type_expr_to_infer(ty, env))
    }
}

fn impl_signature_self_type(ib: &ImplBlock, params: &[ImplParam], target_name: &str) -> InferType {
    if matches!(&ib.target_type, TypeExpr::Named(name, args, _) if args.is_empty() && name == target_name)
        && let Some(prim) = primitive_type_from_name(target_name)
    {
        return InferType::Concrete(prim);
    }
    type_expr_as_infer(&ib.target_type, params)
}

fn next_signature_type_var(next_id: &mut u32) -> TypeVar {
    let var = TypeVar(*next_id);
    *next_id += 1;
    var
}

fn impl_signature_params(ib: &ImplBlock, next_type_var_id: &mut u32) -> Vec<ImplParam> {
    ib.generics
        .iter()
        .map(|param| ImplParam {
            var: next_signature_type_var(next_type_var_id),
            name: param.name.clone(),
        })
        .collect()
}

/// What an `extend` header may give each parameter of its aspect: a row parameter takes a record,
/// and only a row parameter takes a row binder's bare name.
fn check_aspect_row_arguments(
    ib: &ImplBlock,
    aspect_name: &str,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    let Some(parameters) = ctx
        .registry()
        .aspect_row_parameters_in(ctx.current_module_path(), aspect_name)
    else {
        return Ok(());
    };
    let mut next_type_var_id = 0;
    let impl_params = impl_signature_params(ib, &mut next_type_var_id);
    let env = SignatureEnv {
        generic_vars: impl_params
            .iter()
            .map(|param| (param.name.clone(), param.var))
            .collect(),
        alias_types: HashMap::new(),
        self_ty: InferType::Concrete(Type::unit()),
    };
    for (position, ((parameter, is_row), argument)) in
        parameters.iter().zip(&ib.aspect_type_args).enumerate()
    {
        let message = if *is_row {
            if is_record_argument(ib, argument, &env) {
                continue;
            }
            format!(
                "`{aspect_name}`'s parameter `{parameter}` is a row; its argument must be a record, such as `.{{ .0: i64 }}`, or a row binder"
            )
        } else if ib.bare_row_args.contains(&position) {
            format!(
                "a row binder cannot stand for `{aspect_name}`'s type parameter `{parameter}`; write the record of its row, `.{{ .. }}`"
            )
        } else {
            continue;
        };
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            message,
            &ib.span,
        ));
    }
    Ok(())
}

/// Whether an aspect argument denotes a record: one written as such, a record-bounded or row
/// parameter of the block, or a name for a record, tuple or `()`.
fn is_record_argument(ib: &ImplBlock, argument: &TypeExpr, env: &SignatureEnv) -> bool {
    match argument {
        TypeExpr::Record(_)
        | TypeExpr::OpenRecord(..)
        | TypeExpr::RecordProjection { .. }
        | TypeExpr::OpenRecordProjection { .. } => true,
        TypeExpr::Named(name, args, _)
            if args.is_empty()
                && ib
                    .generics
                    .iter()
                    .any(|g| g.name == *name && (g.is_record || g.is_row)) =>
        {
            true
        }
        _ => match signature_type_expr_to_infer(argument, env) {
            InferType::Record(_) | InferType::RowExtend { .. } | InferType::Residual { .. } => true,
            InferType::Concrete(ty) => {
                ty == Type::unit() || matches!(ty, Type::Record(_) | Type::Residual { .. })
            }
            _ => false,
        },
    }
}

fn aspect_impl_method_signature_matches(
    method: &FunDecl,
    declared: &AspectMethod,
    ib: &ImplBlock,
    aspect_name: &str,
    target_name: &str,
    ctx: &InferContext,
) -> bool {
    if method.generics.len() != declared.generics.len()
        || method.params.len() != declared.params.len()
    {
        return false;
    }

    let Some(aspect_generics) = ctx.aspect_generics(aspect_name).cloned() else {
        return false;
    };
    if aspect_generics.len() != ib.aspect_type_args.len() {
        return false;
    }

    let mut next_type_var_id = 0;
    let impl_params = impl_signature_params(ib, &mut next_type_var_id);
    let self_ty = impl_signature_self_type(ib, &impl_params, target_name);
    let impl_generic_vars: HashMap<String, TypeVar> = impl_params
        .iter()
        .map(|param| (param.name.clone(), param.var))
        .collect();
    let method_generic_pairs: Vec<(&str, &str, TypeVar)> = method
        .generics
        .iter()
        .zip(&declared.generics)
        .map(|(actual, expected)| {
            (
                actual.name.as_str(),
                expected.name.as_str(),
                next_signature_type_var(&mut next_type_var_id),
            )
        })
        .collect();
    let actual_generic_vars: HashMap<String, TypeVar> = impl_generic_vars
        .iter()
        .map(|(name, var)| (name.clone(), *var))
        .chain(
            method_generic_pairs
                .iter()
                .map(|(actual_name, _, var)| ((*actual_name).to_string(), *var)),
        )
        .collect();
    // Resolving `aspect_type_args`/`assoc_type_defs`' own type exprs (the values on
    // the right of `type Item = i64;`) never itself needs an alias-type lookup, so
    // this pass can run with an empty map.
    let alias_resolve_env = SignatureEnv {
        generic_vars: impl_generic_vars,
        alias_types: HashMap::new(),
        self_ty: self_ty.clone(),
    };
    let mut alias_types: HashMap<String, InferType> = aspect_generics
        .iter()
        .zip(&ib.aspect_type_args)
        .map(|(name, arg)| {
            (
                name.clone(),
                signature_type_expr_to_infer(arg, &alias_resolve_env),
            )
        })
        .collect();
    for assoc_type in &ib.assoc_type_defs {
        alias_types.insert(
            assoc_type.name.clone(),
            signature_type_expr_to_infer(&assoc_type.ty, &alias_resolve_env),
        );
    }
    // #740 part A: the *actual* (impl) method's own signature can spell its
    // associated type as `Self::Item` just as legitimately as the aspect's declared
    // signature can spell it as bare `Item` (§1.2 sugar) -- both need the same
    // `alias_types` to resolve, or `fun get(&self) -> Self::Item { ... }` gets
    // compared against `fun get(&self) -> Item;` using two different resolutions of
    // the same associated type and fails this check as a false mismatch.
    let mut actual_env = alias_resolve_env;
    actual_env.alias_types.clone_from(&alias_types);
    actual_env.generic_vars = actual_generic_vars;
    let declared_generic_vars: HashMap<String, TypeVar> = declared
        .generics
        .iter()
        .zip(&method_generic_pairs)
        .map(|(param, (_, _, var))| (param.name.clone(), *var))
        .collect();
    let expected_env = SignatureEnv {
        generic_vars: declared_generic_vars,
        alias_types,
        self_ty,
    };

    // RFC-0129 legality-13: the impl method's generic constraints must be
    // structurally equal to the aspect method's after normalization.
    if !generic_constraints_match(method, declared, &actual_env, &expected_env) {
        return false;
    }

    method
        .params
        .iter()
        .zip(&declared.params)
        .all(|(actual, expected)| {
            actual.receiver.as_ref().map(std::mem::discriminant)
                == expected.receiver.as_ref().map(std::mem::discriminant)
                && signature_param_type(actual, &actual_env)
                    == signature_param_type(expected, &expected_env)
        })
        && method
            .return_type
            .as_ref()
            .map_or_else(InferType::unit, |ty| {
                signature_type_expr_to_infer(ty, &actual_env)
            })
            == declared
                .return_type
                .as_ref()
                .map_or_else(InferType::unit, |ty| {
                    signature_type_expr_to_infer(ty, &expected_env)
                })
}

/// RFC-0129 legality-13: whether the impl method's generic constraints are
/// structurally equal to the aspect method's after normalization. An aspect-method
/// declaration carries every constraint inline on `declared.generics` -- it has no
/// `where` clause (metel-core#896) -- while the impl method may split its own
/// between the generic binder and a `where` clause, so fold the two together
/// first. `actual_env`/`expected_env` map a generic parameter to a shared
/// per-position type variable, so parameter names compare alpha-equivalently and
/// `Self` / aspect arguments / associated types resolve to the same identity on
/// both sides. Bound order and duplicates do not matter; neither weakening nor
/// strengthening a constraint conforms.
fn generic_constraints_match(
    method: &FunDecl,
    declared: &AspectMethod,
    actual_env: &SignatureEnv,
    expected_env: &SignatureEnv,
) -> bool {
    method
        .generics
        .iter()
        .zip(&declared.generics)
        .all(|(actual_gp, declared_gp)| {
            let actual_where = method
                .where_clause
                .as_ref()
                .and_then(|wc| wc.constraint_for(&actual_gp.name));
            let actual_is_record =
                actual_gp.is_record || actual_where.is_some_and(|constraint| constraint.is_record);
            if actual_is_record != declared_gp.is_record {
                return false;
            }
            let mut actual_bounds: Vec<String> = actual_gp
                .bounds
                .iter()
                .chain(actual_where.into_iter().flat_map(|c| c.bounds.iter()))
                .map(|bound| canonical_generic_bound(bound, actual_env))
                .collect();
            let mut declared_bounds: Vec<String> = declared_gp
                .bounds
                .iter()
                .map(|bound| canonical_generic_bound(bound, expected_env))
                .collect();
            for bounds in [&mut actual_bounds, &mut declared_bounds] {
                bounds.sort();
                bounds.dedup();
            }
            actual_bounds == declared_bounds
        })
}

/// A source-spelling-independent key for one generic-parameter [`Bound`], used by
/// [`generic_constraints_match`] to compare an impl method's generic constraints
/// against the aspect method's (RFC-0129 legality-13). Constituent type
/// expressions are resolved through `env` so `Self`, aspect arguments, associated
/// types, and generic parameters compare by identity rather than spelling; row
/// fields and associated-type bindings are sorted so field/binding order does not
/// matter.
fn canonical_generic_bound(bound: &Bound, env: &SignatureEnv) -> String {
    let polarity = match bound.polarity {
        Polarity::Positive => "",
        Polarity::Negative => "!",
    };
    let head = match &bound.head {
        BoundHead::Aspect(te) => format!("{:?}", signature_type_expr_to_infer(te, env)),
        BoundHead::Row(row) => {
            let mut fields: Vec<String> = row
                .fields
                .iter()
                .map(|field| {
                    let ty = field.ty.as_ref().map_or_else(
                        || "_".to_string(),
                        |t| format!("{:?}", signature_type_expr_to_infer(t, env)),
                    );
                    format!("{}:{ty}", field.label)
                })
                .collect();
            fields.sort();
            format!("row(open={},{})", row.open, fields.join(","))
        }
    };
    let mut assoc: Vec<String> = bound
        .assoc_bindings
        .iter()
        .map(|(label, te)| format!("{label}={:?}", signature_type_expr_to_infer(te, env)))
        .collect();
    assoc.sort();
    format!("{polarity}{head}[{}]", assoc.join(","))
}

mod declarations;
mod structural_binders;
mod structural_definitions;
pub(super) use declarations::collect_aspect_type_arguments;
use declarations::{infer_decl, rewrite_impl_aspect_returns, type_expr_contains_impl_aspect};

mod narrowing;

/// A block-local type may not take the name of an intrinsic type either (T0038, metel-core#1582).
fn reject_reserved_type_name(name: &str, span: &Span) -> Result<(), MetelError> {
    if crate::stdlib::is_intrinsic_type_name(name) {
        return Err(
            crate::pipeline::name_resolution::name_resolver::reserved_type_name_error(name, span),
        );
    }
    Ok(())
}

fn infer_block(
    block: &Block,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    ctx.push_scope();
    ctx.push_struct_scope();
    // Hoist struct/enum declarations defined in this block before inferring any stmt,
    // so they can be referenced anywhere within the block regardless of order.
    for decl in &block.stmts {
        match decl {
            Decl::Struct(sd) => {
                reject_reserved_type_name(&sd.name, &sd.span)?;
                ctx.register_local_struct(sd);
            }
            Decl::Enum(ed) => {
                reject_reserved_type_name(&ed.name, &ed.span)?;
                ctx.register_local_enum(ed);
            }
            _ => {}
        }
    }
    // An impl written in this block for one of its own types (metel-core#1908, #1970).
    for decl in &block.stmts {
        if let Decl::Impl(ib) = decl {
            ctx.register_local_aspect_impl(ib);
        }
    }
    reject_duplicate_block_functions(&block.stmts)?;
    hoist_fun_decls(&block.stmts, ctx);
    let mut last_stmt_ty = InferType::unit();
    for stmt in &block.stmts {
        last_stmt_ty = infer_decl(stmt, ctx, fun_generalizations)?;
    }
    let ty = match &block.tail {
        Some(tail) => infer_expr(tail, ctx, fun_generalizations)?,
        None => last_stmt_ty,
    };
    ctx.pop_struct_scope();
    ctx.pop_scope();
    Ok(ty)
}

pub(in crate::pipeline::type_checking) mod expressions;
use expressions::{infer_expr, infer_stmt};

mod patterns;
use patterns::{
    builtin_pattern_method_type, chain_provides_mut_access, infer_match, is_shared_reference_chain,
    named_type_name, peel_all_references, record_projection_base_expr, resolve_row_bound_field,
};
pub(super) use patterns::{primitive_type_from_name, primitive_type_name};

fn infer_literal(lit: &Literal, ctx: &mut InferContext) -> InferType {
    use crate::data::ast::{FloatKind, IntKind};
    match lit {
        Literal::Int(_) => ctx.fresh_integer_literal_var(),
        Literal::Float(_) => ctx.fresh_float_literal_var(),
        Literal::SizedInt { kind, .. } => InferType::Concrete(match kind {
            IntKind::I8 => Type::I8,
            IntKind::I16 => Type::I16,
            IntKind::I32 => Type::I32,
            IntKind::I64 => Type::I64,
            IntKind::U8 => Type::U8,
            IntKind::U16 => Type::U16,
            IntKind::U32 => Type::U32,
            IntKind::U64 => Type::U64,
        }),
        Literal::SizedFloat { kind, .. } => InferType::Concrete(match kind {
            FloatKind::F32 => Type::F32,
            FloatKind::F64 => Type::F64,
        }),
        Literal::Char(_) => InferType::Concrete(Type::Char),
        Literal::Boolean(_) => InferType::bool(),
        Literal::Str(_) => InferType::str(),
        Literal::Unit => InferType::unit(),
    }
}

/// RFC-0173 D5: no aspect grants an arithmetic or ordering operator yet, so such an
/// operator on a bare declared parameter is rejected (GAP-TYPES-005).
fn reject_operator_on_declared_parameter(
    op: &BinOp,
    operands: [&InferType; 2],
    span: &Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    if !matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
    ) {
        return Ok(());
    }
    for operand in operands {
        if let InferType::Var(tv) = operand
            && let Some(param) = ctx.declared_type_param_name(*tv)
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0005,
                format!(
                    "operator `{}` on type parameter `{param}`: no declared bound grants it \
                     (no aspect grants an operator yet)",
                    op.symbol()
                ),
                span,
            ));
        }
    }
    Ok(())
}

fn infer_binop(
    lhs: &Expr,
    op: &BinOp,
    rhs: &Expr,
    span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let lhs_ty = infer_expr(lhs, ctx, fun_generalizations)?;
    let rhs_ty = infer_expr(rhs, ctx, fun_generalizations)?;
    reject_operator_on_declared_parameter(op, [&lhs_ty, &rhs_ty], span, ctx)?;
    match op {
        BinOp::Add => {
            let subst = ctx.solve()?;
            let lhs_resolved = subst.apply(&lhs_ty);
            let rhs_resolved = subst.apply(&rhs_ty);
            if matches!(lhs_resolved, InferType::Concrete(Type::Str))
                || matches!(rhs_resolved, InferType::Concrete(Type::Str))
            {
                match (&lhs_resolved, &rhs_resolved) {
                    (InferType::Concrete(Type::Str), InferType::Concrete(Type::Str)) => {
                        return Ok(InferType::str());
                    }
                    (InferType::Concrete(Type::Str), InferType::Var(v))
                    | (InferType::Var(v), InferType::Concrete(Type::Str)) => {
                        // Numeric literal TypeVars cannot be String — reject with
                        // T0005. Walk through `default_literal_vars` rather than a
                        // bare `is_integer_literal_var`/`is_float_literal_var`
                        // check (same fix as #236's method-dispatch case, above):
                        // `v` may not be the literal's own TypeVar but one merely
                        // unified with it, e.g. a generic struct field recovered
                        // from an int literal — a direct containment check misses
                        // that and would fall through to a confusing `cannot
                        // unify` (T0001) instead of this dedicated T0005 message.
                        let defaulted = ctx.default_literal_vars(&subst);
                        let resolved_numeric = defaulted.apply(&InferType::Var(*v));
                        if matches!(resolved_numeric, InferType::Concrete(Type::I64 | Type::F64)) {
                            // Report the concrete type this var just defaulted to,
                            // not its raw `?tN` name — we've already proven it's
                            // i64/f64, so the diagnostic should say so instead of
                            // leaking an internal TypeVar identifier.
                            let (lhs_display, rhs_display) = match &lhs_resolved {
                                InferType::Var(_) => {
                                    (resolved_numeric.to_string(), rhs_resolved.to_string())
                                }
                                _ => (lhs_resolved.to_string(), resolved_numeric.to_string()),
                            };
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0005,
                                format!(
                                    "`+` requires i64, f64, or String operands, got `{lhs_display}` and `{rhs_display}`"
                                ),
                                span,
                            ));
                        }
                        ctx.add_constraint(lhs_ty, InferType::str(), span.clone());
                        ctx.add_constraint(rhs_ty, InferType::str(), span.clone());
                        return Ok(InferType::str());
                    }
                    _ => {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0005,
                            format!(
                                "`+` requires i64, f64, or String operands, got `{lhs_resolved}` and `{rhs_resolved}`"
                            ),
                            span,
                        ));
                    }
                }
            }
            let result = ctx.fresh_var();
            ctx.add_operand_constraint(lhs_ty, result.clone(), span.clone(), op.symbol());
            ctx.add_operand_constraint(rhs_ty, result.clone(), span.clone(), op.symbol());
            Ok(result)
        }
        BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
            let result = ctx.fresh_var();
            ctx.add_operand_constraint(lhs_ty, result.clone(), span.clone(), op.symbol());
            ctx.add_operand_constraint(rhs_ty, result.clone(), span.clone(), op.symbol());
            Ok(result)
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            // Tagged with the operator so a mismatch names it (`operator `==` cannot be
            // applied to `i64` and `String``) instead of the bare `cannot unify`, which
            // never mentioned that a comparison was what required the two to agree.
            ctx.add_operand_constraint(lhs_ty, rhs_ty, span.clone(), op.symbol());
            Ok(InferType::bool())
        }
        BinOp::And | BinOp::Or => {
            ctx.add_constraint(lhs_ty, InferType::bool(), span.clone());
            ctx.add_constraint(rhs_ty, InferType::bool(), span.clone());
            Ok(InferType::bool())
        }
        BinOp::Range | BinOp::RangeInclusive => {
            ctx.add_constraint(lhs_ty, InferType::int(), span.clone());
            ctx.add_constraint(rhs_ty, InferType::int(), span.clone());
            Ok(InferType::Named(
                "Range".to_string(),
                vec![InferType::int()],
                crate::data::types::NominalId::NONE,
            ))
        }
    }
}

/// Which core constructor a `?` operand or return type names (RFC-0182).
#[derive(Clone, Copy, PartialEq, Eq)]
enum PropagateKind {
    Result,
    Option,
}

impl PropagateKind {
    fn builtin(self) -> crate::identity::symbols::SymbolId {
        match self {
            Self::Result => crate::identity::symbols::SYM_TYPE_RESULT,
            Self::Option => crate::identity::symbols::SYM_TYPE_OPTION,
        }
    }

    fn arity(self) -> usize {
        match self {
            Self::Result => 2,
            Self::Option => 1,
        }
    }

    fn placeholders(self) -> &'static str {
        match self {
            Self::Result => "<_, _>",
            Self::Option => "<_>",
        }
    }

    fn short_name(self) -> &'static str {
        match self {
            Self::Result => "Result",
            Self::Option => "Option",
        }
    }
}

/// The core `Result`/`Option` a resolved type names, with the spelling it carries in
/// this scope (`std::core::Result` while a module shadows `Result`). Identity decides, not
/// the spelling, so a module's own `Result` is never mistaken for the core one.
fn propagate_head(ty: &InferType) -> Option<(PropagateKind, String)> {
    let InferType::Named(name, args, id) = ty else {
        return None;
    };
    [PropagateKind::Result, PropagateKind::Option]
        .into_iter()
        .find(|kind| {
            args.len() == kind.arity()
                && match id.get() {
                    Some(id) => id == kind.builtin(),
                    None => name == kind.short_name(),
                }
        })
        .map(|kind| (kind, name.clone()))
}

// arch-implements: ["arch.type-inference.requirement-3"]
fn infer_propagate_error(
    expr: &Expr,
    span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let inner_ty = infer_expr(expr, ctx, fun_generalizations)?;
    let expected_return = ctx.current_return_type().cloned().ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0005,
            "`?` can only be used inside a function or closure that returns Result<T, E> or Option<T>",
            span,
        )
    })?;

    let subst = ctx.solve()?;
    let inner_resolved = subst.apply(&inner_ty);
    let return_resolved = subst.apply(&expected_return);
    let inner_head = propagate_head(&inner_resolved);
    let return_head = propagate_head(&return_resolved);

    // The return type decides the row; when it is not yet known the operand does.
    // Both unresolved plain variables is ambiguous (RFC-0182 §1).
    let (kind, name) = match (&inner_head, &return_head) {
        (Some((ik, _)), Some((rk, _))) if ik != rk => {
            let mut rendered = crate::pipeline::type_checking::type_engine::render_types(
                &[&inner_resolved, &return_resolved],
                &std::collections::HashMap::new(),
            );
            let ret = rendered.pop().unwrap_or_default();
            let found = rendered.pop().unwrap_or_default();
            let help = match ik {
                PropagateKind::Option => "turn the absence into an error first: `.ok_or(...)`",
                PropagateKind::Result => "discard the error visibly first: `.ok()`",
            };
            return Err(MetelError::type_error(
                TypeErrorCode::T0001,
                format!(
                    "`?` on `{found}` needs the enclosing function to return `{}{}`, but it returns `{ret}`\n       help: {help}",
                    ik.short_name(),
                    ik.placeholders()
                ),
                span,
            ));
        }
        (_, Some((kind, name))) | (Some((kind, name)), None) => (*kind, name.clone()),
        (None, None)
            if matches!(inner_resolved, InferType::Var(_))
                && matches!(return_resolved, InferType::Var(_)) =>
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0002,
                "cannot infer whether `?` propagates a Result or an Option; add a type annotation",
                span,
            ));
        }
        // Not a Result/Option anywhere: keep the ordinary unification failure.
        (None, None) => (PropagateKind::Result, "Result".to_string()),
    };

    let named = |args: Vec<InferType>| {
        InferType::Named(
            name.clone(),
            args,
            crate::data::types::NominalId::some(kind.builtin()),
        )
    };
    match kind {
        PropagateKind::Option => {
            let ok_ty = ctx.fresh_var();
            ctx.add_constraint(inner_ty, named(vec![ok_ty.clone()]), span.clone());
            let target_ok_ty = ctx.fresh_var();
            ctx.add_constraint(expected_return, named(vec![target_ok_ty]), span.clone());
            ctx.solve()?;
            Ok(ok_ty)
        }
        PropagateKind::Result => {
            let ok_ty = ctx.fresh_var();
            let source_err_ty = ctx.fresh_var();
            ctx.add_constraint(
                inner_ty,
                named(vec![ok_ty.clone(), source_err_ty.clone()]),
                span.clone(),
            );
            let target_ok_ty = ctx.fresh_var();
            let target_err_ty = ctx.fresh_var();
            ctx.add_constraint(
                expected_return,
                named(vec![target_ok_ty, target_err_ty.clone()]),
                span.clone(),
            );

            let subst = ctx.solve()?;
            let source_resolved = subst.apply(&source_err_ty);
            let target_resolved = subst.apply(&target_err_ty);
            if source_resolved != target_resolved {
                let source_concrete = infer_to_type_for_from(&source_resolved);
                let target_name = infer_type_name(&target_resolved);
                if let (Some(src_t), Some(tgt)) = (source_concrete.as_ref(), target_name)
                    && !ctx.has_from_impl(tgt, src_t)
                {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0007,
                        format!(
                            "cannot propagate `{source_resolved}` as `{target_resolved}` — no `impl From<{source_resolved}> for {target_resolved}` found"
                        ),
                        span,
                    ));
                }
            }

            Ok(ok_ty)
        }
    }
}

fn infer_unaryop(
    op: &UnaryOp,
    operand: &Expr,
    span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let ty = infer_expr(operand, ctx, fun_generalizations)?;
    // metel-core#1455: a projection moves its non-`Copy` fields (keeping the
    // brand), so there is nothing to lend; a borrowing form is reserved for
    // RFC-0109/0122. A projection of only `Copy` fields borrows its copy.
    if matches!(op, UnaryOp::Ref | UnaryOp::RefMut)
        && matches!(operand, Expr::RecordProjection { .. })
    {
        let resolved = ctx.solve()?.apply(&ty);
        let all_copy = match &resolved {
            InferType::Residual { fields, .. } => fields.iter().all(|(_, f)| ctx.field_is_copy(f)),
            other => ctx.field_is_copy(other),
        };
        if !all_copy {
            return Err(MetelError::type_error(
                TypeErrorCode::T0001,
                "cannot borrow a field projection that moves a non-`Copy` field: `h.{ f }` \
                 moves the named fields; project into a binding first, then borrow that",
                span,
            ));
        }
    }
    match op {
        UnaryOp::Neg => Ok(ty),
        UnaryOp::Not => {
            ctx.add_constraint(ty, InferType::bool(), span.clone());
            Ok(InferType::bool())
        }
        UnaryOp::Absent => Ok(InferType::bool()),
        UnaryOp::Omitted => Ok(ctx.fresh_var()),
        UnaryOp::Ref => Ok(InferType::Reference(Box::new(ty))),
        UnaryOp::RefMut => {
            if let Expr::Ident(name, ident_span) = operand {
                let _ = ctx.lookup_for_write(name, ident_span)?;
            }
            if let Expr::FieldAccess { object, field, .. } = operand
                && let Expr::Ident(root, _) = object.as_ref()
                && let Some(root_ty) = ctx.lookup_local_type(root)
                && let Some(param) = read_only_param(ctx, &root_ty)
            {
                return Err(read_only_violation(
                    &param,
                    field,
                    "borrow `&var` the",
                    span,
                ));
            }
            Ok(InferType::MutReference(Box::new(ty)))
        }
        UnaryOp::Deref => match ctx.solve()?.apply(&ty) {
            InferType::Reference(inner) | InferType::MutReference(inner) => Ok(*inner),
            other => Err(MetelError::type_error(
                TypeErrorCode::T0002,
                format!("cannot dereference non-pointer type `{other}`"),
                span,
            )),
        },
    }
}

/// Constrain `actual` against the declared type at a binding, ascription, `return`,
/// `break` or body-tail boundary, applying the declared-type coercions that are not
/// reference reads (dyn erasure, `[T; N]` -> `[T]`, singleton, written fn type).
/// Never inside `unify()` itself, which stays a strict match everywhere else.
///
/// `declared` being an unresolved `InferType::Var` means there is no real declared
/// type at this site (e.g. a function/closure with no return-type annotation, where
/// `ret_ty` is just a fresh var to be solved from the body) — that case must fall
/// through to plain unification so the body's own reference-ness flows out normally,
/// not be mistaken for "declared as a non-reference."
///
/// Returns `declared` only when a declared-type coercion (dyn erasure, `[T; N]` ->
/// `[T]`, RFC-0078 singleton, written fn type) fires; otherwise returns `actual`
/// unchanged. Binding a `let` to a freshly-reconstructed `declared` instead of the
/// value's own `actual` swaps in a structurally-equal but not type-variable-identical
/// `InferType`, which changed diagnostics for unrelated cases.
///
/// RFC-0185: there is no read-copy out of a reference. A reference-typed `actual`
/// against a non-reference `declared` is an ordinary mismatch; the reader writes `*r`.
fn constrain_at_declared_boundary(
    ctx: &mut InferContext,
    actual: InferType,
    declared: InferType,
    span: Span,
) -> InferType {
    ctx.record_definition_value_boundary(span.clone(), actual.clone(), declared.clone());
    if matches!(declared, InferType::Record(_) | InferType::RowView(_))
        && matches!(actual, InferType::Named(..) | InferType::RowView(_))
    {
        ctx.add_expected_constraint(actual, declared.clone(), span);
        return declared;
    }
    // Erasure is a declared-type boundary, not just a coercion check: retaining
    // the concrete initializer would expose methods absent from the dyn vtable.
    if contains_dyn_erasure(&declared) {
        ctx.add_expected_constraint(actual, declared.clone(), span);
        return declared;
    }
    // A written `&T` is what the binding has, even when the value is a `&var T`: keeping the value's type
    // would hand the exclusive reference on to a later use (metel-core#2326).
    if super::type_engine::writes_shared_reference(&declared) {
        ctx.add_expected_constraint(actual, declared.clone(), span);
        return declared;
    }
    // Note the `Var(_)` arm here is deliberately left inspecting the *raw* `declared`.
    // Substituting it was tried and fixed nothing: where `declared` is still a variable
    // — the closure's own return type while its body's tail is being constrained — the
    // constraint that would resolve it has not been generated yet, so applying the
    // current substitution is a no-op. That is an ordering limitation, not a missing
    // `apply`, and it is out of scope here. See RFC-0112 §1.0.
    if matches!(
        declared,
        InferType::Reference(_) | InferType::MutReference(_) | InferType::Var(_)
    ) {
        ctx.add_expected_constraint(actual.clone(), declared, span);
        return actual;
    }
    // RFC-0053/RFC-0177: an owning fixed-size array may enter an explicitly
    // view-typed binding through the one-way `[T; N]` -> `[T]` coercion. Keep
    // the declared view type in the environment so a later use cannot regain
    // the literal's length accidentally.
    if matches!(declared, InferType::Array(_)) && matches!(actual, InferType::SizedArray(_, _)) {
        ctx.add_expected_constraint(actual, declared.clone(), span);
        return declared;
    }
    // RFC-0078 §3.3: if `actual` is (plausibly) a singleton-coercible enum, bind
    // the environment to `declared` rather than the raw enum type — otherwise a
    // later use of this binding (e.g. `x + y` where `y`'s binding is still the raw
    // `Result<i64, !>`) would compare the wrong, uncoerced type. The constraint
    // recorded here still carries the raw `actual`; `InferContext::solve`'s
    // registry-aware retry (`apply_constraint_with_coercion`) is what actually
    // verifies (or rejects) the coercion once types are fully resolved — this is
    // only an optimistic environment-binding choice, not the enforcement point.
    if crate::pipeline::type_checking::type_engine::singleton_coerce_field_ty(
        ctx.registry(),
        &actual,
    )
    .is_some()
    {
        ctx.add_expected_constraint(actual, declared.clone(), span);
        return declared;
    }
    // RFC-0166: a written function type `fun(T): U` is move-only. At a declared-type
    // boundary (`let` / `mut` / ascription / return) bind to the *written* type,
    // not the value's own — a function value the compiler proved copyable is
    // accepted into the slot by moving, and its copyability is neither carried by
    // the written type nor recovered downstream. The `add_constraint` still runs
    // the ordinary `unify` check (first-order Copy→Move is legal there), so this
    // only changes which of two constrained-equal types names the binding.
    if matches!(declared, InferType::Fun(..)) {
        ctx.add_expected_constraint(actual, declared.clone(), span);
        return declared;
    }
    ctx.add_expected_constraint(actual.clone(), declared, span);
    actual
}

fn is_same_declaring_module(
    current_module_path: &[String],
    declaring_module: Option<&Vec<String>>,
) -> bool {
    declaring_module.is_some_and(|module| module.as_slice() == current_module_path)
}

pub(crate) fn check_field_visibility(
    field: &FieldEntry,
    type_name: &str,
    current_module_path: &[String],
    declaring_module: Option<&Vec<String>>,
    container_visibility: Option<&Visibility>,
    span: &Span,
    action: &str,
) -> Result<(), MetelError> {
    if is_same_declaring_module(current_module_path, declaring_module) {
        return Ok(());
    }
    // RFC-0032 §7 / #776: a `public` field grant is conditional on the
    // enclosing type's own visibility, not an independent grant -- a public
    // field on a private struct must stay unreachable across a module
    // boundary even once a value of that type is obtained some other way
    // (e.g. via a public constructor function that never names the type).
    let container_is_private = container_visibility == Some(&Visibility::Private);
    if field.visibility == Visibility::Public && !container_is_private {
        return Ok(());
    }
    if container_is_private && field.visibility == Visibility::Public {
        return Err(MetelError::type_error(
            TypeErrorCode::T0009,
            format!(
                "visibility error: cannot {action} field `{}` of `{type_name}` from outside its declaring module: `{type_name}` itself is private, so its public field is not reachable",
                field.name
            ),
            span,
        ));
    }
    Err(MetelError::type_error(
        TypeErrorCode::T0009,
        format!(
            "visibility error: cannot {action} private field `{}` of `{type_name}` from outside its declaring module",
            field.name
        ),
        span,
    ))
}

fn infer_enum_variant_literal(
    enum_name: &str,
    variant_name: &str,
    resolved_enum: Option<crate::identity::symbols::SymbolId>,
    fields: &[(String, Expr)],
    span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    // A module-qualified literal (`std::core::Option::Some { .. }`) carries the id of the enum its
    // prefix names. That enum is the one meant even when the module declares its own enum of the
    // same name, so it is read by id, not by the bare name (metel-core#1616).
    let resolved_enum = resolved_enum.filter(|id| ctx.registry().enum_info_by_id(*id).is_some());
    let enum_decl_module = match resolved_enum {
        Some(id) => ctx.registry().enum_declaring_module_by_id(id).cloned(),
        None => ctx
            .registry()
            .enum_declaring_module(ctx.current_module_path(), enum_name)
            .cloned(),
    };
    let enum_info = match resolved_enum {
        Some(id) => ctx.registry().enum_info_by_id(id),
        None => ctx.get_enum(enum_name),
    }
    .ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0003,
            format!("unknown enum `{enum_name}`"),
            span,
        )
    })?
    .clone();
    let variant = enum_info
        .variants
        .iter()
        .find(|v| v.name == variant_name)
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0003,
                format!("no variant `{variant_name}` on enum `{enum_name}`"),
                span,
            )
        })?
        .clone();
    reserve_past_declared(
        ctx,
        &enum_info.type_params,
        variant.fields.iter().map(|field| &field.ty),
    );
    let mut remap = Substitution::new();
    // #266: tag each fresh var with the declared generic parameter it stands
    // in for (e.g. `E<T>`'s `T`), so a diagnostic mentioning this value's type
    // can show `T` instead of an anonymous placeholder. `struct_generic_names_for`
    // covers enums too (registered under the enum's own name, same order as
    // `type_params`) — see `registry.rs`'s enum-registration path.
    let declared_names = match resolved_enum {
        Some(id) => ctx.registry().struct_generic_names_by_id(id).cloned(),
        None => ctx.struct_generic_names_for(enum_name).cloned(),
    }
    .unwrap_or_default();
    for (i, &tp) in enum_info.type_params.iter().enumerate() {
        let fresh = ctx.fresh_var();
        if let InferType::Var(fresh_tv) = fresh
            && let Some(name) = declared_names.get(i)
        {
            ctx.tag_declared_var_name(fresh_tv, name.clone());
        }
        remap.bind(tp, fresh);
    }
    for (fname, expr) in fields {
        let field = variant
            .fields
            .iter()
            .find(|field| field.name == *fname)
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{fname}` on `{enum_name}::{variant_name}`"),
                    span,
                )
            })?;
        check_field_visibility(
            field,
            &format!("{enum_name}::{variant_name}"),
            ctx.current_module_path(),
            enum_decl_module.as_ref(),
            None,
            span,
            "construct",
        )?;
        let decl_ty = remap.apply(&field.ty);
        let expr_ty = infer_expr(expr, ctx, fun_generalizations)?;
        constrain_constructor_field(ctx, expr_ty, decl_ty, span);
    }
    let type_args: Vec<InferType> = enum_info
        .type_params
        .iter()
        .map(|tp| remap.apply(&InferType::Var(*tp)))
        .collect();
    // metel-core#1137: same reasoning as `infer_struct_literal`'s matching fix
    // -- `enum_name` is written right here in this module's own source.
    let type_id = resolved_enum.or_else(|| {
        ctx.registry()
            .resolve_type_id(ctx.current_module_path(), enum_name)
    });
    Ok(InferType::Named(
        enum_name.to_string(),
        type_args,
        crate::data::types::NominalId(type_id),
    ))
}

fn check_all_fields_present(
    expected_fields: &[FieldEntry],
    fields: &[(String, Expr)],
    struct_name: &str,
    span: &Span,
) -> Result<(), MetelError> {
    match expected_fields
        .iter()
        .find(|field| !fields.iter().any(|(n, _)| n == &field.name))
    {
        Some(field) => Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!("missing field `{}` in `{struct_name}`", field.name),
            span,
        )),
        None => Ok(()),
    }
}

/// Substitute a struct's declared type parameters in `ty` by `args` in one step. Going through
/// variables that nothing else uses keeps a declared variable and an argument that share a number
/// from chaining into each other (metel-core#1715).
fn substitute_declared_parameters(
    ctx: &mut InferContext,
    params: &[TypeVar],
    ty: &InferType,
    args: &[InferType],
) -> InferType {
    reserve_past_declared(ctx, params, std::iter::once(ty).chain(args.iter()));
    let temporaries: Vec<InferType> = params.iter().map(|_| ctx.fresh_var()).collect();
    let mut to_temporary = Substitution::new();
    let mut to_argument = Substitution::new();
    for ((&param, temporary), arg) in params.iter().zip(&temporaries).zip(args) {
        to_temporary.bind(param, temporary.clone());
        if let InferType::Var(temp) = temporary {
            to_argument.bind(*temp, arg.clone());
        }
    }
    to_argument.apply(&to_temporary.apply(ty))
}

/// Reserve the context's variable generator past the declared type parameters and the variables
/// of the types that mention them, so fresh variables minted next cannot reuse one of them.
fn reserve_past_declared<'a>(
    ctx: &mut InferContext,
    params: &[TypeVar],
    types: impl Iterator<Item = &'a InferType>,
) {
    let highest = params
        .iter()
        .copied()
        .chain(types.flat_map(free_vars))
        .map(|var| var.0)
        .max();
    if let Some(highest) = highest {
        ctx.reserve_vars_past(TypeVar(highest));
    }
}

fn infer_struct_literal(
    struct_name: String,
    symbol_id: Option<crate::identity::symbols::SymbolId>,
    fields: &[(String, Expr)],
    span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    // Normalization carries imported constructor identities even when it rewrites
    // an alias to its declared spelling. Unresolved source names must not use the
    // broad lookup reserved for types carried by values from other modules.
    let type_id = symbol_id
        .or_else(|| {
            ctx.registry()
                .resolve_type_id(ctx.current_module_path(), &struct_name)
        })
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0003,
                format!("unknown struct `{struct_name}`"),
                span,
            )
        })?;
    let struct_decl_module = ctx
        .registry()
        .struct_declaring_module(ctx.current_module_path(), &struct_name)
        .cloned();
    let expected_fields = ctx
        .get_struct_fields(&struct_name)
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0003,
                format!("unknown struct `{struct_name}`"),
                span,
            )
        })?
        .clone();
    // For generic structs, create fresh type vars and remap declared TypeVars.
    let type_params = ctx.get_struct_type_params(&struct_name).cloned();
    let mut remap: HashMap<TypeVar, InferType> = HashMap::new();
    if let Some(ref params) = type_params {
        // The declared variables of a struct imported from another module come from that module's
        // generator and can sit in this module's range. A fresh variable numbered like another
        // parameter would make the remap below a chain (`A -> v19`, `B -> v20` read as `A -> v20`),
        // so reserve past every declared variable first (metel-core#1715).
        reserve_past_declared(ctx, params, expected_fields.iter().map(|field| &field.ty));
        // #266: tag each fresh var with the declared generic parameter it
        // stands in for (e.g. `Pair<A, B>`'s `A`), so a diagnostic mentioning
        // this value's type can show `A` instead of an anonymous placeholder.
        let declared_names = ctx
            .struct_generic_names_for(&struct_name)
            .cloned()
            .unwrap_or_default();
        for (i, &tp) in params.iter().enumerate() {
            let fresh = ctx.fresh_var();
            if let InferType::Var(fresh_tv) = fresh
                && let Some(name) = declared_names.get(i)
            {
                ctx.tag_declared_var_name(fresh_tv, name.clone());
            }
            remap.insert(tp, fresh);
        }
    }
    // A declared parameter may sit under a compound field type. In particular,
    // `{ x: i64, ..R }` must receive this literal's fresh `R`, not retain the
    // declaration's original variable beneath the row extension.
    let apply_remap = |ty: &InferType| -> InferType {
        let mut substitution = Substitution::new();
        for (param, arg) in &remap {
            substitution.bind(*param, arg.clone());
        }
        substitution.apply(ty)
    };
    for (name, expr) in fields {
        let field = expected_fields
            .iter()
            .find(|field| field.name == *name)
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{name}` on `{struct_name}`"),
                    span,
                )
            })?;
        check_field_visibility(
            field,
            &struct_name,
            ctx.current_module_path(),
            struct_decl_module.as_ref(),
            ctx.registry()
                .struct_visibility_for(ctx.current_module_path(), &struct_name),
            span,
            "construct",
        )?;
        let decl_ty = apply_remap(&field.ty);
        let expr_ty = infer_expr(expr, ctx, fun_generalizations)?;
        ctx.record_definition_value_boundary(expr.span().clone(), expr_ty.clone(), decl_ty.clone());
        constrain_constructor_field(ctx, expr_ty, decl_ty, span);
    }
    check_all_fields_present(&expected_fields, fields, &struct_name, span)?;
    let type_args: Vec<InferType> = type_params
        .as_deref()
        .unwrap_or(&[])
        .iter()
        .map(|tp| remap[tp].clone())
        .collect();
    let canonical_name = ctx
        .registry()
        .canonicalize_type_name(ctx.current_module_path(), &struct_name)
        .unwrap_or(struct_name);
    Ok(InferType::Named(
        canonical_name,
        type_args,
        crate::data::types::NominalId(Some(type_id)),
    ))
}

fn constrain_constructor_field(
    ctx: &mut InferContext,
    actual: InferType,
    declared: InferType,
    span: &Span,
) {
    if let (InferType::Var(var), InferType::RowView(source)) = (&actual, &declared) {
        // An open-row value parameter already denotes the anonymous row. A
        // variable without that proof must keep an explicit extraction.
        let row = if ctx.is_anonymous_row_var(*var) {
            actual.clone()
        } else {
            InferType::RowView(Box::new(actual.clone()))
        };
        ctx.add_constraint(source.as_ref().clone(), row, span.clone());
    }
    ctx.add_expected_constraint(actual, declared, span.clone());
}

/// Walk an lvalue chain to the root identifier for mutability checking.
/// Returns `None` when the chain passes through a pointer dereference,
/// meaning write access is conferred by the pointer rather than the binding.
fn root_binding_for_write(expr: &Expr) -> Option<(&str, &Span)> {
    match expr {
        Expr::Ident(name, span) => Some((name.as_str(), span)),
        Expr::FieldAccess { object, .. } | Expr::Index { object, .. } => {
            root_binding_for_write(object)
        }
        _ => None,
    }
}

fn original_record_field_type(object: &Expr, field: &str, ctx: &InferContext) -> Option<InferType> {
    let Expr::Ident(name, _) = object else {
        return None;
    };
    let declared = ctx.lookup_mono_raw(name)?;
    let InferType::Record(fields) = ctx.apply_cached_subst(&declared) else {
        return None;
    };
    fields
        .into_iter()
        .find(|(name, _)| name == field)
        .map(|(_, ty)| ty)
}

fn infer_field_assign_type(
    object: &Expr,
    field: &str,
    target_span: &Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let obj_ty = infer_expr(object, ctx, fun_generalizations)?;
    let obj_ty = ctx.solve()?.apply(&obj_ty);
    // Auto-deref through &mut T: writing via a mutable reference doesn't require
    // the reference binding itself to be mutable — only the referent is being written.
    // This must also cover a *chain* rooted in a reference (`optr.inner.x = 42` where
    // `optr: &mut Outer`): `obj_ty` here is `optr.inner`'s own type (`Point`), which no
    // longer shows any reference at all — auto-deref already stripped it one level up.
    // So the check isn't just "is `obj_ty` itself a reference," it's "is the write
    // access for this whole chain conferred by a reference anywhere along it" — which
    // reduces to asking whether the chain's *root* binding is reference-typed, since a
    // reference confers write access to everything reachable through it regardless of
    // projection depth.
    let is_through_mut_ptr = matches!(&obj_ty, InferType::MutReference(_))
        || matches!(
            root_binding_for_write(object).and_then(|(name, _)| ctx.lookup_mono_raw(name)),
            Some(InferType::MutReference(_))
        );
    if !is_through_mut_ptr && let Some((name, span)) = root_binding_for_write(object) {
        let _ = ctx.lookup_for_write(name, span)?;
    }
    field_assign_type_for(object, &obj_ty, field, is_through_mut_ptr, target_span, ctx)
}

/// RFC-0254 (row-bounds legality-11): the name of the declared type parameter `ty` is (through any
/// references) when its bounds include a row bound. Its fields are read-only: a bound describes
/// what the body may see, not what it owns. (A row binder's parameter is an anonymous record,
/// whose representation is its row, so it is not one of these.)
pub(super) fn read_only_param(ctx: &InferContext, ty: &InferType) -> Option<String> {
    let InferType::Var(tv) = peel_all_references(&ctx.apply_cached_subst(ty)) else {
        return None;
    };
    let name = ctx.declared_type_param_name(tv)?.to_string();
    // `Self` in a structural `extend` is the impl's own target, whose representation it has.
    if name == "Self" {
        return None;
    }
    ctx.bounds_for_type_var(tv)?
        .iter()
        .any(|b| matches!(b, GenericBound::Row(_)))
        .then_some(name)
}

/// The T0035 for a write, `&var` borrow or move through a read-only type parameter.
pub(super) fn read_only_violation(param: &str, field: &str, what: &str, span: &Span) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0035,
        format!(
            "cannot {what} field `{field}` through the type parameter `{param}`: its bounds grant \
             reading, copying and shared borrows only; take an anonymous record through a row \
             binder (`<..R>`, `.{{ .{field}: T, R }}`) to own or write its fields"
        ),
        span,
    )
}

/// The type a write to `field` of a value of type `obj_ty` has (the write-access checks are the caller's). `field` is
/// a label, an integer label's digits for `r.0 = v` on a record (RFC-0151).
fn field_assign_type_for(
    object: &Expr,
    obj_ty: &InferType,
    field: &str,
    is_through_mut_ptr: bool,
    target_span: &Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    if let Some(param) = read_only_param(ctx, obj_ty) {
        return Err(read_only_violation(&param, field, "assign to", target_span));
    }
    let peeled = peel_all_references(obj_ty);
    if let InferType::Record(fields) = &peeled {
        // A direct write can restore an anonymous record's removed label; the
        // binding's original row supplies its type, not the narrowed read row.
        let declared_field = original_record_field_type(object, field, ctx);
        return fields
            .iter()
            .find(|(name, _)| name == field)
            .map(|(_, ty)| ty.clone())
            .or(declared_field)
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field}` on {peeled}"),
                    target_span,
                )
            });
    }
    if let InferType::RowExtend { fields, tail } = &peeled {
        return infer_row_extend_field_type(fields, tail, field, target_span, ctx, &peeled);
    }
    if let InferType::RowView(source) = &peeled {
        return infer_row_extend_field_type(&[], source, field, target_span, ctx, &peeled);
    }
    // Mirror of Expr::FieldAccess's row-bound branch above, so `p.x = value` works
    // symmetrically wherever `p.x` does. `fresh_row_field_var` is memoized by
    // (tv, field), so an untyped field's read and write sides agree on a type.
    if let InferType::Var(tv) = &peeled
        && let Some(result) = resolve_row_bound_field(ctx, *tv, field, target_span)
    {
        return result;
    }
    // RFC-0137 slice 2 (metel-core#858): assigning a field to a narrowed residual
    // is a *widening* write — the field may be one currently absent from the
    // residual's row, so it is resolved against the brand's full declared row.
    // `Expr::Assign` calls `note_reassigned_infer` right after this to widen the
    // binding's type back.
    if let InferType::Residual { brand, fields, .. } = &peeled {
        // metel-core#1465: through a reference there is no owning binding to
        // widen, so only the fields the residual still has are writable.
        if is_through_mut_ptr && !fields.iter().any(|(name, _)| name == field) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!("no field `{field}` on `{brand}.{{ .. }}`"),
                target_span,
            ));
        }
        if let Some(entry) = ctx
            .get_struct_fields(brand)
            .and_then(|fields| fields.iter().find(|e| e.name == field).cloned())
        {
            ctx.record_definition_nominal_field(target_span.clone(), entry.id);
            return Ok(entry.ty);
        }
        return Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!("no field `{field}` on `{brand}`"),
            target_span,
        ));
    }
    let struct_name = named_type_name(obj_ty).ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0002,
            "cannot infer struct type for field assignment; add a type annotation",
            target_span,
        )
    })?;
    let type_args = match &obj_ty {
        InferType::Named(_, args, ..) => args.clone(),
        InferType::Reference(inner) | InferType::MutReference(inner) => match inner.as_ref() {
            InferType::Named(_, args, ..) => args.clone(),
            _ => vec![],
        },
        _ => vec![],
    };
    // metel-core#1222: prefer the identity the value's own type already
    // carries over a bare-name lookup; see the mirrored read-side fix in
    // `inference/expressions.rs`'s `Expr::FieldAccess` arm.
    let nominal_struct_id = match &peeled {
        InferType::Named(_, _, id) => id.get(),
        _ => None,
    };
    let (field_entry, declaring_module, visibility, resolved_type_params) =
        resolve_struct_field_by_identity(ctx, nominal_struct_id, &struct_name, field, target_span)?;
    check_field_visibility(
        &field_entry,
        &struct_name,
        ctx.current_module_path(),
        declaring_module.as_ref(),
        visibility.as_ref(),
        target_span,
        "assign to",
    )?;
    ctx.record_definition_nominal_field(target_span.clone(), field_entry.id);
    let raw_ty = field_entry.ty.clone();
    if let Some(type_params) = resolved_type_params {
        Ok(substitute_declared_parameters(
            ctx,
            &type_params,
            &raw_ty,
            &type_args,
        ))
    } else {
        Ok(raw_ty)
    }
}

/// Resolve a field of a nested row extension for the assignment path. Its
/// fixed fields are directly available; the solved tail supplies the rest.
fn infer_row_extend_field_type(
    fields: &[(String, InferType)],
    tail: &InferType,
    field: &str,
    target_span: &Span,
    ctx: &mut InferContext,
    whole: &InferType,
) -> Result<InferType, MetelError> {
    if let Some((_, ty)) = fields.iter().find(|(name, _)| name == field) {
        return Ok(ty.clone());
    }
    match tail {
        InferType::Record(tail_fields)
        | InferType::Residual {
            fields: tail_fields,
            ..
        } => tail_fields
            .iter()
            .find(|(name, _)| name == field)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field}` on {whole}"),
                    target_span,
                )
            }),
        InferType::Var(tv)
            if let Some(result) = resolve_row_bound_field(ctx, *tv, field, target_span) =>
        {
            result
        }
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!("no field `{field}` on {whole}"),
            target_span,
        )),
    }
}

/// The declaration id a solved scrutinee type already carries, if any.
pub(super) fn scrutinee_nominal_id(ty: &InferType) -> Option<crate::identity::symbols::SymbolId> {
    match ty {
        InferType::Named(_, _, id) | InferType::Concrete(Type::Named(_, _, id)) => id.get(),
        _ => None,
    }
}

fn infer_enum_variant_pattern(
    enum_name: &str,
    variant_name: &str,
    fields: &[String],
    scrutinee_ty: &InferType,
    pat_span: &Span,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    // The scrutinee's own declaration wins over the spelling: a user enum that
    // shadows `Option`/`Result` must not capture patterns on a core value.
    let by_id = scrutinee_nominal_id(scrutinee_ty).filter(|id| {
        ctx.registry().declared_type_name(*id) == Some(enum_name)
            && ctx
                .registry()
                .enum_info_by_id(*id)
                .is_some_and(|info| info.variants.iter().any(|v| v.name == variant_name))
    });
    let enum_decl_module = match by_id {
        Some(id) => ctx.registry().enum_declaring_module_by_id(id).cloned(),
        None => ctx
            .registry()
            .enum_declaring_module(ctx.current_module_path(), enum_name)
            .cloned(),
    };
    let enum_info = match by_id {
        Some(id) => ctx.registry().enum_info_by_id(id),
        None => ctx.get_enum(enum_name),
    }
    .ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0003,
            format!("unknown enum `{enum_name}` in pattern"),
            pat_span,
        )
    })?
    .clone();
    let variant = enum_info
        .variants
        .iter()
        .find(|v| v.name == variant_name)
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0003,
                format!("no variant `{variant_name}` on `{enum_name}`"),
                pat_span,
            )
        })?
        .clone();
    reserve_past_declared(
        ctx,
        &enum_info.type_params,
        variant.fields.iter().map(|field| &field.ty),
    );
    let mut remap = Substitution::new();
    for &tp in &enum_info.type_params {
        remap.bind(tp, ctx.fresh_var());
    }
    let type_args: Vec<InferType> = enum_info
        .type_params
        .iter()
        .map(|tp| remap.apply(&InferType::Var(*tp)))
        .collect();
    ctx.add_constraint(
        scrutinee_ty.clone(),
        InferType::Named(
            enum_name.to_string(),
            type_args,
            crate::data::types::NominalId::NONE,
        ),
        pat_span.clone(),
    );
    for field_name in fields {
        let field = variant
            .fields
            .iter()
            .find(|field| field.name == *field_name)
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field_name}` on `{enum_name}::{variant_name}`"),
                    pat_span,
                )
            })?;
        check_field_visibility(
            field,
            &format!("{enum_name}::{variant_name}"),
            ctx.current_module_path(),
            enum_decl_module.as_ref(),
            None,
            pat_span,
            "pattern-match on",
        )?;
        ctx.bind_mono(field_name, remap.apply(&field.ty), false);
    }
    Ok(())
}

/// RFC-0032 §4/§5, RFC-0034 §5: a named-struct pattern (`Point { x, y }`,
/// `Token { kind, span, .. }`), already rewritten from a one-segment `EnumVariant`
/// by `resolve_struct_pattern` -- this is the struct counterpart of
/// `infer_enum_variant_pattern` above, same field-visibility check included, plus
/// the exhaustiveness requirement enum-variant patterns don't have: a struct
/// pattern must name every field unless it ends in `..` (RFC-0032 §5).
fn infer_struct_pattern(
    struct_name: &str,
    fields: &[String],
    rest: bool,
    scrutinee_ty: &InferType,
    pat_span: &Span,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    let struct_decl_module = ctx
        .registry()
        .struct_declaring_module(ctx.current_module_path(), struct_name)
        .cloned();
    let struct_fields = ctx
        .get_struct_fields(struct_name)
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0003,
                format!("unknown struct `{struct_name}` in pattern"),
                pat_span,
            )
        })?
        .clone();
    let type_params = ctx
        .get_struct_type_params(struct_name)
        .cloned()
        .unwrap_or_default();
    let mut remap: HashMap<TypeVar, InferType> = HashMap::new();
    for &tp in &type_params {
        remap.insert(tp, ctx.fresh_var());
    }
    let type_args: Vec<InferType> = type_params.iter().map(|tp| remap[tp].clone()).collect();
    ctx.add_constraint(
        scrutinee_ty.clone(),
        InferType::Named(
            struct_name.to_string(),
            type_args,
            crate::data::types::NominalId::NONE,
        ),
        pat_span.clone(),
    );
    for field_name in fields {
        let field = struct_fields
            .iter()
            .find(|f| f.name == *field_name)
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field_name}` on `{struct_name}`"),
                    pat_span,
                )
            })?;
        check_field_visibility(
            field,
            struct_name,
            ctx.current_module_path(),
            struct_decl_module.as_ref(),
            ctx.registry()
                .struct_visibility_for(ctx.current_module_path(), struct_name),
            pat_span,
            "pattern-match on",
        )?;
        let field_ty = match &field.ty {
            InferType::Var(v) => remap.get(v).cloned().unwrap_or_else(|| field.ty.clone()),
            other => other.clone(),
        };
        ctx.bind_mono(field_name, field_ty, false);
    }
    if !rest && fields.len() != struct_fields.len() {
        let missing: Vec<&str> = struct_fields
            .iter()
            .map(|f| f.name.as_str())
            .filter(|name| !fields.iter().any(|f| f == name))
            .collect();
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            format!(
                "pattern for `{struct_name}` does not name field(s) {} -- name them or add `..`",
                missing.join(", ")
            ),
            pat_span,
        ));
    }
    Ok(())
}

// ── Helpers for From/Iterable dispatch ───────────────────────────────────────

/// Extract a concrete `Type` from an `InferType` for use in From-impl lookups.
fn infer_to_type_for_from(ty: &InferType) -> Option<Type> {
    match ty {
        InferType::Concrete(t) => Some(t.clone()),
        InferType::Named(name, ..) => Some(Type::Named(
            name.clone(),
            vec![],
            crate::data::types::NominalId::NONE,
        )),
        _ => None,
    }
}

/// Extract the type name string from an `InferType` for registry lookups.
fn infer_type_name(ty: &InferType) -> Option<&str> {
    match ty {
        InferType::Concrete(Type::I64) => Some("i64"),
        InferType::Concrete(Type::F64) => Some("f64"),
        InferType::Concrete(Type::Boolean) => Some("boolean"),
        InferType::Concrete(Type::Char) => Some("Char"),
        InferType::Concrete(Type::Str) => Some("String"),
        InferType::Concrete(Type::I8) => Some("i8"),
        InferType::Concrete(Type::I16) => Some("i16"),
        InferType::Concrete(Type::I32) => Some("i32"),
        InferType::Concrete(Type::U8) => Some("u8"),
        InferType::Concrete(Type::U16) => Some("u16"),
        InferType::Concrete(Type::U32) => Some("u32"),
        InferType::Concrete(Type::U64) => Some("u64"),
        InferType::Concrete(Type::F32) => Some("f32"),
        InferType::Named(name, ..) => Some(name.as_str()),
        _ => None,
    }
}

// ── impl Aspect lowering pass ─────────────────────────────────────────────────

/// Lower `impl Aspect` type expressions in function parameter positions to fresh
/// anonymous generic type parameters before inference runs. This pass rewrites
/// the `FunDecl` AST in-place (via a returned owned copy).
///
/// `fun foo(x: impl Display)` becomes `fun foo<_T0: Display>(x: _T0)`.
///
/// Each `impl Aspect` occurrence generates a fresh, independent type parameter.
/// The source spelling ("impl Display") is stored in the param name as a hint
/// for error messages (the typechecker uses GenericParam.bounds for enforcement).
mod lowering;

pub(crate) use lowering::impl_aspect_param_name;
pub(super) use lowering::lower_with_definition_sites;
