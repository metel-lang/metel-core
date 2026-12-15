use super::{
    ConstructCtx, EnumInfo, GenericArgs, InferType, Literal, MatchExpr, MetelError, Pattern, Span,
    Substitution, Type, TypeErrorCode, TypedBlock, TypedDecl, TypedExpr, TypedMatchArm,
    TypedMatchExpr, TypedPattern, TypedStmt, VariantInfo, check_type_aspect_arguments,
    check_type_does_not_satisfy_bound, check_type_satisfies_bounds, construct_block,
    construct_expr, infer_type_to_type, peel_type_references, type_to_infer,
};
use crate::identity::symbols::SymbolId;

pub(super) fn builtin_pattern_method_expr(
    receiver: TypedExpr,
    method: &str,
    args: Vec<TypedExpr>,
    span: &Span,
) -> Option<Result<TypedExpr, MetelError>> {
    if matches!(
        peel_type_references(receiver.ty()),
        Type::Array(_) | Type::SizedArray(_, _)
    ) && method == "len"
        && args.is_empty()
    {
        return Some(Ok(TypedExpr::MethodCall {
            order: crate::data::typed_ast::CallOrder::CalleeFirst,
            receiver: Box::new(receiver),
            method: method.to_string(),
            args,
            ty: Type::I64,
            impl_site: None,
            dispatch: crate::data::typed_ast::MethodDispatch::Dynamic,
            type_arguments: Vec::new(),
            span: span.clone(),
        }));
    }

    None
}

/// Issue #229: `break` can now be a block's own tail expression (e.g.
/// `loop { if (c) { break 5 } }`, no longer requiring `break 5;` as a
/// statement), so the tail must be checked too, not just `block.stmts`.
pub(super) fn find_loop_break_type(block: &TypedBlock) -> Option<Type> {
    if let Some(tail) = &block.tail
        && let Some(ty) = find_break_in_expr(tail)
    {
        return Some(ty);
    }
    block.stmts.iter().find_map(find_break_in_decl)
}

pub(super) fn find_break_in_decl(decl: &TypedDecl) -> Option<Type> {
    match decl {
        TypedDecl::Stmt(stmt) => find_break_in_stmt(stmt),
        _ => None,
    }
}

pub(super) fn find_break_in_stmt(stmt: &TypedStmt) -> Option<Type> {
    match stmt {
        TypedStmt::Expr(expr) => find_break_in_expr(expr),
        // break inside a nested while/for/for-in exits that loop, not the outer loop
        TypedStmt::While(_) | TypedStmt::For(_) | TypedStmt::ForIn(_) => None,
    }
}

pub(super) fn find_break_in_expr(expr: &TypedExpr) -> Option<Type> {
    match expr {
        TypedExpr::Break(b) => Some(b.value.as_ref().map_or(Type::unit(), |v| v.ty().clone())),
        TypedExpr::If {
            then_branch,
            else_branch,
            ..
        } => find_loop_break_type(then_branch)
            .or_else(|| else_branch.as_ref().and_then(find_loop_break_type)),
        // A `break` written as a match-arm body -- same shape as an `if`
        // branch, previously never checked (a pre-existing gap, fixed here
        // since #229 unifies match-arm bodies through the same mechanism).
        TypedExpr::Match(m) => m.arms.iter().find_map(|a| find_loop_break_type(&a.body)),
        // Everything else: a nested loop's own `break` exits that inner loop,
        // not the outer one; a closure's `break` doesn't escape to the
        // enclosing loop either. Both fall out of the same `None` as any
        // other non-propagating expression kind.
        _ => None,
    }
}

pub(super) fn construct_match(
    m: &MatchExpr,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let scrutinee = construct_expr(&m.scrutinee, None, ctx)?;
    // RFC-0108: peel `&T`/`&mut T` layers so a reference-typed scrutinee matches
    // against `T`'s own patterns, using construction's own existing
    // `peel_type_references` (already used for method/field receivers). Only the
    // local copy used for pattern resolution and exhaustiveness is peeled — the
    // typed scrutinee expression's own recorded type (`scrutinee.ty()`) is untouched.
    let scrutinee_ty = peel_type_references(scrutinee.ty()).clone();
    // RFC-0107: bare variant patterns (`Red`, `Some { value }`) resolve against the
    // scrutinee's own enum. Compute the enum's variant list once from the (already
    // reference-peeled, RFC-0108) scrutinee type; `None` here means the scrutinee
    // isn't a known enum, so patterns are left exactly as written.
    let scrutinee_variants: Option<(String, Vec<(String, bool)>)> = match &scrutinee_ty {
        Type::Named(enum_name, ..) => ctx.enum_info_of(&scrutinee_ty).map(|info| {
            (
                enum_name.clone(),
                info.variants
                    .iter()
                    .map(|v| (v.name.clone(), v.fields.is_empty()))
                    .collect(),
            )
        }),
        _ => None,
    };
    // RFC-0032 §4/§5, RFC-0034 §5: same idea, for a struct rather than an enum --
    // Pass 2's own counterpart of `infer_match`'s parallel resolution (inference.rs),
    // since construction re-derives everything from the AST rather than reusing
    // Pass 1's rewritten patterns.
    let scrutinee_struct_name: Option<String> = match &scrutinee_ty {
        Type::Named(name, ..) if ctx.struct_fields_of(&scrutinee_ty).is_some() => {
            Some(name.clone())
        }
        _ => None,
    };
    let mut typed_arms = vec![];
    // metel-core#958: fork each arm's row-narrowing move state from the state
    // before the `match` and join (union) afterward — Pass 2's counterpart of
    // `infer_match`'s per-arm fork/join, so the residual type this pass stamps
    // on later arms and on code after the `match` matches Pass 1.
    let entry_flow = ctx.flow.clone();
    let mut joined_flow = entry_flow.clone();
    let mut any_arm = false;
    for arm in &m.arms {
        let pattern = if let Some((enum_name, variants)) = &scrutinee_variants {
            resolve_bare_variant(&arm.pattern, enum_name, variants)
        } else if let Some(struct_name) = &scrutinee_struct_name {
            resolve_struct_pattern(&arm.pattern, struct_name)
        } else {
            arm.pattern.clone()
        };
        let pattern = resolve_nested_patterns(&pattern, &scrutinee_ty, &ConstructPatternTypes(ctx));
        ctx.flow = entry_flow.clone();
        ctx.push_scope();
        construct_pattern_bindings(&pattern, &scrutinee_ty, false, ctx)?;
        let guard = match &arm.guard {
            Some(g) => Some(construct_expr(g, None, ctx)?),
            None => None,
        };
        let body = construct_block(&arm.body, expected_ty, ctx)?;
        let typed_pattern = lower_typed_pattern(&pattern, ctx);
        typed_arms.push(TypedMatchArm {
            pattern: typed_pattern,
            guard,
            body,
            span: arm.span.clone(),
        });
        ctx.pop_scope();
        joined_flow.union_from(&ctx.flow);
        any_arm = true;
    }
    if any_arm {
        ctx.flow = joined_flow;
    }
    // RFC-0151: a record (a tuple is one) is covered field by field, so arms with refutable sub-patterns can
    // cover it together (metel-core#2040). Every other scrutinee keeps the per-kind check.
    if matches!(scrutinee_ty, Type::Record(_)) {
        let rows: Vec<Vec<Option<&TypedPattern>>> = typed_arms
            .iter()
            .filter(|arm| arm.guard.is_none())
            .map(|arm| vec![refutable(&arm.pattern)])
            .collect();
        if !rows_exhaustive(&rows, std::slice::from_ref(&scrutinee_ty), ctx, &m.span) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0008,
                "non-exhaustive match: not all cases are covered".to_string(),
                &m.span,
            ));
        }
    } else {
        check_match_exhaustiveness(
            &typed_arms,
            &scrutinee_ty,
            match &scrutinee_ty {
                Type::Named(..) => ctx.enum_info_of(&scrutinee_ty),
                _ => None,
            },
            &m.span,
        )?;
    }
    // RFC-0078 §3.4: if all arms diverge, the match's type is `!`. An empty match
    // (only legal on a `!` scrutinee, per the exhaustiveness check above) is
    // vacuously `!` too — it can never actually be entered.
    let expr_type = if typed_arms.is_empty() {
        Type::Never
    } else {
        merge_branch_types(
            &typed_arms
                .iter()
                .map(|a| block_result_type(&a.body))
                .collect::<Vec<_>>(),
            &m.span,
        )
    };
    Ok(TypedExpr::Match(TypedMatchExpr {
        scrutinee: Box::new(scrutinee),
        arms: typed_arms,
        expr_type,
        span: m.span.clone(),
    }))
}

/// Lower a resolution-rewritten `ast::Pattern` to a `TypedPattern`, stamping
/// each nominal member site (ADR-0054 / #1062b) with its interned `FieldId` /
/// `VariantId` from `ctx.members`. The owner `SymbolId` is resolved from the
/// pattern's own nominal spelling — `construct_match` has already rewritten bare
/// top-level variants/structs to their qualified form, and nested variant
/// patterns are required to be written qualified — so no scrutinee-type context
/// is needed here. `None` at any member site is the sanctioned recovery state
/// (no member table, or a member the table never interned, e.g. a block-local
/// type); it is never a fabricated id.
pub(super) fn lower_typed_pattern(pattern: &Pattern, ctx: &ConstructCtx) -> TypedPattern {
    match pattern {
        Pattern::Wildcard(span) => TypedPattern::Wildcard(span.clone()),
        Pattern::Literal(lit, span) => TypedPattern::Literal(lit.clone(), span.clone()),
        Pattern::Binding(name, span) => {
            TypedPattern::Binding(name.clone(), ctx.local_binding_at(span), span.clone())
        }
        Pattern::EnumVariant {
            path,
            fields,
            field_spans,
            rest,
            span,
        } => {
            // `path` is `[.., Enum, Variant]` after resolution rewriting.
            let (enum_name, variant_name) = match path.as_slice() {
                [.., e, v] => (Some(e.as_str()), v.as_str()),
                [v] => (None, v.as_str()),
                [] => (None, ""),
            };
            let enum_id = enum_name.and_then(|e| ctx.type_symbol_id(e));
            let variant_id = ctx.variant_id_for(enum_id, variant_name);
            let fields = fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    (
                        f.clone(),
                        ctx.variant_field_id(enum_id, variant_name, f),
                        field_spans.get(i).and_then(|s| ctx.local_binding_at(s)),
                    )
                })
                .collect();
            TypedPattern::EnumVariant {
                path: path.clone(),
                variant_id,
                fields,
                rest: *rest,
                span: span.clone(),
            }
        }
        Pattern::Struct {
            name,
            fields,
            field_spans,
            rest,
            span,
        } => {
            let type_id = ctx.type_symbol_id(name);
            let fields = fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    (
                        f.clone(),
                        ctx.member_field_id(type_id, f),
                        field_spans.get(i).and_then(|s| ctx.local_binding_at(s)),
                    )
                })
                .collect();
            TypedPattern::Struct {
                name: name.clone(),
                type_id,
                fields,
                rest: *rest,
                span: span.clone(),
            }
        }
        Pattern::Record {
            fields,
            labels,
            field_spans,
            ignored_fields,
            nested,
            rest,
            rest_binding,
            span,
        } => lower_record_pattern(
            (fields, labels, field_spans),
            ignored_fields,
            nested,
            *rest,
            rest_binding.as_ref(),
            span,
            ctx,
        ),
        Pattern::Array { elems, rest, span } => TypedPattern::Array {
            elems: elems.iter().map(|p| lower_typed_pattern(p, ctx)).collect(),
            rest: rest
                .as_ref()
                .map(|(name, rest_span)| (name.clone(), ctx.local_binding_at(rest_span))),
            span: span.clone(),
        },
    }
}

fn lower_record_pattern(
    entries: (&[String], &[String], &[Span]),
    ignored_fields: &[String],
    nested: &[(String, Pattern)],
    rest: bool,
    rest_binding: Option<&(String, Span)>,
    span: &Span,
    ctx: &ConstructCtx,
) -> TypedPattern {
    let (binders, labels, field_spans) = entries;
    // An entry whose binder is generated (`nested_binder`) is a sub-pattern, not a binding.
    let sub_pattern_of = |binder: &String| nested.iter().find(|(name, _)| name == binder);
    let mut bound = Vec::new();
    let mut lowered_nested = Vec::new();
    for (index, label) in labels.iter().enumerate() {
        if let Some((_, sub)) = binders.get(index).and_then(sub_pattern_of) {
            lowered_nested.push((label.clone(), lower_typed_pattern(sub, ctx)));
        } else {
            bound.push((
                label.clone(),
                field_spans
                    .get(index)
                    .and_then(|field_span| ctx.local_binding_at(field_span)),
            ));
        }
    }
    TypedPattern::Record {
        fields: bound,
        ignored_fields: ignored_fields.to_vec(),
        nested: lowered_nested,
        rest_binding: rest_binding
            .map(|(name, rest_span)| (name.clone(), ctx.local_binding_at(rest_span))),
        rest,
        span: span.clone(),
    }
}

/// RFC-0078: a block's own type when used as an expression (`if`/`match` branch
/// body). The tail expression's type if there is one; else `!` if the block's
/// last statement is a `Never`-typed expression statement (`return`/`break`/
/// `continue`, or any other diverging expression like `panic(msg)`) — mirroring
/// pass 1's tail-less handling (`infer_block`, `src/typechecker/inference.rs`);
/// else `Unit` for an ordinary non-diverging statement-only block. Since issue
/// #229, `return`/`break`/`continue` are ordinary `Expr`s reached only through
/// `TypedStmt::Expr`/a tail expression — the type check is generic rather than
/// naming those variants specifically, which also means a bare `panic(msg);`
/// (semicolon, not tail position) is correctly recognized as diverging too.
pub(super) fn block_result_type(block: &TypedBlock) -> Type {
    if let Some(tail) = &block.tail {
        return tail.ty().clone();
    }
    match block.stmts.last() {
        Some(TypedDecl::Stmt(stmt)) => match &**stmt {
            TypedStmt::Expr(e) if *e.ty() == Type::Never => Type::Never,
            _ => Type::unit(),
        },
        _ => Type::unit(),
    }
}

/// RFC-0078 §6: does a function body genuinely diverge (never returns from the
/// function at all), as opposed to merely having "type `!`" as a block
/// expression? These differ precisely for `return`: `block_result_type` above
/// correctly treats a `return`-terminated block as `!`-typed for match/if
/// arm-merging purposes (code after it is unreachable, sound at any type) — but
/// a *function* ending in a reachable, ordinary `return 5` does not diverge; it
/// returns, which is exactly what `-> !` forbids. `return <expr>` only counts
/// as divergence here if `<expr>` itself never produces a value (e.g.
/// `return panic(msg)`) — checked wherever `Return` appears, since issue #229
/// lets it be either the block's tail expression or (wrapped in
/// `TypedStmt::Expr`) an ordinary statement.
pub(super) fn fun_body_diverges(block: &TypedBlock) -> bool {
    fn is_divergent_return(e: &TypedExpr) -> bool {
        match e {
            TypedExpr::Return(r) => r.value.as_ref().is_some_and(|v| *v.ty() == Type::Never),
            other => *other.ty() == Type::Never,
        }
    }
    if let Some(tail) = &block.tail {
        return is_divergent_return(tail);
    }
    match block.stmts.last() {
        Some(TypedDecl::Stmt(stmt)) => match &**stmt {
            TypedStmt::Expr(e) => is_divergent_return(e),
            _ => false,
        },
        _ => false,
    }
}

/// RFC-0078 §3.4: merge sibling branch/arm types — the first non-`!` type, or `!`
/// if every branch diverges. A diverging branch imposes no constraint of its own
/// (`! <: T` for all `T`), so it must never be picked over a concretely-typed
/// sibling regardless of source order.
///
/// References of both kinds merge at the shared one (metel-core#2326).
pub(super) fn merge_branch_types(types: &[Type], span: &Span) -> Type {
    let infer: Vec<_> = types.iter().map(type_to_infer).collect();
    if let Some(joined) = crate::pipeline::type_checking::type_engine::shared_reference_join(&infer)
        && let Ok(joined) = infer_type_to_type(&joined, span)
    {
        return joined;
    }
    if let Some(joined) = join_callable_arms(types) {
        return joined;
    }
    types
        .iter()
        .find(|t| **t != Type::Never)
        .cloned()
        .unwrap_or(Type::Never)
}

/// The function type that sibling arms of function type join at (closures legality-32): the first arm's
/// parameters and result, with the strongest call capability of the arms and `Copy` only if every arm is.
/// The value of the conditional is whichever arm ran, so what a caller may do with it is what the
/// weakest arm allows, whatever order the arms are written in.
fn join_callable_arms(types: &[Type]) -> Option<Type> {
    use crate::data::types::{CallMultiplicity, CallMutation, UseMultiplicity};
    let mut arms = types.iter().filter(|t| **t != Type::Never);
    let Type::Fun(params, ret, mut call, mut use_multiplicity, mut mutation) = arms.next()?.clone()
    else {
        return None;
    };
    for arm in arms {
        let Type::Fun(other_params, _, other_call, other_use, other_mutation) = arm else {
            return None;
        };
        if other_params.len() != params.len() {
            return None;
        }
        if *other_call == CallMultiplicity::Once {
            call = CallMultiplicity::Once;
        }
        if *other_use == UseMultiplicity::Move {
            use_multiplicity = UseMultiplicity::Move;
        }
        if *other_mutation == CallMutation::Mutating {
            mutation = CallMutation::Mutating;
        }
    }
    Some(Type::Fun(params, ret, call, use_multiplicity, mutation))
}

/// Map `enum_info`'s type params to the scrutinee's concrete type args, the same
/// substitution `bind_enum_variant_fields` builds for pattern binding — needed here
/// to resolve a variant's field types for the current instantiation (e.g. whether
/// `Result<T, !>`'s `Err { error: E }` is uninhabited depends on what `E` actually is).
pub(super) fn enum_variant_type_param_remap(
    enum_info: &EnumInfo,
    type_args: &[Type],
) -> Substitution {
    let mut remap = Substitution::new();
    for (&tp, arg_ty) in enum_info.type_params.iter().zip(type_args.iter()) {
        remap.bind(tp, InferType::Concrete(arg_ty.clone()));
    }
    remap
}

/// RFC-0078 §3.2: a variant is uninhabited if any of its fields' (substituted)
/// type is `!` — no value of that variant can ever be constructed, since a struct
/// literal needs a value for every field and none exists of type `!`. A zero-field
/// variant is always inhabited (e.g. `Option::None`).
pub(super) fn is_variant_uninhabited(
    variant: &VariantInfo,
    remap: &Substitution,
    span: &Span,
) -> bool {
    variant
        .fields
        .iter()
        .any(|f| infer_type_to_type(&remap.apply(&f.ty), span).is_ok_and(|t| t == Type::Never))
}

/// `None` for a pattern that matches every value of its type, `Some` for one that can fail.
fn refutable(pattern: &TypedPattern) -> Option<&TypedPattern> {
    if is_catch_all_pattern(pattern) {
        None
    } else {
        Some(pattern)
    }
}

fn tail_of<'a>(row: &[Option<&'a TypedPattern>]) -> Vec<Option<&'a TypedPattern>> {
    row[1..].to_vec()
}

/// Whether the rows cover every combination of values of `tys`: the usual pattern-matrix check. Each row holds one
/// pattern per column, `None` standing for a wildcard. A record is one constructor whose fields become columns, an
/// enum splits by variant, a boolean by `true` and `false`; any other type is covered only by a wildcard.
fn rows_exhaustive(
    rows: &[Vec<Option<&TypedPattern>>],
    tys: &[Type],
    ctx: &ConstructCtx,
    span: &Span,
) -> bool {
    let Some((ty, rest_tys)) = tys.split_first() else {
        return !rows.is_empty();
    };
    if matches!(ty, Type::Never) {
        return true;
    }
    match ty {
        Type::Record(fields) => {
            let mut next_tys: Vec<Type> = fields
                .iter()
                .map(|(_, field_ty)| field_ty.clone())
                .collect();
            next_tys.extend_from_slice(rest_tys);
            let mut next = Vec::new();
            for row in rows {
                let mut expanded: Vec<Option<&TypedPattern>> = match row[0] {
                    None => vec![None; fields.len()],
                    Some(TypedPattern::Record { nested, .. }) => fields
                        .iter()
                        .map(|(label, _)| {
                            nested
                                .iter()
                                .find(|(name, _)| name == label)
                                .and_then(|(_, sub)| refutable(sub))
                        })
                        .collect(),
                    Some(_) => continue,
                };
                expanded.extend(tail_of(row));
                next.push(expanded);
            }
            rows_exhaustive(&next, &next_tys, ctx, span)
        }
        Type::Boolean => [true, false].into_iter().all(|value| {
            let next: Vec<_> = rows
                .iter()
                .filter(|row| match row[0] {
                    None => true,
                    Some(pattern) => is_bool_literal_pattern(pattern, value),
                })
                .map(|row| tail_of(row))
                .collect();
            rows_exhaustive(&next, rest_tys, ctx, span)
        }),
        Type::Named(name, type_args, ..) if ctx.enum_info_of(ty).is_some() => {
            let info = ctx.enum_info_of(ty).expect("checked above");
            let remap = enum_variant_type_param_remap(info, type_args);
            info.variants.iter().all(|variant| {
                is_variant_uninhabited(variant, &remap, span) || {
                    let next: Vec<_> = rows
                        .iter()
                        .filter(|row| match row[0] {
                            None => true,
                            Some(pattern) => pattern_covers_variant(pattern, name, &variant.name),
                        })
                        .map(|row| tail_of(row))
                        .collect();
                    rows_exhaustive(&next, rest_tys, ctx, span)
                }
            })
        }
        _ => {
            let next: Vec<_> = rows
                .iter()
                .filter(|row| row[0].is_none())
                .map(|row| tail_of(row))
                .collect();
            rows_exhaustive(&next, rest_tys, ctx, span)
        }
    }
}

pub(super) fn check_match_exhaustiveness(
    arms: &[TypedMatchArm],
    scrutinee_ty: &Type,
    scrutinee_enum: Option<&EnumInfo>,
    span: &Span,
) -> Result<(), MetelError> {
    if arms
        .iter()
        .any(|a| a.guard.is_none() && is_catch_all_pattern(&a.pattern))
    {
        return Ok(());
    }
    let exhaustive = match scrutinee_ty {
        Type::Boolean => {
            let has_true = arms
                .iter()
                .any(|a| a.guard.is_none() && is_bool_literal_pattern(&a.pattern, true));
            let has_false = arms
                .iter()
                .any(|a| a.guard.is_none() && is_bool_literal_pattern(&a.pattern, false));
            has_true && has_false
        }
        // RFC-0078 §3.2: a variant whose payload is uninhabited (some field's type
        // is `!`) can never be constructed, so it doesn't need a covering arm to be
        // exhaustive. This subsumes `Result<T, !>` (§4.1) as the general rule's
        // special case, rather than hardcoding `Result`/`Option` separately —
        // both are ordinary entries in `enum_env` like any user enum.
        Type::Named(name, type_args, ..) => {
            if let Some(enum_info) = scrutinee_enum {
                let remap = enum_variant_type_param_remap(enum_info, type_args);
                enum_info.variants.iter().all(|v| {
                    is_variant_uninhabited(v, &remap, span)
                        || arms.iter().any(|a| {
                            a.guard.is_none() && pattern_covers_variant(&a.pattern, name, &v.name)
                        })
                })
            } else {
                false
            }
        }
        // Never is uninhabited — a match on it is vacuously exhaustive.
        Type::Never => true,
        // SizedArray [T; N]: exhaustive if there is an arm with an exact N-element array
        // pattern (each element itself exhaustive) or a rest pattern.
        Type::SizedArray(_, n) => arms.iter().any(|a| {
            a.guard.is_none()
                && match &a.pattern {
                    TypedPattern::Array {
                        elems,
                        rest: Some(_),
                        ..
                    } => elems.iter().all(is_catch_all_pattern),
                    TypedPattern::Array {
                        elems, rest: None, ..
                    } => elems.len() as u64 == *n && elems.iter().all(is_catch_all_pattern),
                    _ => false,
                }
        }),
        // Int, Float, Str, Tuple, Array, Fun — value-infinite; only a catch-all suffices.
        _ => false,
    };
    if !exhaustive {
        return Err(MetelError::type_error(
            TypeErrorCode::T0008,
            "non-exhaustive match: not all cases are covered".to_string(),
            span,
        ));
    }
    Ok(())
}

pub(super) fn is_catch_all_pattern(pattern: &TypedPattern) -> bool {
    match pattern {
        // A struct pattern, like `Record`, is irrefutable by construction: field
        // sub-patterns here are always plain bindings (no `field: subpattern` form),
        // and `infer_struct_pattern` already requires either every field named or a
        // trailing `..` (RFC-0032 §5) before this point is ever reached -- so an
        // unguarded arm with one always covers the entire struct type, regardless of
        // which fields it names.
        TypedPattern::Wildcard(_)
        | TypedPattern::Binding(_, _, _)
        | TypedPattern::Struct { .. } => true,
        // A record pattern is irrefutable when each sub-pattern of its `.label: pattern` entries is (RFC-0151).
        TypedPattern::Record { nested, .. } => {
            nested.iter().all(|(_, sub)| is_catch_all_pattern(sub))
        }
        // A tuple pattern is irrefutable when every element is also irrefutable.
        // An array pattern with a rest binding is irrefutable if all explicit elems are.
        TypedPattern::Array {
            elems,
            rest: Some(_),
            ..
        } => elems.iter().all(is_catch_all_pattern),
        _ => false,
    }
}

pub(super) fn is_bool_literal_pattern(pattern: &TypedPattern, expected: bool) -> bool {
    matches!(pattern, TypedPattern::Literal(Literal::Boolean(b), _) if *b == expected)
}

/// Returns true if `pattern` (unguarded) covers variant `variant_name` of enum `enum_name`.
pub(super) fn pattern_covers_variant(
    pattern: &TypedPattern,
    enum_name: &str,
    variant_name: &str,
) -> bool {
    match pattern {
        TypedPattern::EnumVariant { path, .. } => {
            path.first().map(String::as_str) == Some(enum_name)
                && path.get(1).map(String::as_str) == Some(variant_name)
        }
        _ => false,
    }
}

/// RFC-0107: rewrite a bare variant match-arm pattern into its fully-qualified form
/// when it resolves against the scrutinee's enum. `variants` is `(name, is_fieldless)`
/// for each variant of the scrutinee enum `enum_name`. A bare no-field variant is
/// parsed as a `Binding` (`Red`); a bare fieldful variant is parsed as a one-segment
/// `EnumVariant` (`Some { value }`). Anything else — including a `Binding` that names
/// no variant, which stays an ordinary binding — is returned unchanged. Resolution is
/// top-level only: nested bare variants inside a tuple/array pattern are out of scope
/// (they would resolve against a nested field type, not the scrutinee enum). Once
/// rewritten, every downstream consumer sees an ordinary two-segment `EnumVariant`,
/// so exhaustiveness, binding, and runtime matching need no changes.
/// What a pattern after `.label:` has to be resolved against: the nominal kind of the field's type.
pub(in crate::pipeline::type_checking) enum NominalPatternKind {
    /// An enum, with the name and fieldlessness of each variant.
    Enum(String, Vec<(String, bool)>),
    /// A struct.
    Struct(String),
    Other,
}

/// How the two passes look up the types a nested pattern is matched against (`Type` in construction, `InferType`
/// in inference).
pub(in crate::pipeline::type_checking) trait PatternTypes<T> {
    fn kind(&self, ty: &T) -> NominalPatternKind;
    fn field(&self, ty: &T, label: &str) -> Option<T>;
    fn element(&self, ty: &T) -> Option<T>;
}

/// RFC-0151 (metel-core#2053): a bare variant or struct pattern nested in a record or array pattern is resolved
/// against the type of the field it matches, as the top of a `match` resolves its arm against the scrutinee. The
/// pattern's own children are rewritten, so the result can be walked by the ordinary pattern code.
pub(in crate::pipeline::type_checking) fn resolve_nested_patterns<T>(
    pattern: &Pattern,
    ty: &T,
    types: &dyn PatternTypes<T>,
) -> Pattern {
    let resolve_one = |sub: &Pattern, sub_ty: &T| -> Pattern {
        let top = match types.kind(sub_ty) {
            NominalPatternKind::Enum(name, variants) => resolve_bare_variant(sub, &name, &variants),
            NominalPatternKind::Struct(name) => resolve_struct_pattern(sub, &name),
            NominalPatternKind::Other => sub.clone(),
        };
        resolve_nested_patterns(&top, sub_ty, types)
    };
    match pattern {
        Pattern::Record {
            fields,
            labels,
            nested,
            ..
        } if !nested.is_empty() => {
            let mut rewritten = pattern.clone();
            if let Pattern::Record { nested: out, .. } = &mut rewritten {
                for (binder, sub) in out.iter_mut() {
                    let label = fields
                        .iter()
                        .position(|field| field == binder)
                        .and_then(|index| labels.get(index));
                    if let Some(field_ty) = label.and_then(|label| types.field(ty, label)) {
                        *sub = resolve_one(sub, &field_ty);
                    }
                }
            }
            rewritten
        }
        Pattern::Array { elems, rest, span } => match types.element(ty) {
            Some(element_ty) => Pattern::Array {
                elems: elems
                    .iter()
                    .map(|elem| resolve_one(elem, &element_ty))
                    .collect(),
                rest: rest.clone(),
                span: span.clone(),
            },
            None => pattern.clone(),
        },
        _ => pattern.clone(),
    }
}

/// `PatternTypes` over the checked `Type`s of construction.
pub(in crate::pipeline::type_checking) struct ConstructPatternTypes<'a, 'b>(
    pub &'a ConstructCtx<'b>,
);

impl PatternTypes<Type> for ConstructPatternTypes<'_, '_> {
    fn kind(&self, ty: &Type) -> NominalPatternKind {
        let Type::Named(name, ..) = ty else {
            return NominalPatternKind::Other;
        };
        if let Some(info) = self.0.enum_info_of(ty) {
            NominalPatternKind::Enum(
                name.clone(),
                info.variants
                    .iter()
                    .map(|v| (v.name.clone(), v.fields.is_empty()))
                    .collect(),
            )
        } else if self.0.struct_fields_of(ty).is_some() {
            NominalPatternKind::Struct(name.clone())
        } else {
            NominalPatternKind::Other
        }
    }

    fn field(&self, ty: &Type, label: &str) -> Option<Type> {
        // A named record's declared fields, with its type arguments substituted (metel-core#2054), as the
        // record pattern itself reads them.
        let fields = match ty {
            Type::Record(fields) | Type::OpenRecord { fields, .. } => fields.clone(),
            Type::Named(..) => record_pattern_fields(ty, &Span::new(0, 0, ""), self.0).ok()?,
            _ => return None,
        };
        fields
            .into_iter()
            .find(|(name, _)| name == label)
            .map(|(_, ty)| ty)
    }

    fn element(&self, ty: &Type) -> Option<Type> {
        match ty {
            Type::Array(item) | Type::SizedArray(item, _) => Some(item.as_ref().clone()),
            _ => None,
        }
    }
}

pub(in crate::pipeline::type_checking) fn resolve_bare_variant(
    pattern: &Pattern,
    enum_name: &str,
    variants: &[(String, bool)],
) -> Pattern {
    match pattern {
        Pattern::Binding(name, span)
            if variants
                .iter()
                .any(|(vn, fieldless)| vn == name && *fieldless) =>
        {
            Pattern::EnumVariant {
                path: vec![enum_name.to_string(), name.clone()],
                fields: vec![],
                field_spans: vec![],
                rest: false,
                span: span.clone(),
            }
        }
        Pattern::EnumVariant {
            path,
            fields,
            field_spans,
            rest,
            span,
        } if path.len() == 1 && variants.iter().any(|(vn, _)| vn == &path[0]) => {
            Pattern::EnumVariant {
                path: vec![enum_name.to_string(), path[0].clone()],
                fields: fields.clone(),
                field_spans: field_spans.clone(),
                rest: *rest,
                span: span.clone(),
            }
        }
        _ => pattern.clone(),
    }
}

/// RFC-0032 §4/§5, RFC-0034 §5: rewrite a one-segment `EnumVariant` pattern into a
/// `Struct` pattern when it names `struct_name`, the scrutinee's own struct -- the
/// struct-pattern counterpart of `resolve_bare_variant` above. Shares that function's
/// grammar ambiguity (`Point { x, y }` parses as a one-segment `EnumVariant` regardless
/// of whether `Point` is an enum or a struct) and its resolution strategy (let the
/// scrutinee's type decide, once it's known). Once rewritten, every downstream
/// consumer sees a `Pattern::Struct`, so field binding, visibility checking, and
/// runtime matching need no further disambiguation.
pub(in crate::pipeline::type_checking) fn resolve_struct_pattern(
    pattern: &Pattern,
    struct_name: &str,
) -> Pattern {
    match pattern {
        Pattern::EnumVariant {
            path,
            fields,
            field_spans,
            rest,
            span,
        } if path.len() == 1 && path[0] == struct_name => Pattern::Struct {
            name: struct_name.to_string(),
            fields: fields.clone(),
            field_spans: field_spans.clone(),
            rest: *rest,
            span: span.clone(),
        },
        _ => pattern.clone(),
    }
}

pub(super) fn construct_pattern_bindings(
    pattern: &Pattern,
    scrutinee_ty: &Type,
    mutable: bool,
    ctx: &mut ConstructCtx,
) -> Result<(), MetelError> {
    match pattern {
        Pattern::Wildcard(_) | Pattern::Literal(_, _) => {}
        Pattern::Binding(name, span) => {
            ctx.bind(name, span, scrutinee_ty.clone());
        }
        Pattern::EnumVariant {
            path,
            fields,
            field_spans,
            rest: _,
            span,
        } => {
            let [enum_name, variant_name] = path.as_slice() else {
                return Err(MetelError::internal("invalid pattern path"));
            };
            let _ = span;
            bind_enum_variant_fields(
                enum_name,
                variant_name,
                fields,
                field_spans,
                scrutinee_ty,
                ctx,
            )?;
        }
        Pattern::Struct {
            name,
            fields,
            field_spans,
            ..
        } => {
            bind_struct_pattern_fields(name, fields, field_spans, scrutinee_ty, ctx)?;
        }
        Pattern::Record { .. } => bind_record_pattern_fields(pattern, scrutinee_ty, mutable, ctx)?,
        Pattern::Array {
            elems,
            rest,
            span: _,
        } => {
            let elem_ty = match scrutinee_ty {
                Type::Array(t) | Type::SizedArray(t, _) => *t.clone(),
                _ => return Err(MetelError::internal("array pattern on non-array type")),
            };
            if let Some((rest_name, rest_span)) = rest {
                ctx.bind(rest_name, rest_span, Type::Array(Box::new(elem_ty.clone())));
            }
            for pat in elems {
                construct_pattern_bindings(pat, &elem_ty, false, ctx)?;
            }
        }
    }
    Ok(())
}

/// Bind the fields (and optional remainder) a bare record pattern names.
fn bind_record_pattern_fields(
    pattern: &Pattern,
    scrutinee_ty: &Type,
    mutable: bool,
    ctx: &mut ConstructCtx,
) -> Result<(), MetelError> {
    let Pattern::Record {
        fields,
        labels,
        field_spans,
        ignored_fields,
        nested,
        rest_binding,
        span,
        ..
    } = pattern
    else {
        return Ok(());
    };
    let record_fields = record_pattern_fields(scrutinee_ty, span, ctx)?;
    // Each entry reads the row label `label` and binds `field` (the same name for a pun, `.label: name`
    // otherwise, RFC-0151).
    for (index, (label, field)) in labels.iter().zip(fields).enumerate() {
        let field_span = field_binding_span(field_spans, index);
        let field_ty = record_fields
            .iter()
            .find(|(name, _)| name == label)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| MetelError::internal(format!("missing record field `{label}`")))?;
        if let Some((_, sub_pattern)) = nested.iter().find(|(binder, _)| binder == field) {
            // RFC-0151: the sub-pattern is matched against the field; the generated binder is not a name.
            construct_pattern_bindings(sub_pattern, &field_ty, mutable, ctx)?;
        } else if mutable {
            ctx.bind_mut(field, &field_span, field_ty);
        } else {
            ctx.bind(field, &field_span, field_ty);
        }
    }
    for field in ignored_fields {
        if !record_fields.iter().any(|(name, _)| name == field) {
            return Err(MetelError::internal(format!(
                "missing discarded record field `{field}`"
            )));
        }
    }
    if let Some((rest_name, rest_span)) = rest_binding.as_ref() {
        let remaining = record_fields
            .iter()
            .filter(|(name, _)| !labels.contains(name) && !ignored_fields.contains(name))
            .cloned()
            .collect();
        // RFC-0243 (metel-core#2138): the rest of a struct, or of a residual of one, keeps the brand:
        // a residual of its type.
        let rest_ty = match scrutinee_ty {
            Type::Named(brand, args, _) | Type::Residual { brand, args, .. } => Type::Residual {
                brand: brand.clone(),
                args: args.clone(),
                fields: remaining,
            },
            _ => Type::with_row_tail(remaining, scrutinee_ty.row_tail().cloned().map(Box::new)),
        };
        if mutable {
            ctx.bind_mut(rest_name, rest_span, rest_ty);
        } else {
            ctx.bind(rest_name, rest_span, rest_ty);
        }
    }
    Ok(())
}

fn record_pattern_fields(
    scrutinee_ty: &Type,
    span: &Span,
    ctx: &ConstructCtx,
) -> Result<Vec<(String, Type)>, MetelError> {
    match scrutinee_ty {
        Type::Record(fields) | Type::OpenRecord { fields, .. } | Type::Residual { fields, .. } => {
            Ok(fields.clone())
        }
        Type::SymbolicRow { .. } => Ok(Vec::new()),
        Type::Named(name, args, nominal_id) => {
            let id = nominal_id
                .get()
                .or_else(|| ctx.written_type_id(name))
                .ok_or_else(|| MetelError::internal("missing nominal record identity"))?;
            let raw_fields = ctx
                .registry
                .raw_struct_env()
                .get(&id)
                .ok_or_else(|| MetelError::internal("missing nominal record fields"))?;
            let mut remap = super::Substitution::new();
            if let Some(params) = ctx.registry.raw_struct_type_params().get(&id) {
                for (&param, arg) in params.iter().zip(args) {
                    remap.bind(param, super::type_to_infer(arg));
                }
            }
            raw_fields
                .iter()
                .map(|field| {
                    Ok((
                        field.name.clone(),
                        super::infer_type_to_type(&remap.apply(&field.ty), span)?,
                    ))
                })
                .collect()
        }
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0012,
            "record rest pattern requires a record value",
            span,
        )),
    }
}

pub(super) fn extract_type_args_from_type(ty: &Type) -> Vec<Type> {
    match ty {
        Type::Named(_, args, ..) => args.clone(),
        _ => vec![],
    }
}

// Exhaustive handling of every enum-literal construction case (generic args,
// variant shapes, inference fallbacks); splitting it up would scatter one
// coherent dispatch table across many small functions with no real gain in
// clarity.
#[allow(clippy::too_many_lines)]
pub(super) fn construct_enum_literal_ty(
    enum_id: Option<SymbolId>,
    enum_name: &str,
    variant_name: &str,
    typed_fields: &[(String, TypedExpr)],
    expected_ty: Option<&Type>,
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<Type, MetelError> {
    // Resolve concrete type arguments using the same instantiate-then-unify
    // pattern as instantiate_scheme_for_call.
    let enum_info = enum_id
        .and_then(|id| ctx.registry.enum_info_by_id(id))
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
        })?;

    // Assign a fresh type variable to each formal type parameter and
    // build an instantiation substitution for this particular usage site.
    let mut init_subst = Substitution::new();
    let fresh_vars: Vec<InferType> = enum_info
        .type_params
        .iter()
        .map(|&tp| {
            let fresh = InferType::Var(ctx.type_var_gen.fresh());
            init_subst.bind(tp, fresh.clone());
            fresh
        })
        .collect();

    // Unify each instantiated field type against the actual expression type
    // to solve for the fresh variables.
    let mut local_subst = Substitution::new();
    for (field_name, typed_expr) in typed_fields {
        if let Some(field_entry) = variant
            .fields
            .iter()
            .find(|entry| &entry.name == field_name)
        {
            let instantiated = init_subst.apply(&field_entry.ty);
            let actual = type_to_infer(typed_expr.ty());
            if let Ok(s) = crate::pipeline::type_checking::type_engine::unify_expected_found(
                &local_subst.apply(&instantiated),
                &local_subst.apply(&actual),
                ctx.registry,
                ctx.current_module,
            ) {
                local_subst = local_subst.compose(&s);
            }
        }
    }

    // Apply the local substitution to recover concrete type arguments.
    // If a type param remains unresolved (fieldless variants like `Option::None`),
    // fall back to the annotation's args.
    // type_to_infer normalises Option/Result into Named for uniform handling.
    let hint_args: Vec<Type> = expected_ty
        .map(|ty| {
            if let InferType::Named(n, args, nominal) = type_to_infer(ty) {
                // The annotation may spell the enum through an alias (`CR<i64, String>`
                // for `Result`), so match on the declaration when both carry one.
                let same_enum = match (nominal.get(), enum_id) {
                    (Some(written), Some(constructed)) => written == constructed,
                    _ => n == enum_name,
                };
                if same_enum {
                    args.iter()
                        .map(|a| infer_type_to_type(a, span))
                        .collect::<Result<Vec<_>, _>>()
                        .unwrap_or_default()
                } else {
                    vec![]
                }
            } else {
                vec![]
            }
        })
        .unwrap_or_default();
    let concrete_args: Vec<Type> = fresh_vars
        .iter()
        .enumerate()
        .map(|(i, fv)| {
            let resolved = local_subst.apply(fv);
            if matches!(resolved, InferType::Var(_)) {
                hint_args.get(i).cloned().ok_or_else(|| {
                    MetelError::type_error(
                        TypeErrorCode::T0002,
                        "cannot infer type; add a type annotation",
                        span,
                    )
                })
            } else {
                infer_type_to_type(&resolved, span)
            }
        })
        .collect::<Result<_, _>>()?;

    // T0012: check each resolved type arg satisfies the enum's declared bounds.
    let generic_types_by_name = GenericArgs::from_declaration(
        ctx.identity.binding_spans,
        enum_id.map_or(&[][..], |id| {
            ctx.identity.binding_spans.type_decl_params(id)
        }),
        concrete_args.iter().cloned(),
    );
    let record_kinds = enum_id
        .and_then(|id| ctx.registry.type_param_record_kinds_by_id(id))
        .cloned()
        .unwrap_or_else(|| vec![false; concrete_args.len()]);
    if let Some(param_bounds) = enum_id.and_then(|id| ctx.registry.type_param_bounds_by_id(id)) {
        for (i, bounds) in param_bounds.iter().enumerate() {
            let record_kind = record_kinds.get(i).copied().unwrap_or(false);
            if bounds.is_empty() && !record_kind {
                continue;
            }
            let Some(concrete_arg) = concrete_args.get(i) else {
                continue;
            };
            check_type_satisfies_bounds(
                concrete_arg,
                bounds,
                record_kind,
                enum_name,
                span,
                ctx.registry,
                ctx.current_module,
                &generic_types_by_name,
            )?;
        }
    }
    // RFC-0228: the bounds' aspect arguments (`T: Conv<i64>`), as for a struct (metel-core#2315).
    if let Some(arguments) =
        enum_id.and_then(|id| ctx.registry.type_param_aspect_arguments_by_id(id))
    {
        let var_to_type: std::collections::HashMap<
            crate::pipeline::type_checking::type_engine::TypeVar,
            Type,
        > = enum_info
            .type_params
            .iter()
            .copied()
            .zip(concrete_args.iter().cloned())
            .collect();
        check_type_aspect_arguments(
            enum_name,
            arguments,
            &var_to_type,
            span,
            ctx.registry,
            ctx.current_module,
        )?;
    }
    // T0012 negative bounds: check each resolved type arg does NOT implement
    // the declared negative bounds (RFC-0072, issue #243).
    if let Some(neg_param_bounds) =
        enum_id.and_then(|id| ctx.registry.neg_type_param_bounds_by_id(id))
    {
        for (i, neg_bounds) in neg_param_bounds.iter().enumerate() {
            let record_kind = record_kinds.get(i).copied().unwrap_or(false);
            if neg_bounds.is_empty() && !record_kind {
                continue;
            }
            let Some(concrete_arg) = concrete_args.get(i) else {
                continue;
            };
            check_type_does_not_satisfy_bound(
                concrete_arg,
                neg_bounds,
                record_kind,
                enum_name,
                span,
                ctx.registry,
                ctx.current_module,
                &generic_types_by_name,
            )?;
        }
    }

    let infer_args: Vec<InferType> = concrete_args.iter().map(type_to_infer).collect();
    infer_type_to_type(
        &InferType::Named(
            enum_name.to_string(),
            infer_args,
            crate::data::types::NominalId(enum_id),
        ),
        span,
    )
}

/// The declaration site of the `index`th field-shorthand binding of a pattern. The parser records
/// one span per field; a pattern built any other way has none, and its bindings then carry no
/// lexical identity of their own.
fn field_binding_span(field_spans: &[Span], index: usize) -> Span {
    field_spans
        .get(index)
        .cloned()
        .unwrap_or_else(|| Span::new(0, 0, ""))
}

pub(super) fn bind_enum_variant_fields(
    enum_name: &str,
    variant_name: &str,
    fields: &[String],
    field_spans: &[Span],
    scrutinee_ty: &Type,
    ctx: &mut ConstructCtx,
) -> Result<(), MetelError> {
    let enum_info = ctx
        .enum_info_of(scrutinee_ty)
        .ok_or_else(|| MetelError::internal(format!("unknown enum `{enum_name}`")))?
        .clone();
    let variant = enum_info
        .variants
        .iter()
        .find(|v| v.name == variant_name)
        .ok_or_else(|| MetelError::internal(format!("unknown variant `{variant_name}`")))?
        .clone();
    let type_args = extract_type_args_from_type(scrutinee_ty);
    let mut remap = Substitution::new();
    for (&tp, arg_ty) in enum_info.type_params.iter().zip(type_args.iter()) {
        remap.bind(tp, InferType::Concrete(arg_ty.clone()));
    }
    for (index, field_name) in fields.iter().enumerate() {
        let (template_ty, field_span) = variant
            .fields
            .iter()
            .find(|entry| entry.name == *field_name)
            .map(|entry| (entry.ty.clone(), entry.span.clone()))
            .ok_or_else(|| {
                MetelError::internal(format!(
                    "no field `{field_name}` on variant `{variant_name}`"
                ))
            })?;
        let concrete = infer_type_to_type(&remap.apply(&template_ty), &field_span)?;
        ctx.bind(
            field_name,
            &field_binding_span(field_spans, index),
            concrete,
        );
    }
    Ok(())
}

/// RFC-0032 §4/§5, RFC-0034 §5: Pass 2 counterpart of `infer_struct_pattern` --
/// field-visibility and exhaustiveness were already checked in Pass 1 against the
/// scrutinee's unsubstituted type; this binds each named field to its concrete
/// (generic-substituted) type for the arm body, the same shape as
/// `bind_enum_variant_fields` above.
pub(super) fn bind_struct_pattern_fields(
    struct_name: &str,
    fields: &[String],
    field_spans: &[Span],
    scrutinee_ty: &Type,
    ctx: &mut ConstructCtx,
) -> Result<(), MetelError> {
    let struct_fields = ctx
        .struct_fields_of(scrutinee_ty)
        .ok_or_else(|| MetelError::internal(format!("unknown struct `{struct_name}`")))?
        .clone();
    let type_params = ctx
        .struct_type_params_of(scrutinee_ty)
        .cloned()
        .unwrap_or_default();
    let type_args = extract_type_args_from_type(scrutinee_ty);
    let mut remap = Substitution::new();
    for (&tp, arg_ty) in type_params.iter().zip(type_args.iter()) {
        remap.bind(tp, InferType::Concrete(arg_ty.clone()));
    }
    for (index, field_name) in fields.iter().enumerate() {
        let (template_ty, field_span) = struct_fields
            .iter()
            .find(|entry| entry.name == *field_name)
            .map(|entry| (entry.ty.clone(), entry.span.clone()))
            .ok_or_else(|| {
                MetelError::internal(format!("no field `{field_name}` on `{struct_name}`"))
            })?;
        let concrete = infer_type_to_type(&remap.apply(&template_ty), &field_span)?;
        ctx.bind(
            field_name,
            &field_binding_span(field_spans, index),
            concrete,
        );
    }
    Ok(())
}
