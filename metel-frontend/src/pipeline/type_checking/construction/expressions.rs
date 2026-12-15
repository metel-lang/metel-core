use super::super::closure_uses::{capture_name, capture_span, collect_closure_body_uses};
use super::super::conversions::{AssocResolveCtx, type_expr_to_infer_by_identity};
use super::{
    AssignTarget, ConstructCtx, Expr, ForInit, GenericArgs, GenericMethodCall, GenericScope,
    HashMap, InferType, Literal, MetelError, MethodDispatch, Param, Span, Stmt, Substitution, Type,
    TypeErrorCode, TypeVar, TypedBreakExpr, TypedExpr, TypedForInStmt, TypedForInit, TypedForStmt,
    TypedLetDecl, TypedMutDecl, TypedReturnExpr, TypedStmt, TypedWhileStmt, UnaryOp,
    assign_target_to_typed_place, block_result_type, builtin_pattern_method_expr,
    check_fun_call_aspect_arguments, check_fun_call_assoc_eq, check_fun_call_bounds,
    check_fun_call_neg_bounds, check_scheme_aspect_arguments, check_scheme_assoc_eq,
    check_scheme_bounds, check_scheme_neg_bounds, check_type_aspect_arguments,
    check_type_does_not_satisfy_bound, check_type_satisfies_bounds, construct_binop,
    construct_block, construct_call, construct_enum_literal_ty, construct_match,
    construct_method_args, construct_propagate_error, construct_unaryop,
    dispatch_for_resolved_method, find_loop_break_type, infer_type_to_type,
    instantiate_scheme_for_call, maybe_dyn_coerce, maybe_fn_move_coerce, maybe_singleton_coerce,
    merge_branch_types, peel_type_references, resolve_expected_enum, resolve_generic_method_call,
    resolve_unqualified_variant_expr, resolved_to_type, type_chain_provides_mut_access,
    type_to_infer, typed_place_ty, unify, unqualified_variant_needs_annotation_error,
};
use crate::identity::TypeParamId;
use crate::identity::symbols::SymbolId;

/// Legality-25, first half: a `[&x]` capture is read-only, so writing it asks for `&var`.
fn verify_shared_capture_writes(
    capture_specs: &[crate::data::ast::CaptureSpec],
    writes: &std::collections::BTreeSet<String>,
) {
    for capture in capture_specs {
        if let crate::data::ast::CaptureSpec::SharedRef { name, span } = capture
            && writes.contains(name)
        {
            crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
                TypeErrorCode::T0028,
                super::super::closure_uses::shared_ref_write_message(name),
                span,
            ));
            return;
        }
    }
}

/// Legality-25, second half, after `once` verification (legality-19): a write to a by-value
/// capture needs `var` on the closure. With a capture list the by-value captures are the
/// listed names; without one they are the body's free names that resolve to enclosing locals
/// (the set the `Copy` check walks).
fn verify_var_for_capture_writes(
    capture_specs: &[crate::data::ast::CaptureSpec],
    write_permitted: bool,
    listed: &std::collections::BTreeSet<String>,
    writes: &std::collections::BTreeSet<String>,
    use_site: &dyn Fn(&str) -> Span,
    span: &Span,
    ctx: &ConstructCtx,
) {
    if write_permitted {
        return;
    }
    for name in writes {
        let is_by_value_capture = if capture_specs.is_empty() {
            ctx.has_local_binding(&use_site(name))
        } else {
            listed.contains(name)
        };
        if is_by_value_capture {
            crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
                TypeErrorCode::T0028,
                super::super::closure_uses::var_required_message(name),
                span,
            ));
            return;
        }
    }
}

/// RFC-0273: the typed initializers of a capture list, parallel to it (`None` for an item that is not one). They are
/// expressions of the enclosing scope, typed in the written order with no expected type, before the closure's own scope
/// opens, so their moves stay in the enclosing flow.
#[inline(never)]
pub(super) fn construct_capture_inits(
    captures: &[crate::data::ast::CaptureSpec],
    asserts_copy: bool,
    ctx: &mut ConstructCtx,
) -> Result<Vec<Option<TypedExpr>>, MetelError> {
    use crate::data::ast::CaptureSpec;
    let mut inits: Vec<Option<TypedExpr>> = Vec::with_capacity(captures.len());
    for capture in captures {
        inits.push(match capture {
            CaptureSpec::Init { value, .. } => {
                let init = construct_expr(value, None, ctx)?;
                // Closures dynamics-15: the initializer is consumed at its own position, so a partial move in it
                // narrows the binding for the items after it, as a `let` would (metel-core#2406).
                ctx.note_consumed(&init);
                Some(init)
            }
            _ => None,
        });
    }
    for (capture, init) in captures.iter().zip(&inits) {
        // Closures legality-35: a reference into the environment of an enclosing closure cannot be captured, however it
        // is held: `[&x]` is `T0030` directly (verify_capture_specs), and so is a local that holds one, or an
        // initializer that is one.
        let (name, span, held) = match (capture, init) {
            (CaptureSpec::Init { name, span, .. }, Some(init)) => {
                (name, span, ctx.refers_into_enclosing_environment(init))
            }
            (CaptureSpec::Owned { name, span }, _) => (
                name,
                span,
                ctx.binding_id_at(span)
                    .is_some_and(|binding| ctx.environment_references.contains(&binding)),
            ),
            _ => continue,
        };
        if held {
            return Err(MetelError::type_error(
                TypeErrorCode::T0030,
                format!(
                    "cannot capture `{name}`: it refers into an enclosing closure's environment"
                ),
                span,
            ));
        }
        // `copy` asserts that every capture is `Copy` (RFC-0219), and an initializer's type is only known here.
        if asserts_copy
            && let (CaptureSpec::Init { name, span, .. }, Some(init)) = (capture, init)
            && !ctx.registry.type_is_copy(ctx.current_module, init.ty())
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0001,
                format!(
                    "this closure is written `copy`, but its capture `{name}` is not copyable: `{name}` has type `{}`, \
                     which is not `Copy`. A `copy` closure's captures must all be `Copy`; drop `copy` to let the closure \
                     be move-only",
                    init.ty()
                ),
                span,
            ));
        }
    }
    Ok(inits)
}

/// The captures of a closure about to be constructed, sorted by how it holds them.
fn called_captures_of(
    captures: &[crate::data::ast::CaptureSpec],
    ctx: &ConstructCtx,
) -> super::CalledCaptures {
    let mut called = super::CalledCaptures::default();
    for capture in captures {
        let Some(binding) = ctx.binding_id_at(capture_span(capture)) else {
            continue;
        };
        match capture {
            crate::data::ast::CaptureSpec::Owned { .. }
            | crate::data::ast::CaptureSpec::Init { .. }
            | crate::data::ast::CaptureSpec::Clone { .. } => called.by_value.insert(binding),
            crate::data::ast::CaptureSpec::SharedRef { .. } => {
                called.by_shared_reference.insert(binding)
            }
            crate::data::ast::CaptureSpec::MutRef { .. } => {
                called.by_exclusive_reference.insert(binding)
            }
        };
    }
    called
}

/// Legality-8 and legality-25 for the captures a closure calls, `once` before `var`
/// (legality-19).
fn verify_called_captures(
    called: &super::CalledCaptures,
    call_multiplicity: crate::data::types::CallMultiplicity,
    call_mutation: crate::data::types::CallMutation,
    span: &Span,
) -> Result<(), MetelError> {
    if let Some(name) = &called.consumed_through_reference {
        return Err(MetelError::type_error(
            TypeErrorCode::T0019,
            super::super::closure_uses::once_call_of_reference_capture_message(name),
            span,
        ));
    }
    if call_multiplicity != crate::data::types::CallMultiplicity::Once
        && let Some(name) = &called.consumed
    {
        crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
            TypeErrorCode::T0027,
            super::super::closure_uses::once_required_message(name),
            span,
        ));
        return Ok(());
    }
    if let Some(name) = &called.mutated_through_shared {
        crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
            TypeErrorCode::T0028,
            super::super::closure_uses::shared_ref_write_message(name),
            span,
        ));
        return Ok(());
    }
    if call_mutation != crate::data::types::CallMutation::Mutating
        && call_multiplicity != crate::data::types::CallMultiplicity::Once
        && let Some(name) = &called.mutated
    {
        crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
            TypeErrorCode::T0028,
            super::super::closure_uses::var_required_message(name),
            span,
        ));
    }
    Ok(())
}

/// The names the closure holds by value, which are the ones a write needs permission for.
fn by_value_capture_names(
    capture_specs: &[crate::data::ast::CaptureSpec],
) -> std::collections::BTreeSet<String> {
    capture_specs
        .iter()
        .filter(|capture| {
            matches!(
                capture,
                crate::data::ast::CaptureSpec::Owned { .. }
                    | crate::data::ast::CaptureSpec::Init { .. }
                    | crate::data::ast::CaptureSpec::Clone { .. }
            )
        })
        .map(capture_name)
        .map(str::to_string)
        .collect()
}

/// A by-value use of an owned non-Copy capture (returned, bound, passed on) consumes the environment field,
/// which makes the literal `once`. Where nothing infers that, the literal has to say so (legality-8).
fn verify_consumed_captures_are_once(
    capture_specs: &[crate::data::ast::CaptureSpec],
    params: &[Param],
    body: &crate::data::ast::Block,
    span: &Span,
    ctx: &ConstructCtx,
) {
    let mut consumed = Vec::new();
    let mut consume_bound: std::collections::BTreeSet<String> =
        params.iter().map(|param| param.name.clone()).collect();
    super::super::closure_uses::collect_consumed_names(body, &mut consume_bound, &mut consumed);
    let by_value = by_value_capture_names(capture_specs);
    for used in &consumed {
        // A bare `&var` argument is a reborrow, not a move of the capture (legality-31).
        if used.bare_argument.is_some()
            && matches!(ctx.consumed_type(used), Some(Type::MutReference(_)))
        {
            continue;
        }
        if by_value.contains(&used.name)
            && ctx
                .consumed_type(used)
                .is_some_and(|ty| !ctx.registry.type_is_copy(ctx.current_module, &ty))
        {
            crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
                TypeErrorCode::T0027,
                super::super::closure_uses::once_required_message(&used.name),
                span,
            ));
            return;
        }
    }
}

// arch-implements: ["arch.move-check.requirement-3"]
fn verify_closure_capture_list(
    capture_specs: &[crate::data::ast::CaptureSpec],
    call_multiplicity: crate::data::types::CallMultiplicity,
    call_mutation: crate::data::types::CallMutation,
    params: &[Param],
    body: &crate::data::ast::Block,
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<Vec<crate::data::ast::CaptureSpec>, MetelError> {
    verify_capture_specs(capture_specs, ctx)?;
    let mut bound: std::collections::BTreeSet<String> =
        params.iter().map(|param| param.name.clone()).collect();
    let mut reads = std::collections::BTreeSet::new();
    let mut writes = std::collections::BTreeSet::new();
    let mut use_spans = std::collections::HashMap::new();
    collect_closure_body_uses(body, &mut bound, &mut reads, &mut writes, &mut use_spans);
    // A `&var self` method call writes its receiver, which only inference can tell from a read
    // (it depends on the method the receiver's type resolves to); legality-25 counts it too.
    if let Some(method_writes) = ctx.resolved_facts.closure_capture_writes(span) {
        writes.extend(method_writes.iter().cloned());
    }
    let used: std::collections::BTreeSet<_> = reads.union(&writes).cloned().collect();
    let listed: std::collections::BTreeSet<_> = capture_specs
        .iter()
        .map(capture_name)
        .map(str::to_string)
        .collect();
    // The first use of each free name in the body: the site its binding is resolved from.
    let use_site = |name: &str| {
        use_spans
            .get(name)
            .cloned()
            .unwrap_or_else(|| Span::new(0, 0, ""))
    };

    if capture_specs.is_empty() {
        for name in &used {
            if !ctx.has_local_binding(&use_site(name)) {
                continue;
            }
            let Some(ty) = ctx.capture_entry_type(&use_site(name)) else {
                continue;
            };
            if !ctx.registry.type_is_copy(ctx.current_module, &ty) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0026,
                    format!("closure captures non-`Copy` `{name}`; add a capture list"),
                    span,
                ));
            }
        }
    } else {
        for name in &used {
            if ctx.has_local_binding(&use_site(name)) && !listed.contains(name) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0026,
                    format!("`{name}` is captured but not listed"),
                    span,
                ));
            }
        }
    }

    verify_shared_capture_writes(capture_specs, &writes);

    // A by-value use of an owned non-Copy capture (returned, bound, passed on) consumes the
    // environment field. RFC-0134 requires that capability to be written as `once`; reads in
    // non-consuming positions stay many.
    if call_multiplicity != crate::data::types::CallMultiplicity::Once {
        verify_consumed_captures_are_once(capture_specs, params, body, span, ctx);
    }

    // A written `var` or `once`, or a `var` or `once` slot, permits a write to a by-value capture
    // (legality-25): `once` is above `var` on the capability chain.
    let write_permitted = call_mutation == crate::data::types::CallMutation::Mutating
        || call_multiplicity == crate::data::types::CallMultiplicity::Once;
    // A write through a `[&var x]` capture is the capture's own business: only a by-value capture
    // needs the permission.
    let by_value_listed = by_value_capture_names(capture_specs);
    verify_var_for_capture_writes(
        capture_specs,
        write_permitted,
        &by_value_listed,
        &writes,
        &use_site,
        span,
        ctx,
    );

    // An implicit (no `[...]` list) closure's free variables are, by the
    // Copy check above, all Copy-typed — materialize the genuinely *local*
    // ones as `CaptureSpec::Clone` entries at their own first-use span so
    // the runtime learns which `LocalId`s to copy into the closure's frame
    // at capture time (metel-core#1096). Without this, `captures` stayed
    // empty and the evaluator's `capture_clone` fallback relied entirely on
    // the name map to make free variables visible inside the body.
    //
    // Filtered by `ctx.local_binding_at`, not `ctx.lookup`: a free name that
    // resolves to a *global* (an imported function, say) is also in
    // `ctx.env` — `ctx.lookup` can't tell the two apart — but a global needs
    // no runtime capture at all, resolving through its own `SymbolId`
    // independent of any environment. Materializing a capture for one would
    // give it no `LocalId` to install (its `binding_spans` entry is
    // `Global`, not `Local`) and the runtime would fall back to a name map
    // that, post-#1092, nothing populates for it anymore.
    if capture_specs.is_empty() {
        Ok(used
            .iter()
            .filter_map(|name| {
                let use_span = use_spans.get(name)?;
                ctx.local_binding_at(use_span)?;
                Some(crate::data::ast::CaptureSpec::Clone {
                    name: name.clone(),
                    span: use_span.clone(),
                })
            })
            .collect())
    } else {
        Ok(capture_specs.to_vec())
    }
}

// arch-implements: ["arch.move-check.requirement-3"]
fn verify_capture_specs(
    capture_specs: &[crate::data::ast::CaptureSpec],
    ctx: &ConstructCtx,
) -> Result<(), MetelError> {
    for capture in capture_specs {
        if let crate::data::ast::CaptureSpec::MutRef { name, span } = capture {
            if ctx.lookup_at(span).is_none() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("undefined variable `{name}`"),
                    span,
                ));
            }
            if !ctx.is_mutable(span) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0028,
                    format!("`{name}` must be a `var` binding for a `&var` capture"),
                    span,
                ));
            }
        }
        if matches!(
            capture,
            crate::data::ast::CaptureSpec::SharedRef { .. }
                | crate::data::ast::CaptureSpec::MutRef { .. }
        ) && ctx.is_enclosing_owned_capture(capture_span(capture))
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0030,
                format!(
                    "cannot borrow `{}` into an enclosing closure's environment",
                    capture_name(capture)
                ),
                capture_span(capture),
            ));
        }
    }
    Ok(())
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
pub(super) fn construct_stmt(stmt: &Stmt, ctx: &mut ConstructCtx) -> Result<TypedStmt, MetelError> {
    match stmt {
        Stmt::Expr(e) => Ok(TypedStmt::Expr(construct_expr(e, None, ctx)?)),
        Stmt::While(ws) => {
            let condition = construct_expr(&ws.condition, None, ctx)?;
            ctx.enter_loop();
            let body = construct_block(&ws.body, None, ctx)?;
            ctx.exit_loop();
            Ok(TypedStmt::While(TypedWhileStmt {
                condition,
                body,
                span: ws.span.clone(),
            }))
        }
        Stmt::For(fs) => {
            ctx.push_scope();
            let init = match &fs.init {
                Some(ForInit::Let(ld)) => {
                    let expected_ty = ld
                        .type_ann
                        .as_ref()
                        .map(|ann| ctx.annotation_expected_type(ann, &ld.span))
                        .transpose()?
                        .flatten();
                    let value = construct_expr(&ld.value, expected_ty.as_ref(), ctx)?;
                    let value = match &expected_ty {
                        Some(t) => {
                            let value = maybe_singleton_coerce(t, value, &ld.span, ctx.registry)?;
                            let value = maybe_dyn_coerce(t, value, &ld.span, ctx)?;
                            maybe_fn_move_coerce(t, value, &ld.span)?
                        }
                        None => value,
                    };
                    let ty = expected_ty.unwrap_or_else(|| value.ty().clone());
                    ctx.bind(&ld.name, &ld.span, ty);
                    let typed_ld = TypedLetDecl {
                        name: ld.name.clone(),
                        type_ann: ld.type_ann.clone(),
                        value,
                        def_id: None,
                        local_id: ctx.local_binding_at(&ld.span),
                        span: ld.span.clone(),
                    };
                    Some(TypedForInit::Let(typed_ld))
                }
                Some(ForInit::Mut(md)) => {
                    let expected_ty = md
                        .type_ann
                        .as_ref()
                        .map(|ann| ctx.annotation_expected_type(ann, &md.span))
                        .transpose()?
                        .flatten();
                    let value = construct_expr(&md.value, expected_ty.as_ref(), ctx)?;
                    let value = match &expected_ty {
                        Some(t) => {
                            let value = maybe_singleton_coerce(t, value, &md.span, ctx.registry)?;
                            let value = maybe_dyn_coerce(t, value, &md.span, ctx)?;
                            maybe_fn_move_coerce(t, value, &md.span)?
                        }
                        None => value,
                    };
                    let ty = expected_ty.unwrap_or_else(|| value.ty().clone());
                    ctx.bind_mut(&md.name, &md.span, ty);
                    let typed_md = TypedMutDecl {
                        name: md.name.clone(),
                        type_ann: md.type_ann.clone(),
                        value,
                        def_id: None,
                        local_id: ctx.local_binding_at(&md.span),
                        span: md.span.clone(),
                    };
                    Some(TypedForInit::Mut(typed_md))
                }
                Some(ForInit::Expr(e)) => Some(TypedForInit::Expr(construct_expr(e, None, ctx)?)),
                None => None,
            };
            let condition = match &fs.condition {
                Some(c) => Some(construct_expr(c, None, ctx)?),
                None => None,
            };
            let step = match &fs.step {
                Some(s) => Some(construct_expr(s, None, ctx)?),
                None => None,
            };
            ctx.enter_loop();
            let body = construct_block(&fs.body, None, ctx)?;
            ctx.exit_loop();
            ctx.pop_scope();
            Ok(TypedStmt::For(Box::new(TypedForStmt {
                init,
                condition,
                step,
                body,
                span: fs.span.clone(),
            })))
        }
        Stmt::ForIn(fi) => {
            let iterable = construct_expr(&fi.iterable, None, ctx)?;
            let elem_ty = match peel_type_references(iterable.ty()) {
                Type::Array(elem) | Type::SizedArray(elem, _) => *elem.clone(),
                Type::Named(name, ..) if name == "Range" => Type::I64,
                Type::Named(type_name, type_args, id) => {
                    // User-defined Iterable: derive elem type from next() -> Option<T>.
                    // Concrete-impl method_env first; fall back to the polymorphic
                    // method_scheme_env (mirrors the method-call construction path
                    // above) for a generic struct implementing Iterable<T> generically
                    // -- e.g. `extend<T> Wrapper<T>: Iterable<T> { ... }` -- whose
                    // `next` is only registered there, not in method_env.
                    let next_ret = ctx
                        .concrete_method_with_id(type_name.as_str(), id.get(), "next")
                        .and_then(|ty| {
                            if let Type::Fun(_, ret, ..) = ty {
                                Some(ret.as_ref().clone())
                            } else {
                                None
                            }
                        })
                        .or_else(|| {
                            let (scheme, struct_tvars) = ctx.registry.method_scheme_by_id(
                                ctx.written_type_id(type_name.as_str())?,
                                "next",
                            )?;
                            let mut subst = Substitution::new();
                            for (&tv, concrete) in struct_tvars.iter().zip(type_args.iter()) {
                                subst.bind(tv, type_to_infer(concrete));
                            }
                            match subst.apply(&scheme.ty) {
                                InferType::Fun(_, ret, ..) => {
                                    let dummy = Span::new(0, 0, "");
                                    infer_type_to_type(&ret, &dummy).ok()
                                }
                                _ => None,
                            }
                        });
                    match next_ret {
                        Some(Type::Named(n, mut args, ..)) if n == "Option" && args.len() == 1 => {
                            args.remove(0)
                        }
                        _ => {
                            return Err(MetelError::internal(format!(
                                "for-in: `{type_name}` has no `next() -> Option<T>` method"
                            )));
                        }
                    }
                }
                _ => return Err(MetelError::internal("for-in over non-iterable type")),
            };
            ctx.push_scope();
            ctx.bind(&fi.binding, &fi.span, elem_ty);
            ctx.enter_loop();
            let body = construct_block(&fi.body, None, ctx)?;
            ctx.exit_loop();
            ctx.pop_scope();
            Ok(TypedStmt::ForIn(Box::new(TypedForInStmt {
                binding: fi.binding.clone(),
                binding_id: ctx.local_binding_at(&fi.span),
                mutable: fi.mutable,
                iterable,
                body,
                span: fi.span.clone(),
            })))
        }
    }
}

// arch-implements: ["arch.type-construction.requirement-6"]
pub(super) fn construct_expr(
    expr: &Expr,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let typed = construct_expr_with_input(expr, expected_ty, ctx)?;
    super::calls::note_captured_receiver(&typed, ctx);
    Ok(typed)
}

/// A closure literal (closures legality-1 to -36, RFC-0273). Out of line: it is the largest arm of `construct_expr`, and
/// expressions nest through it, so keeping it in that function's own frame made every level of nesting cost more stack.
// clippy-allow: one literal, one capability and capture analysis; splitting it would scatter that single flow.
#[allow(clippy::too_many_lines)]
#[inline(never)]
fn construct_closure_expr(
    expr: &Expr,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let Expr::Closure {
        captures,
        call_multiplicity,
        call_mutation,
        asserts_copy,
        params,
        return_type,
        body,
        span,
    } = expr
    else {
        return Err(MetelError::internal(
            "construct_closure_expr: not a closure",
        ));
    };
    if *asserts_copy && let Some(err) = super::closure_copy_assertion_error(captures, ctx) {
        return Err(err);
    }
    let (effective_multiplicity, effective_mutation) = match expected_ty {
        Some(Type::Fun(_, _, expected_multiplicity, _, expected_mutation)) => {
            (*expected_multiplicity, *expected_mutation)
        }
        _ if ctx.resolved_facts.closure_is_inferred_once(span) => {
            (crate::data::types::CallMultiplicity::Once, *call_mutation)
        }
        _ if ctx.resolved_facts.closure_is_inferred_var(span) => (
            *call_multiplicity,
            crate::data::types::CallMutation::Mutating,
        ),
        _ => (*call_multiplicity, *call_mutation),
    };
    // A literal that consumes its environment is `once` whatever slot it fills (legality-8): a slot
    // that asks for less is an error naming the capture, not a silent narrowing.
    if let Some(Type::Fun(..)) = expected_ty
        && effective_multiplicity != crate::data::types::CallMultiplicity::Once
        && let Some(name) = ctx.resolved_facts.closure_once_reason(span)
    {
        crate::pipeline::type_checking::defer_capability_diagnostic(MetelError::type_error(
            TypeErrorCode::T0027,
            super::super::closure_uses::once_required_message(name),
            span,
        ));
    }
    // A `[&var x]` capture writes through the capture, which is `var` evidence (legality-25). A
    // slot that asks for less than `var` is an error naming the capture; with no slot the literal
    // is `var` without writing it.
    let exclusive_capture = captures
        .iter()
        .find(|capture| matches!(capture, crate::data::ast::CaptureSpec::MutRef { .. }));
    if let Some(capture) = exclusive_capture
        && let Some(Type::Fun(..)) = expected_ty
        && effective_mutation != crate::data::types::CallMutation::Mutating
        && effective_multiplicity != crate::data::types::CallMultiplicity::Once
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0028,
            "a `&var` capture makes this closure `var`, and the slot it fills asks for less: \
                     take it by `[&var ...]` into a `var` or `once` function type, or capture by value",
            capture_span(capture),
        ));
    }
    let type_mutation = if exclusive_capture.is_some() {
        crate::data::types::CallMutation::Mutating
    } else {
        effective_mutation
    };
    // For an implicit (no `[...]` list) closure, this also
    // materializes the body's free Copy-typed variables as
    // `CaptureSpec::Clone` entries, each resolvable to its enclosing
    // binding's `LocalId` (metel-core#1096) — `captures` itself
    // stays empty (the AST, and every other reader of it, is
    // unaffected); only the typed IR built below sees the
    // materialized list.
    let effective_captures = verify_closure_capture_list(
        captures,
        effective_multiplicity,
        effective_mutation,
        params,
        body,
        span,
        ctx,
    )?;
    let capture_inits = construct_capture_inits(captures, *asserts_copy, ctx)?;
    let param_types: Vec<Type> = params
                .iter()
                .map(|p| {
                    p.type_ann.as_ref().map_or_else(
                        || {
                            // Pass 1 solved this parameter from the expected function type
                            // or the body (metel-core#1624).
                            ctx.resolved_facts
                                .closure_param_type(&p.span)
                                .cloned()
                                .ok_or_else(|| {
                                    MetelError::type_error(
                                        TypeErrorCode::T0002,
                                        format!(
                                            "closure parameter `{}` has no determined type; \
                                             add an annotation or give the closure an expected function type",
                                            p.name
                                        ),
                                        &p.span,
                                    )
                                })
                        },
                        |ann| {
                            resolved_to_type(&ctx.type_expr_to_infer_ctx(ann), ctx.subst, &p.span)
                        },
                    )
                })
                .collect::<Result<_, _>>()?;
    // The return type Pass 1 solved, else the written annotation. Reconstructing a generic body at a call
    // carries no Pass 1 facts, so an unannotated closure's return type is then read off its body
    // (metel-core#2085): defaulting to `()` typed `let r := g();` as `()` and `r + 1` failed as I0010.
    let known_ret = if let Some(inferred) = ctx.resolved_facts.closure_return_type(span) {
        Some(inferred.clone())
    } else {
        return_type
            .as_ref()
            .map(|ann| resolved_to_type(&ctx.type_expr_to_infer_ctx(ann), ctx.subst, span))
            .transpose()?
    };
    let use_multiplicity =
        if captures
            .iter()
            .zip(&capture_inits)
            .all(|(capture, init)| match capture {
                crate::data::ast::CaptureSpec::SharedRef { .. } => true,
                crate::data::ast::CaptureSpec::MutRef { .. } => false,
                crate::data::ast::CaptureSpec::Init { .. } => init
                    .as_ref()
                    .is_some_and(|init| ctx.registry.type_is_copy(ctx.current_module, init.ty())),
                crate::data::ast::CaptureSpec::Owned { span, .. }
                | crate::data::ast::CaptureSpec::Clone { span, .. } => ctx
                    .lookup_at(span)
                    .is_some_and(|ty| ctx.registry.type_is_copy(ctx.current_module, ty)),
            })
        {
            crate::data::types::UseMultiplicity::Copy
        } else {
            crate::data::types::UseMultiplicity::Move
        };
    let mut capture_entry_types = ctx.capture_entry_types(&effective_captures);
    for (entry, init) in capture_entry_types.iter_mut().zip(&capture_inits) {
        if let Some(init) = init {
            *entry = Some(init.ty().clone());
        }
    }
    // Construct with the entry row state. Writes and moves in the closure
    // affect its environment when called, so they cannot escape this pass.
    let entry_flow = ctx.flow.clone();
    ctx.push_scope();
    for (capture, init) in captures.iter().zip(&capture_inits) {
        if let (crate::data::ast::CaptureSpec::Init { name, span, .. }, Some(init)) =
            (capture, init)
        {
            ctx.bind(name, span, init.ty().clone());
        }
    }
    let owned_captures = captures
        .iter()
        .filter_map(|capture| match capture {
            crate::data::ast::CaptureSpec::Owned { span, .. }
            | crate::data::ast::CaptureSpec::Init { span, .. }
            | crate::data::ast::CaptureSpec::Clone { span, .. } => ctx.binding_id_at(span),
            crate::data::ast::CaptureSpec::SharedRef { .. }
            | crate::data::ast::CaptureSpec::MutRef { .. } => None,
        })
        .collect();
    let called = called_captures_of(&effective_captures, ctx);
    ctx.enter_closure(owned_captures, called);
    for (p, ty) in params.iter().zip(param_types.iter()) {
        ctx.bind(&p.name, &p.span, ty.clone());
    }
    // Without this, unmentioned type params in variant literals (e.g. the
    // E in Result::Ok inside a ()->Result<T,E>) have no hint and fail T0002.
    let body_expected = known_ret.as_ref();
    // Push the closure's own return type so an explicit `return` inside its
    // body (constructed via `construct_stmt`'s `Stmt::Return` arm) compares
    // against the closure's declared type, not whatever enclosing function's
    // return type happened to be in scope (declared-type coercions
    // such as dyn erasure and singleton coercion at `return` rely on this being
    // correct).
    let saved_return = ctx.push_return_type(known_ret.clone());
    let saved_loop_depth = ctx.push_loop_depth_reset();
    let typed_body = construct_block(body, body_expected, ctx)?;
    let ret_ty = known_ret.unwrap_or_else(|| {
        typed_body
            .tail
            .as_ref()
            .map_or_else(Type::unit, |tail| tail.ty().clone())
    });
    ctx.pop_loop_depth(saved_loop_depth);
    ctx.pop_return_type(saved_return);
    let called = ctx.exit_closure();
    ctx.pop_scope();
    ctx.flow = entry_flow;
    verify_called_captures(&called, effective_multiplicity, effective_mutation, span)?;
    let ty = Type::Fun(
        param_types,
        Box::new(ret_ty),
        effective_multiplicity,
        use_multiplicity,
        // `once var` is `once` (closures legality-29).
        if effective_multiplicity == crate::data::types::CallMultiplicity::Once {
            crate::data::types::CallMutation::Reading
        } else {
            type_mutation
        },
    );
    Ok(TypedExpr::Closure {
        capture_ids: ctx.capture_local_ids(&effective_captures),
        capture_entry_types,
        capture_inits,
        captures: effective_captures,
        call_multiplicity: effective_multiplicity,
        call_mutation: effective_mutation,
        params: params.clone(),
        param_ids: ctx.param_local_ids(params),
        return_type: return_type.clone(),
        body: typed_body,
        ty,
        span: span.clone(),
    })
}

/// Construct an expression, building a pipeline stage's input before the stage itself.
fn construct_expr_with_input(
    expr: &Expr,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    if let Some((span, input)) = &ctx.prepared_pipeline_input
        && span == expr.span()
    {
        return Ok(input.clone());
    }
    let Expr::MethodCall {
        input_first: true,
        args,
        ..
    } = expr
    else {
        return construct_expr_inner(expr, expected_ty, ctx);
    };
    let input = &args[0];
    if ctx
        .prepared_pipeline_input
        .as_ref()
        .is_some_and(|(span, _)| span == input.span())
    {
        // Keyword binding rebuilds the same call with the same input.
        return construct_expr_inner(expr, expected_ty, ctx);
    }
    let hint = ctx
        .resolved_facts
        .definition_expression_types()
        .get(input.span())
        .and_then(|inferred| resolved_to_type(inferred, ctx.subst, input.span()).ok());
    let typed_input = construct_expr(input, hint.as_ref(), ctx)?;
    if !matches!(typed_input.ty(), Type::MutReference(_)) {
        ctx.note_consumed(&typed_input);
    }
    let outer = ctx
        .prepared_pipeline_input
        .replace((input.span().clone(), typed_input));
    let result = construct_expr_inner(expr, expected_ty, ctx);
    ctx.prepared_pipeline_input = outer;
    result
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn construct_expr_inner(
    expr: &Expr,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    match expr {
        Expr::Literal(lit, span) => ctx.construct_literal_expr(lit, expected_ty, span, false),
        Expr::ParamAbsent { operand, span } => Ok(TypedExpr::UnaryOp(
            crate::data::ast::UnaryOp::Absent,
            Box::new(construct_expr(operand, None, ctx)?),
            Type::Boolean,
            span.clone(),
        )),
        Expr::UseDefaults(_) => Err(MetelError::internal(
            "a call's final `..` reached construction unbound",
        )),
        Expr::Ident(name, span) => {
            if let Some(ty) = ctx.lookup_at(span).cloned() {
                // RFC-0137 slice 2 (metel-core#858): a binding with a field moved
                // out reads at its narrowed residual type from that point on.
                let ty = ctx.narrowed_type(&ctx.flow_root_at(span)).unwrap_or(ty);
                return Ok(TypedExpr::Ident(
                    name.clone(),
                    ctx.binding_id_at(span),
                    ty,
                    span.clone(),
                ));
            }
            if ctx.can_be_unqualified_variant(name) {
                return resolve_unqualified_variant_expr(name, expected_ty, span, ctx);
            }
            // #736: `name` may be a real, checked declaration -- a generic
            // function's own scheme is deliberately kept out of `ctx.env`
            // (see the `GenericClosure` construction above for why: call
            // sites resolve it through `scheme_ids` instead), so a bare,
            // non-call reference to it reaches here. It genuinely exists;
            // `undefined name` would be a lie. Generic functions are
            // call-only today (`functions.md`'s first-class-functions
            // carve-out; RFC-0138 proposes lifting this) -- say so instead.
            if let Some(scheme) = ctx.scheme_at(span)
                && !scheme.quantified_vars.is_empty()
            {
                // metel-core#736 / RFC-0138 §4: a concrete expected type here
                // (a higher-order call argument whose own parameter position is
                // monomorphic, or an explicitly-annotated `let`) instantiates
                // this one reference once, at this one use site -- rank-1, not
                // let-polymorphism, so no `GenericClosure`/`fn_table` lookup is
                // needed: `instantiate_scheme_for_call` (the same helper a
                // direct call already uses) unifies `expected_ty`'s own param
                // types against the scheme exactly as if they were argument
                // types.
                if let Some(Type::Fun(expected_params, ..)) = expected_ty {
                    let arity_matches = matches!(
                        &scheme.ty,
                        InferType::Fun(p, ..) if p.len() == expected_params.len()
                    );
                    if arity_matches {
                        let arg_types: Vec<&Type> = expected_params.iter().collect();
                        if let Ok((concrete, var_map)) = instantiate_scheme_for_call(
                            scheme,
                            &arg_types,
                            span,
                            &mut ctx.type_var_gen,
                            ctx.registry,
                            ctx.current_module,
                        ) {
                            check_fun_call_bounds(
                                name,
                                scheme,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                                ctx.identity.binding_spans,
                            )?;
                            check_scheme_bounds(
                                name,
                                scheme,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                                ctx.identity.binding_spans,
                            )?;
                            check_fun_call_assoc_eq(
                                name,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                            )?;
                            check_fun_call_aspect_arguments(
                                name,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                            )?;
                            check_scheme_assoc_eq(
                                name,
                                scheme,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                            )?;
                            check_scheme_aspect_arguments(
                                name,
                                scheme,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                            )?;
                            check_fun_call_neg_bounds(
                                name,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                            )?;
                            check_scheme_neg_bounds(
                                name,
                                scheme,
                                &var_map,
                                span,
                                ctx.registry,
                                ctx.current_module,
                                ctx.identity.binding_spans,
                            )?;
                            return Ok(TypedExpr::Ident(
                                name.clone(),
                                ctx.binding_id_at(span),
                                concrete,
                                span.clone(),
                            ));
                        }
                    }
                }
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!(
                        "generic function `{name}` cannot be referenced except by \
                             direct call; a generic function is not yet a first-class \
                             value (RFC-0138)"
                    ),
                    span,
                ));
            }
            let message = match ctx.get_struct_fields(name) {
                Some(fields) => {
                    crate::pipeline::type_checking::inference::expressions::struct_name_as_value(
                        name,
                        fields.is_empty(),
                    )
                }
                None => format!("undefined name `{name}`"),
            };
            Err(MetelError::type_error(TypeErrorCode::T0003, message, span))
        }
        Expr::ResolvedPath {
            resolved,
            original,
            symbol_id,
            span,
        } => {
            let ty = ctx.lookup_resolved(*symbol_id).cloned().ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("undefined name `{}`", original.join("::")),
                    span,
                )
            })?;
            // A normalized module-qualified path resolves straight to a global;
            // the identity walk runs pre-normalization and never sees this node,
            // so take the id from the path itself (#1052).
            let binding = symbol_id.map(crate::identity::BindingId::Global);
            Ok(TypedExpr::Ident(
                resolved.clone(),
                binding,
                ty,
                span.clone(),
            ))
        }
        Expr::BinOp(lhs, op, rhs, span) => construct_binop(lhs, op, rhs, span, ctx),
        // RFC-0223: a keyword argument has the type of its value; the call that holds it binds it to
        // a parameter.
        Expr::NamedArg { value, .. } => construct_expr(value, expected_ty, ctx),
        Expr::UnaryOp(op, operand, span) => {
            // For negation, propagate expected_ty to the operand so `-100` in
            // `let x: i8 = -100` resolves to i8. Unsigned targets are excluded:
            // negation of an unsigned value is a type error that must stay detectable.
            let inner_hint = if matches!(op, UnaryOp::Neg) {
                match expected_ty {
                    Some(Type::U8 | Type::U16 | Type::U32 | Type::U64) => None,
                    other => other,
                }
            } else {
                None
            };
            construct_unaryop(op, operand, span, inner_hint, ctx)
        }
        Expr::RecordLiteral {
            fields,
            spread,
            span,
        } => {
            let expected_record = match expected_ty {
                Some(Type::Record(fields)) => Some(fields),
                _ => None,
            };
            let mut typed_fields = Vec::with_capacity(fields.len());
            for (name, expr) in fields {
                let hint = expected_record.and_then(|expected_fields| {
                    expected_fields
                        .iter()
                        .find(|(expected_name, _)| expected_name == name)
                        .map(|(_, ty)| ty)
                });
                let value = construct_expr(expr, hint, ctx)?;
                let value = match hint {
                    Some(hint) => maybe_dyn_coerce(hint, value, expr.span(), ctx)?,
                    None => value,
                };
                typed_fields.push((name.clone(), value));
            }
            let typed_spread = spread
                .as_ref()
                .map(|(expr, index, _)| Ok((Box::new(construct_expr(expr, None, ctx)?), *index)))
                .transpose()?;
            let mut result_fields = if let Some((spread, _)) = &typed_spread {
                // A spread through a reference spreads the referent's row (RFC-0178).
                match peel_type_references(spread.ty()) {
                    Type::Record(fields)
                    | Type::OpenRecord { fields, .. }
                    | Type::Residual { fields, .. } => fields.clone(),
                    Type::Named(name, args, nominal_id) => {
                        let id = nominal_id.get().or_else(|| ctx.written_type_id(name));
                        let raw_fields = id
                            .and_then(|id| ctx.registry.raw_struct_env().get(&id))
                            .ok_or_else(|| {
                            MetelError::internal(format!(
                                "missing fields for record spread `{name}`"
                            ))
                        })?;
                        let mut remap = Substitution::new();
                        if let Some(params) =
                            id.and_then(|id| ctx.registry.raw_struct_type_params().get(&id))
                        {
                            for (&param, arg) in params.iter().zip(args) {
                                remap.bind(param, type_to_infer(arg));
                            }
                        }
                        raw_fields
                            .iter()
                            .map(|field| {
                                Ok((
                                    field.name.clone(),
                                    infer_type_to_type(&remap.apply(&field.ty), span)?,
                                ))
                            })
                            .collect::<Result<Vec<_>, MetelError>>()?
                    }
                    _ => Vec::new(),
                }
            } else {
                Vec::new()
            };
            // RFC-0191: a written label the spread already has replaces that field (same type, same
            // row); any other is an addition.
            for (name, expr) in &typed_fields {
                match result_fields
                    .iter_mut()
                    .find(|(existing, _)| existing == name)
                {
                    Some(slot) => slot.1 = expr.ty().clone(),
                    None => result_fields.push((name.clone(), expr.ty().clone())),
                }
            }
            result_fields
                .sort_by(|(left, _), (right, _)| crate::data::types::label_cmp(left, right));
            let open_tail = typed_spread
                .as_ref()
                .and_then(|(spread, _)| spread.ty().row_tail())
                .cloned()
                .map(Box::new);
            let ty = if let Some(expected_fields) = expected_record {
                Type::Record(expected_fields.clone())
            } else {
                Type::with_row_tail(result_fields, open_tail)
            };
            Ok(TypedExpr::RecordLiteral {
                fields: typed_fields,
                spread: typed_spread,
                ty,
                span: span.clone(),
            })
        }
        Expr::Array(elems, span) => {
            if elems.is_empty() {
                let ty = expected_ty.cloned().ok_or_else(|| {
                    MetelError::type_error(
                        TypeErrorCode::T0002,
                        "cannot infer element type of empty array; add a type annotation",
                        span,
                    )
                })?;
                return Ok(TypedExpr::Array(vec![], ty, span.clone()));
            }
            // When the expected type is SizedArray, validate element count and use that type.
            if let Some(Type::SizedArray(expected_elem, n)) = expected_ty {
                if elems.len() as u64 != *n {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        format!("expected array of {} element(s), got {}", n, elems.len()),
                        span,
                    ));
                }
                let typed: Vec<TypedExpr> = elems
                    .iter()
                    .map(|e| {
                        let typed = construct_expr(e, Some(expected_elem.as_ref()), ctx)?;
                        // RFC-0008 §6: an array element declared `dyn Aspect`
                        // needs the same coercion any other hinted site gets.
                        maybe_dyn_coerce(expected_elem.as_ref(), typed, e.span(), ctx)
                    })
                    .collect::<Result<_, _>>()?;
                let ty = Type::SizedArray(expected_elem.clone(), *n);
                return Ok(TypedExpr::Array(typed, ty, span.clone()));
            }
            // When expected type is Array(T), propagate element type hint.
            if let Some(Type::Array(expected_elem)) = expected_ty {
                let typed: Vec<TypedExpr> = elems
                    .iter()
                    .map(|e| {
                        let typed = construct_expr(e, Some(expected_elem.as_ref()), ctx)?;
                        maybe_dyn_coerce(expected_elem.as_ref(), typed, e.span(), ctx)
                    })
                    .collect::<Result<_, _>>()?;
                let ty = Type::Array(expected_elem.clone());
                return Ok(TypedExpr::Array(typed, ty, span.clone()));
            }
            let typed: Vec<TypedExpr> = elems
                .iter()
                .map(|e| construct_expr(e, None, ctx))
                .collect::<Result<_, _>>()?;
            let elem_tys: Vec<Type> = typed.iter().map(|elem| elem.ty().clone()).collect();
            let elem_ty = super::patterns::merge_branch_types(&elem_tys, span);
            // RFC-0053/RFC-0177: a literal owns its elements and retains its
            // statically known length. Coercion to `[T]` is inserted only when
            // an enclosing use site explicitly requires the view type.
            let ty = Type::SizedArray(Box::new(elem_ty), elems.len() as u64);
            Ok(TypedExpr::Array(typed, ty, span.clone()))
        }
        Expr::RepeatArray(elem, n, span) => {
            let elem_hint: Option<&Type> = match expected_ty {
                Some(Type::SizedArray(elem_ty, _) | Type::Array(elem_ty)) => Some(elem_ty.as_ref()),
                _ => None,
            };
            let typed_elem = construct_expr(elem, elem_hint, ctx)?;
            let elem_ty = typed_elem.ty().clone();
            // `[e; N]` with `N > 1` duplicates `e` without running any `clone`, so the element must be
            // `Copy` (RFC-0206, metel-core#1817).
            if *n > 1
                && !matches!(elem_ty, Type::Never)
                && !ctx.registry.type_is_copy(ctx.current_module, &elem_ty)
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!(
                        "`[e; {n}]` repeats its element without cloning it, so `{elem_ty}` must be `Copy`; write the elements out or use `.clone()` for each"
                    ),
                    span,
                ));
            }
            let ty = Type::SizedArray(Box::new(elem_ty), *n);
            Ok(TypedExpr::RepeatArray(
                Box::new(typed_elem),
                *n,
                ty,
                span.clone(),
            ))
        }
        Expr::Call {
            callee,
            type_args,
            args,
            span,
            input_first,
        } if super::calls::construction_of(callee, ctx).is_some() => {
            // RFC-0100 (metel-core#2199/#2201): a call that constructs is checked ahead of the
            // keyword-call arm below, which assumes any callee it sees is a function value with
            // declared parameter names. `construct_call` builds the brace literal it is
            // equivalent to, so the raw, unrewritten arguments pass straight through.
            construct_call(
                callee,
                type_args,
                args,
                span,
                expected_ty,
                ctx,
                *input_first,
            )
        }
        Expr::Call {
            callee,
            type_args,
            args,
            span,
            input_first,
        } if super::super::keyword_binding::has_keyword(args)
            && keyword_callee_is_defined(callee, ctx) =>
        {
            // RFC-0223: construct the ordinary positional call the keyword call is equivalent to.
            let names = ctx
                .identity
                .binding_spans
                .get(callee.span())
                .and_then(|binding| ctx.identity.binding_spans.callee_params(binding));
            let defaults = ctx
                .identity
                .binding_spans
                .get(callee.span())
                .and_then(|binding| ctx.identity.binding_spans.callee_defaults(binding));
            let methods = ctx.identity.binding_spans.method_params();
            let positional = super::super::keyword_binding::positional_for_call(
                callee, args, span, names, defaults, &methods,
            )?;
            let callee = super::super::keyword_binding::callee_calling(
                callee,
                positional.companion.as_deref(),
            );
            let call = construct_call(
                &callee,
                type_args,
                &positional.args,
                span,
                expected_ty,
                ctx,
                *input_first,
            )?;
            if let TypedExpr::Call { args, .. } = &call {
                for arg in args {
                    ctx.note_consumed(arg);
                }
            }
            Ok(in_written_order(
                call,
                positional.written_to_param.as_deref(),
            ))
        }
        Expr::Call {
            callee,
            type_args,
            args,
            span,
            input_first,
        } => {
            let call = construct_call(
                callee,
                type_args,
                args,
                span,
                expected_ty,
                ctx,
                *input_first,
            )?;
            // RFC-0137 slice 2: a by-value argument that is a partial move of a
            // struct field narrows the base binding from here on.
            if let TypedExpr::Call { args, .. } = &call {
                for arg in args {
                    ctx.note_consumed(arg);
                }
            }
            Ok(call)
        }
        Expr::Index {
            object,
            index,
            span,
        } => {
            let typed_obj = construct_expr(object, None, ctx)?;
            let typed_idx = construct_expr(index, Some(&Type::U64), ctx)?;
            if typed_idx.ty() != &Type::U64 {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!(
                        "array index must be u64, got {}; use `expr as u64`",
                        typed_idx.ty()
                    ),
                    span,
                ));
            }
            if matches!(peel_type_references(typed_obj.ty()), Type::SizedArray(_, 0))
                && matches!(
                    index.as_ref(),
                    Expr::Literal(Literal::Int(_) | Literal::SizedInt { .. }, _)
                )
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0001,
                    "cannot index an empty fixed-size array with a literal index",
                    span,
                ));
            }
            let elem_ty = match peel_type_references(typed_obj.ty()) {
                Type::Array(elem) | Type::SizedArray(elem, _) => *elem.clone(),
                _ => {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        "indexed value is not an array",
                        span,
                    ));
                }
            };
            Ok(TypedExpr::Index {
                object: Box::new(typed_obj),
                index: Box::new(typed_idx),
                ty: elem_ty,
                span: span.clone(),
            })
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
            span,
        } => {
            let condition = construct_expr(condition, None, ctx)?;

            // metel-core#958: fork each arm's row-narrowing move state from the
            // pre-`if` state and join (union) afterward — Pass 2's counterpart of
            // the `Expr::If` fork/join in `inference/expressions.rs`.
            let entry_flow = ctx.flow.clone();
            let then_branch = construct_block(then_branch, expected_ty, ctx)?;
            let then_flow = std::mem::replace(&mut ctx.flow, entry_flow.clone());
            let mut joined_flow = entry_flow.clone();
            joined_flow.union_from(&then_flow);

            let (else_branch, ty) = match else_branch {
                Some(eb) => {
                    let typed_else = construct_block(eb, expected_ty, ctx)?;
                    joined_flow.union_from(&ctx.flow);
                    // RFC-0078: prefer whichever branch's type isn't `!` — a
                    // diverging branch (e.g. a `return`-only `then`) must not mask
                    // the other branch's real type; only `!` if both diverge.
                    let ty = merge_branch_types(
                        &[
                            block_result_type(&then_branch),
                            block_result_type(&typed_else),
                        ],
                        span,
                    );
                    (Some(typed_else), ty)
                }
                None => (None, Type::unit()),
            };
            ctx.flow = joined_flow;
            Ok(TypedExpr::If {
                condition: Box::new(condition),
                then_branch,
                else_branch,
                ty,
                span: span.clone(),
            })
        }
        Expr::Assign {
            target,
            op,
            value,
            span,
        } => {
            // RFC-0110 §4.2: bare assignment to an identifier rebinds. The value's
            // expected type is simply the binding's own type — no peeling. Writing
            // through is spelled `*p = v` (AssignTarget::Deref), one `*` per layer.
            let value_hint: Option<Type> = match target {
                AssignTarget::Ident(_, target_span) => ctx.lookup_at(target_span).cloned(),
                AssignTarget::Deref { object, .. } => match construct_expr(object, None, ctx) {
                    Ok(o) => match o.ty() {
                        Type::MutReference(inner) => Some((**inner).clone()),
                        _ => None,
                    },
                    Err(_) => None,
                },
                _ => None,
            };
            if matches!(target, AssignTarget::Deref { .. })
                && matches!(value_hint, Some(Type::Dyn { .. }))
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0006,
                    "cannot replace the entire value through an erased borrow",
                    span,
                ));
            }
            let typed_value = construct_expr(value, value_hint.as_ref(), ctx)?;
            // RFC-0008 §6: reassigning an existing `dyn Aspect` binding needs
            // the same coercion its original `let`/`var` got.
            let typed_value = match &value_hint {
                Some(h) => maybe_dyn_coerce(h, typed_value, span, ctx)?,
                None => typed_value,
            };
            let typed_place = assign_target_to_typed_place(target, ctx)?;
            let _ = typed_place_ty(&typed_place, ctx, span)?;
            // RFC-0137 slice 2: the RHS may itself partially move a struct field
            // (`a.f := b.f`); then assigning `a.f` widens `a`'s type back by
            // reinitializing that place.
            ctx.note_consumed(&typed_value);
            ctx.note_reassigned(&typed_place);
            Ok(TypedExpr::Assign {
                target: typed_place,
                op: op.clone(),
                value: Box::new(typed_value),
                ty: Type::unit(),
                span: span.clone(),
            })
        }
        Expr::FieldAccess {
            object,
            field,
            span,
        } => {
            let typed_obj = construct_expr(object, None, ctx)?;
            let peeled = peel_type_references(typed_obj.ty());
            // RFC-0137 (metel-core#857): a Residual resolves field access exactly like
            // Record does -- directly from its own field list.
            if let Type::Record(fields)
            | Type::OpenRecord { fields, .. }
            | Type::Residual { fields, .. } = peeled
            {
                let field_ty = fields
                    .iter()
                    .find(|(name, _)| name == field)
                    .map(|(_, ty)| ty.clone())
                    .ok_or_else(|| {
                        MetelError::internal(format!("no field `{field}` on {peeled}"))
                    })?;
                return Ok(TypedExpr::FieldAccess {
                    object: Box::new(typed_obj),
                    field: field.clone(),
                    // Structural record / residual bases have no nominal owner,
                    // so no `FieldId` (row labels are `LabelId`, ADR-0054).
                    field_id: None,
                    ty: field_ty,
                    span: span.clone(),
                });
            }
            let (struct_name, type_args, nominal_id) = match peeled {
                Type::Named(name, args, id) => (name.clone(), args.clone(), id.clone()),
                t => {
                    return Err(MetelError::internal(format!(
                        "field access on non-struct type {t}"
                    )));
                }
            };
            // metel-core#1222: prefer the identity the value's own type already
            // carries over a bare-name re-lookup, which conflates same-named
            // structs declared in different modules.
            let struct_id = nominal_id
                .get()
                .or_else(|| ctx.written_type_id(&struct_name));
            let field_ty = if let Some(type_params) =
                struct_id.and_then(|id| ctx.registry.raw_struct_type_params().get(&id))
            {
                // Generic struct: look up raw InferType field, build remap, apply, convert.
                let raw_fields = struct_id
                    .and_then(|id| ctx.registry.raw_struct_env().get(&id))
                    .ok_or_else(|| {
                        MetelError::internal(format!("missing raw fields for `{struct_name}`"))
                    })?;
                let raw_ty = raw_fields
                    .iter()
                    .find(|entry| entry.name == *field)
                    .map(|entry| entry.ty.clone())
                    .ok_or_else(|| {
                        MetelError::internal(format!("no field `{field}` on `{struct_name}`"))
                    })?;
                let mut remap = Substitution::new();
                for (&tp, arg) in type_params.iter().zip(type_args.iter()) {
                    remap.bind(tp, type_to_infer(arg));
                }
                infer_type_to_type(&remap.apply(&raw_ty), span)?
            } else if let Some(raw_fields) =
                struct_id.and_then(|id| ctx.registry.raw_struct_env().get(&id))
            {
                // Non-generic struct with a resolved declaration identity
                // (#1222): look up by `SymbolId`, not by bare name --
                // `ConstructCtx::struct_scopes`'s global scope collapses
                // same-named structs from different modules into one slot.
                let raw_ty = raw_fields
                    .iter()
                    .find(|entry| entry.name == *field)
                    .map(|entry| entry.ty.clone())
                    .ok_or_else(|| {
                        MetelError::internal(format!("no field `{field}` on `{struct_name}`"))
                    })?;
                infer_type_to_type(&ctx.subst.apply(&raw_ty), span)?
            } else {
                ctx.get_struct_fields(&struct_name)
                    .and_then(|fs| fs.iter().find(|(name, _, _)| name == field))
                    .map(|(_, ty, _)| ty.clone())
                    .ok_or_else(|| {
                        MetelError::internal(format!("no field `{field}` on `{struct_name}`"))
                    })?
            };
            let field_id = ctx.field_id_for(typed_obj.ty(), field);
            Ok(TypedExpr::FieldAccess {
                object: Box::new(typed_obj),
                field: field.clone(),
                field_id,
                ty: field_ty,
                span: span.clone(),
            })
        }
        Expr::MethodCall {
            receiver,
            method,
            type_args,
            args,
            span,
            input_first,
        } if super::super::keyword_binding::has_keyword(args) => {
            // RFC-0223: construct the ordinary positional method call the keyword call is equivalent to.
            let methods = ctx.identity.binding_spans.method_params();
            // Methods of one name that declare different names are told apart by the receiver's type.
            let head = if super::super::keyword_binding::method_needs_receiver(method, &methods) {
                let typed_receiver = construct_expr(receiver, None, ctx)?;
                let receiver_ty = peel_type_references(typed_receiver.ty());
                let named = match receiver_ty {
                    Type::Named(name, ..) => Some(name.as_str()),
                    _ => None,
                };
                super::super::keyword_binding::receiver_head(named, &receiver_ty.to_string())
            } else {
                None
            };
            let positional = super::super::keyword_binding::positional_for_method(
                method,
                args,
                span,
                &methods,
                head.as_deref(),
            )?;
            let call = construct_expr(
                &Expr::MethodCall {
                    input_first: *input_first,
                    receiver: receiver.clone(),
                    method: positional.companion.unwrap_or_else(|| method.clone()),
                    type_args: type_args.clone(),
                    args: positional.args,
                    span: span.clone(),
                },
                expected_ty,
                ctx,
            )?;
            Ok(in_written_order(
                call,
                positional.written_to_param.as_deref(),
            ))
        }
        Expr::MethodCall {
            receiver,
            method,
            type_args,
            args,
            span,
            input_first,
        } => {
            let order = crate::data::typed_ast::CallOrder::from_input_first(*input_first);
            let typed_receiver = construct_expr(receiver, None, ctx)?;
            // Peel references before the builtin-pattern gate, matching what the
            // scheme-based path below already does and what
            // `builtin_pattern_method_expr` itself checks. Without this, `.len()`
            // on a `&T[]` fell past the builtin and into the scheme lookup, which
            // has no entry for it, so the diagnostic claimed the method did not
            // exist on arrays at all (#314).
            //
            // `args.is_empty()` guards the *construction* below, not the builtin
            // match: every builtin pattern is nullary, so a call with arguments can
            // never match one, and constructing its arguments here only to discard
            // them advances `ctx.gen` — the shared TypeVar generator — a second
            // time before the real path constructs them again. That shifts `?tN`
            // numbering for everything downstream (#307).
            if args.is_empty()
                && matches!(
                    peel_type_references(typed_receiver.ty()),
                    Type::Array(_) | Type::SizedArray(_, _)
                )
            {
                let typed_args: Vec<TypedExpr> = args
                    .iter()
                    .map(|arg| construct_expr(arg, None, ctx))
                    .collect::<Result<_, _>>()?;
                if let Some(result) =
                    builtin_pattern_method_expr(typed_receiver.clone(), method, typed_args, span)
                {
                    return result;
                }
            }
            // Resolve explicit method type args once.
            let explicit_method_tys: Option<Vec<Type>> = if type_args.is_empty() {
                None
            } else {
                Some(
                    type_args
                        .iter()
                        // A generic caller's own type parameter, solved through the rebuilt body's
                        // substitution (`w.with::<U>()`, metel-core#2500).
                        .map(|te| {
                            resolved_to_type(&ctx.type_expr_to_infer_ctx(te), ctx.subst, span)
                        })
                        .collect::<Result<_, _>>()?,
                )
            };

            // Resolve the method's function type and construct the arguments.
            if let Type::Array(elem) | Type::SizedArray(elem, _) =
                peel_type_references(typed_receiver.ty())
            {
                let candidates = ctx
                    .registry
                    .array_method_scheme_variants_for(method)
                    .to_vec();
                if candidates.is_empty() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!("no method `{method}` on array type"),
                        span,
                    ));
                }
                let receiver_type_args = [elem.as_ref().clone()];
                let GenericMethodCall {
                    ty: method_fun_ty,
                    args: typed_args,
                    aspect: winning_aspect,
                    type_arguments,
                    ..
                } = resolve_generic_method_call(
                    &candidates,
                    &receiver_type_args,
                    explicit_method_tys.as_deref(),
                    expected_ty,
                    args,
                    method,
                    span,
                    ctx,
                )?;
                if matches!(
                    ctx.registry.array_method_receiver_kind(method),
                    Some(crate::data::ast::ReceiverKind::RefMut)
                ) && !type_chain_provides_mut_access(typed_receiver.ty())
                {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0008,
                        format!(
                            "cannot call `&var self` method `{method}` through shared receiver"
                        ),
                        span,
                    ));
                }
                let ret_ty = match method_fun_ty {
                    Type::Fun(_, ret, ..) => *ret,
                    _ => return Err(MetelError::internal("array method type is not a function")),
                };
                let dispatch = dispatch_for_resolved_method(ctx, winning_aspect.as_deref());
                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: typed_args,
                    ty: ret_ty,
                    impl_site: None,
                    dispatch,
                    type_arguments,
                    span: span.clone(),
                });
            }

            // The `Clone` a `Copy` brand provides for its residual (RFC-0211 rule 1): the residual is `Copy`,
            // so the clone is the copy the runtime performs. Inference has already rejected any other case.
            if method == "clone"
                && args.is_empty()
                && let residual @ Type::Residual { .. } = peel_type_references(typed_receiver.ty())
            {
                let ty = residual.clone();
                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: Vec::new(),
                    ty,
                    impl_site: None,
                    dispatch: MethodDispatch::Dynamic,
                    type_arguments: Vec::new(),
                    span: span.clone(),
                });
            }

            // A record receiver dispatches through the impls whose target is a record
            // type (RFC-0121 §3): each candidate's receiver var carries the impl's row
            // condition, so `resolve_generic_method_call` keeps the ones this record
            // satisfies.
            if matches!(
                peel_type_references(typed_receiver.ty()),
                Type::Record(_)
                    | Type::Residual { .. }
                    | Type::OpenRecord { .. }
                    | Type::SymbolicRow { .. }
            ) && !ctx
                .registry
                .record_method_scheme_variants_for(method)
                .is_empty()
            {
                return construct_record_method_call(
                    typed_receiver,
                    method,
                    args,
                    explicit_method_tys.as_deref(),
                    expected_ty,
                    span,
                    ctx,
                    order,
                );
            }

            if matches!(peel_type_references(typed_receiver.ty()), Type::Never) {
                // Receiver's type is unknowable -- e.g. `construct_generic_body`'s
                // call-time reconstruction sampling an empty collection's element
                // type (issue #271), or a genuinely diverging receiver expression.
                // Either way nothing here actually runs, but construction must
                // still produce a valid typed node: skip static method resolution
                // and defer to runtime dynamic dispatch, which resolves by the
                // receiver's real value/kind (see `eval_method_call_expr`), not by
                // this placeholder type.
                let typed_args = args
                    .iter()
                    .map(|a| construct_expr(a, None, ctx))
                    .collect::<Result<_, _>>()?;
                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: typed_args,
                    ty: Type::Never,
                    impl_site: None,
                    dispatch: crate::data::typed_ast::MethodDispatch::Dynamic,
                    type_arguments: Vec::new(),
                    span: span.clone(),
                });
            }
            // `dyn Aspect` receiver (RFC-0008 slice 2): mirrors the bounded-TypeVar
            // slow path Pass 1 already has (`inference.rs`'s own `InferType::Dyn`
            // arm) but working in concrete `Type`s, the way Pass 2 construction
            // does everywhere else. Object safety already guarantees no `Self`/
            // associated type outside receiver position, so the only substitution
            // needed is the aspect's own generic params against this `dyn
            // Aspect`'s type args. `dispatch: MethodDispatch::Dynamic` here is
            // deliberate, not a placeholder to fix later — elaboration (a later,
            // separate pass) resolves it to `Aspect { aspect_id }` by inspecting
            // the receiver's own `Type::Dyn`, the same way the concrete-struct
            // fast path below defers to elaboration too.
            if let Type::Dyn {
                aspect,
                type_args,
                aspect_id,
            } = peel_type_references(typed_receiver.ty())
            {
                let aspect = aspect.clone();
                let (method_aspect, entry, method_def) = ctx
                    .registry
                    .erased_aspect_method(ctx.current_module, &aspect, *aspect_id, method)
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("no unambiguous method `{method}` on `dyn {aspect}`"),
                            span,
                        )
                    })?;
                if !method_def.generics.is_empty() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!(
                            "generic method `{method}` is excluded from `dyn {aspect}` dispatch"
                        ),
                        span,
                    ));
                }
                let aspect_generics = entry.generics.len();
                let type_args = if method_aspect == *aspect_id {
                    type_args.clone()
                } else {
                    let root: Vec<_> = type_args.iter().map(type_to_infer).collect();
                    ctx.registry
                        .erased_super_arguments(
                            ctx.current_module,
                            &aspect,
                            *aspect_id,
                            &root,
                            method_aspect,
                        )
                        .unwrap_or_default()
                        .iter()
                        .map(|ty| infer_type_to_type(ty, span))
                        .collect::<Result<Vec<_>, _>>()?
                };
                let mut local_subst = Substitution::new();
                // The aspect's own parameters come first in the method's declared list; each
                // takes the type argument at its position.
                let mut generics_map: HashMap<TypeParamId, TypeVar> = HashMap::new();
                let declared = ctx
                    .identity
                    .binding_spans
                    .declared_type_params(&method_def.span);
                for ((_, id), arg_ty) in declared.iter().take(aspect_generics).zip(type_args.iter())
                {
                    let tv = ctx.type_var_gen.fresh();
                    generics_map.insert(*id, tv);
                    local_subst.bind(tv, type_to_infer(arg_ty));
                }
                let generic_scope = GenericScope::ById {
                    spans: ctx.identity.binding_spans,
                    vars: &generics_map,
                    names: None,
                };

                let assoc_ctx = AssocResolveCtx {
                    registry: ctx.registry,
                    current_module: &entry.declaring_module,
                    current_aspect: None,
                    local_types: &[],
                };
                let declared_params: Vec<&Param> = method_def
                    .params
                    .iter()
                    .filter(|p| p.name != "self")
                    .collect();
                if args.len() != declared_params.len() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0004,
                        format!(
                            "`{aspect}::{method}` expects {} argument(s), got {}",
                            declared_params.len(),
                            args.len()
                        ),
                        span,
                    ));
                }
                let mut typed_args = Vec::with_capacity(args.len());
                for (arg_expr, param) in args.iter().zip(declared_params.iter()) {
                    let expected = param
                        .type_ann
                        .as_ref()
                        .map(|ann| {
                            let infer_ty = type_expr_to_infer_by_identity(
                                ann,
                                generic_scope,
                                None,
                                &assoc_ctx,
                            );
                            resolved_to_type(&infer_ty, &local_subst, span)
                        })
                        .transpose()?;
                    let typed = construct_expr(arg_expr, expected.as_ref(), ctx)?;
                    typed_args.push(match expected {
                        Some(expected) => maybe_dyn_coerce(&expected, typed, arg_expr.span(), ctx)?,
                        None => typed,
                    });
                }

                // No mutable-access guard here, unlike the array fast path
                // below: Pass 1 (`inference.rs`'s own `InferType::Dyn` arm)
                // already checked this, with the binding-mutability fallback
                // (`lookup_for_write`) for a bare owned receiver that the
                // array path's simpler `type_chain_provides_mut_access`-only
                // check doesn't have -- mirroring the concrete-struct fast
                // path just below, which likewise trusts Pass 1 and re-checks
                // nothing here.
                let ret_ty = match &method_def.return_type {
                    Some(rt) => {
                        let infer_ty =
                            type_expr_to_infer_by_identity(rt, generic_scope, None, &assoc_ctx);
                        resolved_to_type(&infer_ty, &local_subst, span)?
                    }
                    None => Type::unit(),
                };

                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: typed_args,
                    ty: ret_ty,
                    impl_site: None,
                    dispatch: method_aspect.map_or(MethodDispatch::Dynamic, |aspect_id| {
                        MethodDispatch::Aspect { aspect_id }
                    }),
                    type_arguments: Vec::new(),
                    span: span.clone(),
                });
            }

            // RFC-0121 §3 (`spec.types.generics.row-conditional-impls.legality-2`): a
            // nominal record's own (brand-keyed) impls are checked first; only when
            // none provides this method does a record-target impl whose row its fields
            // satisfy apply.
            if let named @ Type::Named(name, _, id) = peel_type_references(typed_receiver.ty())
                && ctx
                    .concrete_method_with_id(name, id.get(), method.as_str())
                    .is_none()
                && ctx
                    .registry
                    .method_scheme_variants_for(ctx.current_module, name, method)
                    .is_empty()
                && ctx
                    .registry
                    .record_method_variant_for(ctx.current_module, method, &type_to_infer(named))
                    .is_some()
            {
                return construct_record_method_call(
                    typed_receiver,
                    method,
                    args,
                    explicit_method_tys.as_deref(),
                    expected_ty,
                    span,
                    ctx,
                    order,
                );
            }

            // `x.clone()` on `&&U` clones the `&U` it points at, not the `U` (Rust's method probing finds
            // `<&U as Clone>::clone` first): a shared reference is `Clone` for every referent, the clone
            // being another reference (RFC-0206 section 2; metel-core#1929). One layer is dropped.
            if method == "clone"
                && args.is_empty()
                && let Type::Reference(outer) = typed_receiver.ty()
                && matches!(outer.as_ref(), Type::Reference(_))
            {
                let ty = outer.as_ref().clone();
                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: Vec::new(),
                    ty,
                    impl_site: None,
                    dispatch: MethodDispatch::Dynamic,
                    type_arguments: Vec::new(),
                    span: span.clone(),
                });
            }

            // A callable aspect's method on a function value (RFC-0161 section 3). Source programs reach
            // this only when a generic body is rebuilt at run time with a function type for its bounded
            // parameter; the definition was checked against the bound.
            if let Type::Fun(params, ret, ..) = peel_type_references(typed_receiver.ty())
                && let Some(aspect_id) = crate::identity::symbols::callable_aspect_of_method(method)
                && let [argument] = args.as_slice()
            {
                let row = Type::Record(
                    params
                        .iter()
                        .enumerate()
                        .map(|(position, param)| (position.to_string(), param.clone()))
                        .collect(),
                );
                let ty = ret.as_ref().clone();
                let argument = construct_expr(argument, Some(&row), ctx)?;
                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: vec![argument],
                    ty,
                    impl_site: None,
                    dispatch: MethodDispatch::Aspect { aspect_id },
                    type_arguments: Vec::new(),
                    span: span.clone(),
                });
            }

            // The `Clone` the compiler provides for a kind with no impl to write it in (RFC-0206 section
            // 2): the unit type, a tuple of `Clone` parts, a `Copy` closure. The runtime performs the copy.
            if method == "clone"
                && args.is_empty()
                && let provided @ Type::Fun(..) = peel_type_references(typed_receiver.ty())
            {
                if !ctx
                    .registry
                    .type_satisfies_aspect(ctx.current_module, provided, "Clone")
                {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        if matches!(provided, Type::Fun(..)) {
                            format!(
                                "no method `clone` on `{provided}`: a function type is `Clone` only when it is `Copy`"
                            )
                        } else {
                            format!("no method `clone` on `{provided}`: it is not `Clone`")
                        },
                        span,
                    ));
                }
                let ty = provided.clone();
                return Ok(TypedExpr::MethodCall {
                    order,
                    receiver: Box::new(typed_receiver),
                    method: method.clone(),
                    args: Vec::new(),
                    ty,
                    impl_site: None,
                    dispatch: MethodDispatch::Dynamic,
                    type_arguments: Vec::new(),
                    span: span.clone(),
                });
            }

            let (struct_name, receiver_type_args, struct_id) =
                match peel_type_references(typed_receiver.ty()) {
                    Type::Named(name, targs, id) => (name.clone(), targs.clone(), id.get()),
                    t => match super::super::inference::primitive_type_name(t) {
                        Some(name) => (name, vec![], None),
                        None => {
                            return Err(MetelError::internal(format!(
                                "method call on non-struct type {t}"
                            )));
                        }
                    },
                };

            // Resolve the method's function type and construct the arguments.
            // Two cases: a concrete method already in method_env (fast path), or a
            // polymorphic scheme on a generic struct/enum (slow path).
            let (method_fun_ty, typed_args, dispatch, impl_site, type_arguments): (
                Type,
                Vec<TypedExpr>,
                MethodDispatch,
                Option<Span>,
                Vec<Type>,
            ) = if let Some(chosen) = chosen_aspect_method(
                ctx,
                &struct_name,
                struct_id,
                method,
                typed_receiver.ty(),
                span,
            )? {
                let typed_args = construct_method_args(&chosen.ty, args, ctx)?;
                let dispatch = dispatch_for_resolved_method(ctx, Some(&chosen.aspect));
                (
                    chosen.ty,
                    typed_args,
                    dispatch,
                    Some(chosen.span),
                    Vec::new(),
                )
            } else if let Some(ty) = ctx
                .concrete_method_with_id(&struct_name, struct_id, method.as_str())
                .cloned()
            {
                if explicit_method_tys.is_some() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0004,
                        format!("method `{method}` on `{struct_name}` has no type parameters"),
                        span,
                    ));
                }
                let typed_args = construct_method_args(&ty, args, ctx)?;
                (ty, typed_args, MethodDispatch::Dynamic, None, Vec::new())
            } else {
                // Slow path: method on a generic struct/enum — look up the polymorphic
                // scheme(s) and instantiate against the receiver's concrete type
                // arguments. More than one candidate can be registered here (issue
                // #272: different aspects providing the same method name for the
                // same generic target) -- try each and use the one whose bounds the
                // receiver's concrete type args actually satisfy.
                // The receiver's own type names its declaration; looking the name up in the
                // module would find a user type that shadows a core one (`Option`, `Result`)
                // instead (metel-core#1585).
                let candidates = match struct_id {
                    Some(id) => ctx.registry.method_scheme_variants_by_id(id, method),
                    None => match ctx.written_type_id(&struct_name) {
                        Some(id) => ctx.registry.method_scheme_variants_by_id(id, method),
                        None => &[],
                    },
                }
                .to_vec();
                if candidates.is_empty() {
                    return Err(MetelError::internal(format!(
                        "no method `{method}` on `{struct_name}`"
                    )));
                }
                let spans = match struct_id.or_else(|| ctx.written_type_id(&struct_name)) {
                    Some(id) => ctx.registry.method_variant_spans_by_id(id, method).to_vec(),
                    None => Vec::new(),
                };
                let witnessed = witnessed_generic_variants(
                    ctx,
                    &candidates,
                    &spans,
                    &typed_receiver.ty().clone(),
                    &receiver_type_args,
                    (&struct_name, method, span),
                )?;
                let (candidates, spans) = match witnessed {
                    Some(kept) => kept,
                    None => (candidates, spans),
                };
                let GenericMethodCall {
                    ty,
                    args: typed_args,
                    aspect: winning_aspect,
                    index: winning_index,
                    type_arguments,
                } = resolve_generic_method_call(
                    &candidates,
                    &receiver_type_args,
                    explicit_method_tys.as_deref(),
                    expected_ty,
                    args,
                    method,
                    span,
                    ctx,
                )?;
                let dispatch = dispatch_for_resolved_method(ctx, winning_aspect.as_deref());
                // Several variants can provide one method name (inherent blocks told
                // apart only by their bounds): record which one the type checker chose.
                let impl_site = (candidates.len() > 1 || spans.len() == 1)
                    .then(|| spans.get(winning_index).cloned())
                    .flatten();
                (ty, typed_args, dispatch, impl_site, type_arguments)
            };
            let ret_ty = match method_fun_ty {
                Type::Fun(_, ret, ..) => *ret,
                _ => return Err(MetelError::internal("method type is not a function")),
            };
            Ok(TypedExpr::MethodCall {
                order,
                receiver: Box::new(typed_receiver),
                method: method.clone(),
                args: typed_args,
                ty: ret_ty,
                impl_site,
                dispatch,
                type_arguments,
                span: span.clone(),
            })
        }
        Expr::StructLiteral {
            path,
            fields,
            symbol_id,
            span,
        } => {
            // A block-local type in scope shadows the outer type the resolver identified.
            let literal_type_name = if path.len() == 2 {
                path.first()
            } else {
                path.last()
            };
            let symbol_id = &literal_type_name
                .and_then(|name| ctx.scoped_local_type_id(name))
                .or(*symbol_id);
            // The enum a bare `Variant { .. }` resolves to comes from the expected type, so its
            // identity is read off that type rather than looked up by the name it spells.
            let mut expected_enum_id: Option<SymbolId> = None;
            let resolved_path = if path.len() == 1
                && ctx.can_be_unqualified_variant(&path[0])
                && !ctx.has_struct_named(&path[0])
            {
                let expected_ty = expected_ty
                    .ok_or_else(|| unqualified_variant_needs_annotation_error(&path[0], span))?;
                let (enum_name, enum_info) = resolve_expected_enum(Some(expected_ty), span, ctx)?;
                if enum_info
                    .variants
                    .iter()
                    .any(|variant| variant.name == path[0])
                {
                    expected_enum_id = ctx.type_id_of(expected_ty);
                    vec![enum_name.clone(), path[0].clone()]
                } else {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        format!("cannot unify `{}` with `{expected_ty}`", path[0]),
                        span,
                    ));
                }
            } else {
                path.clone()
            };
            // Look up field type hints from the struct definition for non-generic structs.
            // Clone to release the borrow on ctx before calling construct_expr below.
            let type_name = resolved_path.last().map_or("", std::string::String::as_str);
            // resolution-freeze-allow: field names of the one struct literal being constructed; unique within it.
            let mut field_hints: HashMap<String, Type> = ctx
                .get_struct_fields(type_name)
                .map(|fs| fs.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect())
                .unwrap_or_default();
            if let Some(Type::Named(_, expected_args, nominal)) = expected_ty
                && let Some(type_id) = symbol_id.or_else(|| ctx.type_symbol_id(type_name))
                && nominal.get() == Some(type_id)
                && let Some(params) = ctx.registry.raw_struct_type_params().get(&type_id)
                && let Some(raw_fields) = ctx.registry.raw_struct_env().get(&type_id)
            {
                let mut remap = Substitution::new();
                for (&param, arg) in params.iter().zip(expected_args) {
                    remap.bind(param, type_to_infer(arg));
                }
                for field in raw_fields {
                    let resolved = ctx
                        .registry
                        .resolve_row_views(ctx.current_module, &remap.apply(&field.ty));
                    if let Ok(ty) = infer_type_to_type(&resolved, span) {
                        field_hints.insert(field.name.clone(), ty);
                    }
                }
            }
            // A generic struct has no concrete field list to hint from, but a field whose
            // declared type mentions no type parameter is as concrete as any other: hint
            // it, or an unsuffixed literal takes its default type and later disagrees
            // with the field (#1438). Fields that mention a parameter stay unhinted,
            // because their type is only known from the values, and nothing is guessed.
            if field_hints.is_empty() && resolved_path.len() != 2 {
                let type_id = symbol_id.or_else(|| ctx.type_symbol_id(type_name));
                if let Some(raw_fields) = type_id.and_then(|id| {
                    ctx.registry
                        .raw_struct_type_params()
                        .contains_key(&id)
                        .then(|| ctx.registry.raw_struct_env().get(&id))
                        .flatten()
                }) {
                    field_hints = raw_fields
                        .iter()
                        .filter(|field| {
                            crate::pipeline::type_checking::type_engine::free_vars(&field.ty)
                                .is_empty()
                        })
                        .filter_map(|field| {
                            infer_type_to_type(&field.ty, span)
                                .ok()
                                .map(|ty| (field.name.clone(), ty))
                        })
                        .collect();
                }
            }
            let mut typed_fields: Vec<(String, TypedExpr)> = fields
                .iter()
                .map(|(name, expr)| {
                    let hint = field_hints.get(name.as_str());
                    let typed = construct_expr(expr, hint, ctx)?;
                    // RFC-0008 §6: a struct field declared `dyn Aspect` needs
                    // the same coercion any other hinted site gets.
                    let typed = match hint {
                        Some(h) => {
                            let typed =
                                maybe_singleton_coerce(h, typed, expr.span(), ctx.registry)?;
                            maybe_dyn_coerce(h, typed, expr.span(), ctx)?
                        }
                        None => typed,
                    };
                    Ok((name.clone(), typed))
                })
                .collect::<Result<_, _>>()?;

            if let Some(type_id) = symbol_id.or_else(|| ctx.type_symbol_id(type_name))
                && let Some(raw_fields) = ctx.registry.raw_struct_env().get(&type_id)
            {
                for (name, value) in &mut typed_fields {
                    if raw_fields.iter().any(|field| {
                        field.name == *name && matches!(field.ty, InferType::RowView(_))
                    }) && matches!(value.ty(), Type::Named(..))
                    {
                        let row = ctx.registry.resolve_row_views(
                            ctx.current_module,
                            &InferType::RowView(Box::new(type_to_infer(value.ty()))),
                        );
                        if let Ok(row) = infer_type_to_type(&row, expr.span()) {
                            *value = maybe_singleton_coerce(
                                &row,
                                value.clone(),
                                expr.span(),
                                ctx.registry,
                            )?;
                        }
                    }
                }
            }

            let ty = if resolved_path.len() == 2 {
                let enum_id = expected_enum_id
                    .or(*symbol_id)
                    .or_else(|| ctx.written_enum_id(&resolved_path[0]));
                construct_enum_literal_ty(
                    enum_id,
                    &resolved_path[0],
                    &resolved_path[1],
                    &typed_fields,
                    expected_ty,
                    span,
                    ctx,
                )?
            } else {
                let type_name = resolved_path.last().unwrap();
                let type_id = symbol_id.or_else(|| ctx.type_symbol_id(type_name));
                if let Some(type_params) =
                    type_id.and_then(|id| ctx.registry.raw_struct_type_params().get(&id))
                {
                    // Generic struct: infer type args from the typed field values.
                    let raw_fields = type_id
                        .and_then(|id| ctx.registry.raw_struct_env().get(&id))
                        .ok_or_else(|| {
                            MetelError::internal(format!("missing raw fields for `{type_name}`"))
                        })?;
                    // Recover the type arguments by unifying every raw field
                    // type with its constructed value. A field can mention a
                    // parameter structurally (not only as a bare `T`): row
                    // extensions use `{ fixed, ..R }`, whose unification binds
                    // `R` to the exact remaining record fields.
                    let mut field_subst = Substitution::new();
                    for (fname, fexpr) in &typed_fields {
                        if let Some(field) = raw_fields.iter().find(|entry| entry.name == *fname) {
                            let expected = field_subst.apply(&field.ty);
                            let actual = type_to_infer(fexpr.ty());
                            let delta = unify(&actual, &expected).map_err(|_| {
                                MetelError::internal(format!(
                                    "constructed field `{fname}` does not match its inferred type"
                                ))
                            })?;
                            field_subst.compose_in_place(&delta);
                        }
                    }
                    // A parameter no field mentions (a phantom parameter) cannot be
                    // recovered from the field values. Inference already solved it from
                    // the expected type, so take it from there when that type is this
                    // same struct. A parameter a field fixed is never overridden.
                    if let Some(Type::Named(_, expected_args, nominal)) = expected_ty
                        && nominal.get() == type_id
                        && expected_args.len() == type_params.len()
                    {
                        for (tp, expected_arg) in type_params.iter().zip(expected_args) {
                            if matches!(field_subst.apply(&InferType::Var(*tp)), InferType::Var(_))
                            {
                                field_subst.bind(*tp, type_to_infer(expected_arg));
                            }
                        }
                    }
                    let type_args: Vec<Type> = type_params
                        .iter()
                        .map(|tp| {
                            let it = field_subst.apply(&InferType::Var(*tp));
                            infer_type_to_type(&ctx.subst.apply(&it), span)
                        })
                        .collect::<Result<_, _>>()?;
                    // T0012: check each resolved type arg satisfies the declared bounds.
                    let generic_types_by_name = GenericArgs::from_declaration(
                        ctx.identity.binding_spans,
                        type_id.map_or(&[][..], |id| {
                            ctx.identity.binding_spans.type_decl_params(id)
                        }),
                        type_args.iter().cloned(),
                    );
                    let record_kinds = type_id
                        .and_then(|id| ctx.registry.type_param_record_kinds_by_id(id))
                        .cloned()
                        .unwrap_or_else(|| vec![false; type_args.len()]);
                    if let Some(param_bounds) =
                        type_id.and_then(|id| ctx.registry.type_param_bounds_by_id(id))
                    {
                        for (i, bounds) in param_bounds.iter().enumerate() {
                            let record_kind = record_kinds.get(i).copied().unwrap_or(false);
                            if bounds.is_empty() && !record_kind {
                                continue;
                            }
                            let Some(arg) = type_args.get(i) else {
                                continue;
                            };
                            check_type_satisfies_bounds(
                                arg,
                                bounds,
                                record_kind,
                                type_name,
                                span,
                                ctx.registry,
                                ctx.current_module,
                                &generic_types_by_name,
                            )?;
                        }
                    }
                    if let Some(arguments) =
                        type_id.and_then(|id| ctx.registry.type_param_aspect_arguments_by_id(id))
                    {
                        let var_to_type: HashMap<TypeVar, Type> = type_params
                            .iter()
                            .copied()
                            .zip(type_args.iter().cloned())
                            .collect();
                        check_type_aspect_arguments(
                            type_name,
                            arguments,
                            &var_to_type,
                            span,
                            ctx.registry,
                            ctx.current_module,
                        )?;
                    }
                    // T0012 negative bounds: check each resolved type arg does NOT
                    // implement the declared negative bounds (RFC-0072, issue #243).
                    if let Some(neg_param_bounds) =
                        type_id.and_then(|id| ctx.registry.neg_type_param_bounds_by_id(id))
                    {
                        for (i, neg_bounds) in neg_param_bounds.iter().enumerate() {
                            let record_kind = record_kinds.get(i).copied().unwrap_or(false);
                            if neg_bounds.is_empty() && !record_kind {
                                continue;
                            }
                            let Some(arg) = type_args.get(i) else {
                                continue;
                            };
                            check_type_does_not_satisfy_bound(
                                arg,
                                neg_bounds,
                                record_kind,
                                type_name,
                                span,
                                ctx.registry,
                                ctx.current_module,
                                &generic_types_by_name,
                            )?;
                        }
                    }
                    Type::Named(
                        type_name.clone(),
                        type_args,
                        crate::data::types::NominalId::NONE,
                    )
                } else {
                    Type::Named(
                        type_name.clone(),
                        vec![],
                        crate::data::types::NominalId::NONE,
                    )
                }
            };

            // Resolve the constructed type's stable identity. A module-qualified
            // literal carries its resolver-stamped id (correct across modules with
            // same-named types); otherwise derive it from the declaring-module index
            // (struct name, or the enum name for a 2-segment `Enum::Variant` literal).
            let type_id = symbol_id.or_else(|| {
                if resolved_path.len() == 2 {
                    ctx.type_symbol_id(&resolved_path[0])
                } else {
                    ctx.type_symbol_id(resolved_path.last().unwrap())
                }
            });

            // A 2-segment `Enum::Variant` literal selects a variant; `type_id` is
            // the enum's `SymbolId`, so the member table keys the variant off it.
            let variant_id = (resolved_path.len() == 2)
                .then(|| ctx.variant_id_for(type_id, &resolved_path[1]))
                .flatten();

            // Preserve synthetic identities for block-local records as well as
            // resolver-assigned top-level declarations.  Generic calls may
            // inspect this value after the declaring block has closed, so a
            // bare name is not sufficient to recover its record kind (#1307).
            let ty = match ty {
                Type::Named(name, args, _) => {
                    let name = ctx
                        .registry
                        .canonicalize_type_name(ctx.current_module, &name)
                        .unwrap_or(name);
                    Type::Named(name, args, crate::data::types::NominalId(type_id))
                }
                other => other,
            };

            Ok(TypedExpr::StructLiteral {
                path: resolved_path,
                fields: typed_fields,
                ty,
                type_id,
                variant_id,
                span: span.clone(),
            })
        }
        Expr::RecordProjection {
            path,
            path_span,
            fields,
            span,
        } => {
            // metel-core#1054: re-typed with `path_span`, not the whole
            // projection's `span` -- the identity walk recorded this base's
            // use at `path_span` (`identity::allocate`'s own
            // `Expr::RecordProjection` arm), so `ctx.binding_id_at` only
            // finds it there.
            let base_expr = if path.len() == 1 {
                Expr::Ident(path[0].clone(), path_span.clone())
            } else {
                // Synthesised for re-typing; no per-segment spans (identity walk
                // already ran on the parser's own `Expr::Path`).
                Expr::Path(path.clone(), Vec::new(), path_span.clone())
            };
            let typed_base = construct_expr(&base_expr, None, ctx)?;
            let (struct_name, type_args, nominal_id) = match peel_type_references(typed_base.ty()) {
                Type::Named(name, args, id) => (name.clone(), args.clone(), id.clone()),
                // RFC-0137 slice 2: re-projecting a narrowed residual, as long as
                // every named field is still in its current row.
                Type::Residual {
                    brand,
                    args: res_args,
                    fields: res_fields,
                } => {
                    for field in fields {
                        if !res_fields.iter().any(|(n, _)| n == field) {
                            // Mirrors the inference pass (metel-core#1455): a field the
                            // brand declares but the residual lacks was moved out earlier.
                            let declared = ctx
                                .get_struct_fields(brand)
                                .is_some_and(|all| all.iter().any(|(n, _, _)| n == field));
                            return Err(if declared {
                                MetelError::type_error(
                                    TypeErrorCode::T0019,
                                    format!(
                                        "use of moved value: `{}.{field}` was moved out of this \
                                         `{brand}` and cannot be projected",
                                        path.join(".")
                                    ),
                                    span,
                                )
                            } else {
                                MetelError::type_error(
                                    TypeErrorCode::T0003,
                                    format!("no field `{field}` on `{brand}`"),
                                    span,
                                )
                            });
                        }
                    }
                    (
                        brand.clone(),
                        res_args.clone(),
                        crate::data::types::NominalId::NONE,
                    )
                }
                other => {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0002,
                        format!("record projection requires a nominal struct value, got {other}"),
                        span,
                    ));
                }
            };
            let mut projected_fields = Vec::with_capacity(fields.len());
            let mut record_ty = Vec::with_capacity(fields.len());
            // RFC-0137 (metel-core#857): the struct's own total declared field count,
            // captured once, decides whether this projection is full-width -- a
            // full-width projection normalizes to the plain struct type instead of a
            // branded Residual (§3's own worked example: naming every field is still
            // just the struct, not a distinct form).
            let mut total_field_count: Option<usize> = None;
            // metel-core#1222: prefer the identity the value's own type already
            // carries (see the `FieldAccess` arm above) over a bare-name
            // re-lookup.
            let struct_id = nominal_id
                .get()
                .or_else(|| ctx.written_type_id(&struct_name));
            for field in fields {
                let field_ty = if let Some(type_params) =
                    struct_id.and_then(|id| ctx.registry.raw_struct_type_params().get(&id))
                {
                    let raw_fields = struct_id
                        .and_then(|id| ctx.registry.raw_struct_env().get(&id))
                        .ok_or_else(|| {
                            MetelError::internal(format!("missing raw fields for `{struct_name}`"))
                        })?;
                    total_field_count.get_or_insert(raw_fields.len());
                    let raw_ty = raw_fields
                        .iter()
                        .find(|entry| entry.name == *field)
                        .map(|entry| entry.ty.clone())
                        .ok_or_else(|| {
                            MetelError::type_error(
                                TypeErrorCode::T0003,
                                format!("no field `{field}` on `{struct_name}`"),
                                span,
                            )
                        })?;
                    let mut remap = Substitution::new();
                    for (&tp, arg) in type_params.iter().zip(type_args.iter()) {
                        remap.bind(tp, type_to_infer(arg));
                    }
                    infer_type_to_type(&remap.apply(&raw_ty), span)?
                } else if let Some(raw_fields) =
                    struct_id.and_then(|id| ctx.registry.raw_struct_env().get(&id))
                {
                    total_field_count.get_or_insert(raw_fields.len());
                    let raw_ty = raw_fields
                        .iter()
                        .find(|entry| entry.name == *field)
                        .map(|entry| entry.ty.clone())
                        .ok_or_else(|| {
                            MetelError::type_error(
                                TypeErrorCode::T0003,
                                format!("no field `{field}` on `{struct_name}`"),
                                span,
                            )
                        })?;
                    infer_type_to_type(&ctx.subst.apply(&raw_ty), span)?
                } else {
                    let entries = ctx.get_struct_fields(&struct_name);
                    total_field_count.get_or_insert(entries.map_or(0, Vec::len));
                    entries
                        .and_then(|entries| entries.iter().find(|(name, _, _)| name == field))
                        .map(|(_, ty, _)| ty.clone())
                        .ok_or_else(|| {
                            MetelError::type_error(
                                TypeErrorCode::T0003,
                                format!("no field `{field}` on `{struct_name}`"),
                                span,
                            )
                        })?
                };
                record_ty.push((field.clone(), field_ty.clone()));
                let field_id = ctx.field_id_for(typed_base.ty(), field);
                projected_fields.push((
                    field.clone(),
                    TypedExpr::FieldAccess {
                        object: Box::new(typed_base.clone()),
                        field: field.clone(),
                        field_id,
                        ty: field_ty,
                        span: span.clone(),
                    },
                ));
            }
            let ty = if total_field_count == Some(record_ty.len()) {
                // metel-core#1222/#1137: carry the base's own resolved identity
                // through a full-width projection instead of dropping it, so a
                // later field access on the projected value can still resolve
                // by declaration id.
                Type::Named(
                    struct_name.clone(),
                    type_args.clone(),
                    crate::data::types::NominalId(struct_id),
                )
            } else {
                // `Residual::fields` is always lexicographically sorted (mirrors
                // `Record`'s own invariant), regardless of the projection's written order.
                record_ty.sort_by(|(a, _), (b, _)| a.cmp(b));
                Type::Residual {
                    brand: struct_name.clone(),
                    args: type_args.clone(),
                    fields: record_ty,
                }
            };
            Ok(TypedExpr::RecordLiteral {
                fields: projected_fields,
                spread: None,
                ty,
                span: span.clone(),
            })
        }
        Expr::Path(segments, _, span) => {
            if let Some(path) = construct_aspect_function_path(segments, span, ctx)? {
                return Ok(path);
            }
            // For 2-segment paths, try method_env first (static methods, enum variant constructors).
            if let [type_name, member_name] = segments.as_slice() {
                // A `module::Type::member` path written in full names the type through its module
                // prefix (metel-core#1683), ahead of the bare type name.
                let qualified = ctx.qualified_type_id(span);
                if let Some(ty) = ctx
                    .concrete_method_with_id(type_name.as_str(), qualified, member_name.as_str())
                    .cloned()
                {
                    // metel-core#1093: a static-method reference carries the
                    // owning type's SymbolId (no per-method identity — methods
                    // have none, same as #1101's array-impl methods).
                    return Ok(TypedExpr::Path {
                        segments: segments.clone(),
                        type_id: qualified.or_else(|| ctx.type_symbol_id(type_name)),
                        variant_id: None,
                        aspect: None,
                        ty,
                        span: span.clone(),
                    });
                }
                // Also check enum variants via enum_env.
                let written_enum = qualified
                    .filter(|id| ctx.registry.enum_info_by_id(*id).is_some())
                    .or_else(|| ctx.written_enum_id(type_name));
                if let Some(info) = written_enum.and_then(|id| ctx.registry.enum_info_by_id(id))
                    && let Some(variant) = info.variants.iter().find(|v| &v.name == member_name)
                {
                    if variant.fields.is_empty() {
                        // A unit enum variant is a value, not a constructor: emit it as
                        // a (field-less) struct literal so it carries the enum's type
                        // SymbolId onto the runtime value, like any other constructor
                        // (METEL-185). The evaluator builds `Value::Enum` from a
                        // 2-segment struct-literal path.
                        let type_id = ctx.type_symbol_id(type_name);
                        return Ok(TypedExpr::StructLiteral {
                            path: segments.clone(),
                            fields: vec![],
                            ty: Type::Named(
                                type_name.clone(),
                                vec![],
                                crate::data::types::NominalId(type_id),
                            ),
                            type_id,
                            variant_id: ctx.variant_id_for(type_id, member_name),
                            span: span.clone(),
                        });
                    }
                    let field_types: Vec<Type> = variant
                        .fields
                        .iter()
                        .map(|field| infer_type_to_type(&field.ty, span))
                        .collect::<Result<_, _>>()?;
                    // metel-core#1093: a tuple-variant constructor carries
                    // both the owning enum's SymbolId and the variant's own
                    // VariantId, same helpers as the unit-variant literal
                    // above. The enum's identity also travels on the type it
                    // builds (metel-core#1568).
                    let type_id = ctx.type_symbol_id(type_name);
                    let ty = crate::data::types::default_fun_type(
                        field_types,
                        Type::Named(
                            type_name.clone(),
                            vec![],
                            crate::data::types::NominalId(type_id),
                        ),
                    );
                    return Ok(TypedExpr::Path {
                        segments: segments.clone(),
                        type_id,
                        variant_id: ctx.variant_id_for(type_id, member_name),
                        aspect: None,
                        ty,
                        span: span.clone(),
                    });
                }
            }
            Err(MetelError::internal(format!(
                "unresolved path `{}`",
                segments.join("::")
            )))
        }
        Expr::Closure { .. } => construct_closure_expr(expr, expected_ty, ctx),
        Expr::Match(m) => construct_match(m, expected_ty, ctx),
        Expr::PropagateError { expr, span } => construct_propagate_error(expr, span, ctx),
        Expr::Ascribe { expr, ann, span } => {
            let ty = resolved_to_type(&ctx.type_expr_to_infer_ctx(ann), ctx.subst, span)?;
            let constructed = construct_expr(expr, Some(&ty), ctx)?;
            let constructed = maybe_singleton_coerce(&ty, constructed, span, ctx.registry)?;
            maybe_dyn_coerce(&ty, constructed, span, ctx)
        }

        Expr::Cast {
            expr,
            target_type,
            span,
        } => {
            let typed_expr = construct_expr(expr, None, ctx)?;
            let ty = resolved_to_type(&ctx.type_expr_to_infer_ctx(target_type), ctx.subst, span)?;
            Ok(TypedExpr::Cast {
                expr: Box::new(typed_expr),
                target_type: target_type.clone(),
                ty,
                span: span.clone(),
            })
        }

        Expr::Loop { body, span } => {
            let saved_break = ctx.push_break_type(expected_ty.cloned());
            ctx.enter_loop();
            let typed_body = construct_block(body, None, ctx)?;
            ctx.exit_loop();
            ctx.pop_break_type(saved_break);
            let ty = find_loop_break_type(&typed_body).unwrap_or(Type::Never);
            Ok(TypedExpr::Loop {
                body: typed_body,
                ty,
                span: span.clone(),
            })
        }
        // Issue #229: `return`/`break`/`continue` as expressions of type `!`,
        // reachable anywhere (not just as a braced statement). Direct port of
        // the former `Stmt::Return`/`Break`/`Continue` construction.
        Expr::Return(r) => {
            let return_ty = ctx.current_return_ty.clone();
            let value = match &r.value {
                Some(e) => {
                    let constructed = construct_expr(e, return_ty.as_ref(), ctx)?;
                    Some(Box::new(match &return_ty {
                        Some(t) => {
                            let constructed =
                                maybe_singleton_coerce(t, constructed, e.span(), ctx.registry)?;
                            maybe_dyn_coerce(t, constructed, e.span(), ctx)?
                        }
                        None => constructed,
                    }))
                }
                None => None,
            };
            Ok(TypedExpr::Return(TypedReturnExpr {
                value,
                span: r.span.clone(),
            }))
        }
        Expr::Break(b) => {
            if !ctx.is_in_loop() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0021,
                    "`break` used with no enclosing loop",
                    &b.span,
                ));
            }
            let break_ty = ctx.current_break_ty.clone();
            let value = match &b.value {
                Some(e) => {
                    let constructed = construct_expr(e, break_ty.as_ref(), ctx)?;
                    Some(Box::new(match &break_ty {
                        Some(t) => {
                            let constructed =
                                maybe_singleton_coerce(t, constructed, e.span(), ctx.registry)?;
                            maybe_dyn_coerce(t, constructed, e.span(), ctx)?
                        }
                        None => constructed,
                    }))
                }
                None => None,
            };
            Ok(TypedExpr::Break(TypedBreakExpr {
                value,
                span: b.span.clone(),
            }))
        }
        Expr::Continue(span) => {
            if !ctx.is_in_loop() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0021,
                    "`continue` used with no enclosing loop",
                    span,
                ));
            }
            Ok(TypedExpr::Continue(span.clone()))
        }
    }
}

/// Construct a method call whose receiver is a record -- anonymous, or a nominal
/// record reached through a record-target impl (RFC-0121 §3). Candidates are the
/// record-target impls' schemes; each one's receiver var carries the impl's row
/// condition, so `resolve_generic_method_call` keeps those the receiver satisfies.
// clippy-allow: the method-call arm's own inputs, passed on unchanged as to `resolve_generic_method_call`
#[allow(clippy::too_many_arguments)]
fn construct_record_method_call(
    typed_receiver: TypedExpr,
    method: &str,
    args: &[Expr],
    explicit_method_tys: Option<&[Type]>,
    expected_ty: Option<&Type>,
    span: &Span,
    ctx: &mut ConstructCtx,
    order: crate::data::typed_ast::CallOrder,
) -> Result<TypedExpr, MetelError> {
    let receiver = peel_type_references(typed_receiver.ty()).clone();
    let (candidates, spans) = record_candidates_for_witnesses(ctx, method, &receiver, span)?;
    let several = ctx.registry.record_method_scheme_variants_for(method).len() > 1;
    let receiver_type_args = [receiver];
    let GenericMethodCall {
        ty: method_fun_ty,
        args: typed_args,
        aspect: winning_aspect,
        index: winning_index,
        type_arguments,
    } = resolve_generic_method_call(
        &candidates,
        &receiver_type_args,
        explicit_method_tys,
        expected_ty,
        args,
        method,
        span,
        ctx,
    )?;
    // No mutable-access guard here: Pass 1 already checked it, with the
    // binding-mutability fallback for a bare owned receiver (the same split the
    // nominal fast path uses).
    let ret_ty = match method_fun_ty {
        Type::Fun(_, ret, ..) => *ret,
        _ => return Err(MetelError::internal("record method type is not a function")),
    };
    let dispatch = dispatch_for_resolved_method(ctx, winning_aspect.as_deref());
    // Several record-target impls can match one record: record which one was chosen, so the evaluator does
    // not take the last one whose row condition holds (metel-core#2314).
    let impl_site = several.then(|| spans.get(winning_index).cloned()).flatten();
    Ok(TypedExpr::MethodCall {
        order,
        receiver: Box::new(typed_receiver),
        method: method.to_string(),
        args: typed_args,
        ty: ret_ty,
        impl_site,
        dispatch,
        type_arguments,
        span: span.clone(),
    })
}

/// The record-target candidates for `method`, with their declaration spans. Where the bounds of the body
/// being built name this receiver's aspect at arguments (`F: Op<String>` with `F` this record), only the
/// impls at those arguments are kept. Otherwise two impls of one aspect at different arguments that both
/// match the record make the call ambiguous, as for a named type (metel-core#2314).
fn record_candidates_for_witnesses(
    ctx: &ConstructCtx,
    method: &str,
    receiver: &Type,
    span: &Span,
) -> Result<
    (
        Vec<crate::pipeline::type_checking::type_engine::ArrayMethodSchemeVariant>,
        Vec<Span>,
    ),
    MetelError,
> {
    let all = ctx.registry.record_method_scheme_variants_for(method);
    let spans = ctx.registry.record_method_definition_spans_for(method);
    let named: Vec<usize> = all
        .iter()
        .enumerate()
        .filter(|(index, (_, _, aspect))| {
            let (Some(aspect), Some(arguments)) = (
                aspect.as_ref(),
                spans
                    .get(*index)
                    .and_then(|span| ctx.registry.record_method_aspect_arguments(span)),
            ) else {
                return false;
            };
            ctx.aspect_witnesses.iter().any(|witness| {
                &witness.receiver == receiver
                    && &witness.aspect == aspect
                    && witness.arguments.as_slice() == arguments
            })
        })
        .map(|(index, _)| index)
        .collect();
    if named.is_empty() {
        let receiver_infer = crate::pipeline::type_checking::type_engine::type_to_infer(receiver);
        let applying: Vec<(&String, &[Type])> = all
            .iter()
            .enumerate()
            .filter(|(_, variant)| {
                ctx.registry
                    .record_variant_applies(ctx.current_module, &receiver_infer, variant)
            })
            .filter_map(|(index, (_, _, aspect))| {
                Some((
                    aspect.as_ref()?,
                    ctx.registry
                        .record_method_aspect_arguments(spans.get(index)?)?,
                ))
            })
            .collect();
        let mut competing: Vec<String> = Vec::new();
        for (index, (aspect, arguments)) in applying.iter().enumerate() {
            if applying[index + 1..]
                .iter()
                .any(|(other, other_arguments)| other == aspect && other_arguments != arguments)
            {
                for (other, other_arguments) in &applying {
                    if other == aspect {
                        let shown: Vec<String> =
                            other_arguments.iter().map(ToString::to_string).collect();
                        let written = format!("`{other}<{}>`", shown.join(", "));
                        if !competing.contains(&written) {
                            competing.push(written);
                        }
                    }
                }
            }
        }
        if !competing.is_empty() {
            return Err(MetelError::type_error(
                TypeErrorCode::T0013,
                format!(
                    "ambiguous method call: `{receiver}` implements {} and each provides `{method}`; call it through a bound that names the type arguments",
                    competing.join(" and ")
                ),
                span,
            ));
        }
        return Ok((all.to_vec(), spans.to_vec()));
    }
    Ok((
        named.iter().map(|&index| all[index].clone()).collect(),
        named
            .iter()
            .filter_map(|&index| spans.get(index).cloned())
            .collect(),
    ))
}

/// Evaluate a keyword call's arguments strictly as written (RFC-0223 dynamics-1), then call.
///
/// The call was constructed with its arguments in declaration order. When `written_to_param` says the
/// written order is observable, each non-literal argument is bound to a temporary in written order and
/// the call takes the temporaries, so no argument runs earlier or later than it was written. The typed
/// AST has no block expression, so the temporaries sit in an always-taken `if` block.
pub(super) fn in_written_order(
    mut call: TypedExpr,
    written_to_param: Option<&[usize]>,
) -> TypedExpr {
    use crate::data::typed_ast::{TypedBlock, TypedDecl, TypedLetDecl};
    let Some(written_to_param) = written_to_param else {
        return call;
    };
    if let TypedExpr::Call { order, .. } | TypedExpr::MethodCall { order, .. } = &mut call
        && order.input_first()
    {
        *order = crate::data::typed_ast::CallOrder::Pipeline(Some(written_to_param.to_vec()));
        return call;
    }
    let (args, ty, span) = match &call {
        TypedExpr::Call { args, ty, span, .. } | TypedExpr::MethodCall { args, ty, span, .. } => {
            (args.clone(), ty.clone(), span.clone())
        }
        _ => return call,
    };
    let mut taken = args;
    let mut stmts = Vec::new();
    for (written, &param) in written_to_param.iter().enumerate() {
        let value = taken[param].clone();
        if matches!(value, TypedExpr::Literal(..)) {
            continue;
        }
        let name = format!("__keyword_argument_{written}");
        let id = keyword_argument_local(&span, written);
        let arg_span = value.span().clone();
        let arg_ty = value.ty().clone();
        stmts.push(TypedDecl::Let(TypedLetDecl {
            name: name.clone(),
            type_ann: None,
            value,
            def_id: None,
            local_id: Some(id),
            span: arg_span.clone(),
        }));
        taken[param] = TypedExpr::Ident(
            name,
            Some(crate::identity::BindingId::Local(id)),
            arg_ty,
            arg_span,
        );
    }
    let mut call = call;
    match &mut call {
        TypedExpr::Call { args, .. } | TypedExpr::MethodCall { args, .. } => *args = taken,
        _ => unreachable!("matched a call above"),
    }
    TypedExpr::If {
        condition: Box::new(TypedExpr::Literal(
            Literal::Boolean(true),
            Type::Boolean,
            span.clone(),
        )),
        then_branch: TypedBlock {
            stmts,
            tail: Some(Box::new(call)),
            span: span.clone(),
        },
        else_branch: None,
        ty,
        span,
    }
}

/// The identity of the temporary holding the `written`-th argument of the keyword call at `call_span`.
/// The call's own span and the argument's position make it unique among all temporaries, and no source
/// binding can collide with it because the hash is salted with a name no program can write.
fn keyword_argument_local(call_span: &Span, written: usize) -> crate::identity::LocalId {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    "metel.identity.keyword-argument-temporary".hash(&mut hasher);
    (&call_span.filename, call_span.start, call_span.end, written).hash(&mut hasher);
    crate::identity::LocalId(hasher.finish())
}

// Keep RFC-0223 undefined-callee diagnostics independent of constructor syntax.
fn keyword_callee_is_defined(callee: &Expr, ctx: &ConstructCtx) -> bool {
    match callee {
        Expr::Ident(..) => {
            ctx.binding_id_at(callee.span()).is_some()
                || ctx.lookup_at(callee.span()).is_some()
                || ctx.scheme_at(callee.span()).is_some()
        }
        _ => true,
    }
}

type GenericMethodCandidate = (
    crate::pipeline::type_checking::TypeScheme,
    Vec<TypeVar>,
    Option<String>,
);

/// The candidates a bound keeps, with their declaration spans.
type WitnessedVariants = (Vec<GenericMethodCandidate>, Vec<Span>);

/// RFC-0228 section 3 (#2488): the variants of a generic target's method that a call answers. In a
/// generic body rebuilt for the receiver, a bound naming the receiver's aspect arguments keeps the
/// variants of that identity. A call no bound speaks for, where impls of one aspect at different
/// arguments both apply to the receiver, is `T0013`. `None` leaves the candidates as they are.
fn witnessed_generic_variants(
    ctx: &ConstructCtx,
    candidates: &[GenericMethodCandidate],
    spans: &[Span],
    receiver: &Type,
    receiver_type_args: &[Type],
    (struct_name, method, span): (&str, &str, &Span),
) -> Result<Option<WitnessedVariants>, MetelError> {
    if candidates.len() < 2 || spans.len() != candidates.len() {
        return Ok(None);
    }
    let receiver = peel_type_references(receiver);
    let mut kept = (Vec::new(), Vec::new());
    let mut applying: Vec<crate::pipeline::type_checking::type_engine::AspectMethodVariant> =
        Vec::new();
    for (candidate, declared) in candidates.iter().zip(spans) {
        let (scheme, struct_tvars, Some(aspect)) = candidate else {
            continue;
        };
        let Some(written) = ctx.registry.generic_method_aspect_arguments(declared) else {
            continue;
        };
        let mut at_receiver = Substitution::new();
        for (tv, ty) in struct_tvars.iter().zip(receiver_type_args) {
            at_receiver.bind(*tv, type_to_infer(ty));
        }
        let Ok(arguments) = written
            .iter()
            .map(|argument| infer_type_to_type(&at_receiver.apply(argument), declared))
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };
        if ctx.aspect_witnesses.iter().any(|witness| {
            &witness.receiver == receiver
                && &witness.aspect == aspect
                && witness.arguments == arguments
        }) {
            kept.0.push(candidate.clone());
            kept.1.push(declared.clone());
        }
        // The impl applies to this receiver when its `self` type, at the receiver's arguments, is
        // the receiver's type (`extend W<i64>` does not apply to a `W<String>`).
        let applies = match &scheme.ty {
            InferType::Fun(params, ..) => params.first().is_some_and(|this| {
                let this = match this {
                    InferType::Reference(inner) | InferType::MutReference(inner) => inner,
                    other => other,
                };
                infer_type_to_type(&at_receiver.apply(this), declared)
                    .is_ok_and(|this| &this == receiver)
            }),
            _ => false,
        };
        if applies
            && !applying
                .iter()
                .any(|seen| &seen.aspect == aspect && seen.arguments == arguments)
        {
            applying.push(
                crate::pipeline::type_checking::type_engine::AspectMethodVariant {
                    aspect: aspect.clone(),
                    arguments,
                    ty: receiver.clone(),
                    span: declared.clone(),
                },
            );
        }
    }
    if !kept.0.is_empty() {
        return Ok(Some(kept));
    }
    let competing = applying.iter().enumerate().any(|(index, variant)| {
        applying[index + 1..]
            .iter()
            .any(|other| other.aspect == variant.aspect)
    });
    if competing {
        return Err(
            super::super::inference::expressions::ambiguous_aspect_method(
                struct_name,
                method,
                &applying,
                span,
            ),
        );
    }
    Ok(None)
}

/// The impl of an aspect that a method call answers when two impls of one aspect, for different type arguments,
/// both provide it: the one a bound of the generic function being reconstructed names for the receiver's type
/// (metel-core#1987). `None` when no such pair exists. A call no bound speaks for is ambiguous.
fn chosen_aspect_method(
    ctx: &ConstructCtx,
    struct_name: &str,
    struct_id: Option<crate::identity::SymbolId>,
    method: &str,
    receiver: &Type,
    span: &Span,
) -> Result<Option<crate::pipeline::type_checking::type_engine::AspectMethodVariant>, MetelError> {
    let Some(owner) = struct_id.or_else(|| ctx.written_type_id(struct_name)) else {
        return Ok(None);
    };
    let receiver = peel_type_references(receiver);
    let competing = ctx.registry.competing_aspect_methods(owner, method);
    if competing.is_empty() {
        // A direct call finds an inherent method of this name first (metel-core#2478). In a
        // generic body rebuilt for this receiver, a call through a bound that proves an aspect
        // providing the method reaches the aspect's instead (metel-core#2479).
        if !ctx.registry.has_inherent_method(owner, method) {
            return Ok(None);
        }
        return Ok(ctx
            .registry
            .aspect_method_variants(owner, method)
            .iter()
            .find(|variant| {
                ctx.aspect_witnesses.iter().any(|witness| {
                    &witness.receiver == receiver
                        && witness.aspect == variant.aspect
                        && witness.arguments == variant.arguments
                })
            })
            .cloned());
    }
    competing
        .iter()
        .find(|variant| {
            ctx.aspect_witnesses.iter().any(|witness| {
                &witness.receiver == receiver
                    && witness.aspect == variant.aspect
                    && witness.arguments == variant.arguments
            })
        })
        .cloned()
        .map(Some)
        .ok_or_else(|| {
            super::super::inference::expressions::ambiguous_aspect_method(
                struct_name,
                method,
                competing,
                span,
            )
        })
}

/// RFC-0282: what `T::f` or a default body's `Self::f` names, once `T` or `Self` is a concrete type.
pub(super) struct AspectFunction {
    pub(super) owner_name: String,
    pub(super) type_id: crate::identity::symbols::SymbolId,
    pub(super) aspect: Option<crate::data::typed_ast::AspectSelection>,
    pub(super) member: String,
    /// The implementation's own signature, when it has one that is not a scheme: a generic
    /// implementing type's function is instantiated at its call instead.
    pub(super) declared: Option<Type>,
}

/// RFC-0282: `T::f`, in a generic body rebuilt for the call's types, and a default body's `Self::f`
/// (`[Self, "..as A", f]`), as the path to the function that the type's implementation of the
/// declaring aspect supplies; never an inherent function of the same name. `None` for any other path.
fn construct_aspect_function_path(
    segments: &[String],
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<Option<TypedExpr>, MetelError> {
    let Some(function) = resolve_aspect_function(segments, span, ctx)? else {
        return Ok(None);
    };
    let ty = match function.declared {
        Some(ty) => ty,
        None => ctx
            .concrete_method_with_id(
                &function.owner_name,
                Some(function.type_id),
                &function.member,
            )
            .cloned()
            .ok_or_else(|| {
                MetelError::internal(format!(
                    "no type for `{}::{}`",
                    function.owner_name, function.member
                ))
            })?,
    };
    Ok(Some(TypedExpr::Path {
        segments: vec![function.owner_name, function.member],
        type_id: Some(function.type_id),
        variant_id: None,
        aspect: function.aspect,
        ty,
        span: span.clone(),
    }))
}

/// See [`construct_aspect_function_path`]; `None` for a path that is not `T::f` or `[Self, "..as A", f]`.
pub(super) fn resolve_aspect_function(
    segments: &[String],
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<Option<AspectFunction>, MetelError> {
    let module = ctx.current_module.to_vec();
    let Some(ConstructionPathHead {
        owner,
        aspects,
        member,
        known,
    }) = construction_path_head(segments, span, ctx)?
    else {
        return Ok(None);
    };
    let Some(declaring) = aspects.into_iter().find(|aspect| {
        ctx.registry
            .aspect_method_defs_in(&module, aspect)
            .is_some_and(|defs| defs.iter().any(|def| def.name == member))
    }) else {
        return Err(MetelError::internal(format!(
            "no aspect supplies `{}::{member}` for `{owner}`",
            segments[0]
        )));
    };
    // A primitive is found by its name, as the written path `i64::f` is.
    let (owner_name, type_id) = match &owner {
        Type::Named(name, _, crate::data::types::NominalId(Some(type_id))) => {
            (name.clone(), Some(*type_id))
        }
        other => {
            let name = other.to_string();
            let type_id = ctx.type_symbol_id(&name);
            (name, type_id)
        }
    };
    let Some(type_id) = type_id else {
        return Err(MetelError::internal(format!(
            "`{}::{member}` through `{owner}`, which has no declaration identity",
            segments[0]
        )));
    };
    // The implementation's aspect arguments, when the bound or the implementation being built says
    // which; a function a super-aspect declares is selected by its aspect alone.
    let arguments: Option<Vec<Type>> = known
        .iter()
        .find(|(aspect, _)| *aspect == declaring)
        .map(|(_, arguments)| arguments.clone());
    let spelled = |arguments: &[Type]| {
        arguments
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
    };
    let declared = ctx
        .registry
        .aspect_method_variants(type_id, &member)
        .iter()
        .find(|variant| {
            variant.aspect == declaring
                && arguments
                    .as_ref()
                    .is_none_or(|arguments| spelled(&variant.arguments) == spelled(arguments))
        })
        .map(|variant| variant.ty.clone());
    let aspect = ctx
        .registry
        .resolve_type_id(&module, &declaring)
        .map(|aspect_id| crate::data::typed_ast::AspectSelection {
            aspect_id,
            arguments: arguments.as_deref().map(spelled).unwrap_or_default(),
        });
    Ok(Some(AspectFunction {
        owner_name,
        type_id,
        aspect,
        member,
        declared,
    }))
}

/// What `T::f` or `[Self, "..as A", f]` is written through, once `T` or `Self` is concrete.
struct ConstructionPathHead {
    owner: Type,
    /// Where `f` is looked for, in order, without repeats.
    aspects: Vec<String>,
    member: String,
    /// The aspect arguments of the implementations a bound or the implementation being built
    /// names, by aspect.
    known: Vec<(String, Vec<Type>)>,
}

fn construction_path_head(
    segments: &[String],
    span: &Span,
    ctx: &ConstructCtx,
) -> Result<Option<ConstructionPathHead>, MetelError> {
    let module = ctx.current_module;
    let mut head =
        if let Some((head, aspect, member)) = crate::data::ast::split_aspect_qualified(segments) {
            let target = if head == "Self" {
                ctx.current_self_type_name.clone()
            } else {
                Some(head.to_string())
            };
            let Some(target) = target else {
                return Err(MetelError::internal(format!(
                    "`Self::{member}` constructed outside an implementation"
                )));
            };
            let owner = match super::super::inference::primitive_type_from_name(&target) {
                Some(primitive) => primitive,
                None => Type::Named(
                    target.clone(),
                    Vec::new(),
                    crate::data::types::NominalId(ctx.type_symbol_id(&target)),
                ),
            };
            let mut aspects = vec![aspect.to_string()];
            aspects.extend(ctx.registry.aspect_super_closure(module, aspect));
            ConstructionPathHead {
                owner,
                aspects,
                member: member.to_string(),
                known: ctx.impl_aspect.iter().cloned().collect(),
            }
        } else if let [head, member] = segments
            && let Some(tv) = ctx.generic_param_names.get(head).copied()
        {
            let owner = resolved_to_type(&InferType::Var(tv), ctx.subst, span)?;
            let mut aspects = Vec::new();
            let mut known = Vec::new();
            for witness in ctx.aspect_witnesses.iter().filter(|w| w.receiver == owner) {
                aspects.push(witness.aspect.clone());
                aspects.extend(ctx.registry.aspect_super_closure(module, &witness.aspect));
                known.push((witness.aspect.clone(), witness.arguments.clone()));
            }
            ConstructionPathHead {
                owner,
                aspects,
                member: member.clone(),
                known,
            }
        } else {
            return Ok(None);
        };
    let mut seen = std::collections::HashSet::new();
    head.aspects.retain(|aspect| seen.insert(aspect.clone()));
    Ok(Some(head))
}
