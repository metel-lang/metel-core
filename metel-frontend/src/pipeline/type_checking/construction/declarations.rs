use super::patterns::{construct_pattern_bindings, is_catch_all_pattern, lower_typed_pattern};
use super::{
    AspectMethod, AssocResolveCtx, ConstructCtx, Decl, Expr, FunBody, FunDecl, ImplBlock,
    InferType, MetelError, Substitution, Type, TypeErrorCode, TypeExpr, TypedAspectDecl, TypedDecl,
    TypedEnumDecl, TypedExpr, TypedFunDecl, TypedImplBlock, TypedLetDecl, TypedMutDecl,
    TypedStructDecl, construct_block, construct_expr, construct_stmt, fun_body_diverges,
    infer_type_to_type, maybe_dyn_coerce, maybe_fn_move_coerce, maybe_singleton_coerce,
    resolved_to_type, type_expr_to_infer_in_assoc_ctx,
};
use crate::data::typed_ast::DerivedCloneOrder;

/// A `TypedFunDecl` for an impl-block method: everything but `body` is copied
/// straight off the source `FunDecl` (methods carry no top-level identity).
fn method_fun_decl(
    method: &FunDecl,
    param_ids: Vec<Option<crate::identity::LocalId>>,
    body: FunBody,
) -> TypedFunDecl {
    TypedFunDecl {
        name: method.name.clone(),
        generics: method.generics.clone(),
        params: method.params.clone(),
        param_ids,
        return_type: method.return_type.clone(),
        body,
        abstract_signature: None,
        abstract_body: None,
        nested_definitions: Vec::new(),
        local_id: None,
        def_id: None,
        span: method.span.clone(),
    }
}

/// ADR-0063: a let-bound polymorphic closure is a generic definition like any generic
/// function, so it gets the same retained abstract signature and body. The closure's
/// parameters, return type and body stand in for a function declaration, and its own
/// span keys the definition-time facts recorded while inferring it.
// arch-implements: ["arch.move-check.requirement-5"]
fn closure_definition(
    ld: &crate::data::ast::LetDecl,
    params: &[crate::data::ast::Param],
    return_type: Option<&crate::data::ast::TypeExpr>,
    body: &crate::data::ast::Block,
    closure_span: &crate::data::ast::Span,
    ctx: &mut ConstructCtx,
) -> Result<Option<Box<TypedFunDecl>>, MetelError> {
    let Some(scheme) = ctx.scheme_at(&ld.span).cloned() else {
        return Ok(None);
    };
    let fun = crate::data::ast::FunDecl {
        visibility: crate::data::ast::Visibility::Private,
        name: ld.name.clone(),
        generics: Vec::new(),
        where_clause: None,
        params: params.to_vec(),
        return_type: return_type.cloned(),
        native: None,
        body: body.clone(),
        span: closure_span.clone(),
    };
    let binder = ctx.definition_binder_at(&ld.span);
    let abstract_signature = binder
        .map(|binder| {
            super::super::handoff::freeze_declaration_signature(
                &scheme,
                binder,
                &fun,
                ctx.registry,
                ctx.current_module,
                ctx.resolved_facts.definition_aspect_arguments(&fun.span),
            )
        })
        .transpose()?;
    let abstract_body = abstract_signature.as_ref().map(|signature| {
        super::super::handoff::prepare_abstract_body(
            signature,
            &scheme,
            &fun,
            ctx.resolved_facts,
            ctx.identity,
            ctx.registry,
        )
    });
    reject_non_exhaustive(abstract_body.as_ref())?;
    let nested_definitions = if abstract_body.is_some() {
        prepare_nested_definitions(&fun.body, ctx)
    } else {
        Vec::new()
    };
    Ok(Some(Box::new(TypedFunDecl {
        name: fun.name,
        generics: fun.generics,
        params: fun.params,
        param_ids: ctx.param_local_ids(params),
        return_type: fun.return_type,
        body: FunBody::Generic(fun.body),
        abstract_signature,
        abstract_body,
        nested_definitions,
        local_id: ctx.local_binding_at(&ld.span),
        def_id: None,
        span: fun.span,
    })))
}

/// A `let` of a closure literal that is generalized over type or row variables, kept as a `GenericClosure` whose body is
/// rebuilt at each call. Out of line so `construct_decl`'s own frame stays small.
#[inline(never)]
fn construct_generic_closure_let(
    ld: &crate::data::ast::LetDecl,
    (captures, call_multiplicity, call_mutation, asserts_copy): (
        &[crate::data::ast::CaptureSpec],
        crate::data::types::CallMultiplicity,
        crate::data::types::CallMutation,
        bool,
    ),
    (params, return_type, body, cls_span): (
        &[crate::data::ast::Param],
        Option<&crate::data::ast::TypeExpr>,
        &crate::data::ast::Block,
        &crate::data::ast::Span,
    ),
    ctx: &mut ConstructCtx,
) -> Result<TypedDecl, MetelError> {
    if asserts_copy && let Some(err) = super::closure_copy_assertion_error(captures, ctx) {
        return Err(err);
    }
    let capture_inits = super::expressions::construct_capture_inits(captures, asserts_copy, ctx)?;
    let mut capture_entry_types = ctx.capture_entry_types(captures);
    for (entry, init) in capture_entry_types.iter_mut().zip(&capture_inits) {
        if let Some(init) = init {
            *entry = Some(init.ty().clone());
        }
    }
    let definition = closure_definition(ld, params, return_type, body, cls_span, ctx)?;
    Ok(TypedDecl::Let(TypedLetDecl {
        name: ld.name.clone(),
        type_ann: ld.type_ann.clone(),
        value: TypedExpr::GenericClosure {
            name: Some(ld.name.clone()),
            scheme_id: ctx.binding_id_at(&ld.span),
            definition,
            is_function_alias: false,
            captures: captures.to_vec(),
            capture_ids: ctx.capture_local_ids(captures),
            capture_types: ctx.capture_types(captures, &capture_inits),
            capture_entry_types,
            capture_inits,
            call_multiplicity,
            call_mutation,
            params: params.to_vec(),
            param_ids: ctx.param_local_ids(params),
            return_type: return_type.cloned(),
            body: body.clone(),
            ty: Type::unit(),
            span: cls_span.clone(),
        },
        def_id: None,
        local_id: ctx.local_binding_at(&ld.span),
        span: ld.span.clone(),
    }))
}

#[allow(clippy::too_many_lines)]
pub(super) fn construct_decl(decl: &Decl, ctx: &mut ConstructCtx) -> Result<TypedDecl, MetelError> {
    match decl {
        Decl::Let(ld) => {
            // Let-polymorphism: if a closure is in scheme_ids with quantified vars,
            // store it as GenericClosure. The name stays absent from ctx.env so call
            // sites use scheme_ids instantiation in construct_call.
            if let Expr::Closure {
                captures,
                call_multiplicity,
                call_mutation,
                asserts_copy,
                params,
                return_type,
                body,
                span: cls_span,
            } = &ld.value
                && let Some(scheme) = ctx.scheme_at(&ld.span)
                && !scheme.quantified_vars.is_empty()
            {
                return construct_generic_closure_let(
                    ld,
                    (captures, *call_multiplicity, *call_mutation, *asserts_copy),
                    (params, return_type.as_ref(), body, cls_span),
                    ctx,
                );
            }
            // metel-core#736 / RFC-0138: a bare reference to an already-declared
            // generic function (`let alias = identity;`) needs the same treatment
            // as the closure-literal case above -- the widened inference-side gate
            // (`infer_decl`'s `Decl::Let` arm) re-generalizes `alias` into
            // `scheme_ids` under its own binding whenever this shape matches, so the
            // check below is exactly the closure case's own check, just sourcing
            // `params`/`return_type`/`body` from the referenced function's own
            // declaration (via `ctx.fn_table`, hoisted in `construct_program`/
            // `construct_block`) instead of an inline literal.
            if let Expr::Ident(_, ident_span) = &ld.value
                && let Some(scheme) = ctx.scheme_at(&ld.span)
                && !scheme.quantified_vars.is_empty()
                && let Some((params, return_type, body)) = ctx.lookup_fn_decl(ident_span)
            {
                let (params, return_type, body) =
                    (params.clone(), return_type.clone(), body.clone());
                return Ok(TypedDecl::Let(TypedLetDecl {
                    name: ld.name.clone(),
                    type_ann: ld.type_ann.clone(),
                    value: TypedExpr::GenericClosure {
                        name: Some(ld.name.clone()),
                        scheme_id: ctx.binding_id_at(&ld.span),
                        definition: None,
                        is_function_alias: true,
                        captures: vec![],
                        capture_ids: vec![],
                        capture_types: vec![],
                        capture_entry_types: vec![],
                        capture_inits: vec![],
                        call_multiplicity: crate::data::types::CallMultiplicity::Many,
                        call_mutation: crate::data::types::CallMutation::Reading,
                        param_ids: ctx.param_local_ids(&params),
                        params,
                        return_type,
                        body,
                        ty: Type::unit(),
                        span: ident_span.clone(),
                    },
                    def_id: None,
                    local_id: ctx.local_binding_at(&ld.span),
                    span: ld.span.clone(),
                }));
            }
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
            ctx.note_consumed(&value);
            let ty = expected_ty.unwrap_or_else(|| value.ty().clone());
            let into_environment = ctx.refers_into_enclosing_environment(&value);
            ctx.bind(&ld.name, &ld.span, ty);
            if into_environment && let Some(binding) = ctx.binding_id_at(&ld.span) {
                ctx.environment_references.insert(binding);
            }
            Ok(TypedDecl::Let(TypedLetDecl {
                name: ld.name.clone(),
                type_ann: ld.type_ann.clone(),
                value,
                def_id: None,
                local_id: ctx.local_binding_at(&ld.span),
                span: ld.span.clone(),
            }))
        }
        Decl::LetPattern(decl) => {
            let value = construct_expr(&decl.value, None, ctx)?;
            ctx.note_consumed(&value);
            let resolved = super::patterns::resolve_nested_patterns(
                &decl.pattern,
                value.ty(),
                &super::patterns::ConstructPatternTypes(ctx),
            );
            construct_pattern_bindings(&resolved, value.ty(), decl.mutable, ctx)?;
            let pattern = lower_typed_pattern(&resolved, ctx);
            // RFC-0151: a declaration binds, so its pattern must match every value of the type.
            if !is_catch_all_pattern(&pattern) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0008,
                    "refutable pattern in a declaration: a literal or variant sub-pattern can fail to match; \
                     use `match` instead",
                    &decl.span,
                ));
            }
            Ok(TypedDecl::LetPattern {
                pattern,
                mutable: decl.mutable,
                value,
                span: decl.span.clone(),
            })
        }
        Decl::Mut(md) => {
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
            ctx.note_consumed(&value);
            let ty = expected_ty.unwrap_or_else(|| value.ty().clone());
            ctx.bind_mut(&md.name, &md.span, ty);
            Ok(TypedDecl::Mut(TypedMutDecl {
                name: md.name.clone(),
                type_ann: md.type_ann.clone(),
                value,
                def_id: None,
                local_id: ctx.local_binding_at(&md.span),
                span: md.span.clone(),
            }))
        }
        Decl::Fun(fd) => construct_fun_decl(fd, ctx),
        Decl::Struct(sd) => Ok(TypedDecl::Struct(TypedStructDecl {
            name: sd.name.clone(),
            generics: sd.generics.clone(),
            fields: sd.fields.clone(),
            span: sd.span.clone(),
        })),
        Decl::Enum(ed) => Ok(TypedDecl::Enum(TypedEnumDecl {
            name: ed.name.clone(),
            generics: ed.generics.clone(),
            variants: ed.variants.clone(),
            span: ed.span.clone(),
        })),
        Decl::Impl(ib) => construct_impl_decl(ib, ctx),
        Decl::Aspect(td) => Ok(TypedDecl::Aspect(TypedAspectDecl {
            name: td.name.clone(),
            generics: td.generics.clone(),
            methods: td.methods.clone(),
            span: td.span.clone(),
        })),
        Decl::TypeAlias(_) => {
            unreachable!("RFC-0160 type aliases are expanded before typechecking")
        }
        Decl::Stmt(stmt) => Ok(TypedDecl::Stmt(Box::new(construct_stmt(stmt, ctx)?))),
    }
}

#[allow(clippy::too_many_lines)]
pub(super) fn construct_fun_decl(
    fun: &FunDecl,
    ctx: &mut ConstructCtx,
) -> Result<TypedDecl, MetelError> {
    // Native functions carry no Metel body; lower the host binding to a NativeKey
    // and emit a Native body for the evaluator to dispatch (METEL-182).
    if let Some(binding) = &fun.native {
        let key = crate::stdlib::native_keys::NativeKey::from_path(&binding.key_path).ok_or_else(
            || {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!(
                        "unknown native binding `@{}`; no host implementation is registered for it",
                        binding.key_path.join(".")
                    ),
                    &binding.span,
                )
            },
        )?;
        return Ok(TypedDecl::Fun(TypedFunDecl {
            name: fun.name.clone(),
            generics: fun.generics.clone(),
            params: fun.params.clone(),
            param_ids: ctx.param_local_ids(&fun.params),
            return_type: fun.return_type.clone(),
            body: FunBody::Native(key),
            abstract_signature: None,
            abstract_body: None,
            nested_definitions: Vec::new(),
            local_id: ctx.local_binding_at(&fun.span),
            def_id: None,
            span: fun.span.clone(),
        }));
    }

    let scheme = ctx
        .scheme_at(&fun.span)
        .ok_or_else(|| MetelError::internal(format!("missing type for fn `{}`", fun.name)))?
        .clone();

    let body = if scheme.quantified_vars.is_empty() {
        let (param_types, ret_ty) = match ctx.subst.apply(&scheme.ty) {
            InferType::Fun(params, ret, ..) => {
                let pts = params
                    .iter()
                    .map(|p| infer_type_to_type(p, &fun.span))
                    .collect::<Result<Vec<_>, _>>()?;
                let rt = infer_type_to_type(&ret, &fun.span).ok();
                (pts, rt)
            }
            _ => {
                return Err(MetelError::internal(format!(
                    "expected Fun type for `{}`",
                    fun.name
                )));
            }
        };
        ctx.push_scope();
        let saved_flow = ctx.flow_enter_body();
        for (param, ty) in fun.params.iter().zip(param_types.iter()) {
            ctx.bind(&param.name, &param.span, ty.clone());
        }
        let saved_return = ctx.push_return_type(ret_ty.clone());
        let typed_block = construct_block(&fun.body, ret_ty.as_ref(), ctx)?;
        ctx.pop_return_type(saved_return);
        ctx.flow_exit_body(saved_flow);
        ctx.pop_scope();
        // RFC-0078 §6: a function declared `-> !` must diverge on every path.
        if matches!(ret_ty, Some(Type::Never)) && !fun_body_diverges(&typed_block) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0016,
                format!(
                    "function `{}` is declared `-> !` but does not diverge on all paths",
                    fun.name
                ),
                &fun.span,
            ));
        }
        FunBody::Typed(typed_block)
    } else if scheme.quantified_vars.iter().all(|qvar| {
        scheme.opaque_returns.iter().any(|opaque| {
            if let Some((_, _concrete_ty)) = opaque {
                // Check if this quantified var is bound to a concrete type in opaque_returns
                // We need to find if there's an opaque entry that covers this quantified var position
                if let Some(idx) = scheme.quantified_vars.iter().position(|v| v == qvar) {
                    scheme.opaque_returns.get(idx).is_some()
                } else {
                    false
                }
            } else {
                false
            }
        })
    }) {
        // All quantified vars are accounted for by opaque_returns - eager build
        let mut subst = Substitution::new();
        for (i, qvar) in scheme.quantified_vars.iter().enumerate() {
            if let Some(Some((_, concrete_ty))) = scheme.opaque_returns.get(i) {
                subst.bind(*qvar, InferType::Concrete(concrete_ty.clone()));
            }
        }
        let substituted_ty = subst.apply(&scheme.ty);
        let (param_types, ret_ty) = match substituted_ty {
            InferType::Fun(params, ret, ..) => {
                let pts = params
                    .iter()
                    .map(|p| infer_type_to_type(p, &fun.span))
                    .collect::<Result<Vec<_>, _>>()?;
                let rt = infer_type_to_type(&ret, &fun.span).ok();
                (pts, rt)
            }
            _ => {
                return Err(MetelError::internal(format!(
                    "expected Fun type for `{}`",
                    fun.name
                )));
            }
        };
        ctx.push_scope();
        let saved_flow = ctx.flow_enter_body();
        for (param, ty) in fun.params.iter().zip(param_types.iter()) {
            ctx.bind(&param.name, &param.span, ty.clone());
        }
        let saved_return = ctx.push_return_type(ret_ty.clone());
        let typed_block = construct_block(&fun.body, ret_ty.as_ref(), ctx)?;
        ctx.pop_return_type(saved_return);
        ctx.flow_exit_body(saved_flow);
        ctx.pop_scope();
        // RFC-0078 §6: a function declared `-> !` must diverge on every path.
        if matches!(ret_ty, Some(Type::Never)) && !fun_body_diverges(&typed_block) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0016,
                format!(
                    "function `{}` is declared `-> !` but does not diverge on all paths",
                    fun.name
                ),
                &fun.span,
            ));
        }
        FunBody::Typed(typed_block)
    } else {
        FunBody::Generic(fun.body.clone())
    };

    let definition_scheme = ctx
        .resolved_facts
        .definition_template(&fun.span)
        .map_or(&scheme, |(definition, _)| definition);
    let abstract_signature = if definition_scheme.quantified_vars.is_empty() {
        None
    } else {
        let binder = ctx.definition_binder_at(&fun.span);
        binder
            .map(|binder| {
                super::super::handoff::freeze_declaration_signature(
                    definition_scheme,
                    binder,
                    fun,
                    ctx.registry,
                    ctx.current_module,
                    ctx.resolved_facts.definition_aspect_arguments(&fun.span),
                )
            })
            .transpose()?
    };

    let abstract_body = abstract_signature.as_ref().map(|signature| {
        super::super::handoff::prepare_abstract_body(
            signature,
            definition_scheme,
            fun,
            ctx.resolved_facts,
            ctx.identity,
            ctx.registry,
        )
    });
    reject_non_exhaustive(abstract_body.as_ref())?;
    let nested_definitions = if abstract_body.is_some() {
        prepare_nested_definitions(&fun.body, ctx)
    } else {
        Vec::new()
    };
    Ok(TypedDecl::Fun(TypedFunDecl {
        name: fun.name.clone(),
        generics: fun.generics.clone(),
        params: fun.params.clone(),
        param_ids: ctx.param_local_ids(&fun.params),
        return_type: fun.return_type.clone(),
        body,
        abstract_signature,
        abstract_body,
        nested_definitions,
        local_id: ctx.local_binding_at(&fun.span),
        def_id: None,
        span: fun.span.clone(),
    }))
}

/// Reject a `Deinit` impl that supplies a destructor body, while still allowing a
/// type to *declare* itself `Deinit`.
///
/// RFC-0071 §9c gates #290 (the `Deinit` aspect) on #261 (destructor invocation):
/// between them, a `drop` body compiles and never runs — "a feature that looks
/// functional and silently does nothing". This guard is tracked by #292; it
/// must remain until #261 lands, so that state cannot ship (#345).
///
/// The rejection is narrower than "reject `Deinit` impls", deliberately. Declaring
/// `Deinit` has type-level effects that are implemented and correct *today*, and
/// none of them involve the destructor running: `Copy`/`Deinit` exclusion,
/// `T: !Drop` bounds, the ban on `Deinit` for anonymous records, and the move
/// checker's refusal to partially move a `Deinit` value. An empty `fun drop(&var
/// self) {}` claims nothing that is not delivered. A body with statements in it does.
// arch-implements: ["arch.type-construction.requirement-5"]
// limit: ["LIMIT-EVALUATION-005"]
pub(super) fn reject_inert_destructor(
    ib: &ImplBlock,
    ctx: &ConstructCtx,
) -> Result<(), MetelError> {
    if ib.polarity != crate::data::ast::Polarity::Positive {
        return Ok(());
    }
    // Match the stdlib aspect by its declaring module, not by name, so a user
    // module's own unrelated `Deinit` aspect is unaffected — the same discipline
    // `coherence.rs` uses for the `Copy`/`Deinit` exclusion.
    let Some(aspect_name) = ib.aspect_name.as_deref() else {
        return Ok(());
    };
    if aspect_name != "Deinit" {
        return Ok(());
    }
    let is_std_core_drop = ctx
        .registry
        .aspect_declaring_module_in(ctx.current_module, aspect_name)
        .is_some_and(|module| module.as_slice() == ["std".to_string(), "core".to_string()]);
    if !is_std_core_drop {
        return Ok(());
    }

    for method in &ib.methods {
        if method.name != "deinit" {
            continue;
        }
        let body_is_empty = method.body.stmts.is_empty() && method.body.tail.is_none();
        if body_is_empty {
            continue;
        }
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            "a `deinit` body cannot run yet: destructor invocation is not implemented \
             (metel-core#261), so this cleanup would silently never happen. Leave the \
             body empty to declare the type `Deinit` for its type-level effects — \
             `Copy` exclusion, `!Deinit` bounds, and the partial-move ban — or move the \
             cleanup into an ordinary method the caller invokes"
                .to_string(),
            &method.span,
        ));
    }
    Ok(())
}

pub(super) fn construct_impl_decl(
    ib: &ImplBlock,
    ctx: &mut ConstructCtx,
) -> Result<TypedDecl, MetelError> {
    reject_inert_destructor(ib, ctx)?;
    // An impl block that declares its own generics (RFC-0036 conditional impls,
    // RFC-0061 structural blanket impls: `impl<T: Bound> Aspect for Type<T>` /
    // `impl<T: Display> Display for T[]`) can't have its methods eagerly constructed
    // against a concrete `self` type here — same reason generic-struct methods
    // already defer to `FunBody::Generic` below. Real bound-satisfaction checking at
    // each instantiation is issue #241/#245's job, not this one's; this only needs to
    // not crash on construction.
    // Structural targets (`T[]`, tuples, `fun` types, anonymous records) have no
    // nominal name to key registry lookups on, so they key on the empty string
    // and their methods take the deferred path below. This used to be reachable
    // only when the impl also declared generics; a structural target *without*
    // them fell through to an internal error (metel-core#581).
    super::super::reject_unregisterable_impl_target(ib)?;
    let defers_bodies = super::super::impl_defers_method_bodies(ib);
    let target_name = super::super::impl_target_head(&ib.target_type)
        .map(ToString::to_string)
        .unwrap_or_default();
    // RFC-0282: a default body's `Self::f`, built here or written out into the block's methods,
    // selects this implementation; its aspect arguments say which when the type has several.
    let impl_aspect = ib.aspect_name.as_ref().and_then(|aspect| {
        let arguments = ib
            .aspect_type_args
            .iter()
            .map(|argument| {
                resolved_to_type(&ctx.type_expr_to_infer_ctx(argument), ctx.subst, &ib.span).ok()
            })
            .collect::<Option<Vec<_>>>()?;
        Some((aspect.clone(), arguments))
    });
    let outer_aspect = std::mem::replace(&mut ctx.impl_aspect, impl_aspect);
    let mut methods = ib
        .methods
        .iter()
        .map(|method| {
            let mut typed = construct_impl_method(method, &target_name, defers_bodies, ctx)?;
            retain_abstract_method(method, ib, &mut typed, ctx)?;
            Ok(typed)
        })
        .collect::<Result<Vec<_>, _>>()?;
    // Default aspect-method bodies are constructed eagerly against a concrete `self`
    // type today (see `construct_default_aspect_method`) — not sound to do against a
    // conditional/structural target without knowing the concrete instantiation.
    // Skipped for now when the impl has its own generics; issue #241/#245's job to
    // do this properly once bound-satisfaction checking exists.
    //
    // Also skipped for a negative impl (RFC-0081, issue #264): `impl !Aspect for
    // Type {}` declares non-implementation, so it must not inherit the aspect's
    // default method bodies — that would make the type appear to implement the
    // aspect via inherited defaults, the opposite of what a negative impl means.
    if !defers_bodies && ib.polarity == crate::data::ast::Polarity::Positive {
        methods.extend(construct_default_aspect_methods(ib, &target_name, ctx)?);
    }
    ctx.impl_aspect = outer_aspect;

    // Resolve aspect_id from the symbol table when available.
    let aspect_id = ib
        .aspect_name
        .as_deref()
        .and_then(|aspect_name| super::calls::resolve_aspect_id(ctx, aspect_name));

    // metel-core#1228: does this impl's target name one specific instantiation
    // (`extend W<i64>: Tag`) or every one of them (`extend Option<T> { ... }`,
    // whose written argument is exactly `Option`'s own declared generic
    // parameter, in the same position -- not a real generic re-declaration on
    // the `extend` itself, which `ib.generics` alone would miss)?
    let target_instantiation_args = match &ib.target_type {
        TypeExpr::Named(target_type_name, args, _) if !args.is_empty() => {
            let struct_generic_names = ctx
                .registry
                .struct_generic_names_for(ctx.current_module, target_type_name)
                .cloned()
                .unwrap_or_default();
            let covers_every_instantiation = args.len() == struct_generic_names.len()
                && args.iter().zip(struct_generic_names.iter()).all(|(arg, gname)| {
                    matches!(arg, TypeExpr::Named(n, inner, _) if inner.is_empty() && n == gname)
                        // RFC-0121 item 2: `extend<R> Session<..R>` splices the impl's
                        // own row generic, which any instantiation's row binds -- the
                        // same "every instantiation" as writing the param's own name.
                        || matches!(arg, TypeExpr::RowArg(tail)
                            if tail.var.as_deref().is_some_and(|v| {
                                ib.generics.iter().any(|g| g.name == v)
                            }))
                });
            if covers_every_instantiation {
                None
            } else {
                Some(args.clone())
            }
        }
        _ => None,
    };

    let row_guards = row_guards_for_impl(ib);
    let derived_clone_order = (ib.from_clause && ib.aspect_name.as_deref() == Some("Clone"))
        .then(|| derived_clone_order_of(&target_name, ctx));

    Ok(TypedDecl::Impl(TypedImplBlock {
        polarity: ib.polarity,
        generics: ib.generics.clone(),
        aspect_name: ib.aspect_name.clone(),
        aspect_id,
        target_type_id: ctx.type_symbol_id(&target_name),
        aspect_type_args: ib.aspect_type_args.clone(),
        target_instantiation_args,
        row_guards,
        derived_clone_order,
        target_type: ib.target_type.clone(),
        methods,
        span: ib.span.clone(),
    }))
}

/// The declaration order of the fields (struct) or of each variant's payload (enum) of `target_name`.
fn derived_clone_order_of(target_name: &str, ctx: &ConstructCtx) -> DerivedCloneOrder {
    if let Some(fields) = ctx.registry.struct_fields(ctx.current_module, target_name) {
        return DerivedCloneOrder {
            fields: fields.iter().map(|f| f.name.clone()).collect(),
            variants: Vec::new(),
        };
    }
    DerivedCloneOrder {
        fields: Vec::new(),
        variants: ctx
            .registry
            .enum_info(ctx.current_module, target_name)
            .map(|info| {
                info.variants
                    .iter()
                    .map(|v| {
                        (
                            v.name.clone(),
                            v.fields.iter().map(|f| f.name.clone()).collect(),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default(),
    }
}

fn retain_abstract_method(
    method: &FunDecl,
    implementation: &ImplBlock,
    typed: &mut TypedFunDecl,
    ctx: &mut ConstructCtx,
) -> Result<(), MetelError> {
    if !matches!(typed.body, FunBody::Generic(_)) {
        return Ok(());
    }
    let inherited = inherited_method_identity(method, implementation, ctx);
    let identity =
        inherited
            .as_ref()
            .map_or(ctx.identity, |(_, spans)| crate::identity::FrozenIdentity {
                members: ctx.identity.members,
                binding_spans: spans,
            });
    let facts = ctx.resolved_facts.for_definition(&method.span);
    let Some((scheme, generics)) = facts.definition_template(&method.span) else {
        return Ok(());
    };
    // The runtime method-group symbol is not a definition identity: conditional
    // variants have separate lexical bodies and binder-local parameters.
    let Some(binder) = identity.binding_spans.get(&method.span) else {
        return Ok(());
    };
    let mut definition = method.clone();
    definition.generics.clone_from(generics);
    let signature = super::super::handoff::freeze_declaration_signature(
        scheme,
        binder,
        &definition,
        ctx.registry,
        ctx.current_module,
        facts.definition_aspect_arguments(&method.span),
    )?;
    typed.abstract_body = Some(super::super::handoff::prepare_abstract_body(
        &signature,
        scheme,
        &definition,
        facts,
        identity,
        ctx.registry,
    ));
    reject_non_exhaustive(typed.abstract_body.as_ref())?;
    typed.abstract_signature = Some(signature);
    typed.nested_definitions = prepare_nested_definitions(&definition.body, ctx);
    Ok(())
}

fn inherited_method_identity(
    method: &FunDecl,
    implementation: &ImplBlock,
    ctx: &mut ConstructCtx,
) -> Option<(crate::identity::BindingId, crate::identity::BindingSpans)> {
    let identity = ctx.identity;
    if identity.binding_spans.get(&method.span).is_some()
        || !ctx.resolved_facts.has_definition_snapshot(&method.span)
    {
        return None;
    }
    let aspect = implementation.aspect_name.as_deref()?;
    let declaring_module = ctx
        .registry
        .aspect_declaring_module_in(ctx.current_module, aspect)?;
    let aspect_identity = ctx.written_type_id(aspect)?;
    let source_method = ctx.registry.aspect_default_method_symbol(
        declaring_module,
        aspect_identity,
        &method.name,
    )?;
    let target = match &implementation.target_type {
        TypeExpr::Record(_) | TypeExpr::OpenRecord(..) => {
            crate::identity::InheritedMethodTarget::Record
        }
        TypeExpr::Named(name, _, _) => {
            crate::identity::InheritedMethodTarget::Nominal(ctx.written_type_id(name)?)
        }
        _ => return None,
    };
    let ordinal = ctx
        .inherited_method_ordinals
        .entry((source_method, target))
        .or_default();
    let allocated = crate::identity::allocate_inherited_body(
        source_method,
        target,
        ctx.current_module,
        *ordinal,
        method,
        identity.binding_spans,
    );
    *ordinal += 1;
    Some(allocated)
}

pub(super) fn construct_impl_method(
    method: &FunDecl,
    target_name: &str,
    impl_has_generics: bool,
    ctx: &mut ConstructCtx,
) -> Result<TypedFunDecl, MetelError> {
    // Native method: no Metel body; lower the host binding to a NativeKey
    // (METEL-181). Dispatched at runtime by the evaluator's impl-method path.
    if let Some(binding) = &method.native {
        let key = crate::stdlib::native_keys::NativeKey::from_path(&binding.key_path).ok_or_else(
            || {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!(
                        "unknown native binding `@{}`; no host implementation is registered for it",
                        binding.key_path.join(".")
                    ),
                    &binding.span,
                )
            },
        )?;
        return Ok(method_fun_decl(
            method,
            ctx.param_local_ids(&method.params),
            FunBody::Native(key),
        ));
    }

    // Methods on a generic struct OR generic enum have T-typed params that can't be
    // resolved to concrete types in Pass 2 without call-site type args. Store the body
    // as Generic (untyped) so the evaluator constructs it at runtime — same pattern as
    // top-level generic fns. (Using raw_struct_type_params would miss enums, whose
    // methods would then be eagerly constructed here and fail on e.g. `match self`.)
    // Also deferred whenever the *impl block itself* declares generics (RFC-0036/
    // RFC-0061) — `target_name` may not even name a real struct/enum in that case
    // (RFC-0061's structural targets), so `struct_generic_names_for` can't be relied
    // on to catch it. And deferred whenever the *method itself* declares its own
    // generics (RFC-0040 §7, issue #746) -- a method on an otherwise-concrete target
    // (`extend Foo { fun describe<U: Aspect>(...) }`) is just as unresolvable here
    // without call-site type args as an impl-level generic is; missing this case used
    // to eagerly resolve `U` as a literal, nonexistent named type instead of deferring.
    // RFC-0121 item 6: a record-tail parameter (`{ x, ..R }`) has no concrete
    // type here either -- it is instantiated per call by the argument's own
    // row, so such a method defers exactly like a generic one.
    let has_open_row_param = method
        .params
        .iter()
        .any(|p| matches!(p.type_ann, Some(TypeExpr::OpenRecord(..))));
    let is_generic_target = impl_has_generics
        || has_open_row_param
        || !method.generics.is_empty()
        || ctx
            .registry
            .struct_generic_names_for(ctx.current_module, target_name)
            .is_some_and(|names| !names.is_empty());
    if is_generic_target {
        return Ok(method_fun_decl(
            method,
            ctx.param_local_ids(&method.params),
            FunBody::Generic(method.body.clone()),
        ));
    }

    let self_ty =
        super::super::inference::primitive_type_from_name(target_name).unwrap_or_else(|| {
            Type::Named(
                target_name.to_string(),
                vec![],
                crate::data::types::NominalId::NONE,
            )
        });
    // #774: `type_expr_to_infer_with_self` resolves `Self` but carries no
    // `AssocResolveCtx` (no registry access), which `Self.{ field }` needs to look
    // up the target struct's actual fields -- mirrors the same fix in inference.rs's
    // own `infer_impl_method`, this pass's Pass-1 counterpart.
    let assoc_ctx = AssocResolveCtx {
        registry: ctx.registry,
        current_module: ctx.current_module,
        current_aspect: None,
        local_types: &ctx.local_struct_ids,
    };
    let te_to_infer =
        |te: &TypeExpr| type_expr_to_infer_in_assoc_ctx(te, Some(target_name), &assoc_ctx);
    let param_types: Vec<Type> = method
        .params
        .iter()
        .map(|p| {
            if p.name == "self" {
                Ok(self_ty.clone())
            } else {
                p.type_ann.as_ref().map_or_else(
                    || {
                        Err(MetelError::type_error(
                            TypeErrorCode::T0002,
                            format!("parameter `{}` needs a type annotation", p.name),
                            &p.span,
                        ))
                    },
                    |ann| resolved_to_type(&te_to_infer(ann), ctx.subst, &p.span),
                )
            }
        })
        .collect::<Result<_, _>>()?;
    let ret_ty = method
        .return_type
        .as_ref()
        .map(|ann| resolved_to_type(&te_to_infer(ann), ctx.subst, &method.span))
        .transpose()?;
    ctx.push_scope();
    let saved_flow = ctx.flow_enter_body();
    for (p, ty) in method.params.iter().zip(param_types.iter()) {
        ctx.bind(&p.name, &p.span, ty.clone());
    }
    let saved_return = ctx.push_return_type(ret_ty.clone());
    let saved_self = ctx.push_self_type_name(Some(target_name.to_string()));
    let typed_block = construct_block(&method.body, ret_ty.as_ref(), ctx)?;
    ctx.pop_self_type_name(saved_self);
    ctx.pop_return_type(saved_return);
    ctx.flow_exit_body(saved_flow);
    ctx.pop_scope();
    Ok(method_fun_decl(
        method,
        ctx.param_local_ids(&method.params),
        FunBody::Typed(typed_block),
    ))
}

// Synthesize typed method bodies for aspect methods not provided by this impl block.
// Bodies come from the aspect's default_body; Self is substituted with the concrete target type.
// The evaluator never needs to know about defaults — see ADR-0034.
pub(super) fn construct_default_aspect_methods(
    ib: &ImplBlock,
    target_name: &str,
    ctx: &mut ConstructCtx,
) -> Result<Vec<TypedFunDecl>, MetelError> {
    let Some(aspect_name) = &ib.aspect_name else {
        return Ok(vec![]);
    };
    let Some(methods) = ctx
        .registry
        .aspect_method_defs_in(ctx.current_module, aspect_name)
        .cloned()
    else {
        return Ok(vec![]);
    };
    let provided: std::collections::HashSet<&str> =
        ib.methods.iter().map(|m| m.name.as_str()).collect();
    methods
        .iter()
        .filter(|method| method.default_body.is_some() && !provided.contains(method.name.as_str()))
        .map(|method| construct_default_aspect_method(method, target_name, ctx))
        .collect()
}

pub(super) fn construct_default_aspect_method(
    method: &AspectMethod,
    target_name: &str,
    ctx: &mut ConstructCtx,
) -> Result<TypedFunDecl, MetelError> {
    let self_ty =
        super::super::inference::primitive_type_from_name(target_name).unwrap_or_else(|| {
            Type::Named(
                target_name.to_string(),
                vec![],
                crate::data::types::NominalId::NONE,
            )
        });
    // #774: `type_expr_to_infer_with_self` resolves `Self` but carries no
    // `AssocResolveCtx` (no registry access), which `Self.{ field }` needs to look
    // up the target struct's actual fields -- mirrors the same fix in inference.rs's
    // own `infer_impl_method`, this pass's Pass-1 counterpart.
    let assoc_ctx = AssocResolveCtx {
        registry: ctx.registry,
        current_module: ctx.current_module,
        current_aspect: None,
        local_types: &ctx.local_struct_ids,
    };
    let te_to_infer =
        |te: &TypeExpr| type_expr_to_infer_in_assoc_ctx(te, Some(target_name), &assoc_ctx);
    let param_types: Vec<Type> = method
        .params
        .iter()
        .map(|p| {
            if p.name == "self" {
                Ok(self_ty.clone())
            } else {
                p.type_ann.as_ref().map_or_else(
                    || {
                        Err(MetelError::type_error(
                            TypeErrorCode::T0002,
                            format!("parameter `{}` needs a type annotation", p.name),
                            &p.span,
                        ))
                    },
                    |ann| resolved_to_type(&te_to_infer(ann), ctx.subst, &p.span),
                )
            }
        })
        .collect::<Result<_, _>>()?;
    let ret_ty = method
        .return_type
        .as_ref()
        .map(|ann| resolved_to_type(&te_to_infer(ann), ctx.subst, &method.span))
        .transpose()?;
    let body = method
        .default_body
        .as_ref()
        .ok_or_else(|| MetelError::internal("missing aspect default body"))?;
    let patched = crate::data::ast::with_impl_type(body, target_name);
    let body = patched.as_ref().unwrap_or(body);
    ctx.push_scope();
    for (p, ty) in method.params.iter().zip(param_types.iter()) {
        ctx.bind(&p.name, &p.span, ty.clone());
    }
    let saved_return = ctx.push_return_type(ret_ty.clone());
    let saved_self = ctx.push_self_type_name(Some(target_name.to_string()));
    let typed_block = construct_block(body, ret_ty.as_ref(), ctx)?;
    ctx.pop_self_type_name(saved_self);
    ctx.pop_return_type(saved_return);
    ctx.pop_scope();
    Ok(TypedFunDecl {
        name: method.name.clone(),
        generics: method.generics.clone(),
        param_ids: ctx.param_local_ids(&method.params),
        params: method.params.clone(),
        return_type: method.return_type.clone(),
        body: FunBody::Typed(typed_block),
        abstract_signature: None,
        abstract_body: None,
        nested_definitions: Vec::new(),
        local_id: None,
        def_id: None,
        span: method.span.clone(),
    })
}

/// RFC-0121 item 5: the row conditions an impl places on its target's type arguments,
/// for runtime dispatch among disjoint row-conditional impls. A target argument that
/// is an impl generic -- written plainly or as a row splice (`Session<..R>`) -- takes
/// that generic's row bounds: inline (`row R: { .. }` / `!{ .. }`), in a `where`
/// constraint, and a `where R = { .. }` decomposition equation (which also bounds `R`).
fn row_guards_for_impl(ib: &crate::data::ast::ImplBlock) -> Vec<crate::data::typed_ast::RowGuard> {
    // An impl whose target is itself a record type (RFC-0121 §3): the receiver is the
    // row, so the one guard sits at position 0 -- a closed target is an exact row, a
    // row-tailed one carries its named fields plus whatever its tail variable's bounds
    // require.
    match &ib.target_type {
        TypeExpr::Record(fields) => {
            return vec![crate::data::typed_ast::RowGuard {
                position: 0,
                present: fields
                    .iter()
                    .map(|(label, ty)| (label.clone(), Some(ty.clone())))
                    .collect(),
                absent: vec![],
                exact: true,
            }];
        }
        TypeExpr::OpenRecord(fields, tail) => {
            let mut guard = tail
                .var
                .as_deref()
                .filter(|name| ib.generics.iter().any(|g| g.name == *name))
                .map_or_else(
                    || crate::data::typed_ast::RowGuard {
                        position: 0,
                        present: vec![],
                        absent: vec![],
                        exact: false,
                    },
                    |name| row_guard_for_generic(ib, name, 0),
                );
            guard.present.splice(
                0..0,
                fields
                    .iter()
                    .map(|(label, ty)| (label.clone(), Some(ty.clone()))),
            );
            return if guard.present.is_empty() && guard.absent.is_empty() {
                vec![]
            } else {
                vec![guard]
            };
        }
        _ => {}
    }
    let TypeExpr::Named(_, args, _) = &ib.target_type else {
        return vec![];
    };
    let mut guards = Vec::new();
    for (position, arg) in args.iter().enumerate() {
        let name = match arg {
            TypeExpr::Named(n, inner, _) if inner.is_empty() => n.as_str(),
            TypeExpr::RowArg(tail) => match tail.var.as_deref() {
                Some(v) => v,
                None => continue,
            },
            _ => continue,
        };
        if !ib.generics.iter().any(|g| g.name == name) {
            continue;
        }
        let guard = row_guard_for_generic(ib, name, position);
        if !guard.present.is_empty() || !guard.absent.is_empty() {
            guards.push(guard);
        }
    }
    guards
}

/// The guard for one impl generic at target position `position`: its inline row
/// bounds, its `where` bounds, and a `where R = { .. }` decomposition equation.
fn row_guard_for_generic(
    ib: &crate::data::ast::ImplBlock,
    name: &str,
    position: usize,
) -> crate::data::typed_ast::RowGuard {
    use crate::data::ast::Polarity;
    use crate::pipeline::type_checking::type_engine::GenericBound;

    let mut guard = crate::data::typed_ast::RowGuard {
        position,
        present: vec![],
        absent: vec![],
        exact: false,
    };
    let inline = ib
        .generics
        .iter()
        .filter(|g| g.name == name)
        .flat_map(|g| g.bounds.iter());
    let in_where = ib
        .where_clause
        .iter()
        .filter_map(|wc| wc.constraint_for(name))
        .flat_map(|c| c.bounds.iter());
    for bound in inline.chain(in_where) {
        let Some(GenericBound::Row(row)) = GenericBound::from_ast(bound) else {
            continue;
        };
        let fields = row.fields.into_iter().map(|f| (f.label, f.ty));
        if bound.polarity == Polarity::Positive {
            guard.exact |= !row.open;
            guard.present.extend(fields);
        } else {
            guard.absent.extend(fields);
        }
    }
    if let Some(eq) = ib
        .where_clause
        .as_ref()
        .and_then(|wc| wc.row_equation_for(name))
    {
        guard
            .present
            .extend(eq.fields.iter().map(|(l, t)| (l.clone(), Some(t.clone()))));
    }
    guard
}

/// The functions declared in a generic definition's body, each prepared as a definition of its own
/// (ADR-0068). They are not constructed with the body, which is not constructed ahead of time, so
/// this is where ownership analysis gets to see them. A nested function that cannot be prepared
/// carries no abstract body, which the move check reports as unanalysed rather than passing it.
/// A generic body whose `match` certainly misses a case is `T0008` at its definition, as a body without
/// type parameters is, whether or not anything instantiates it (metel-core#2429).
fn reject_non_exhaustive(
    preparation: Option<&crate::data::abstract_body::AbstractBodyPreparation>,
) -> Result<(), MetelError> {
    if let Some(crate::data::abstract_body::AbstractBodyPreparation::NonExhaustiveMatch { span }) =
        preparation
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0008,
            "non-exhaustive match: not all cases are covered".to_string(),
            span,
        ));
    }
    Ok(())
}

fn prepare_nested_definitions(
    body: &crate::data::ast::Block,
    ctx: &ConstructCtx,
) -> Vec<TypedFunDecl> {
    super::super::handoff::nested_functions(body)
        .into_iter()
        .map(|nested| nested_definition(nested, ctx))
        .collect()
}

fn nested_definition(nested: &FunDecl, ctx: &ConstructCtx) -> TypedFunDecl {
    let scheme = ctx.scheme_at(&nested.span).cloned();
    let abstract_signature = scheme
        .as_ref()
        .zip(ctx.definition_binder_at(&nested.span))
        .and_then(|(scheme, binder)| {
            super::super::handoff::freeze_declaration_signature(
                scheme,
                binder,
                nested,
                ctx.registry,
                ctx.current_module,
                ctx.resolved_facts.definition_aspect_arguments(&nested.span),
            )
            .ok()
        });
    let abstract_body =
        abstract_signature
            .as_ref()
            .zip(scheme.as_ref())
            .map(|(signature, scheme)| {
                match super::super::handoff::prepare_abstract_body(
                    signature,
                    scheme,
                    nested,
                    ctx.resolved_facts,
                    ctx.identity,
                    ctx.registry,
                ) {
                    // Nested definitions are prepared where no error can be reported; the move
                    // checker reports the body as unanalysed instead.
                    crate::data::abstract_body::AbstractBodyPreparation::NonExhaustiveMatch {
                        ..
                    } => crate::data::abstract_body::AbstractBodyPreparation::Pending {
                        reason: "match exhaustiveness facts are not yet sufficient".to_string(),
                    },
                    other => other,
                }
            });
    TypedFunDecl {
        name: nested.name.clone(),
        generics: nested.generics.clone(),
        params: nested.params.clone(),
        param_ids: ctx.param_local_ids(&nested.params),
        return_type: nested.return_type.clone(),
        body: FunBody::Generic(nested.body.clone()),
        abstract_signature,
        abstract_body,
        nested_definitions: Vec::new(),
        local_id: ctx.local_binding_at(&nested.span),
        def_id: None,
        span: nested.span.clone(),
    }
}
