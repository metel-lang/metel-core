use super::{
    AssignOp, AssignTarget, Expr, ForInit, FunGeneralization, GenericBound, HashMap, InferContext,
    InferType, MetelError, Param, SignatureEnv, Stmt, Substitution, TypeErrorCode, TypeExpr,
    TypeVar, ann_to_infer, builtin_pattern_method_type, chain_provides_mut_access,
    check_field_visibility, constrain_at_declared_boundary, infer_binop, infer_block,
    infer_enum_variant_literal, infer_field_assign_type, infer_literal, infer_match,
    infer_propagate_error, infer_struct_literal, infer_to_type_for_from, infer_type_name,
    infer_unaryop, is_shared_reference_chain, named_type_name, peel_all_references,
    record_projection_base_expr, resolve_row_bound_field, signature_type_expr_to_infer,
};
use crate::pipeline::type_checking::type_engine::{
    ArrayMethodSchemeVariant, DefinitionMethodFact, GenericMethodEntailment, RowConditionCheck,
    TypeScheme, negative_row_bound_failures, row_bound_failures,
};

fn check_explicit_closure_captures(
    captures: &[crate::data::ast::CaptureSpec],
    params: &[crate::data::ast::Param],
    body: &crate::data::ast::Block,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    use super::super::closure_uses::{capture_name, collect_closure_body_uses};

    if captures.is_empty() {
        return Ok(());
    }
    let mut bound = params.iter().map(|param| param.name.clone()).collect();
    let mut reads = std::collections::BTreeSet::new();
    let mut writes = std::collections::BTreeSet::new();
    let mut spans = HashMap::new();
    collect_closure_body_uses(body, &mut bound, &mut reads, &mut writes, &mut spans);
    // Generic bodies defer construction, so capture-list completeness must not
    // depend on reaching construction with a particular caller's type arguments.
    for name in reads.union(&writes) {
        // A hoisted local `fun` is an item, not a local value (RFC-0195): naming it captures nothing.
        if ctx.is_enclosing_local_value(name)
            && !captures.iter().any(|capture| capture_name(capture) == name)
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0026,
                format!("`{name}` is captured but not listed"),
                span,
            ));
        }
    }
    Ok(())
}

fn record_implicit_closure_captures(
    params: &[Param],
    body: &crate::data::ast::Block,
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) {
    use super::super::closure_uses::collect_closure_body_uses;
    let mut bound = params
        .iter()
        .map(|parameter| parameter.name.clone())
        .collect();
    let mut reads = std::collections::BTreeSet::new();
    let mut writes = std::collections::BTreeSet::new();
    let mut spans = HashMap::new();
    collect_closure_body_uses(body, &mut bound, &mut reads, &mut writes, &mut spans);
    let captures = reads
        .union(&writes)
        .filter_map(|name| {
            if !ctx.has_local_binding(name) {
                return None;
            }
            let ty = ctx.narrowed_infertype(name).or_else(|| ctx.lookup(name))?;
            ctx.record_implicit_capture_obligation(span.clone(), name.clone(), ty.clone());
            Some(super::super::type_engine::DefinitionImplicitCapture {
                name: name.clone(),
                span: spans.get(name)?.clone(),
                ty,
            })
        })
        .collect();
    // A transitive free use can have the same span in nested closures, but
    // each closure must retain its own pre-body entry shape.
    ctx.record_definition_implicit_captures(span.clone(), captures);
}

/// RFC-0282: a type parameter that carries evidence but occurs in no parameter and not in the
/// result is named at a call only by explicit type arguments (metel-core#2482). Without them
/// nothing in the call says what it stands for (`T0002`).
fn reject_undetermined_evidence(
    callee_name: &str,
    scheme: &TypeScheme,
    written: &[TypeVar],
    span: &crate::data::ast::Span,
) -> Result<(), MetelError> {
    let Some(&position) = scheme.evidence_positions().first() else {
        return Ok(());
    };
    let parameter = scheme
        .param_names
        .get(position)
        .filter(|name| !name.is_empty())
        .map_or_else(
            || "a type parameter".to_string(),
            |name| format!("`{name}`"),
        );
    // The declared parameters the call writes type arguments for (`written`), in the order they
    // bind: the call writes a type in place of each (there is no placeholder type argument).
    let declared = scheme
        .quantified_vars
        .iter()
        .zip(&scheme.param_names)
        .filter(|(var, name)| !name.is_empty() && written.contains(var))
        .map(|(_, name)| name.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    Err(MetelError::type_error(
        TypeErrorCode::T0002,
        format!(
            "cannot determine {parameter} at this call of `{callee_name}`: it occurs in no \
             parameter and not in the result, so the call names it with explicit type \
             arguments, a type for each of `{callee_name}`'s type parameters `<{declared}>`"
        ),
        span,
    ))
}

/// RFC-0282: a function whose evidence parameter occurs in no parameter and not in the result used
/// other than in a direct call. A direct call names that parameter with type arguments; a use as a
/// value has no type arguments, and the expected type cannot name a parameter the function's type
/// does not mention. A direct generic call is typed before its callee reaches the identifier rule,
/// so only a value use gets here.
fn reject_evidence_function_value(
    name: &str,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    if ctx.has_local_binding(name) {
        return Ok(());
    }
    let Some(scheme) = ctx.poly_scheme(name) else {
        return Ok(());
    };
    let Some(&position) = scheme.evidence_positions().first() else {
        return Ok(());
    };
    let parameter = scheme
        .param_names
        .get(position)
        .filter(|parameter| !parameter.is_empty())
        .map_or_else(
            || "a type parameter".to_string(),
            |parameter| format!("`{parameter}`"),
        );
    Err(MetelError::type_error(
        TypeErrorCode::T0002,
        format!(
            "cannot use `{name}` as a value: its type parameter {parameter} occurs in no parameter \
             and not in the result, so nothing at a use as a value names it; \
             call it in a closure with type arguments instead, as in `|| {name}::<..>(..)`"
        ),
        span,
    ))
}

fn constrain_explicit_call_arguments(
    callee_name: &str,
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    annotations: &[TypeExpr],
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    if annotations.is_empty() {
        return reject_undetermined_evidence(callee_name, scheme, &scheme.quantified_vars, span);
    }
    // A function with an open-record parameter (`{ x: i64, ..R }`) quantifies a synthetic
    // variable for that parameter's own type, so its quantified variables are not the
    // generics the program declared and written arguments cannot be matched to them
    // (metel-core#1646, GAP-FUNCTIONS-005). Say so rather than miscount or mis-bind.
    if scheme.open_row_params.iter().any(|&open| open) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0004,
            format!(
                "explicit type arguments are not supported on `{callee_name}`: it takes an \
                 open-record parameter (a row). Remove the `::<…>`; the row is inferred from \
                 the arguments"
            ),
            span,
        ));
    }
    if annotations.len() != scheme.quantified_vars.len() {
        return Err(MetelError::type_error(
            TypeErrorCode::T0004,
            format!(
                "expected {} type argument(s), got {}",
                scheme.quantified_vars.len(),
                annotations.len()
            ),
            span,
        ));
    }
    for (index, (original, annotation)) in
        scheme.quantified_vars.iter().zip(annotations).enumerate()
    {
        let parameter = InferType::Var(*renaming.get(original).ok_or_else(|| {
            MetelError::internal("explicit call parameter has no fresh identity")
        })?);
        let argument = ann_to_infer(annotation, ctx);
        check_forwarded_generic_bounds(
            callee_name,
            scheme,
            renaming,
            &parameter,
            &argument,
            span,
            ctx,
        )?;
        check_explicit_negative_bounds(callee_name, scheme, index, &argument, span, ctx)?;
        ctx.add_constraint(parameter, argument, span.clone());
    }
    Ok(())
}

/// Enforce RFC-0173 D6(2) for the direct parameter-passing shape. General
/// unification still relates the signatures; it must not invent a caller's
/// entitlement to the callee's bounds.
fn check_forwarded_generic_bounds(
    callee_name: &str,
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    param_ty: &InferType,
    arg_ty: &InferType,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    // A parameter forwarded as a nominal's type or row argument (`Req<..R>`, `Pair<T, U>`) is
    // forwarded all the same: pair the arguments up and judge each pair (metel-core#1495).
    match (param_ty, arg_ty) {
        (InferType::Named(param_name, param_args, _), InferType::Named(arg_name, arg_args, _))
            if param_name == arg_name && param_args.len() == arg_args.len() =>
        {
            for (param_arg, arg_arg) in param_args.iter().zip(arg_args) {
                check_forwarded_generic_bounds(
                    callee_name,
                    scheme,
                    renaming,
                    param_arg,
                    arg_arg,
                    span,
                    ctx,
                )?;
            }
            return Ok(());
        }
        (
            InferType::RowExtend {
                tail: param_tail, ..
            },
            InferType::RowExtend { tail: arg_tail, .. },
        ) => {
            return check_forwarded_generic_bounds(
                callee_name,
                scheme,
                renaming,
                param_tail,
                arg_tail,
                span,
                ctx,
            );
        }
        // The same forwarding through a reference or an array (`x: &T` passed on as `&U`).
        // RFC-0151: a closed row forwards field by field, as a tuple (a row of integer labels) does.
        (InferType::Record(param_fields), InferType::Record(arg_fields))
            if param_fields.len() == arg_fields.len()
                && param_fields
                    .iter()
                    .zip(arg_fields)
                    .all(|((param, _), (arg, _))| param == arg) =>
        {
            for ((_, param_item), (_, arg_item)) in param_fields.iter().zip(arg_fields) {
                check_forwarded_generic_bounds(
                    callee_name,
                    scheme,
                    renaming,
                    param_item,
                    arg_item,
                    span,
                    ctx,
                )?;
            }
            return Ok(());
        }
        (InferType::RowView(param_inner), InferType::RowView(arg_inner))
        | (InferType::Reference(param_inner), InferType::Reference(arg_inner))
        | (InferType::MutReference(param_inner), InferType::MutReference(arg_inner))
        | (InferType::Array(param_inner), InferType::Array(arg_inner)) => {
            return check_forwarded_generic_bounds(
                callee_name,
                scheme,
                renaming,
                param_inner,
                arg_inner,
                span,
                ctx,
            );
        }
        _ => {}
    }
    check_forwarded_variable_bounds(callee_name, scheme, renaming, param_ty, arg_ty, span, ctx)
}

/// The bound check for one forwarded pair of variables.
fn check_forwarded_variable_bounds(
    callee_name: &str,
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    param_ty: &InferType,
    arg_ty: &InferType,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    let (InferType::Var(param_var), InferType::Var(arg_var)) = (param_ty, arg_ty) else {
        return Ok(());
    };
    let Some((index, _)) = scheme
        .quantified_vars
        .iter()
        .enumerate()
        .find(|(_, original)| {
            renaming
                .get(original)
                .is_some_and(|fresh| fresh == param_var)
        })
    else {
        return Ok(());
    };
    let available = ctx.bounds_for_type_var(*arg_var).unwrap_or_default();
    // An open-row parameter is represented by the anonymous type variable of
    // its `{ ..R }` parameter, rather than by `R` itself.  It consequently has
    // no declared type-parameter name, but its `Row`/`AllFields` bounds still
    // identify it as an abstract generic row.  Do not apply this rule to an
    // ordinary inference variable: only a declared parameter or an open-row
    // parameter can forward an entitlement from a generic body.
    let argument_name = ctx.declared_type_param_name(*arg_var);
    let is_open_row_parameter = available
        .iter()
        .any(|bound| matches!(bound, GenericBound::Row(_) | GenericBound::AllFields { .. }));
    if argument_name.is_none() && !is_open_row_parameter {
        return Ok(());
    }
    // RFC-0179: an open-row parameter owns its whole argument, so forwarding an abstract
    // open-row parameter by value to another open-row parameter forgets nothing and needs no
    // `where ..R: Copy` (that bound still lets a body *use* the row more than once). The
    // field-wise bound forwarding below is all that is left to check.
    let required = scheme.bounds.get(index).map_or(&[][..], Vec::as_slice);
    let granted = |need: &GenericBound| {
        available.iter().any(|have| match (have, need) {
            (GenericBound::Aspect(left), GenericBound::Aspect(right)) => left == right,
            (GenericBound::Row(left), GenericBound::Row(right)) => {
                format!("{left:?}") == format!("{right:?}")
            }
            (
                GenericBound::AllFields {
                    aspects: left_aspects,
                    except: left_except,
                    interface: left_interface,
                },
                GenericBound::AllFields {
                    aspects: right_aspects,
                    except: right_except,
                    interface: right_interface,
                },
            ) => {
                left_aspects == right_aspects
                    && left_except == right_except
                    && left_interface == right_interface
            }
            _ => false,
        })
    };
    if let Some(missing) = required.iter().find(|need| !granted(need)) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!(
                "{} does not satisfy required bound `{missing}` for generic call to \
                 `{callee_name}`",
                argument_name.map_or_else(
                    || "open-row parameter".to_owned(),
                    |name| format!("type parameter `{name}`"),
                )
            ),
            span,
        ));
    }
    if let Some(name) = argument_name {
        check_forwarded_aspect_arguments(
            callee_name,
            scheme,
            index,
            renaming,
            (*arg_var, name),
            span,
            ctx,
        )?;
    }
    Ok(())
}

/// RFC-0228 with RFC-0173 D6(2): a callee's bound that names aspect arguments (`T: Conv<i64>`) is granted by a
/// forwarded type parameter only when its own bound names the same arguments; `outer<T: Conv<boolean>>` passing `T`
/// on to `inner<T: Conv<i64>>` is rejected at the call (metel-core#2315). An argument naming a callee parameter the
/// call has not solved, or a caller bound written without arguments, is not decided here.
fn check_forwarded_aspect_arguments(
    callee_name: &str,
    scheme: &TypeScheme,
    index: usize,
    renaming: &HashMap<TypeVar, TypeVar>,
    (arg_var, argument_name): (TypeVar, &str),
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    let original = scheme.quantified_vars[index];
    let mut required: Vec<(String, Vec<InferType>)> = scheme
        .aspect_arguments
        .get(index)
        .cloned()
        .unwrap_or_default();
    // A callee of this module, still being inferred, has its bounds' arguments in the registry only.
    if scheme.aspect_arguments.iter().all(Vec::is_empty)
        && let Some(registered) = ctx.registry().fun_aspect_arguments_for(callee_name)
    {
        for ((var, aspect), lists) in registered {
            if *var == original {
                required.extend(lists.iter().map(|list| (aspect.clone(), list.clone())));
            }
        }
    }
    if required.is_empty() {
        return Ok(());
    }
    let mut renamed = Substitution::new();
    for (from, to) in renaming {
        renamed.bind(*from, InferType::Var(*to));
    }
    let fresh: std::collections::HashSet<TypeVar> = renaming.values().copied().collect();
    for (aspect, expected) in required {
        if expected.is_empty() {
            continue;
        }
        let expected: Vec<InferType> = expected
            .iter()
            .map(|ty| ctx.apply_cached_subst(&renamed.apply(ty)))
            .collect();
        if expected.iter().any(|ty| {
            crate::pipeline::type_checking::type_engine::free_vars(ty)
                .iter()
                .any(|var| fresh.contains(var))
        }) {
            continue;
        }
        let granted = ctx.aspect_type_arguments_for(arg_var, &aspect);
        if granted.is_empty() || granted.contains(&expected) {
            continue;
        }
        let shown = |list: &[InferType]| {
            list.iter()
                .map(|ty| match ty {
                    InferType::Var(var) => ctx
                        .declared_type_param_name(*var)
                        .map_or_else(|| ty.to_string(), ToOwned::to_owned),
                    _ => ty.to_string(),
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        let has: Vec<String> = granted
            .iter()
            .map(|list| format!("{aspect}<{}>", shown(list)))
            .collect();
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!(
                "type parameter `{argument_name}` does not satisfy required bound `{aspect}<{}>` for \
                 generic call to `{callee_name}`; its bounds give {}",
                shown(&expected),
                has.join(", ")
            ),
            span,
        ));
    }
    Ok(())
}

fn check_explicit_negative_bounds(
    callee_name: &str,
    scheme: &TypeScheme,
    index: usize,
    arg_ty: &InferType,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    let InferType::Var(arg_var) = arg_ty else {
        return Ok(());
    };
    let (_, negative_bounds) = ctx.resolved_method_bounds();
    let resolved_argument = ctx.apply_cached_subst(arg_ty);
    let negative_var = match &resolved_argument {
        InferType::Var(var) => var,
        _ => arg_var,
    };
    let negative_available = negative_bounds
        .get(negative_var)
        .map_or(&[][..], Vec::as_slice);
    for missing in scheme.neg_bounds.get(index).into_iter().flatten() {
        let granted = match missing {
            GenericBound::Row(row) => {
                negative_row_bound_failures(negative_available, row).is_empty()
            }
            GenericBound::Aspect(aspect) => {
                negative_available.iter().any(
                    |bound| matches!(bound, GenericBound::Aspect(available) if available == aspect),
                ) || (aspect == "Deinit" && ctx.bounds_for_type_var(*arg_var).unwrap_or_default().iter().any(
                    |bound| matches!(bound, GenericBound::Aspect(available) if ctx.registry().is_copy_aspect(ctx.current_module_path(), available)),
                ))
            }
            GenericBound::AllFields { .. } => false,
        };
        if !granted {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "abstract parameter does not satisfy required negative bound `!{missing}` for generic call to `{callee_name}`"
                ),
                span,
            ));
        }
    }
    Ok(())
}

/// `deinit` is never called by name (RFC-0284, `spec.ownership.drop.legality-3`): it runs when a value
/// ends. The receiver's type implements `std::core::Deinit` when it is a type with that impl, a `dyn Deinit`
/// object or a parameter bounded by it. A program that declares an aspect of its own named `Deinit` shadows
/// the standard one, and a `deinit` of that aspect is an ordinary method.
fn reject_destructor_call(
    method: &str,
    receiver: &InferType,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    if method != "deinit" {
        return Ok(());
    }
    let registry = ctx.registry();
    let std_core = ["std".to_string(), "core".to_string()];
    let standard = registry.resolve_type_id(&std_core, "Deinit");
    if standard.is_none()
        || registry.resolve_type_id(ctx.current_module_path(), "Deinit") != standard
    {
        return Ok(());
    }
    if registry.infer_type_satisfies_aspect(
        ctx.current_module_path(),
        &peel_all_references(receiver),
        "Deinit",
        &ctx.current_aspect_assumptions(),
    ) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0050,
            "`deinit` cannot be called: a type's destructor runs when its value ends. Move the \
             cleanup into an ordinary method the caller invokes"
                .to_string(),
            span,
        ));
    }
    Ok(())
}

pub(super) fn infer_expr(
    expr: &Expr,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let ty = infer_expr_inner(expr, ctx, fun_generalizations)?;
    if ctx.current_return_type().is_some() {
        ctx.record_definition_expression_type(expr.span().clone(), ty.clone());
    }
    if let Expr::MethodCall { receiver, span, .. } = expr {
        note_captured_receiver_use(receiver, span, ctx)?;
    }
    Ok(ty)
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
pub(super) fn infer_stmt(
    stmt: &Stmt,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    match stmt {
        // Issue #229: `return`/`break`/`continue` are now `Expr` variants, so a
        // bare `return 5;` used as a mid-block statement reaches here as an
        // ordinary `Stmt::Expr`. Propagate `Never` when the inner expression
        // is genuinely `Never`-typed (return/break/continue, or any other
        // diverging expression like `panic(msg)`) rather than always
        // discarding to `unit()` — needed so `infer_block`'s tail-less "last
        // statement" type correctly reflects divergence.
        Stmt::Expr(e) => {
            let ty = infer_expr(e, ctx, fun_generalizations)?;
            Ok(if ty == InferType::Never {
                InferType::never()
            } else {
                InferType::unit()
            })
        }
        Stmt::While(ws) => {
            let cond_ty = infer_expr(&ws.condition, ctx, fun_generalizations)?;
            ctx.add_constraint(cond_ty, InferType::bool(), ws.span.clone());
            ctx.enter_loop();
            infer_block(&ws.body, ctx, fun_generalizations)?;
            ctx.exit_loop();
            Ok(InferType::unit())
        }
        Stmt::For(fs) => {
            ctx.push_scope();
            if let Some(init) = &fs.init {
                match init {
                    ForInit::Let(ld) => {
                        let val_ty = infer_expr(&ld.value, ctx, fun_generalizations)?;
                        let bound_ty = if let Some(ann) = &ld.type_ann {
                            let declared = ann_to_infer(ann, ctx);
                            constrain_at_declared_boundary(ctx, val_ty, declared, ld.span.clone())
                        } else {
                            val_ty
                        };
                        ctx.record_definition_binding_type(ld.span.clone(), bound_ty.clone());
                        ctx.bind_mono(&ld.name, bound_ty, false);
                    }
                    ForInit::Mut(md) => {
                        let val_ty = infer_expr(&md.value, ctx, fun_generalizations)?;
                        let bound_ty = if let Some(ann) = &md.type_ann {
                            let declared = ann_to_infer(ann, ctx);
                            constrain_at_declared_boundary(ctx, val_ty, declared, md.span.clone())
                        } else {
                            val_ty
                        };
                        ctx.record_definition_binding_type(md.span.clone(), bound_ty.clone());
                        ctx.bind_mono(&md.name, bound_ty, true);
                    }
                    ForInit::Expr(e) => {
                        infer_expr(e, ctx, fun_generalizations)?;
                    }
                }
            }
            if let Some(cond) = &fs.condition {
                let cond_ty = infer_expr(cond, ctx, fun_generalizations)?;
                ctx.add_constraint(cond_ty, InferType::bool(), fs.span.clone());
            }
            if let Some(step) = &fs.step {
                infer_expr(step, ctx, fun_generalizations)?;
            }
            ctx.enter_loop();
            infer_block(&fs.body, ctx, fun_generalizations)?;
            ctx.exit_loop();
            ctx.pop_scope();
            Ok(InferType::unit())
        }
        Stmt::ForIn(fi) => {
            let iter_ty = infer_expr(&fi.iterable, ctx, fun_generalizations)?;
            let elem_ty = ctx.fresh_var();
            let partial = ctx.solve()?;
            let resolved_iter = peel_all_references(&partial.apply(&iter_ty));
            match &resolved_iter {
                InferType::Array(elem) | InferType::SizedArray(elem, _) => {
                    ctx.add_constraint(elem_ty.clone(), *elem.clone(), fi.span.clone());
                }
                // A type parameter bounded by `Iterable<T>` iterates its `T` (spec
                // runtime.built-in-aspects.iterable-t.legality-1, metel-core#2449).
                InferType::Var(tv)
                    if ctx.bounds_for_type_var(*tv).is_some()
                        && let Some([elem]) =
                            super::bound_aspect_arguments(ctx, *tv, "Iterable").as_deref() =>
                {
                    ctx.add_constraint(elem_ty.clone(), elem.clone(), fi.span.clone());
                }
                InferType::Var(_) => {
                    // Unknown type — constrain to Array as default.
                    ctx.add_constraint(
                        iter_ty,
                        InferType::Array(Box::new(elem_ty.clone())),
                        fi.span.clone(),
                    );
                }
                _ => {
                    // Prefer a per-instantiation resolution via the polymorphic
                    // method scheme over the static Iterable registry entry: for a
                    // generic struct implementing Iterable<T> generically (e.g.
                    // `extend<T> Wrapper<T>: Iterable<T> { ... }`), the registry's
                    // own recorded "type args" are the impl's still-generic
                    // parameter names, not concrete types (registered before any
                    // instantiation is known) -- reading them directly would bind
                    // elem_ty to that bogus placeholder instead of the receiver's
                    // actual instantiation.
                    let elem_from_scheme = if let InferType::Named(name, type_args, ..) =
                        &resolved_iter
                    {
                        ctx.method_scheme_for(name, "next")
                            .and_then(|(scheme, struct_tvars)| {
                                let mut subst = Substitution::new();
                                for (&tv, concrete) in struct_tvars.iter().zip(type_args.iter()) {
                                    subst.bind(tv, concrete.clone());
                                }
                                match subst.apply(&scheme.ty) {
                                    InferType::Fun(_, ret, ..) => match *ret {
                                        InferType::Named(n, mut args, ..)
                                            if n == "Option" && args.len() == 1 =>
                                        {
                                            Some(args.remove(0))
                                        }
                                        _ => None,
                                    },
                                    _ => None,
                                }
                            })
                    } else {
                        None
                    };
                    // Fall back to the Iterable registry (concrete impls).
                    let elem = elem_from_scheme.or_else(|| {
                        let type_name = infer_type_name(&resolved_iter).map(ToOwned::to_owned);
                        type_name
                            .as_deref()
                            .and_then(|name| ctx.iterable_elem_type(name))
                            .cloned()
                            .map(InferType::Concrete)
                    });
                    match elem {
                        Some(t) => {
                            ctx.add_constraint(elem_ty.clone(), t, fi.span.clone());
                        }
                        None => {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0001,
                                format!("type `{resolved_iter}` does not implement `Iterable<T>`"),
                                &fi.span,
                            ));
                        }
                    }
                }
            }
            ctx.push_scope();
            ctx.record_definition_binding_type(fi.span.clone(), elem_ty.clone());
            ctx.bind_mono(&fi.binding, elem_ty, fi.mutable);
            ctx.enter_loop();
            infer_block(&fi.body, ctx, fun_generalizations)?;
            ctx.exit_loop();
            ctx.pop_scope();
            Ok(InferType::unit())
        }
    }
}

/// A chain being probed (metel-core#2401): infer the operands, solve, and record the parameter count of the first
/// operand's function type. The chain itself is typed as a function of those parameters whose result is not
/// constrained, which is enough for the code around it to be checked.
fn infer_chain_probe(
    args: &[Expr],
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let operand = |expr: &Expr| match expr {
        Expr::NamedArg { name, value, .. } if name == "?" => value.as_ref().clone(),
        other => other.clone(),
    };
    let mut operand_types = Vec::with_capacity(args.len());
    for arg in args {
        operand_types.push(infer_expr(&operand(arg), ctx, fun_generalizations)?);
    }
    let solved = ctx.solve()?;
    let solved = ctx.default_literal_vars(&solved);
    let first = peel_all_references(&solved.apply(&operand_types[0]));
    match first {
        InferType::Fun(params, ..) => {
            super::super::chain_arity::note_chain_operand(span, Ok(params.len()));
            Ok(InferType::Fun(
                params,
                Box::new(ctx.fresh_var()),
                crate::data::types::CallMultiplicity::Many,
                crate::data::types::UseMultiplicity::Move,
                crate::data::types::CallMutation::Reading,
            ))
        }
        InferType::Var(_) => Ok(ctx.fresh_var()),
        other => {
            super::super::chain_arity::note_chain_operand(span, Err(other.to_string()));
            Ok(ctx.fresh_var())
        }
    }
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn infer_expr_inner(
    expr: &Expr,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    match expr {
        Expr::Literal(lit, _) => Ok(infer_literal(lit, ctx)),
        // RFC-0248: a call that can use defaults consumes its final `..` while binding its arguments;
        // one that reaches here is a call whose callee declares no defaults it could apply.
        Expr::ParamAbsent { operand, .. } => {
            infer_expr(operand, ctx, fun_generalizations)?;
            Ok(InferType::bool())
        }
        // RFC-0248: call binding consumes a final `..`; one reaching here was not bound against a
        // declared function.
        Expr::UseDefaults(span) => Err(MetelError::type_error(
            TypeErrorCode::T0004,
            "a final `..` applies the declared defaults of a named function; this callee declares \
             none"
                .to_string(),
            span,
        )),
        Expr::Ident(name, span) => {
            if let Some(err) = ctx.check_glob_conflict(name, span) {
                return Err(err);
            }
            // RFC-0137 slice 2 (metel-core#858): a binding with a field moved out
            // reads at its narrowed residual type from that point on.
            if let Some(narrowed) = ctx.narrowed_infertype(name) {
                return Ok(narrowed);
            }
            reject_evidence_function_value(name, span, ctx)?;
            if let Some(ty) = ctx.lookup(name) {
                return Ok(ty);
            }
            if ctx.registry().has_variant_named(name) {
                // RFC-0111 §3.1: defer to pass 2, which resolves against the expected
                // type. Recorded so a deferral that never resolves is reported after
                // solving instead of being silently accepted (metel-core#285).
                let var = ctx.fresh_var();
                if let InferType::Var(tv) = var {
                    ctx.record_variant_deferral(span.clone(), name.clone(), tv);
                }
                return Ok(var);
            }
            Err(ctx.private_import_error(name, span).unwrap_or_else(|| {
                let message = if let Some(fields) = ctx.get_struct_fields(name) {
                    struct_name_as_value(name, fields.is_empty())
                } else {
                    format!("undefined name `{name}`")
                };
                MetelError::type_error(TypeErrorCode::T0003, message, span)
            }))
        }
        Expr::ResolvedPath {
            resolved,
            symbol_id: _,
            original,
            span,
        } => {
            if let Some(err) = ctx.check_glob_conflict(resolved, span) {
                return Err(err);
            }
            reject_evidence_function_value(resolved, span, ctx)?;
            ctx.lookup(resolved).ok_or_else(|| {
                ctx.private_import_error(resolved, span).unwrap_or_else(|| {
                    MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!("undefined name `{}`", original.join("::")),
                        span,
                    )
                })
            })
        }
        Expr::BinOp(lhs, op, rhs, span) => {
            infer_binop(lhs, op, rhs, span, ctx, fun_generalizations)
        }
        Expr::UnaryOp(op, operand, span) => {
            infer_unaryop(op, operand, span, ctx, fun_generalizations)
        }
        // RFC-0223: a keyword argument has the type of its value. Binding it to a parameter is the
        // call's business (`keyword_binding`).
        Expr::NamedArg { value, .. } => infer_expr(value, ctx, fun_generalizations),
        Expr::RecordLiteral { fields, spread, .. } => {
            let mut inferred_fields = Vec::with_capacity(fields.len());
            for (name, expr) in fields {
                inferred_fields.push((name.clone(), infer_expr(expr, ctx, fun_generalizations)?));
            }
            inferred_fields
                .sort_by(|(left, _), (right, _)| crate::data::types::label_cmp(left, right));
            if let Some((spread_expr, _, spread_span)) = spread {
                let raw_spread_ty = infer_expr(spread_expr, ctx, fun_generalizations)?;
                let solved_spread_ty = ctx.solve()?.apply(&raw_spread_ty);
                let through_reference = matches!(
                    solved_spread_ty,
                    InferType::Reference(_) | InferType::MutReference(_)
                );
                // RFC-0254 section 2: an abstract `T` is never spread by value. Its bounds grant
                // reading, not ownership, and the value's other fields are unknown here.
                if !through_reference
                    && let InferType::Var(tv) = &solved_spread_ty
                    && let Some(param) = ctx
                        .declared_type_param_name(*tv)
                        .filter(|name| *name != "Self")
                        .map(str::to_string)
                {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0035,
                        format!(
                            "cannot spread a value of the type parameter `{param}`: its bounds grant \
                             reading, not ownership of its fields; take an anonymous record through a \
                             row binder (`<..R>`, `.{{ R }}`) to own them"
                        ),
                        spread_span,
                    ));
                }
                // RFC-0253 (open-rows legality-8): a value whose tail is opaque here, one anchored on
                // a type with remaining fields this module cannot see, is never spread.
                if let InferType::Var(tv) = peel_all_references(&solved_spread_ty)
                    && let Some((brand, row)) = ctx.projection_tail_constraint_for_type_var(tv)
                    && let Some(field) =
                        super::patterns::hidden_remaining_field(&brand, &row, spread_span, ctx)
                {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0009,
                        format!(
                            "cannot spread a value whose tail is opaque here: it binds `{brand}`'s \
                             private field `{field}`; pass it on in another `{brand}.{{ … }}` \
                             residual instead"
                        ),
                        spread_span,
                    ));
                }
                let spread_ty = match solved_spread_ty {
                    InferType::Reference(inner) | InferType::MutReference(inner) => *inner,
                    other => other,
                };
                let spread_ty = match spread_ty {
                    // A struct, found by the value's own identity or by name (metel-core#2138: its
                    // name need not be in scope, as for a value returned from another module).
                    InferType::Named(name, args, id)
                        if id
                            .get()
                            .and_then(|symbol| ctx.registry().visible_type_kind_by_id(symbol))
                            .or_else(|| {
                                ctx.registry()
                                    .visible_type_kind(ctx.current_module_path(), &name)
                            })
                            == Some(
                                crate::pipeline::type_checking::type_engine::VisibleTypeKind::Struct,
                            ) =>
                    {
                        InferType::Record(super::patterns::struct_spread_fields(
                            &name,
                            &args,
                            id.get(),
                            through_reference,
                            spread_span,
                            ctx,
                        )?)
                    }
                    InferType::Named(name, args, id) => InferType::Record(
                        super::patterns::nominal_record_fields(&name, &args, &id, spread_span, ctx)?,
                    ),
                    // A `record` after some fields were moved out is its remaining fields, whose
                    // row is known: spreading it discards the brand like spreading the whole
                    // record does (metel-core#1459).
                    InferType::Residual { brand, fields, .. } => InferType::Record(
                        super::patterns::residual_spread_fields(
                            &brand,
                            fields,
                            through_reference,
                            spread_span,
                            ctx,
                        )?,
                    ),
                    other => other,
                };
                // RFC-0191: each written label is judged against the spread's row. A label the row proves
                // absent is an addition (RFC-0178); one it proves present is a replacement, which keeps
                // the field's type and leaves the row unchanged; anything else is rejected.
                let mut additions = Vec::new();
                let mut replaced: Vec<String> = Vec::new();
                for (name, field_ty) in inferred_fields {
                    match classify_spread_label(ctx, &spread_ty, &name, spread_span)? {
                        SpreadLabel::Absent => additions.push((name, field_ty)),
                        SpreadLabel::Present(existing) => {
                            if let Some(existing) = existing {
                                ctx.add_constraint(field_ty, existing, spread_span.clone());
                            }
                            replaced.push(name);
                        }
                    }
                }
                // The replaced fields' old values are dropped, so a reference spread needs only the
                // fields that are carried over to be `Copy`.
                let carried = {
                    let solved = ctx.solve()?;
                    let solved = ctx.default_literal_vars(&solved);
                    solved.apply(&row_without(&spread_ty, &replaced))
                };
                if through_reference && !infer_row_is_copy(ctx, &carried) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0033,
                        "cannot spread a record through a reference unless every field is `Copy`; clone the record explicitly",
                        spread_span,
                    ));
                }
                match spread_ty {
                    InferType::Record(mut spread_fields) => {
                        spread_fields.extend(additions);
                        spread_fields.sort_by(|(left, _), (right, _)| {
                            crate::data::types::label_cmp(left, right)
                        });
                        Ok(InferType::Record(spread_fields))
                    }
                    InferType::RowExtend {
                        fields: mut spread_fields,
                        tail,
                    } => {
                        spread_fields.extend(additions);
                        spread_fields.sort_by(|(left, _), (right, _)| {
                            crate::data::types::label_cmp(left, right)
                        });
                        Ok(InferType::RowExtend {
                            fields: spread_fields,
                            tail,
                        })
                    }
                    // A row parameter with named fields beside its remainder (`r: .{ .x: i64, R }`): the
                    // spread keeps those fields and the remainder, with the additions beside them
                    // (metel-core#2473).
                    InferType::Var(tv)
                        if let Some((mut known, Some(tail))) = ctx
                            .row_decomposition_for_type_var(tv)
                            .filter(|(known, _)| !known.is_empty()) =>
                    {
                        known.extend(additions);
                        known.sort_by(|(left, _), (right, _)| {
                            crate::data::types::label_cmp(left, right)
                        });
                        Ok(InferType::RowExtend {
                            fields: known,
                            tail: Box::new(InferType::RowView(Box::new(InferType::Var(tail)))),
                        })
                    }
                    // With nothing added (a bare spread, or only replacements) the literal's row is the
                    // spread's own, which is how `{ ..R }` is written.
                    var @ InferType::Var(_) if additions.is_empty() => {
                        Ok(InferType::RowView(Box::new(var)))
                    }
                    row @ InferType::RowView(_) if additions.is_empty() => Ok(row),
                    var @ InferType::Var(_) => Ok(InferType::RowExtend {
                        fields: additions,
                        tail: Box::new(InferType::RowView(Box::new(var))),
                    }),
                    row @ InferType::RowView(_) => Ok(InferType::RowExtend {
                        fields: additions,
                        tail: Box::new(row),
                    }),
                    other => Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!("record spread requires a record, got `{other}`"),
                        spread_span,
                    )),
                }
            } else {
                Ok(InferType::Record(inferred_fields))
            }
        }
        Expr::Array(elems, span) => {
            if elems.is_empty() {
                return Ok(InferType::SizedArray(Box::new(ctx.fresh_var()), 0));
            }
            let mut elem_tys = Vec::with_capacity(elems.len());
            for elem in elems {
                elem_tys.push(infer_expr(elem, ctx, fun_generalizations)?);
            }
            let first_ty = if let Some(shared) = super::join_siblings(ctx, &elem_tys)? {
                for ty in elem_tys {
                    ctx.add_expected_constraint(ty, shared.clone(), span.clone());
                }
                shared
            } else {
                for ty in &elem_tys[1..] {
                    ctx.add_constraint(ty.clone(), elem_tys[0].clone(), span.clone());
                }
                elem_tys.swap_remove(0)
            };
            // RFC-0053/RFC-0177: an unannotated literal is an owning fixed-size
            // array. It can still coerce to `[T]` at an explicit view-typed use
            // site; keeping the intrinsic length here is what lets later lookup
            // distinguish construction from that coercion.
            Ok(InferType::SizedArray(
                Box::new(first_ty),
                elems.len() as u64,
            ))
        }
        Expr::RepeatArray(elem, n, _span) => {
            let elem_ty = infer_expr(elem, ctx, fun_generalizations)?;
            Ok(InferType::SizedArray(Box::new(elem_ty), *n))
        }
        // metel-core#2401: a `>->` chain the lowering could not count yet, being checked to learn its first operand's
        // parameter count. See `chain_arity`.
        Expr::Call {
            callee, args, span, ..
        } if matches!(callee.as_ref(), Expr::Ident(name, _) if name == crate::data::ast::COMPOSE_MARKER) => {
            infer_chain_probe(args, span, ctx, fun_generalizations)
        }
        Expr::Call {
            callee,
            type_args,
            args,
            span,
            ..
        } if let Some(construction) = inferred_construction(callee, ctx) => {
            // RFC-0100 (metel-core#2199/#2201): a call that constructs a struct or a variant is
            // inferred as the brace literal it is equivalent to (`construction_call`) -- checked
            // ahead of the keyword-call arm below, which assumes any callee it sees
            // is a function value.
            let synthetic = construction.literal(callee, args, span)?;
            let result = infer_expr(&synthetic, ctx, fun_generalizations)?;
            // `Pair::<i64>(1, 2)`: explicit type arguments have no brace-literal equivalent, so
            // they constrain the inferred type directly.
            if !type_args.is_empty()
                && let Some(type_name) = construction.type_name()
            {
                let resolved_args: Vec<InferType> = type_args
                    .iter()
                    .map(crate::pipeline::type_checking::conversions::type_expr_to_infer)
                    .collect();
                let type_id = construction.symbol_id.or_else(|| {
                    ctx.registry()
                        .resolve_type_id(ctx.current_module_path(), type_name)
                });
                let expected = InferType::Named(
                    type_name.to_string(),
                    resolved_args,
                    crate::data::types::NominalId(type_id),
                );
                ctx.add_constraint(result.clone(), expected, span.clone());
            }
            Ok(result)
        }
        Expr::Call {
            callee,
            type_args,
            args,
            span,
            input_first,
        } if (super::super::keyword_binding::has_keyword(args)
            || omits_defaulted_parameters(callee, args, ctx))
            && keyword_callee_is_defined(callee, ctx) =>
        {
            // RFC-0223: bind the keywords against the callee's declared names, then type the call as
            // the ordinary positional call it is equivalent to. A type path to a method is rejected
            // first: binding would treat its receiver as the first value parameter (metel-core#2356).
            if let Expr::Path(segments, _, path_span) = callee.as_ref()
                && let [type_name, member_name] = segments.as_slice()
            {
                let receiver = match ctx
                    .registry()
                    .qualified_path(ctx.current_module_path(), path_span)
                {
                    Some(qualified) => ctx
                        .registry()
                        .method_receiver_kind_by_id(qualified.type_id, member_name),
                    None => ctx.get_method_receiver_kind(type_name, member_name),
                };
                if let Some(receiver) = receiver {
                    return Err(method_through_type_path(
                        type_name,
                        member_name,
                        receiver,
                        path_span,
                    ));
                }
            }
            let positional = keyword_call_positional(callee, args, span, ctx)?;
            infer_expr(
                &Expr::Call {
                    input_first: *input_first,
                    callee: Box::new(super::super::keyword_binding::callee_calling(
                        callee,
                        positional.companion.as_deref(),
                    )),
                    type_args: type_args.clone(),
                    args: positional.args,
                    span: span.clone(),
                },
                ctx,
                fun_generalizations,
            )
        }
        Expr::Call {
            callee,
            type_args,
            args,
            span,
            ..
        } => {
            if let Some(ty) =
                infer_path_call_by_arguments(callee, args, span, ctx, fun_generalizations)?
            {
                return Ok(ty);
            }
            // RFC-0196: remember the arguments of a call to a monomorphic `let`-bound closure, so a
            // mismatch there reads "`id` has one type" instead of a bare `cannot unify`.
            if let Expr::Ident(name, _) = callee.as_ref()
                && ctx.is_monomorphic_closure(name)
            {
                ctx.note_monomorphic_closure_argument(span, name);
                for arg in args {
                    ctx.note_monomorphic_closure_argument(arg.span(), name);
                }
            }
            // Check for opaque-returning function and do dedicated instantiation
            if let Some(callee_name) = super::super::keyword_binding::callee_name(callee)
                && let Some(scheme) = ctx.poly_scheme(callee_name)
                && !scheme.opaque_returns.is_empty()
            {
                // This function has opaque returns - do dedicated instantiation
                let arg_infer: Vec<InferType> = args
                    .iter()
                    .map(|a| infer_expr(a, ctx, fun_generalizations))
                    .collect::<Result<_, _>>()?;

                // Solve constraints to get a complete substitution
                let solved = ctx.solve()?;
                let _solved = ctx.default_literal_vars(&solved);

                // Instantiate the scheme with renaming to get fresh vars.
                // Must mint from ctx's own live TypeVar generator (not a
                // disposable one forked via fresh_var_generator, which
                // snapshots the counter without ever advancing it) --
                // otherwise every subsequent ordinary ctx.fresh_var() call
                // in the rest of this function body reissues the exact
                // same ids just handed out here, aliasing this call's
                // opaque marker with unrelated later TypeVars. Confirmed
                // by reproduction: three or more opaque-returning calls in
                // one block, with .display() called on at least two of
                // them before a third, corrupted the third's inferred type.
                let (instantiated_ty, renaming) = ctx.instantiate_with_renaming(&scheme);
                ctx.stamp_row_remainders(span);

                if let InferType::Fun(params, ret, ..) = instantiated_ty {
                    // Constrain arguments to match the instantiated function type
                    for (arg_ty, param) in arg_infer.iter().zip(params.iter()) {
                        ctx.add_expected_constraint(arg_ty.clone(), param.clone(), span.clone());
                    }

                    // Register aspect bounds and mark opacity guards for each opaque return
                    for (i, opaque) in scheme.opaque_returns.iter().enumerate() {
                        if let Some((aspect, _)) = opaque
                            && let Some(&orig_tv) = scheme.quantified_vars.get(i)
                            && let Some(&fresh_tv) = renaming.get(&orig_tv)
                        {
                            ctx.register_type_var_bound(fresh_tv, aspect.clone());
                            ctx.mark_opaque_return_var(fresh_tv);
                        }
                    }

                    return Ok(*ret);
                }
            }

            // RFC-0173 D6(2): a generic body cannot defer a callee's bound
            // check to construction.  Instantiate the named callee here so a
            // direct declared parameter argument is checked against the
            // callee's own scheme while the caller's declared bounds are in
            // scope.  Concrete arguments retain construction's ordinary
            // call-site diagnostic.
            if let Some(callee_name) = super::super::keyword_binding::callee_name(callee)
                && let Some(scheme) = ctx.poly_scheme(callee_name)
                && !scheme.quantified_vars.is_empty()
            {
                let (callee_ty, renaming) = ctx.instantiate_with_renaming(&scheme);
                ctx.stamp_row_remainders(span);
                constrain_explicit_call_arguments(
                    callee_name,
                    &scheme,
                    &renaming,
                    type_args,
                    span,
                    ctx,
                )?;
                ctx.record_definition_call_type(span.clone(), callee_ty.clone());
                ctx.record_definition_call_origin(span.clone(), callee_ty.clone());
                let InferType::Fun(params, ret, ..) = callee_ty else {
                    return Err(MetelError::internal(
                        "function scheme is not a function type",
                    ));
                };
                if params.len() != args.len() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0004,
                        format!("expected {} argument(s), got {}", params.len(), args.len()),
                        span,
                    ));
                }
                let arg_tys: Vec<InferType> = args
                    .iter()
                    .map(|arg| infer_expr(arg, ctx, fun_generalizations))
                    .collect::<Result<_, _>>()?;
                for index in strongest_function_first(&arg_tys, &params) {
                    let (arg_ty, param_ty) = (&arg_tys[index], &params[index]);
                    check_forwarded_generic_bounds(
                        callee_name,
                        &scheme,
                        &renaming,
                        param_ty,
                        arg_ty,
                        span,
                        ctx,
                    )?;
                    ctx.add_expected_constraint(arg_ty.clone(), param_ty.clone(), span.clone());
                }
                note_closure_arguments(args, &params, span, ctx);
                constrain_call_projections(callee_name, &scheme, &renaming, span, ctx)?;
                constrain_call_assoc_equalities(callee_name, &scheme, &renaming, None, span, ctx)?;
                return Ok(*ret);
            }

            let callee_ty = infer_expr(callee, ctx, fun_generalizations)?;
            ctx.stamp_row_remainders(span);
            // Auto-deref: &(() -> T) and &mut (() -> T) are callable directly.
            let solved_callee = ctx.solve()?.apply(&callee_ty);
            // Legality-10: a `var` closure is not called through a shared reference, whether the
            // callee is itself a `&` to one or sits in a field, element or index reached through a
            // `&` binding. Construction reports the same, but a generic body is not constructed
            // until it is instantiated (metel-core#1684); this sees the shapes with a shared
            // reference at any step of the chain.
            let peeled = match &solved_callee {
                InferType::Reference(inner) | InferType::MutReference(inner) => inner.as_ref(),
                other => other,
            };
            // RFC-0161 (metel-core#2136): a value whose type implements the callable aspects is called
            // through the strongest one known for it.
            if let Some(method) = ctx.callable_method(peeled) {
                ctx.record_definition_callable_call(span.clone(), method);
                let call = super::super::callable_call::as_method_call(callee, args, span, method);
                // `f(..)` on a held callable that only `CallMut` provides is `var` evidence for the closure
                // that holds it, as it is for a function type (legality-30); the method call it stands for
                // would otherwise count as a write that needs `var` written. An explicit `f.call_mut(..)`
                // is an ordinary method call and does count.
                let held_by_value = !matches!(
                    solved_callee,
                    InferType::Reference(_) | InferType::MutReference(_)
                );
                let implicit_receiver = match &**callee {
                    Expr::Ident(name, _) if method == "call_mut" && held_by_value => {
                        Some(name.clone())
                    }
                    _ => None,
                };
                let saved = ctx.set_implicit_callable_receiver(implicit_receiver);
                let inferred = infer_expr(&call, ctx, fun_generalizations);
                ctx.set_implicit_callable_receiver(saved);
                return inferred;
            }
            if matches!(
                peeled,
                InferType::Fun(.., crate::data::types::CallMutation::Mutating)
            ) && (matches!(solved_callee, InferType::Reference(_))
                || callee_chain_reaches_shared_reference(callee, ctx)?)
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0029,
                    super::super::closure_uses::VAR_CALL_THROUGH_SHARED_REFERENCE,
                    span,
                ));
            }
            if matches!(
                peeled,
                InferType::Fun(_, _, crate::data::types::CallMultiplicity::Once, ..)
            ) && matches!(
                solved_callee,
                InferType::Reference(_) | InferType::MutReference(_)
            ) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0019,
                    super::super::closure_uses::ONCE_CALL_THROUGH_REFERENCE,
                    span,
                ));
            }
            note_captured_callee_use(callee, &solved_callee, ctx)?;
            // Auto-deref: &(() -> T) and &mut (() -> T) are callable directly.
            let callee_ty = match solved_callee {
                InferType::Reference(inner) | InferType::MutReference(inner)
                    if matches!(*inner, InferType::Fun(..)) =>
                {
                    *inner
                }
                _ => callee_ty,
            };
            ctx.record_definition_call_type(span.clone(), callee_ty.clone());
            let arg_tys: Vec<InferType> = args
                .iter()
                .map(|a| infer_expr(a, ctx, fun_generalizations))
                .collect::<Result<_, _>>()?;
            // RFC-0137 slice 2: a by-value argument that partially moves a struct
            // field narrows the base binding for the rest of the block.
            for arg in args {
                ctx.note_consumed_infer(arg);
            }
            if let InferType::Fun(params, ret, ..) = &callee_ty {
                if params.len() != arg_tys.len() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0004,
                        format!(
                            "expected {} argument(s), got {}",
                            params.len(),
                            arg_tys.len()
                        ),
                        span,
                    ));
                }
                for (arg_ty, param) in arg_tys.iter().zip(params.iter()) {
                    ctx.add_expected_constraint(arg_ty.clone(), param.clone(), span.clone());
                }
                note_closure_arguments(args, params, span, ctx);
                return Ok(*ret.clone());
            }
            let ret_var = ctx.fresh_var();
            // `callee_ty` on the right, the caller-built `Fun` on the left (#266
            // continuation) -- not just style. `unify`'s `(Var, _)` case binds
            // its *first* argument's var to its second, so whichever side ends
            // up as `unify`'s `a` when this constraint's two `Fun`s are matched
            // param-by-param loses its identity: a declared-name tag applied to
            // one of `callee_ty`'s own fresh vars (via `ctx.instantiate`, tagged
            // from `TypeScheme.param_names`) only survives into the solved
            // substitution if `callee_ty`'s params end up as `unify`'s *second*
            // argument at each position, not the first -- the same
            // union-find-direction root cause diagnosed for #236's method-
            // dispatch bug, here affecting name-tagging instead of literal
            // defaulting. Swapping which side is `lhs` restores that.
            ctx.add_constraint(
                InferType::fun(arg_tys, ret_var.clone()),
                callee_ty,
                span.clone(),
            );
            Ok(ret_var)
        }
        Expr::Index {
            object,
            index,
            span,
        } => {
            let obj_ty = infer_expr(object, ctx, fun_generalizations)?;
            // Index expression type is checked in the construction pass (must be u64).
            // No inference constraint needed here; plain int literals are promoted to u64 by construction.
            let _idx_ty = infer_expr(index, ctx, fun_generalizations)?;
            let resolved_obj = ctx.solve()?.apply(&obj_ty);
            match peel_all_references(&resolved_obj) {
                InferType::Array(elem) | InferType::SizedArray(elem, _) => Ok(*elem),
                _ => {
                    let elem_var = ctx.fresh_var();
                    ctx.add_constraint(
                        obj_ty,
                        InferType::Array(Box::new(elem_var.clone())),
                        span.clone(),
                    );
                    Ok(elem_var)
                }
            }
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
            span,
        } => {
            let cond_ty = infer_expr(condition, ctx, fun_generalizations)?;
            ctx.add_constraint(cond_ty, InferType::bool(), span.clone());

            // metel-core#958: row-narrowing move state is path-sensitive across
            // the arms. Each arm forks from the pre-`if` state, and the arms
            // join after — so the `else` arm never sees the `then` arm's partial
            // moves, and a move on either arm still narrows the binding for the
            // code after the `if` (the join is the union of the arms' moves).
            let entry_flow = ctx.flow_ref().clone();
            let then_ty = infer_block(then_branch, ctx, fun_generalizations)?;
            let then_flow = std::mem::replace(ctx.flow_mut(), entry_flow.clone());
            let mut joined_flow = entry_flow.clone();
            joined_flow.union_from(&then_flow);

            let result = if let Some(else_block) = else_branch {
                let else_ty = infer_block(else_block, ctx, fun_generalizations)?;
                let else_flow = std::mem::replace(ctx.flow_mut(), entry_flow);
                joined_flow.union_from(&else_flow);
                // RFC-0152: a function-valued conditional joins at the least
                // permissive capability. Both arms then widen to that joined type.
                let joined = match (&then_ty, &else_ty) {
                    (
                        InferType::Fun(then_params, then_ret, then_call, then_use, then_mut),
                        InferType::Fun(else_params, else_ret, else_call, else_use, else_mut),
                    ) if then_params.len() == else_params.len() => InferType::Fun(
                        then_params.clone(),
                        Box::new((**then_ret).clone()),
                        if *then_call == crate::data::types::CallMultiplicity::Once
                            || *else_call == crate::data::types::CallMultiplicity::Once
                        {
                            crate::data::types::CallMultiplicity::Once
                        } else {
                            crate::data::types::CallMultiplicity::Many
                        },
                        if *then_use == crate::data::types::UseMultiplicity::Move
                            || *else_use == crate::data::types::UseMultiplicity::Move
                        {
                            crate::data::types::UseMultiplicity::Move
                        } else {
                            crate::data::types::UseMultiplicity::Copy
                        },
                        if *then_mut == crate::data::types::CallMutation::Mutating
                            || *else_mut == crate::data::types::CallMutation::Mutating
                        {
                            crate::data::types::CallMutation::Mutating
                        } else {
                            crate::data::types::CallMutation::Reading
                        },
                    ),
                    _ => then_ty.clone(),
                };
                let sides = [then_ty.clone(), else_ty.clone()];
                if let Some(shared) = super::join_siblings(ctx, &sides)? {
                    for side in sides {
                        ctx.add_expected_constraint(side, shared.clone(), span.clone());
                    }
                    shared
                } else {
                    ctx.add_constraint(then_ty, joined.clone(), span.clone());
                    ctx.add_constraint(else_ty, joined.clone(), span.clone());
                    joined
                }
            } else {
                ctx.add_constraint(then_ty, InferType::unit(), span.clone());
                InferType::unit()
            };
            *ctx.flow_mut() = joined_flow;
            Ok(result)
        }
        Expr::Assign {
            target,
            op,
            value,
            span,
        } => {
            let target_ty = match target {
                AssignTarget::Ident(name, target_span) => {
                    // RFC-0110 §4.2: bare assignment to an identifier always *rebinds*,
                    // for reference-typed bindings exactly as for every other type.
                    // RFC-0067a's implicit whole-value write-through is retired — it was
                    // the one auto-deref mechanism competing with a second sensible
                    // reading of the same syntax, and it made repointing a `&var T`
                    // unrepresentable. `*p = v` (AssignTarget::Deref) is now the spelling
                    // that writes through.
                    ctx.lookup_for_write(name, target_span)?
                }
                // RFC-0110: `*p = v` writes through to the referent. The value's type is
                // the referent type, so peel exactly the layer `*` names.
                AssignTarget::Deref {
                    object,
                    span: target_span,
                } => {
                    let obj_ty = infer_expr(object, ctx, fun_generalizations)?;
                    // A reference already known to be shared gets the diagnostic for writing, not a
                    // unification failure.
                    let known = ctx.solve()?.apply(&obj_ty);
                    if matches!(known, InferType::Reference(_)) {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0002,
                            format!("cannot write through `{known}`; `&var T` required"),
                            target_span,
                        ));
                    }
                    let inner = ctx.fresh_var();
                    ctx.add_constraint(
                        obj_ty,
                        InferType::MutReference(Box::new(inner.clone())),
                        target_span.clone(),
                    );
                    inner
                }
                AssignTarget::Index {
                    object,
                    index,
                    span: target_span,
                } => {
                    let raw_obj_ty = infer_expr(object, ctx, fun_generalizations)?;
                    // RFC-0110 §4.1: an index target reaches through a reference at the
                    // root, the same way a field target already does. Peel before
                    // constraining, or `xs[0] = v` for `xs: &var i64[]` would try to
                    // unify `&var i64[]` with `?t[]` and fail.
                    let obj_ty = peel_all_references(&raw_obj_ty);
                    // Index type checked in construction pass; no inference constraint here.
                    let _idx_ty = infer_expr(index, ctx, fun_generalizations)?;
                    let elem_var = ctx.fresh_var();
                    ctx.add_constraint(
                        obj_ty,
                        InferType::Array(Box::new(elem_var.clone())),
                        target_span.clone(),
                    );
                    elem_var
                }
                AssignTarget::FieldAccess {
                    object,
                    field,
                    span: target_span,
                } => infer_field_assign_type(object, field, target_span, ctx, fun_generalizations)?,
            };
            let target_span = match target {
                AssignTarget::Ident(_, target_span)
                | AssignTarget::Deref {
                    span: target_span, ..
                }
                | AssignTarget::Index {
                    span: target_span, ..
                }
                | AssignTarget::FieldAccess {
                    span: target_span, ..
                } => target_span,
            };
            ctx.record_definition_expression_type(target_span.clone(), target_ty.clone());
            let value_ty = infer_expr(value, ctx, fun_generalizations)?;
            // RFC-0137 slice 2: the RHS may itself partially move a struct field;
            // then a plain `a.f := …` widens `a`'s type back by reinitializing
            // that place.
            ctx.note_consumed_infer(value);
            match op {
                AssignOp::Assign => {
                    ctx.add_expected_constraint(value_ty, target_ty, span.clone());
                    ctx.note_reassigned_infer(target);
                }
                AssignOp::AddAssign
                | AssignOp::SubAssign
                | AssignOp::MulAssign
                | AssignOp::DivAssign
                | AssignOp::RemAssign => {
                    let result = ctx.fresh_var();
                    ctx.add_constraint(target_ty, result.clone(), span.clone());
                    ctx.add_constraint(value_ty, result, span.clone());
                }
            }
            Ok(InferType::unit())
        }
        Expr::FieldAccess {
            object,
            field,
            span,
        } => {
            let obj_ty = infer_expr(object, ctx, fun_generalizations)?;
            let obj_ty = ctx.solve()?.apply(&obj_ty);
            infer_field_access(object, &obj_ty, field, span, ctx)
        }
        Expr::MethodCall {
            receiver,
            method,
            type_args,
            args,
            span,
            input_first,
        } if !input_first
            && (super::super::keyword_binding::has_keyword(args)
                || super::super::keyword_binding::method_omits_defaults(
                    method,
                    args,
                    ctx.method_params(),
                )) =>
        {
            // RFC-0223: bind the keywords against the method's declared names, then type the call as
            // the ordinary positional method call it is equivalent to.
            // Methods of one name that declare different names are told apart by the receiver's type.
            let head = if super::super::keyword_binding::method_needs_receiver(
                method,
                ctx.method_params(),
            ) {
                let recv_ty = infer_expr(receiver, ctx, fun_generalizations)?;
                let solved = ctx.solve()?;
                let recv_ty = peel_all_references(&solved.apply(&recv_ty));
                let named = match &recv_ty {
                    InferType::Named(name, ..) => Some(name.as_str()),
                    _ => None,
                };
                super::super::keyword_binding::receiver_head(named, &recv_ty.to_string())
            } else {
                None
            };
            let positional = super::super::keyword_binding::positional_for_method(
                method,
                args,
                span,
                ctx.method_params(),
                head.as_deref(),
            )?;
            infer_expr(
                &Expr::MethodCall {
                    input_first: *input_first,
                    receiver: receiver.clone(),
                    method: positional.companion.unwrap_or_else(|| method.clone()),
                    type_args: type_args.clone(),
                    args: positional.args,
                    span: span.clone(),
                },
                ctx,
                fun_generalizations,
            )
        }
        Expr::MethodCall {
            receiver,
            method,
            type_args,
            args,
            span,
            input_first,
        } => {
            let input_ty = if *input_first {
                let input = &args[0];
                let ty = infer_expr(input, ctx, fun_generalizations)?;
                if !matches!(ty, InferType::MutReference(_)) {
                    ctx.note_consumed_infer(input);
                }
                Some(ty)
            } else {
                None
            };
            let recv_ty = infer_expr(receiver, ctx, fun_generalizations)?;
            let solved = ctx.solve()?;
            let recv_ty = solved.apply(&recv_ty);
            // If the receiver is (or resolves through a chain of unifications to)
            // a numeric literal TypeVar, default it to i64/f64 so method dispatch
            // can proceed with a concrete type. `default_literal_vars` walks that
            // chain; a bare `is_integer_literal_var`/`is_float_literal_var` check
            // on the post-`solve()` var only catches the receiver being the
            // literal's own original TypeVar, not one merely unified with it —
            // which is exactly what a generic struct field recovers to (#236:
            // `Pair { first = 1, .. }.first` carries `A`'s own fresh TypeVar,
            // constrained equal to the literal `1`'s TypeVar, not that TypeVar
            // itself, so `p.first.to_string()` failed with T0002 even though
            // `p.first + 1` — which goes through `default_literal_vars` via the
            // arithmetic path below — already worked).
            let defaulted = ctx.default_literal_vars(&solved);
            let recv_ty = defaulted.apply(&recv_ty);
            let recv_ty = ctx
                .registry()
                .resolve_row_views(ctx.current_module_path(), &recv_ty);

            let (bound_args, method) =
                if *input_first && super::super::keyword_binding::has_keyword(args) {
                    let recv_head = super::super::keyword_binding::receiver_head(
                        match &peel_all_references(&recv_ty) {
                            InferType::Named(name, ..) => Some(name.as_str()),
                            _ => None,
                        },
                        &recv_ty.to_string(),
                    );
                    let positional = super::super::keyword_binding::positional_for_method(
                        method,
                        args,
                        span,
                        ctx.method_params(),
                        recv_head.as_deref(),
                    )?;
                    (
                        std::borrow::Cow::Owned(positional.args),
                        positional
                            .companion
                            .map_or(std::borrow::Cow::Borrowed(method), std::borrow::Cow::Owned),
                    )
                } else {
                    (
                        std::borrow::Cow::Borrowed(args.as_slice()),
                        std::borrow::Cow::Borrowed(method),
                    )
                };
            let method: &String = &method;
            let args = bound_args.as_ref();
            reject_destructor_call(method, &recv_ty, span, ctx)?;
            let start = usize::from(input_ty.is_some());
            let mut arg_tys = Vec::with_capacity(args.len());
            arg_tys.extend(input_ty);
            for arg in &args[start..] {
                arg_tys.push(infer_expr(arg, ctx, fun_generalizations)?);
            }

            if let Some(result) = builtin_pattern_method_type(&recv_ty, method, &arg_tys, span) {
                ctx.record_definition_array_length(span.clone());
                return result;
            }

            // `x.clone()` on `&&U` clones the `&U` it points at: a shared reference is `Clone` for every
            // referent (RFC-0206 section 2; metel-core#1929). One reference layer is dropped.
            if method == "clone"
                && args.is_empty()
                && let InferType::Reference(outer) = &recv_ty
                && matches!(outer.as_ref(), InferType::Reference(_))
            {
                return Ok(outer.as_ref().clone());
            }

            // Fast path: concrete named type — look up method as usual.
            let peeled_recv = peel_all_references(&recv_ty);
            if let InferType::Array(elem) | InferType::SizedArray(elem, _) = &peeled_recv {
                let method_ty = if let Some(ty) = ctx.get_array_method_type(method).cloned() {
                    ty
                } else if let Some((scheme, struct_tvars)) = ctx
                    .array_method_scheme_for(method)
                    .map(|(s, t)| (s.clone(), t.clone()))
                {
                    let (instance, renaming) = ctx.instantiate_with_renaming(&scheme);
                    let mut pin = Substitution::new();
                    for (&tv, arg) in struct_tvars.iter().zip(std::iter::once(elem.as_ref())) {
                        if let Some(&fresh) = renaming.get(&tv) {
                            pin.bind(fresh, arg.clone());
                        }
                    }
                    pin.apply(&instance)
                } else {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!("no method `{method}` on array type"),
                        span,
                    ));
                };

                if matches!(
                    ctx.get_array_method_receiver_kind(method),
                    Some(crate::data::ast::ReceiverKind::RefMut)
                ) && !chain_provides_mut_access(&recv_ty)
                {
                    // T0006, not T0008 — T0008 is "non-exhaustive match". This site
                    // has been miscoding the error since it was written; no fixture
                    // covered it, so nothing caught it. The spelling is `&var self`
                    // too: `&mut` is not syntax this language has (#301).
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0006,
                        format!(
                            "cannot call `&var self` method `{method}` through a shared reference"
                        ),
                        span,
                    ));
                }

                if let InferType::Fun(params, ret, ..) = &method_ty {
                    if params.len().saturating_sub(1) != arg_tys.len() {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0004,
                            format!(
                                "expected {} argument(s), got {}",
                                params.len().saturating_sub(1),
                                arg_tys.len()
                            ),
                            span,
                        ));
                    }
                    for (arg_ty, param) in arg_tys.iter().zip(params.iter().skip(1)) {
                        ctx.add_expected_constraint(arg_ty.clone(), param.clone(), span.clone());
                    }
                    note_closure_arguments(args, params.get(1..).unwrap_or_default(), span, ctx);
                    if let Some(receiver) = ctx.get_array_method_receiver_kind(method).cloned() {
                        ctx.record_definition_method_fact(
                            span.clone(),
                            DefinitionMethodFact {
                                contract: method_ty.clone(),
                                receiver,
                                origin: crate::data::abstract_body::AbstractMethodOrigin::Array,
                                unsolved: None,
                            },
                        );
                    }
                    return Ok(*ret.clone());
                }
                return Err(MetelError::internal("array method type is not a function"));
            }

            // RFC-0211: a residual of a nominal brand has no method through an impl of the whole type. A call of an
            // aspect's method on it is judged as the bound is: the `Clone` that a granting brand's `Copy` provides
            // is the residual itself, and any other is `T0012` with the cause named (rules 1 to 3 and 7).
            if let InferType::Residual { brand, .. } = &peeled_recv
                && let Some(aspect) =
                    ctx.registry()
                        .aspect_providing_method(ctx.current_module_path(), brand, method)
            {
                if ctx.registry().infer_type_satisfies_aspect(
                    ctx.current_module_path(),
                    &peeled_recv,
                    &aspect,
                    &crate::pipeline::type_checking::type_engine::AspectAssumptions::new(),
                ) && method == "clone"
                    && arg_tys.is_empty()
                {
                    return Ok(peeled_recv.clone());
                }
                let note = ctx.registry().residual_unsatisfied_note(
                    ctx.current_module_path(),
                    brand,
                    &aspect,
                );
                let note = if note.is_empty() {
                    String::new()
                } else {
                    format!("\n       note: {note}")
                };
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!(
                        "`{peeled_recv}` does not implement `{aspect}`, so `{method}` is not available on it{note}"
                    ),
                    span,
                ));
            }

            // A record receiver (`{ w = 2, h = 3 }.area()`) dispatches through the
            // impls whose target is a record type and whose row condition it satisfies.
            if matches!(&peeled_recv, InferType::Record(_))
                || (matches!(&peeled_recv, InferType::Residual { .. })
                    && !ctx
                        .registry()
                        .record_method_scheme_variants_for(method)
                        .is_empty())
            {
                return infer_record_method_call(
                    receiver,
                    &recv_ty,
                    &peeled_recv,
                    method,
                    &arg_tys,
                    span,
                    ctx,
                );
            }

            // RFC-0173 D6: record-target conditional methods can be selected
            // against an abstract open-row parameter only when its declared
            // row/all-fields bounds entail the selected impl's requirements.
            // A concrete record continues through `infer_record_method_call`
            // above, where its actual fields are checked directly.
            let is_symbolic_record = match &peeled_recv {
                InferType::RowView(_) | InferType::RowExtend { .. } => true,
                InferType::Var(var) => ctx.is_anonymous_row_var(*var),
                _ => false,
            };
            if is_symbolic_record {
                let record_candidates = ctx.registry().record_method_scheme_variants_for(method);
                if !record_candidates.is_empty() {
                    let assumptions = ctx.current_aspect_assumptions();
                    let (positive_bounds, negative_bounds) = ctx.resolved_method_bounds();
                    let Some(candidate) =
                        record_candidates
                            .iter()
                            .rev()
                            .find(|(scheme, receiver_tvars, _)| {
                                ctx.registry().generic_method_receiver_bounds_hold(
                                    ctx.current_module_path(),
                                    scheme,
                                    receiver_tvars,
                                    std::slice::from_ref(&peeled_recv),
                                    GenericMethodEntailment {
                                        aspect_assumptions: &assumptions,
                                        bounds: &positive_bounds,
                                        negative_bounds: &negative_bounds,
                                        generic_vars: ctx.type_params(),
                                    },
                                )
                            })
                    else {
                        let row_diagnostic = row_candidate_failure_message(
                            record_candidates,
                            std::slice::from_ref(&peeled_recv),
                            ctx,
                        );
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0035,
                            row_diagnostic.unwrap_or_else(|| format!(
                                "method `{method}` is not granted by the declared bounds of this \
                                 record parameter; its conditional implementation requirements are \
                                 not entailed"
                            )),
                            span,
                        ));
                    };
                    let declaration = ctx
                        .registry()
                        .record_method_definition(method, candidate)
                        .cloned();
                    let (scheme, receiver_tvars, _) = candidate.clone();
                    return infer_record_method_call_with_scheme(
                        &RecordMethodCall {
                            receiver,
                            recv_ty: &recv_ty,
                            peeled_recv: &peeled_recv,
                            method,
                            arg_tys: &arg_tys,
                            span,
                        },
                        ctx,
                        &scheme,
                        &receiver_tvars,
                        declaration.as_ref(),
                    );
                }
            }

            // Fast path: concrete named type — look up method as usual.
            if let Some(struct_name) = named_type_name(&recv_ty) {
                let receiver_owner = match &peeled_recv {
                    InferType::Named(_, _, identity) => identity.0,
                    _ => None,
                };
                let recv_type_args = match &recv_ty {
                    InferType::Named(_, args, ..) => args.clone(),
                    InferType::Reference(inner) | InferType::MutReference(inner) => {
                        match inner.as_ref() {
                            InferType::Named(_, args, ..) => args.clone(),
                            _ => vec![],
                        }
                    }
                    _ => vec![],
                };

                // A conditional generic impl is visible in a generic body only
                // when its receiver requirements are entailed by the body's
                // declared bounds.  Concrete receivers keep the existing
                // construction-time bound diagnostic; the definition-time
                // check matters when an argument is an opaque parameter.
                let generic_candidates = receiver_owner
                    .map_or_else(
                        || {
                            ctx.registry().method_scheme_variants_for(
                                ctx.current_module_path(),
                                &struct_name,
                                method,
                            )
                        },
                        |owner| ctx.registry().method_scheme_variants_by_id(owner, method),
                    )
                    .to_vec();
                // RFC-0282 (metel-core#2500): a method's evidence parameter that occurs in no
                // parameter and not in the result is named only by type arguments.
                if type_args.is_empty()
                    && let Some((scheme, receiver_tvars, _)) = generic_candidates.first()
                    && generic_candidates
                        .iter()
                        .all(|(scheme, _, _)| !scheme.evidence_positions().is_empty())
                {
                    let written: Vec<TypeVar> = scheme
                        .quantified_vars
                        .iter()
                        .copied()
                        .filter(|var| !receiver_tvars.contains(var))
                        .collect();
                    reject_undetermined_evidence(method, scheme, &written, span)?;
                }
                let declared_receiver_param = recv_type_args.iter().find_map(|arg| {
                    let arg = match arg {
                        InferType::RowView(source) => source.as_ref(),
                        other => other,
                    };
                    let InferType::Var(tv) = arg else {
                        return None;
                    };
                    ctx.declared_type_param_name(*tv)
                        .map(|name| (name.to_string(), *tv))
                });
                let assumptions = ctx.current_aspect_assumptions();
                let (positive_bounds, negative_bounds) = ctx.resolved_method_bounds();
                // An inherited aspect default is checked with `Self: Aspect`
                // in scope. Its receiver may already have been constrained to
                // a nominal generic target, but that does not erase the aspect
                // guarantee: resolving another method of the same aspect must
                // remain legal without re-proving which conditional impl will
                // supply it at construction time.
                let self_aspect_grants_method = ctx
                    .type_params()
                    .get("Self")
                    .and_then(|tv| ctx.bounds_for_type_var(*tv))
                    .is_some_and(|bounds| {
                        generic_candidates.iter().any(|(_, _, aspect)| {
                            aspect.as_ref().is_some_and(|candidate| {
                                bounds.iter().any(|bound| {
                                    bound.aspect_name().is_some_and(|known| known == candidate)
                                })
                            })
                        })
                    });
                let selected_generic_method = generic_candidates
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, (scheme, receiver_tvars, _))| {
                        ctx.registry().generic_method_receiver_bounds_hold(
                            ctx.current_module_path(),
                            scheme,
                            receiver_tvars,
                            &recv_type_args,
                            GenericMethodEntailment {
                                aspect_assumptions: &assumptions,
                                bounds: &positive_bounds,
                                negative_bounds: &negative_bounds,
                                generic_vars: ctx.type_params(),
                            },
                        )
                    })
                    .map(|(index, candidate)| (index, candidate.clone()));
                if selected_generic_method.is_none()
                    && declared_receiver_param.is_none()
                    && !self_aspect_grants_method
                    && let Some(message) =
                        row_candidate_failure_message(&generic_candidates, &recv_type_args, ctx)
                {
                    return Err(MetelError::type_error(TypeErrorCode::T0012, message, span));
                }
                // A concrete non-row/aspect failure keeps the established
                // construction-time bound diagnostic. For a generic parameter,
                // the fallback preserves the declaration-time T0035 path below.
                let generic_method = selected_generic_method.or_else(|| {
                    (declared_receiver_param.is_none() || self_aspect_grants_method)
                        .then(|| {
                            generic_candidates
                                .iter()
                                .enumerate()
                                .next_back()
                                .map(|(index, candidate)| (index, candidate.clone()))
                        })
                        .flatten()
                });
                // Two impls of one aspect for different type arguments both provide this method, and a call
                // written on the value says no more than the method's name (metel-core#1987): a call through a
                // bound names the arguments, a direct call does not.
                if let Some(owner) = receiver_owner.or_else(|| {
                    ctx.registry()
                        .resolve_type_id(ctx.current_module_path(), &struct_name)
                }) {
                    let competing = ctx.registry().competing_aspect_methods(owner, method);
                    if !competing.is_empty() {
                        return Err(ambiguous_aspect_method(
                            &struct_name,
                            method,
                            competing,
                            span,
                        ));
                    }
                }
                let concrete_method = receiver_owner
                    .map_or_else(
                        || ctx.get_method_type(&struct_name, method),
                        |owner| ctx.registry().method_type_by_id(owner, method),
                    )
                    .cloned();
                let selected_receiver = if concrete_method.is_some() {
                    receiver_owner
                        .map_or_else(
                            || ctx.get_method_receiver_kind(&struct_name, method),
                            |owner| ctx.registry().method_receiver_kind_by_id(owner, method),
                        )
                        .cloned()
                } else {
                    generic_method.as_ref().and_then(|(index, _)| {
                        receiver_owner
                            .map_or_else(
                                || {
                                    ctx.registry().method_variant_spans_for(
                                        ctx.current_module_path(),
                                        &struct_name,
                                        method,
                                    )
                                },
                                |owner| ctx.registry().method_variant_spans_by_id(owner, method),
                            )
                            .get(*index)
                            .and_then(|span| ctx.registry().definition_receiver(span))
                            .cloned()
                    })
                };

                // Try concrete method_env first; fall back to a generic method scheme.
                let mut unsolved_method: Option<InferType> = None;
                let method_ty = if let Some(ty) = concrete_method {
                    ty
                } else if let Some((_, (scheme, struct_tvars, _))) = generic_method {
                    // Instantiate the scheme with a fresh TypeVar for EVERY
                    // quantified var — the struct's type params and the method's
                    // own generics (e.g. `U` in `fun map<U>(...)`). Instantiating
                    // only the struct tvars would leave the method-level generics
                    // as stale shared vars, so two call sites would collide and a
                    // single call could not resolve `U` from its arguments.
                    let (instance, renaming) = ctx.instantiate_with_renaming(&scheme);
                    unsolved_method = Some(instance.clone());
                    // Pin the struct's (now fresh) type params to the receiver's
                    // concrete type args so `self`/return types line up.
                    let mut pin = Substitution::new();
                    for (&tv, arg) in struct_tvars.iter().zip(recv_type_args.iter()) {
                        if let Some(&fresh) = renaming.get(&tv) {
                            pin.bind(fresh, arg.clone());
                            // RFC-0121 §2: a pending `Rest` derivation watches the fresh
                            // `R` var, which the local pin alone never binds in the
                            // solver -- bind it there too, so the derivation can fire.
                            if !scheme.row_remainders.is_empty() {
                                ctx.add_constraint(
                                    InferType::Var(fresh),
                                    arg.clone(),
                                    span.clone(),
                                );
                            }
                        }
                    }
                    ctx.stamp_row_remainders(span);
                    constrain_call_assoc_equalities(
                        method,
                        &scheme,
                        &renaming,
                        Some(&pin),
                        span,
                        ctx,
                    )?;
                    pin.apply(&instance)
                } else if let Some((param, _)) = declared_receiver_param
                    && !generic_candidates.is_empty()
                {
                    let row_diagnostic =
                        row_candidate_failure_message(&generic_candidates, &recv_type_args, ctx);
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0035,
                        row_diagnostic.unwrap_or_else(|| {
                            format!(
                                "method `{method}` is not granted by the declared bounds of type \
                             parameter `{param}`; its conditional implementation requirements \
                             are not entailed"
                            )
                        }),
                        span,
                    ));
                } else if ctx
                    .registry()
                    .record_method_variant_for(ctx.current_module_path(), method, &peeled_recv)
                    .is_some()
                {
                    // Brand-keyed impls first, then a record-target impl whose row this
                    // nominal record's fields satisfy (RFC-0121 §3, legality-2).
                    return infer_record_method_call(
                        receiver,
                        &recv_ty,
                        &peeled_recv,
                        method,
                        &arg_tys,
                        span,
                        ctx,
                    );
                } else {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!("no method `{method}` on `{struct_name}`"),
                        span,
                    ));
                };

                if matches!(
                    selected_receiver.as_ref(),
                    Some(crate::data::ast::ReceiverKind::RefMut)
                ) && !chain_provides_mut_access(&recv_ty)
                {
                    // Reached through a shared reference: reject outright, the way
                    // the array-method site above already does. The binding check
                    // below cannot speak for a receiver that is not a binding
                    // (`pair.0.bump()`), which let mutation through a `&T` past.
                    if is_shared_reference_chain(&recv_ty) {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0006,
                            format!(
                                "cannot call `&var self` method `{method}` through a shared reference"
                            ),
                            span,
                        ));
                    }
                    if let Expr::Ident(name, recv_span) = receiver.as_ref() {
                        let _ = ctx.lookup_for_receiver_write(name, recv_span)?;
                    }
                }

                let ret_var = ctx.fresh_var();
                let receiver_ty_for_method = peel_all_references(&recv_ty);
                if let Some(owner) = receiver_owner.or_else(|| {
                    ctx.registry()
                        .resolve_type_id(ctx.current_module_path(), &struct_name)
                }) && let Some(receiver_kind) = selected_receiver
                {
                    ctx.record_definition_method_fact(
                        span.clone(),
                        DefinitionMethodFact {
                            contract: method_ty.clone(),
                            receiver: receiver_kind,
                            origin: crate::data::abstract_body::AbstractMethodOrigin::Nominal(
                                owner,
                            ),
                            unsolved: unsolved_method.clone(),
                        },
                    );
                }
                if let InferType::Fun(method_params, ..) = &method_ty {
                    note_closure_arguments(
                        args,
                        method_params.get(1..).unwrap_or_default(),
                        span,
                        ctx,
                    );
                }
                // Each argument is judged against its parameter with the coercing expected-type
                // constraint, as for a function call and an array method, so an unqualified closure
                // takes `once` / `var` from a function-typed parameter (metel-core#1699). Unifying
                // the whole method type would require the written qualifiers to match exactly.
                if let InferType::Fun(method_params, method_ret, ..) = &method_ty
                    && method_params.len().saturating_sub(1) == arg_tys.len()
                {
                    ctx.add_constraint(
                        method_params[0].clone(),
                        receiver_ty_for_method,
                        span.clone(),
                    );
                    for (arg_ty, param) in arg_tys.iter().zip(method_params.iter().skip(1)) {
                        ctx.add_expected_constraint(arg_ty.clone(), param.clone(), span.clone());
                    }
                    ctx.add_constraint(ret_var.clone(), method_ret.as_ref().clone(), span.clone());
                    return Ok(ret_var);
                }
                let expected = InferType::fun(
                    std::iter::once(receiver_ty_for_method)
                        .chain(arg_tys)
                        .collect(),
                    ret_var.clone(),
                );
                ctx.add_constraint(method_ty, expected, span.clone());
                return Ok(ret_var);
            }

            // `dyn Aspect` receiver (RFC-0008 slice 2): the aspect is already known
            // statically from the receiver's own type — no bound lookup needed the
            // way a generic type param's `T: Aspect` bound requires below. Resolve
            // the method straight off the aspect's own declaration. Object safety
            // (already checked before Pass 1 even starts — `projections::check`
            // runs first) guarantees no method signature mentions `Self` or an
            // associated type outside receiver position, so unlike the TypeVar slow
            // path below, no `Self`-substitution or associated-type-projection
            // handling is needed — the only substitution is the aspect's own
            // generic params against this `dyn Aspect`'s type args (`dyn
            // Callable<A, B>`'s `A`/`B`).
            let peeled_recv_for_dyn = peel_all_references(&recv_ty);
            if let InferType::Dyn {
                aspect,
                type_args,
                aspect_id,
            } = &peeled_recv_for_dyn
            {
                let (method_aspect, entry, method_def) = ctx
                    .registry()
                    .erased_aspect_method(ctx.current_module_path(), aspect, *aspect_id, method)
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("no unambiguous method `{method}` on `dyn {aspect}`"),
                            span,
                        )
                    })?;
                let aspect_generics = entry.generics.clone();
                let method_def = method_def.clone();
                let declaring_module = entry.declaring_module.clone();
                let super_arguments;
                let type_args = if method_aspect == *aspect_id {
                    type_args.as_slice()
                } else {
                    super_arguments = ctx
                        .registry()
                        .erased_super_arguments(
                            ctx.current_module_path(),
                            aspect,
                            *aspect_id,
                            type_args,
                            method_aspect,
                        )
                        .ok_or_else(|| ambiguous_erased_method(aspect, method, span))?;
                    super_arguments.as_slice()
                };
                if !method_def.generics.is_empty() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!(
                            "generic method `{method}` is excluded from `dyn {aspect}` dispatch"
                        ),
                        span,
                    ));
                }
                let alias_types: HashMap<String, InferType> = aspect_generics
                    .iter()
                    .cloned()
                    .zip(type_args.iter().cloned())
                    .collect();
                let env = SignatureEnv {
                    generic_vars: HashMap::new(),
                    alias_types,
                    // `Self` cannot appear outside receiver position in an
                    // object-safe aspect's method (rule 1), so this is never
                    // actually consulted — a harmless placeholder, not a bound.
                    self_ty: InferType::unit(),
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
                for ((arg, arg_ty), param) in args.iter().zip(&arg_tys).zip(declared_params.iter())
                {
                    if let Some(ann) = &param.type_ann {
                        let mut param_ty = signature_type_expr_to_infer(ann, &env);
                        super::super::registry::resolve_declaring_nominals(
                            &mut param_ty,
                            ctx.registry(),
                            &declaring_module,
                        );
                        note_closure_argument(arg, &param_ty, ctx);
                        ctx.add_expected_constraint(arg_ty.clone(), param_ty, span.clone());
                    }
                }

                // Mutable-access guard, mirroring the concrete-receiver and
                // bounded-TypeVar paths.
                let receiver_kind = method_def
                    .params
                    .iter()
                    .find(|p| p.name == "self")
                    .and_then(|p| p.receiver.clone());
                if matches!(receiver_kind, Some(crate::data::ast::ReceiverKind::RefMut))
                    && !chain_provides_mut_access(&recv_ty)
                {
                    if is_shared_reference_chain(&recv_ty) {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0006,
                            format!(
                                "cannot call `&var self` method `{method}` through a shared reference"
                            ),
                            span,
                        ));
                    }
                    if let Some((name, recv_span)) = super::root_binding_for_write(receiver)
                        && let Some(root) = ctx.lookup_mono_raw(name)
                    {
                        let root = ctx.apply_cached_subst(&root);
                        if is_shared_reference_chain(&root) {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0006,
                                format!(
                                    "cannot call `&var self` method `{method}` through a shared reference"
                                ),
                                span,
                            ));
                        }
                        if !chain_provides_mut_access(&root) {
                            ctx.lookup_for_receiver_write(name, recv_span)?;
                        }
                    }
                }

                let mut ret_ty = method_def
                    .return_type
                    .as_ref()
                    .map_or(InferType::unit(), |rt| {
                        signature_type_expr_to_infer(rt, &env)
                    });
                super::super::registry::resolve_declaring_nominals(
                    &mut ret_ty,
                    ctx.registry(),
                    &declaring_module,
                );
                // The dispatch contract the frozen body of a generic definition reads (`--move-check`): the
                // object, then the method's parameters at the object's arguments.
                let parameter_types: Option<Vec<InferType>> = declared_params
                    .iter()
                    .map(|param| {
                        param.type_ann.as_ref().map(|ann| {
                            let mut ty = signature_type_expr_to_infer(ann, &env);
                            super::super::registry::resolve_declaring_nominals(
                                &mut ty,
                                ctx.registry(),
                                &declaring_module,
                            );
                            ty
                        })
                    })
                    .collect();
                if let (Some(parameter_types), Some(method_aspect)) =
                    (parameter_types, method_aspect)
                {
                    ctx.record_definition_method_fact(
                        span.clone(),
                        DefinitionMethodFact {
                            contract: InferType::fun(
                                std::iter::once(peeled_recv_for_dyn.clone())
                                    .chain(parameter_types)
                                    .collect(),
                                ret_ty.clone(),
                            ),
                            receiver: receiver_kind
                                .unwrap_or(crate::data::ast::ReceiverKind::Value),
                            origin: crate::data::abstract_body::AbstractMethodOrigin::Aspect(
                                method_aspect,
                            ),
                            unsolved: None,
                        },
                    );
                }
                let ret_var = ctx.fresh_var();
                ctx.add_constraint(ret_var.clone(), ret_ty, span.clone());
                return Ok(ret_var);
            }

            // Slow path: TypeVar receiver — may be a bounded generic type param.
            //
            // Peeled first, so `x: &T` under `T: Show` reaches the same bound
            // lookup as `x: T` (#334). The concrete-receiver path above already
            // peels; without it here, a borrowing generic could not call an
            // aspect method on its own parameter, which is the shape every
            // read-only generic wants once move checking pushes it to borrow.
            let peeled_recv_for_bounds = peel_all_references(&recv_ty);
            if let InferType::Var(tv) = &peeled_recv_for_bounds
                && let Some(aspect_names) = ctx.bounds_for_type_var(*tv)
            {
                let self_generic_map: HashMap<String, TypeVar> =
                    std::iter::once(("Self".to_string(), *tv)).collect();
                // Two bounds of one aspect (`Z: Conv<i64> + Conv<String>`) that both provide the method: the
                // call names no type arguments to choose between them (metel-core#1987).
                let providing: Vec<&str> = aspect_names
                    .iter()
                    .filter_map(GenericBound::aspect_name)
                    .filter(|aspect| {
                        ctx.get_aspect_method_defs(aspect)
                            .is_some_and(|methods| methods.iter().any(|m| m.name == *method))
                    })
                    .collect();
                // The same bound written twice (a struct's bound restated on its `extend` block) is one
                // identity, not two (metel-core#2533).
                if let Some(repeated) = providing.iter().enumerate().find_map(|(index, aspect)| {
                    let mut identities: Vec<Vec<InferType>> = Vec::new();
                    for arguments in ctx.aspect_type_arguments_for(*tv, aspect) {
                        if !identities.contains(&arguments) {
                            identities.push(arguments);
                        }
                    }
                    (providing[..index].contains(aspect) && identities.len() > 1).then_some(*aspect)
                }) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0013,
                        format!(
                            "ambiguous method call: this type parameter has more than one bound of `{repeated}`, and each provides `{method}`; the call names no type arguments to choose between them"
                        ),
                        span,
                    ));
                }
                for aspect_name in aspect_names.iter().filter_map(GenericBound::aspect_name) {
                    if let Some(methods) = ctx.get_aspect_method_defs(aspect_name).cloned()
                        && let Some(method_def) = methods.iter().find(|m| m.name == *method)
                    {
                        // The method's own generic parameters (`fun sink<U>(self, x: U)`)
                        // are fresh at every call. Left unmapped they would resolve to a
                        // concrete type named `U`, or -- worse -- to the caller's own
                        // parameter of the same name (RFC-0173).
                        let mut method_generic_map = self_generic_map.clone();
                        for gp in &method_def.generics {
                            method_generic_map.insert(gp.name.clone(), ctx.fresh_type_var_raw());
                        }
                        let aspect_arguments = super::bound_aspect_arguments(ctx, *tv, aspect_name)
                            .ok_or_else(|| ambiguous_bound_arguments(aspect_name, span))?;
                        let mut alias_types: HashMap<String, InferType> = ctx
                            .aspect_generics(aspect_name)
                            .into_iter()
                            .flatten()
                            .cloned()
                            .zip(aspect_arguments)
                            .collect();
                        // `Self::Item` in the method's signature is the projection through this
                        // bound, the same placeholder a bare `Item` gets below (metel-core#2063).
                        let assoc_names: Vec<String> = ctx
                            .aspect_assoc_type_decls(aspect_name)
                            .into_iter()
                            .flatten()
                            .map(|decl| decl.name.clone())
                            .collect();
                        for assoc in assoc_names {
                            let projection =
                                ctx.fresh_assoc_projection_var(*tv, aspect_name, &assoc);
                            alias_types.insert(assoc, InferType::Var(projection));
                        }
                        let signature_env = SignatureEnv {
                            generic_vars: method_generic_map,
                            alias_types,
                            self_ty: InferType::Var(*tv),
                        };
                        // Resolve return type: Self → the TypeVar itself. A bare
                        // associated-type name (RFC-0082 §1.2 sugar, e.g. `Item` in
                        // `fun next(...) -> Option<Item>`'s inner `Item`, or here the
                        // whole return type) means `Self::Item` -- mint the same
                        // projection placeholder as an explicit `T::Item` would.
                        let ret_ty = method_def.return_type.as_ref().map_or(
                            InferType::unit(),
                            |rt| match rt {
                                TypeExpr::Named(n, _, _) if n == "Self" => InferType::Var(*tv),
                                TypeExpr::Named(n, args, _)
                                    if args.is_empty()
                                        && ctx
                                            .aspect_assoc_type_decls(aspect_name)
                                            .is_some_and(|decls| {
                                                decls.iter().any(|d| d.name == *n)
                                            }) =>
                                {
                                    InferType::Var(ctx.fresh_assoc_projection_var(
                                        *tv,
                                        aspect_name,
                                        n,
                                    ))
                                }
                                other => signature_type_expr_to_infer(other, &signature_env),
                            },
                        );

                        // Collect declared non-self params for arity + type checking.
                        let declared_params: Vec<&Param> = method_def
                            .params
                            .iter()
                            .filter(|p| p.name != "self")
                            .collect();

                        // Arity check.
                        if args.len() != declared_params.len() {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0004,
                                format!(
                                    "`{aspect_name}::{method}` expects {} argument(s), got {}",
                                    declared_params.len(),
                                    args.len()
                                ),
                                span,
                            ));
                        }

                        // Infer arg types and constrain each against the declared param type.
                        let arg_tys: Vec<InferType> = args
                            .iter()
                            .map(|a| infer_expr(a, ctx, fun_generalizations))
                            .collect::<Result<_, _>>()?;

                        for ((arg, arg_ty), param) in
                            args.iter().zip(&arg_tys).zip(declared_params.iter())
                        {
                            if let Some(ann) = &param.type_ann {
                                let param_ty = signature_type_expr_to_infer(ann, &signature_env);
                                note_closure_argument(arg, &param_ty, ctx);
                                ctx.add_expected_constraint(arg_ty.clone(), param_ty, span.clone());
                            }
                        }

                        // Mutable-access guard, mirroring the concrete-receiver
                        // path above. Peeling the receiver (#334) is what makes
                        // this reachable at all: without it a `&var self` method
                        // on a bounded `T` was rejected for the wrong reason —
                        // "cannot infer receiver type" — and peeling alone would
                        // have made `x.bump()` legal through a shared `&T`.
                        let receiver_kind = method_def
                            .params
                            .iter()
                            .find(|p| p.name == "self")
                            .and_then(|p| p.receiver.clone());
                        if matches!(receiver_kind, Some(crate::data::ast::ReceiverKind::RefMut))
                            && !chain_provides_mut_access(&recv_ty)
                        {
                            if is_shared_reference_chain(&recv_ty) {
                                return Err(MetelError::type_error(
                                    TypeErrorCode::T0006,
                                    format!(
                                        "cannot call `&var self` method `{method}` through a shared reference"
                                    ),
                                    span,
                                ));
                            }
                            if let Expr::Ident(name, recv_span) = receiver.as_ref() {
                                let _ = ctx.lookup_for_receiver_write(name, recv_span)?;
                            }
                        }

                        let ret_var = ctx.fresh_var();
                        ctx.add_constraint(ret_var.clone(), ret_ty.clone(), span.clone());
                        let parameter_types: Option<Vec<_>> = declared_params
                            .iter()
                            .map(|param| {
                                param
                                    .type_ann
                                    .as_ref()
                                    .map(|ann| signature_type_expr_to_infer(ann, &signature_env))
                            })
                            .collect();
                        let receiver_kind =
                            receiver_kind.unwrap_or(crate::data::ast::ReceiverKind::Value);
                        // `parameter_types` contains the fresh method variables,
                        // which the solved definition substitution resolves to the
                        // actual body argument type before handoff. The enclosing
                        // signature facts then supply that argument's declared
                        // bounds to the ownership consumer.
                        if let (Some(parameter_types), Some(aspect)) = (
                            parameter_types,
                            ctx.registry()
                                .resolve_type_id(ctx.current_module_path(), aspect_name),
                        ) {
                            ctx.record_definition_method_fact(
                                span.clone(),
                                DefinitionMethodFact {
                                    contract: InferType::fun(
                                        std::iter::once(InferType::Var(*tv))
                                            .chain(parameter_types)
                                            .collect(),
                                        ret_ty.clone(),
                                    ),
                                    receiver: receiver_kind,
                                    origin:
                                        crate::data::abstract_body::AbstractMethodOrigin::Aspect(
                                            aspect,
                                        ),
                                    unsolved: None,
                                },
                            );
                        }
                        return Ok(ret_var);
                    }
                }
                let bounds_list = aspect_names
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" + ");
                // RFC-0173 D2: on a declared parameter this is "not granted by the
                // declared bounds"; on any other bounded variable (an opaque
                // `extends Aspect` return value) it stays an ordinary missing method.
                return Err(match ctx.declared_type_param_name(*tv) {
                    Some(param) => MetelError::type_error(
                        TypeErrorCode::T0035,
                        format!(
                            "method `{method}` is not granted by the declared bounds of type \
                             parameter `{param}` (bounds: {bounds_list})"
                        ),
                        span,
                    ),
                    None => MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!("no method `{method}` on type parameter (bounds: {bounds_list})"),
                        span,
                    ),
                });
            }

            if let InferType::Var(tv) = &peeled_recv_for_bounds
                && let Some(param) = ctx.declared_type_param_name(*tv)
            {
                // RFC-0173 D2: a declared parameter with no bounds grants no method.
                return Err(MetelError::type_error(
                    TypeErrorCode::T0035,
                    format!(
                        "method `{method}` is not granted by the declared bounds of type \
                         parameter `{param}` (it has none)"
                    ),
                    span,
                ));
            }

            // The `Clone` the compiler provides for a `Copy` closure (RFC-0206 section 2), which has no impl to
            // write it in. The clone has the receiver's type. A closure's copy-ness is settled when its
            // captures are known, so construction judges it. A tuple is a row and clones through the row impl.
            if method == "clone"
                && args.is_empty()
                && matches!(peeled_recv_for_bounds, InferType::Fun(..))
            {
                return Ok(peeled_recv_for_bounds);
            }

            // A function type is a known type with no method to call here: it implements no `Display`
            // or other aspect with methods besides the callable ones, which are not yet callable on it
            // directly (metel-core#2333). Saying "add a type annotation" here sends the user to a change
            // that does nothing (metel-core#1242).
            if matches!(peeled_recv_for_bounds, InferType::Fun(..)) {
                let reason = if crate::identity::symbols::callable_aspect_of_method(method)
                    .is_some()
                {
                    "a callable aspect's method cannot be called directly on a function value yet \
                     (metel-core#2333); call the value itself, as in `f(..)`"
                } else {
                    "a function type implements only the callable aspects and, when `Copy`, `Clone`, \
                     so it has no such method"
                };
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no method `{method}` on `{peeled_recv_for_bounds}`: {reason}"),
                    span,
                ));
            }

            Err(MetelError::type_error(
                TypeErrorCode::T0002,
                "cannot infer receiver type for method call; add a type annotation",
                span,
            ))
        }
        Expr::StructLiteral {
            path,
            fields,
            symbol_id,
            span,
        } => {
            if path.len() == 2 {
                infer_enum_variant_literal(
                    &path[0],
                    &path[1],
                    *symbol_id,
                    fields,
                    span,
                    ctx,
                    fun_generalizations,
                )
            } else if path.len() == 1
                && ctx.registry().has_variant_named(&path[0])
                && ctx.get_struct_fields(&path[0]).is_none()
            {
                // The field values are typed now, as a qualified variant's are, so a generic body's
                // retained facts cover them; the variant itself waits for its expected type.
                for (_, value) in fields {
                    infer_expr(value, ctx, fun_generalizations)?;
                }
                let var = ctx.fresh_var();
                if let InferType::Var(tv) = var {
                    ctx.record_variant_deferral(span.clone(), path[0].clone(), tv);
                }
                Ok(var)
            } else {
                let struct_name = path
                    .last()
                    .ok_or_else(|| MetelError::internal("empty path in struct literal"))?
                    .clone();
                // A block-local type in scope shadows the outer type the resolver identified
                // (metel-core#1615): the resolver knows only module-level names, so the id it
                // carries names the shadowed type.
                let symbol_id = ctx
                    .registry()
                    .scoped_local_type_id(&struct_name)
                    .or(*symbol_id);
                infer_struct_literal(
                    struct_name,
                    symbol_id,
                    fields,
                    span,
                    ctx,
                    fun_generalizations,
                )
            }
        }
        Expr::RecordProjection {
            path,
            path_span,
            fields,
            span,
        } => {
            let base_expr = record_projection_base_expr(path, path_span);
            let base_ty = infer_expr(&base_expr, ctx, fun_generalizations)?;
            let base_ty = ctx.solve()?.apply(&base_ty);
            // RFC-0137 slice 2: re-projecting a narrowed residual is fine, as long
            // as every named field is still in its current row.
            if let InferType::Residual {
                brand,
                fields: res_fields,
                ..
            } = &base_ty
            {
                for field in fields {
                    if !res_fields.iter().any(|(n, _)| n == field) {
                        let base = path.join(".");
                        return Err(residual_field_error(
                            ctx,
                            brand,
                            Some(base.as_str()),
                            field,
                            "projected",
                            span,
                        ));
                    }
                }
            }
            // A parameter typed by an anchored open residual (`h: Handle.{ .name, R }`) is a type
            // variable with a projection-tail constraint, not a `Residual`: projecting it is not
            // implemented, and "annotation required" would send the user to a change that does
            // nothing (metel-core#2237).
            if let InferType::Var(tv) = peel_all_references(&base_ty)
                && let Some((brand, _)) = ctx.projection_tail_constraint_for_type_var(tv)
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!(
                        "projecting a value typed by an open `{brand}.{{ … }}` residual is not \
                         implemented yet (metel-core#2237)"
                    ),
                    span,
                ));
            }
            let struct_name = named_type_name(&base_ty)
                .or_else(|| match &base_ty {
                    InferType::Residual { brand, .. } => Some(brand.clone()),
                    _ => None,
                })
                .ok_or_else(|| {
                    MetelError::type_error(
                        TypeErrorCode::T0002,
                        "record projection requires a nominal struct value",
                        span,
                    )
                })?;
            let type_args = match &base_ty {
                InferType::Named(_, args, ..) | InferType::Residual { args, .. } => args.clone(),
                InferType::Reference(inner) | InferType::MutReference(inner) => {
                    match inner.as_ref() {
                        InferType::Named(_, args, ..) | InferType::Residual { args, .. } => {
                            args.clone()
                        }
                        _ => vec![],
                    }
                }
                _ => vec![],
            };
            // metel-core#1137: carry the base value's own identity through a
            // full-width projection instead of dropping it -- the base could be
            // of a type from any module, so this is more correct than (and must
            // not be re-derived from) `ctx.current_module_path()`.
            let struct_id = match &base_ty {
                InferType::Named(_, _, id) => id.get(),
                InferType::Reference(inner) | InferType::MutReference(inner) => {
                    match inner.as_ref() {
                        InferType::Named(_, _, id) => id.get(),
                        _ => None,
                    }
                }
                _ => None,
            };
            // metel-core#1222: prefer the identity captured above over a
            // bare-name lookup, which conflates same-named structs declared
            // in different modules.
            let (declared_fields, resolved_type_params) = if let Some(id) = struct_id
                && let Some(fields) = ctx.registry().struct_fields_by_id(id)
            {
                (
                    fields.clone(),
                    ctx.registry().struct_type_params_by_id(id).cloned(),
                )
            } else {
                let fields = ctx
                    .get_struct_fields(&struct_name)
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("unknown type `{struct_name}`"),
                            span,
                        )
                    })?
                    .clone();
                (fields, ctx.get_struct_type_params(&struct_name).cloned())
            };
            let mut projected = Vec::with_capacity(fields.len());
            for field in fields {
                let field_entry = declared_fields
                    .iter()
                    .find(|entry| entry.name == *field)
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("no field `{field}` on `{struct_name}`"),
                            span,
                        )
                    })?;
                let raw_ty = field_entry.ty.clone();
                let ty = if let Some(type_params) = &resolved_type_params {
                    let mut remap = Substitution::new();
                    for (&tp, arg) in type_params.iter().zip(type_args.iter()) {
                        remap.bind(tp, arg.clone());
                    }
                    remap.apply(&raw_ty)
                } else {
                    raw_ty
                };
                // RFC-0032: projecting a private field out of its declaring module
                // would hand the caller a value of a type that names it.
                let (_, declaring_module, visibility, _) = super::resolve_struct_field_by_identity(
                    ctx,
                    struct_id,
                    &struct_name,
                    field,
                    span,
                )?;
                check_field_visibility(
                    field_entry,
                    &struct_name,
                    ctx.current_module_path(),
                    declaring_module.as_ref(),
                    visibility.as_ref(),
                    span,
                    "project",
                )?;
                projected.push((field.clone(), ty));
            }
            // RFC-0137 (metel-core#857): branded, not a bare Record -- and a full-width
            // projection normalizes back to the plain struct type (mirrors
            // `resolve_record_projection_type` in `conversions.rs`, which does the same
            // for the type-annotation form; both must agree, or a signature naming
            // `Self.{ fd }` and a call site producing it from `h.{ fd }` would disagree
            // over what type it actually is).
            if projected.len() == declared_fields.len() {
                return Ok(InferType::Named(
                    struct_name,
                    type_args,
                    crate::data::types::NominalId(struct_id),
                ));
            }
            projected.sort_by(|(a, _), (b, _)| a.cmp(b));
            Ok(InferType::Residual {
                brand: struct_name,
                args: type_args,
                fields: projected,
            })
        }
        Expr::Ascribe { expr, ann, span } => {
            let inner_ty = infer_expr(expr, ctx, fun_generalizations)?;
            let ascribed_ty = ann_to_infer(ann, ctx);
            Ok(constrain_at_declared_boundary(
                ctx,
                inner_ty,
                ascribed_ty,
                span.clone(),
            ))
        }

        Expr::Cast {
            expr,
            target_type,
            span,
        } => {
            let source_ty = infer_expr(expr, ctx, fun_generalizations)?;
            let target_ty = ann_to_infer(target_type, ctx);
            let solved = ctx.solve()?;
            let subst = ctx.default_literal_vars(&solved);
            let source_resolved = subst.apply(&source_ty);
            let target_resolved = subst.apply(&target_ty);
            // Identity casts always allowed.
            if source_resolved == target_resolved {
                return Ok(target_ty);
            }
            // Check via From aspect registry requires target must implement From<source>.
            let source_concrete = infer_to_type_for_from(&source_resolved);
            let target_name = infer_type_name(&target_resolved);
            let valid = match (source_concrete.as_ref(), target_name) {
                (Some(src_t), Some(tgt)) => ctx.has_from_impl(tgt, src_t),
                _ => false,
            };
            if !valid {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0007,
                    format!(
                        "cannot cast `{source_resolved}` to `{target_resolved}` — no `impl From<{source_resolved}> for {target_resolved}` found"
                    ),
                    span,
                ));
            }
            Ok(target_ty)
        }
        Expr::Loop { body, span } => {
            let break_var = ctx.fresh_var();
            let saved_break = ctx.push_break_type(break_var.clone());
            ctx.enter_loop();
            infer_block(body, ctx, fun_generalizations)?;
            ctx.exit_loop();
            ctx.pop_break_type(saved_break);
            ctx.record_definition_loop(span.clone(), &break_var);
            Ok(break_var)
        }
        Expr::Path(segments, _, span) => {
            if let Some(ty) = infer_aspect_function_path(segments, span, ctx)? {
                return Ok(ty);
            }
            // For 2-segment paths, first try TypeName::member (static methods, enum variants).
            if let [type_name, member_name] = segments.as_slice() {
                // RFC-0228: two impls of one aspect, for different arguments, both supply
                // `member`; a path through the type cannot say which (an inherent function of
                // that name would come first).
                // As a value, nothing says which; a call picks by its arguments
                // (`infer_path_call_by_arguments`).
                let competing = path_call_candidates(type_name, member_name, span, ctx);
                if !competing.is_empty() {
                    return Err(ambiguous_aspect_method(
                        type_name,
                        member_name,
                        &competing,
                        span,
                    ));
                }
                // `module::Type::member` written in full: the type is the one the module prefix
                // names, whether or not it is in scope here (metel-core#1683).
                if let Some(qualified) = ctx
                    .registry()
                    .qualified_path(ctx.current_module_path(), span)
                    .cloned()
                {
                    return infer_qualified_type_member(
                        &qualified,
                        type_name,
                        member_name,
                        span,
                        ctx,
                    );
                }
                if let Some(fun_ty) = ctx.get_method_type(type_name, member_name).cloned() {
                    if let Some(receiver) = ctx.get_method_receiver_kind(type_name, member_name) {
                        return Err(method_through_type_path(
                            type_name,
                            member_name,
                            receiver,
                            span,
                        ));
                    }
                    ctx.record_definition_static_path(span, type_name, member_name);
                    return Ok(fun_ty);
                }
                // Try builtin static constructors registered as joined-path poly schemes (e.g. "List::new").
                let joined = format!("{type_name}::{member_name}");
                if let Some(ty) = ctx.lookup(&joined) {
                    ctx.record_definition_static_path(span, type_name, member_name);
                    return Ok(ty);
                }
                // Static method on a generic struct/enum registered as a polymorphic
                // method scheme (e.g. native `List::new`). Resolving it here — from the
                // method scheme env rather than the prelude's joined-key schemes — lets
                // std::core reference its own static methods (e.g. `List::new()` inside
                // `List::map`) regardless of how the prelude is seeded.
                if let Some((scheme, _)) = ctx
                    .method_scheme_for(type_name, member_name)
                    .map(|(s, t)| (s.clone(), t.clone()))
                {
                    ctx.record_definition_static_path(span, type_name, member_name);
                    return Ok(ctx.instantiate(&scheme));
                }
                if let Some(info) = ctx.get_enum(type_name).cloned()
                    && let Some(variant) = info.variants.iter().find(|v| v.name == *member_name)
                {
                    if variant.fields.is_empty() {
                        if let Some(id) = variant.id {
                            ctx.record_definition_path(
                                span.clone(),
                                super::super::type_engine::DefinitionPathFact::UnitVariant(id),
                            );
                        }
                        let type_args: Vec<InferType> =
                            info.type_params.iter().map(|_| ctx.fresh_var()).collect();
                        // metel-core#1137: `type_name` is written right here in
                        // this module's own source (a 2-segment path segment),
                        // always resolvable from this module's own scope.
                        let type_id = ctx
                            .registry()
                            .resolve_type_id(ctx.current_module_path(), type_name);
                        return Ok(InferType::Named(
                            type_name.clone(),
                            type_args,
                            crate::data::types::NominalId(type_id),
                        ));
                    }
                    // metel-core#1108: a fieldful variant has no bare-value
                    // form -- Metel's grammar has no positional/tuple-variant
                    // syntax, only `Variant { field: Type, ... }`, so there is
                    // no "declared order" a constructor call could mean
                    // without inventing that as new language semantics (a
                    // design question of its own, not a bug fix). Point at
                    // the two forms that do exist instead of the generic
                    // "unresolved path".
                    let fields = variant
                        .fields
                        .iter()
                        .map(|f| format!("{} = ...", f.name))
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!(
                            "`{type_name}::{member_name}` is a fieldful variant and has no \
                                 bare-value form -- construct it with `{type_name}::{member_name} \
                                 {{ {fields} }}`, or destructure it in a `match`"
                        ),
                        span,
                    ));
                }
            }
            let path_str = segments.join("::");
            Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!("unresolved path `{path_str}`"),
                span,
            ))
        }
        Expr::Closure {
            captures,
            call_multiplicity,
            call_mutation,
            params,
            return_type,
            body,
            span,
            ..
        } => {
            // Closures legality-5: a binding appears once in a capture list, under any combination of forms.
            let mut listed: std::collections::HashSet<&str> = std::collections::HashSet::new();
            for capture in captures {
                let name = super::super::closure_uses::capture_name(capture);
                if !listed.insert(name) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0026,
                        format!("`{name}` appears more than once in the capture list"),
                        super::super::closure_uses::capture_span(capture),
                    ));
                }
            }
            check_explicit_closure_captures(captures, params, body, span, ctx)?;
            if captures.is_empty() {
                record_implicit_closure_captures(params, body, span, ctx);
            }
            let param_types: Vec<InferType> = params
                .iter()
                .map(|p| {
                    if let Some(ann) = &p.type_ann {
                        ann_to_infer(ann, ctx)
                    } else {
                        ctx.fresh_var()
                    }
                })
                .collect();
            for (p, pt) in params.iter().zip(param_types.iter()) {
                if p.type_ann.is_none() {
                    ctx.record_closure_param_type(p.span.clone(), pt.clone());
                }
            }
            // Not rewritten to `map_or_else` (clippy's own suggestion): both
            // closures would capture `ctx` mutably, and `map_or_else` requires
            // constructing both simultaneously as arguments, which the borrow
            // checker rejects (unlike this sequential match).
            let ret_ty = match &return_type {
                Some(ann) => ann_to_infer(ann, ctx),
                None => ctx.fresh_var(),
            };
            // RFC-0273: initializers are expressions of the enclosing scope, evaluated in the written order before
            // the closure exists, so they are inferred here, outside the closure's scope and before its entry flow.
            let mut init_types: HashMap<String, InferType> = HashMap::new();
            for capture in captures {
                if let crate::data::ast::CaptureSpec::Init { name, value, .. } = capture {
                    let ty = infer_expr(value, ctx, fun_generalizations)?;
                    // Closures dynamics-15: an initializer is consumed at its own position, so a partial move in it
                    // narrows the binding for the items after it, as a `let` would (metel-core#2406).
                    ctx.note_consumed_infer(value);
                    init_types.insert(name.clone(), ty);
                }
            }
            let entry_flow = ctx.flow_ref().clone();
            ctx.push_scope();
            for capture in captures {
                if let crate::data::ast::CaptureSpec::Init { name, .. } = capture {
                    if let Some(ty) = init_types.remove(name) {
                        ctx.bind_owned_capture(name, ty);
                    }
                    continue;
                }
                let (name, span, owned) = match capture {
                    crate::data::ast::CaptureSpec::Owned { name, span }
                    | crate::data::ast::CaptureSpec::Clone { name, span } => (name, span, true),
                    crate::data::ast::CaptureSpec::SharedRef { name, span }
                    | crate::data::ast::CaptureSpec::MutRef { name, span } => (name, span, false),
                    crate::data::ast::CaptureSpec::Init { .. } => continue,
                };
                // Legality-7: only a local binding is a capture item. A module-level function or value is
                // resolved by name and needs none, and a name that is nothing is undefined.
                if !ctx.is_bound_in_function_scope(name) {
                    let (code, message) = if ctx.lookup(name).is_some() {
                        (
                            TypeErrorCode::T0026,
                            format!(
                                "`{name}` is declared at module level, not a local binding: it needs no capture, so remove it from the capture list"
                            ),
                        )
                    } else {
                        (TypeErrorCode::T0003, format!("undefined variable `{name}`"))
                    };
                    return Err(MetelError::type_error(code, message, span));
                }
                if let Some(ty) = ctx.narrowed_infertype(name).or_else(|| ctx.lookup(name)) {
                    ctx.record_definition_capture_type(span.clone(), ty.clone());
                    if owned {
                        ctx.bind_owned_capture(name, ty);
                    } else {
                        // Construction performs the closure-specific write diagnostic.
                        ctx.bind_mono(name, ty, true);
                    }
                }
            }
            for (p, pt) in params.iter().zip(param_types.iter()) {
                ctx.bind_mono(&p.name, pt.clone(), p.mutable);
            }
            let saved_ret = ctx.push_return_type(ret_ty.clone());
            let saved_loop_depth = ctx.push_loop_depth_reset();
            ctx.enter_closure_writes(
                span.clone(),
                captures
                    .iter()
                    .map(|capture| super::super::closure_uses::capture_name(capture).to_string())
                    .collect(),
            );
            let body_ty = infer_block(body, ctx, fun_generalizations)?;
            ctx.exit_closure_writes();
            check_reference_captures_not_consumed(captures, span, ctx)?;
            // Calling a `var` function that the literal holds by value is `var` evidence (legality-30); through
            // a shared reference it is a write through it, and through `[&var f]` it is the capture's own.
            let mut calls_held_var = false;
            let mut var_reason: Option<String> = None;
            for name in ctx.closure_capture_call_mutates(span) {
                match captures
                    .iter()
                    .find(|capture| super::super::closure_uses::capture_name(capture) == name)
                {
                    Some(crate::data::ast::CaptureSpec::SharedRef { .. }) => {
                        ctx.note_capture_write_for(span, &name);
                    }
                    Some(crate::data::ast::CaptureSpec::MutRef { .. }) => {}
                    _ => {
                        calls_held_var = true;
                        var_reason.get_or_insert(name);
                    }
                }
            }
            if calls_held_var && *call_mutation != crate::data::types::CallMutation::Mutating {
                ctx.record_closure_inferred_var(span.clone());
            }
            if let Some(name) = var_reason.or_else(|| {
                captures.iter().find_map(|capture| match capture {
                    crate::data::ast::CaptureSpec::MutRef { name, .. } => Some(name.clone()),
                    _ => None,
                })
            }) && *call_mutation != crate::data::types::CallMutation::Mutating
            {
                ctx.record_closure_capability_reason(span.clone(), name, false);
            }
            if let Some(violation) =
                closure_capture_write_violation(captures, params, body, *call_mutation, span, ctx)
            {
                ctx.record_closure_write_violation(span.clone(), violation);
            }
            // A listed by-value capture consumed in the body (returned, bound, passed on) consumes
            // the environment when its type is not `Copy`; that needs `once` (legality-8).
            let mut call_multiplicity = *call_multiplicity;
            if call_multiplicity != crate::data::types::CallMultiplicity::Once {
                let mut consumed = Vec::new();
                let mut consume_bound: std::collections::BTreeSet<String> =
                    params.iter().map(|p| p.name.clone()).collect();
                super::super::closure_uses::collect_consumed_names(
                    body,
                    &mut consume_bound,
                    &mut consumed,
                );
                if let Some((name, ty)) = first_consumed_capture(captures, &consumed, span, ctx)? {
                    // Legality-8: a body that consumes a non-`Copy` capture makes the literal `once`
                    // without writing it. Where the type is not known yet the obligation waits, and a
                    // slot that asks for less is then reported as before.
                    let resolved = ctx.solve()?.apply(&ty);
                    let assumptions = ctx.current_aspect_assumptions();
                    if super::super::type_engine::free_vars(&resolved).is_empty()
                        && !super::super::capture_has_copy_grant(
                            ctx,
                            &resolved,
                            ctx.current_module_path(),
                            &assumptions,
                        )
                    {
                        call_multiplicity = crate::data::types::CallMultiplicity::Once;
                        ctx.record_closure_inferred_once(span.clone());
                        ctx.record_closure_capability_reason(span.clone(), name, true);
                    } else {
                        ctx.record_closure_once_obligation(span.clone(), name, ty);
                    }
                }
            }
            ctx.pop_loop_depth(saved_loop_depth);
            constrain_at_declared_boundary(ctx, body_ty, ret_ty.clone(), body.span.clone());
            ctx.pop_return_type(saved_ret);
            ctx.pop_scope();
            *ctx.flow_mut() = entry_flow;
            ctx.record_closure_return_type(span.clone(), ret_ty.clone());
            Ok(InferType::Fun(
                param_types,
                Box::new(ret_ty),
                call_multiplicity,
                crate::data::types::UseMultiplicity::Move,
                // `once var` is `once` (closures legality-29), and a `[&var x]` capture is `var` evidence
                // (legality-25).
                if call_multiplicity == crate::data::types::CallMultiplicity::Once {
                    crate::data::types::CallMutation::Reading
                } else if calls_held_var
                    || captures.iter().any(|capture| {
                        matches!(capture, crate::data::ast::CaptureSpec::MutRef { .. })
                    })
                {
                    crate::data::types::CallMutation::Mutating
                } else {
                    *call_mutation
                },
            ))
        }
        Expr::Match(m) => infer_match(m, ctx, fun_generalizations),
        Expr::PropagateError { expr, span } => {
            infer_propagate_error(expr, span, ctx, fun_generalizations)
        }
        // Issue #229: `return`/`break`/`continue` as expressions of type `!`.
        Expr::Return(r) => {
            let ret_ty = match &r.value {
                Some(e) => infer_expr(e, ctx, fun_generalizations)?,
                None => InferType::unit(),
            };
            if let Some(expected) = ctx.current_return_type().cloned() {
                constrain_at_declared_boundary(ctx, ret_ty, expected, r.span.clone());
            }
            Ok(InferType::never())
        }
        Expr::Break(b) => {
            if !ctx.is_in_loop() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0021,
                    "`break` used with no enclosing loop",
                    &b.span,
                ));
            }
            let break_ty = match &b.value {
                Some(e) => infer_expr(e, ctx, fun_generalizations)?,
                None => InferType::unit(),
            };
            if let Some(expected) = ctx.current_break_type().cloned() {
                ctx.record_definition_break_target();
                constrain_at_declared_boundary(ctx, break_ty, expected, b.span.clone());
            }
            Ok(InferType::never())
        }
        Expr::Continue(span) => {
            if !ctx.is_in_loop() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0021,
                    "`continue` used with no enclosing loop",
                    span,
                ));
            }
            Ok(InferType::never())
        }
    }
}

/// The diagnostic for naming a field of a narrowed residual that is no longer in its row.
///
/// A field the brand declares but the residual lacks was moved out earlier, so using it is a
/// use of a moved value (`T0019`, metel-core#1455). The narrowing is a type-level fact, so this
/// is reported with or without `--move-check`. A name the brand never declared stays an
/// ordinary unknown-field error.
fn residual_field_error(
    ctx: &InferContext,
    brand: &str,
    base: Option<&str>,
    field: &str,
    action: &str,
    span: &crate::data::ast::Span,
) -> MetelError {
    let declared = ctx
        .get_struct_fields(brand)
        .is_some_and(|fields| fields.iter().any(|entry| entry.name == field));
    if !declared {
        return MetelError::type_error(
            TypeErrorCode::T0003,
            format!("no field `{field}` on `{brand}`"),
            span,
        );
    }
    let subject = base.map_or_else(
        || format!("field `{field}`"),
        |base| format!("`{base}.{field}`"),
    );
    MetelError::type_error(
        TypeErrorCode::T0019,
        format!(
            "use of moved value: {subject} was moved out of this `{brand}` and cannot be {action}"
        ),
        span,
    )
}

/// What a spread's row proves about a label written beside the spread (RFC-0191 section 1).
enum SpreadLabel {
    /// The row proves the label absent: the field is added (RFC-0178).
    Absent,
    /// The row proves the label present, with this type when it is known: the field is replaced.
    Present(Option<InferType>),
}

/// Judge `label` against the spread's row: absent is an addition, present a replacement, and a row
/// that proves neither is rejected, naming the missing fact.
fn classify_spread_label(
    ctx: &mut InferContext,
    row: &InferType,
    label: &str,
    span: &crate::data::ast::Span,
) -> Result<SpreadLabel, MetelError> {
    let row = ctx.solve()?.apply(row);
    let (present, absent) = match &row {
        InferType::Record(fields) => (
            fields.iter().any(|(name, _)| name == label),
            !fields.iter().any(|(name, _)| name == label),
        ),
        InferType::RowExtend { fields, tail } => {
            let fixed_present = fields.iter().any(|(name, _)| name == label);
            let (tail_present, tail_absent) = known_row_label_facts(ctx, tail, label);
            (
                fixed_present || tail_present,
                !fixed_present && !tail_present && tail_absent,
            )
        }
        InferType::Var(_) | InferType::RowView(_) => known_row_label_facts(ctx, &row, label),
        _ => (false, false),
    };
    if present {
        return Ok(SpreadLabel::Present(known_row_label_type(ctx, &row, label)));
    }
    if !absent {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!(
                "cannot prove field `{label}` absent from the spread row; \
                 bound the row parameter with `!{{ {label} }}` (or with `{{ {label}, .. }}` to replace it)"
            ),
            span,
        ));
    }
    Ok(SpreadLabel::Absent)
}

/// The type a row proves for `label`: a concrete record's, a decomposition's, or the one a row bound
/// writes, read in the function's own generic scope (so a bound `.price: T` is `T`, not a named type).
fn known_row_label_type(ctx: &InferContext, row: &InferType, label: &str) -> Option<InferType> {
    match row {
        InferType::RowView(source) => known_row_label_type(ctx, source, label),
        InferType::Record(fields) => fields
            .iter()
            .find(|(name, _)| name == label)
            .map(|(_, ty)| ty.clone()),
        InferType::RowExtend { fields, tail } => fields
            .iter()
            .find(|(name, _)| name == label)
            .map(|(_, ty)| ty.clone())
            .or_else(|| known_row_label_type(ctx, tail, label)),
        InferType::Var(tv) => {
            let decomposed = ctx
                .row_decomposition_for_type_var(*tv)
                .and_then(|(fields, _)| {
                    fields
                        .iter()
                        .find(|(name, _)| name == label)
                        .map(|(_, ty)| ty.clone())
                });
            decomposed.or_else(|| {
                let bounds = ctx.bounds_for_type_var(*tv)?;
                bounds.iter().find_map(|bound| match bound {
                    GenericBound::Row(row) => row
                        .fields
                        .iter()
                        .find(|field| field.label == label)
                        .and_then(|field| field.ty.as_ref())
                        .map(|ty| {
                            super::super::conversions::type_expr_to_infer_with_generics(
                                ty,
                                ctx.type_params(),
                            )
                        }),
                    _ => None,
                })
            })
        }
        _ => None,
    }
}

/// The row without the labels a literal replaces.
fn row_without(row: &InferType, labels: &[String]) -> InferType {
    match row {
        InferType::Record(fields) => InferType::Record(
            fields
                .iter()
                .filter(|(name, _)| !labels.contains(name))
                .cloned()
                .collect(),
        ),
        InferType::RowExtend { fields, tail } => InferType::RowExtend {
            fields: fields
                .iter()
                .filter(|(name, _)| !labels.contains(name))
                .cloned()
                .collect(),
            tail: tail.clone(),
        },
        other => other.clone(),
    }
}

fn known_row_label_facts(ctx: &InferContext, row: &InferType, label: &str) -> (bool, bool) {
    match row {
        InferType::RowView(source) => known_row_label_facts(ctx, source, label),
        InferType::Record(fields) => {
            let present = fields.iter().any(|(name, _)| name == label);
            (present, !present)
        }
        InferType::RowExtend { fields, tail } => {
            let fixed_present = fields.iter().any(|(name, _)| name == label);
            let (tail_present, tail_absent) = known_row_label_facts(ctx, tail, label);
            (
                fixed_present || tail_present,
                !fixed_present && !tail_present && tail_absent,
            )
        }
        InferType::Var(tv) => {
            let bound_present = ctx.bounds_for_type_var(*tv).is_some_and(|bounds| {
                bounds.iter().any(|bound| {
                    matches!(bound,
                    GenericBound::Row(row) if row.fields.iter().any(|field| field.label == label))
                })
            });
            let decomposed_present = ctx
                .row_decomposition_for_type_var(*tv)
                .is_some_and(|(fields, _)| fields.iter().any(|(name, _)| name == label));
            let decomposed_absent = ctx
                .row_decomposition_for_type_var(*tv)
                .and_then(|(_, tail)| tail)
                .is_some_and(|tail| known_row_label_facts(ctx, &InferType::Var(tail), label).1);
            let present = bound_present || decomposed_present;
            (
                present,
                !present && (decomposed_absent || ctx.row_excludes_field(*tv, label)),
            )
        }
        _ => (false, false),
    }
}

pub(super) fn infer_row_is_copy(ctx: &InferContext, row: &InferType) -> bool {
    let assumptions = ctx.current_aspect_assumptions();
    match row {
        InferType::RowView(source) => infer_row_is_copy(ctx, source),
        InferType::Record(fields) => fields.iter().all(|(_, ty)| {
            ctx.registry()
                .infer_type_is_copy(ctx.current_module_path(), ty, &assumptions)
        }),
        InferType::RowExtend { fields, tail } => {
            fields.iter().all(|(_, ty)| {
                ctx.registry()
                    .infer_type_is_copy(ctx.current_module_path(), ty, &assumptions)
            }) && infer_row_is_copy(ctx, tail)
        }
        InferType::Var(tv) => {
            let all_fields_copy = ctx.bounds_for_type_var(*tv).is_some_and(|bounds| {
                bounds.iter().any(|bound| {
                    matches!(bound, GenericBound::AllFields { aspects, .. } if aspects.iter().any(|aspect| ctx.registry().is_copy_aspect(ctx.current_module_path(), aspect)))
                })
            });
            all_fields_copy
                || ctx
                    .row_decomposition_for_type_var(*tv)
                    .is_some_and(|(fields, tail)| {
                        fields.iter().all(|(_, ty)| {
                            ctx.registry().infer_type_is_copy(
                                ctx.current_module_path(),
                                ty,
                                &assumptions,
                            )
                        }) && tail.is_some_and(|tail| infer_row_is_copy(ctx, &InferType::Var(tail)))
                    })
        }
        _ => false,
    }
}

/// Type a method call whose receiver is a record, through the record-target impl
/// candidates (RFC-0121 §3). The receiver var of the chosen candidate's scheme is
/// pinned to the receiver's own type; the arguments are constrained against the
/// remaining parameters and the call has the declared return type.
fn infer_record_method_call(
    receiver: &Expr,
    recv_ty: &InferType,
    peeled_recv: &InferType,
    method: &str,
    arg_tys: &[InferType],
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    let candidates = ctx.registry().record_method_scheme_variants_for(method);
    let Some(candidate) =
        ctx.registry()
            .record_method_variant_for(ctx.current_module_path(), method, peeled_recv)
    else {
        let diagnostic =
            row_candidate_failure_message(candidates, std::slice::from_ref(peeled_recv), ctx);
        return Err(MetelError::type_error(
            if diagnostic.is_some() {
                TypeErrorCode::T0012
            } else {
                TypeErrorCode::T0003
            },
            diagnostic.unwrap_or_else(|| {
                format!("no method `{method}` on this record type: no `extend` for it provides one")
            }),
            span,
        ));
    };
    let declaration = ctx
        .registry()
        .record_method_definition(method, candidate)
        .cloned();
    let (scheme, receiver_tvars, _) = candidate.clone();
    infer_record_method_call_with_scheme(
        &RecordMethodCall {
            receiver,
            recv_ty,
            peeled_recv,
            method,
            arg_tys,
            span,
        },
        ctx,
        &scheme,
        &receiver_tvars,
        declaration.as_ref(),
    )
}

/// Explain row-condition failures without collapsing distinct impl candidates
/// into one synthetic conjunction. Each displayed alternative corresponds to
/// one implementation candidate and retains all of its own row requirements.
fn row_candidate_failure_message(
    candidates: &[ArrayMethodSchemeVariant],
    receiver_args: &[InferType],
    ctx: &InferContext,
) -> Option<String> {
    let (_, negative_bounds) = ctx.resolved_method_bounds();
    let mut alternatives = Vec::new();
    let mut saw_rejected = false;
    let mut every_candidate_rejected = true;
    for (candidate_index, (scheme, receiver_tvars, _)) in candidates.iter().enumerate() {
        let mut requirements = Vec::new();
        let mut failures = Vec::new();
        for (&receiver_tv, receiver) in receiver_tvars.iter().zip(receiver_args) {
            let receiver = match receiver {
                InferType::RowView(source) => source.as_ref(),
                other => other,
            };
            let Some(index) = scheme
                .quantified_vars
                .iter()
                .position(|tv| *tv == receiver_tv)
            else {
                continue;
            };
            for (forbidden, bounds) in [
                (false, scheme.bounds.get(index)),
                (true, scheme.neg_bounds.get(index)),
            ] {
                for row in bounds
                    .into_iter()
                    .flatten()
                    .filter_map(|bound| match bound {
                        GenericBound::Row(row) => Some(row),
                        _ => None,
                    })
                {
                    let requirement = if forbidden {
                        format!("!{}", GenericBound::Row(row.clone()))
                    } else {
                        GenericBound::Row(row.clone()).to_string()
                    };
                    requirements.push(requirement);
                    let candidate_failures = if let InferType::Var(tv) = receiver {
                        let available = if forbidden {
                            negative_bounds.get(tv).cloned().unwrap_or_default()
                        } else {
                            ctx.bounds_for_type_var(*tv).unwrap_or_default()
                        };
                        if forbidden {
                            negative_row_bound_failures(&available, row)
                        } else {
                            row_bound_failures(&available, row)
                        }
                    } else {
                        match ctx.registry().row_condition_check(
                            ctx.current_module_path(),
                            receiver,
                            row,
                            forbidden,
                        ) {
                            RowConditionCheck::Rejected(failures) => failures,
                            RowConditionCheck::Satisfied | RowConditionCheck::Unknown => Vec::new(),
                        }
                    };
                    if !candidate_failures.is_empty() {
                        saw_rejected = true;
                        failures.extend(candidate_failures);
                    }
                }
            }
        }
        if requirements.is_empty() {
            continue;
        }
        if failures.is_empty() {
            every_candidate_rejected = false;
        }
        let requirement_text = requirements.join(" and ");
        let failure_text = if failures.is_empty() {
            "row requirements are established".to_string()
        } else {
            failures.sort_by_key(ToString::to_string);
            failures.dedup();
            failures
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; ")
        };
        alternatives.push(format!(
            "candidate {} requires {requirement_text}: {failure_text}",
            candidate_index + 1
        ));
    }
    if !saw_rejected || !every_candidate_rejected || alternatives.is_empty() {
        return None;
    }
    let receiver_description = receiver_args.first().map_or_else(
        || "the receiver".to_string(),
        |receiver| format!("receiver `{receiver}`"),
    );
    Some(format!(
        "no row-conditional implementation matches {receiver_description}; {}",
        alternatives.join("; ")
    ))
}

struct RecordMethodCall<'a> {
    receiver: &'a Expr,
    recv_ty: &'a InferType,
    peeled_recv: &'a InferType,
    method: &'a str,
    arg_tys: &'a [InferType],
    span: &'a crate::data::ast::Span,
}

fn infer_record_method_call_with_scheme(
    call: &RecordMethodCall<'_>,
    ctx: &mut InferContext,
    scheme: &TypeScheme,
    receiver_tvars: &[TypeVar],
    declaration: Option<&crate::data::ast::Span>,
) -> Result<InferType, MetelError> {
    let RecordMethodCall {
        receiver,
        recv_ty,
        peeled_recv,
        method,
        arg_tys,
        span,
    } = *call;
    let (instance, renaming) = ctx.instantiate_with_renaming(scheme);
    let mut pin = Substitution::new();
    for &tv in receiver_tvars {
        if let Some(&fresh) = renaming.get(&tv) {
            pin.bind(fresh, peeled_recv.clone());
        }
    }
    let method_ty = pin.apply(&instance);
    let selected_receiver = declaration
        .and_then(|declaration| ctx.registry().definition_receiver(declaration))
        .cloned();
    if matches!(
        selected_receiver,
        Some(crate::data::ast::ReceiverKind::RefMut)
    ) && !chain_provides_mut_access(recv_ty)
    {
        if is_shared_reference_chain(recv_ty) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0006,
                format!("cannot call `&var self` method `{method}` through a shared reference"),
                span,
            ));
        }
        if let Expr::Ident(name, recv_span) = receiver {
            let _ = ctx.lookup_for_receiver_write(name, recv_span)?;
        }
    }
    let InferType::Fun(params, ret, ..) = &method_ty else {
        return Err(MetelError::internal("record method type is not a function"));
    };
    if params.len().saturating_sub(1) != arg_tys.len() {
        return Err(MetelError::type_error(
            TypeErrorCode::T0004,
            format!(
                "expected {} argument(s), got {}",
                params.len().saturating_sub(1),
                arg_tys.len()
            ),
            span,
        ));
    }
    for (arg_ty, param) in arg_tys.iter().zip(params.iter().skip(1)) {
        ctx.add_expected_constraint(arg_ty.clone(), param.clone(), span.clone());
    }
    if let (Some(receiver), Some(aspect)) = (
        selected_receiver,
        declaration.and_then(|declaration| ctx.registry().definition_aspect(declaration)),
    ) {
        ctx.record_definition_method_fact(
            span.clone(),
            DefinitionMethodFact {
                contract: method_ty.clone(),
                receiver,
                origin: crate::data::abstract_body::AbstractMethodOrigin::Aspect(aspect),
                unsolved: None,
            },
        );
    }
    Ok(*ret.clone())
}

/// `module::Type::member` used as a value, where the path normalizer has already identified the
/// type its module prefix names (metel-core#1683). Looks the member up by that type's identity.
/// Whether a call constructs a struct or a variant (RFC-0100 sections 2, 5 and 7), and as what
/// brace literal, decided from what inference can look up. The construction pass decides the same
/// way from its own context (`construction::calls::construction_of`).
fn inferred_construction(
    callee: &Expr,
    ctx: &InferContext,
) -> Option<super::super::construction_call::Construction> {
    use super::super::construction_call::{CalleeShape, Construction, Fields, callee_shape};
    let names = |fields: &Vec<crate::pipeline::type_checking::type_engine::FieldEntry>| {
        fields.iter().map(|f| f.name.clone()).collect::<Vec<_>>()
    };
    let registry = ctx.registry();
    let module = ctx.current_module_path();
    match callee_shape(callee)? {
        CalleeShape::Name { name, symbol_id } => {
            let declared = match symbol_id {
                Some(id) => registry.raw_struct_env().get(&id).map(names),
                None => ctx.get_struct_fields(name).map(names),
            };
            if let Some(declared) = declared {
                return Some(Construction {
                    path: vec![name.to_string()],
                    symbol_id,
                    fields: Fields::Declared(declared),
                });
            }
            // An unqualified variant, resolved against the expected type (RFC-0111) -- unless a
            // lexical binding of the name takes precedence (RFC-0100 section 7).
            (symbol_id.is_none() && !ctx.binds_value(name) && registry.has_variant_named(name))
                .then(|| Construction {
                    path: vec![name.to_string()],
                    symbol_id: None,
                    fields: Fields::Unqualified,
                })
        }
        CalleeShape::Member {
            type_name,
            member,
            path_span,
        } => {
            // RFC-0282: `T::f` through a type parameter calls a function; it constructs nothing.
            if ctx.type_params().contains_key(type_name) {
                return None;
            }
            let qualified = registry
                .qualified_path(module, path_span)
                .map(|path| path.type_id);
            let static_member = qualified.map_or_else(
                || ctx.get_method_type(type_name, member).is_some(),
                |id| {
                    registry.method_type_by_id(id, member).is_some()
                        || registry.method_scheme_by_id(id, member).is_some()
                },
            ) || ctx.binds_value(&format!("{type_name}::{member}"));
            let info = match qualified {
                Some(id) => registry.enum_info_by_id(id),
                None => registry.enum_info(module, type_name),
            };
            let fields = match info {
                Some(info) => match info.variants.iter().find(|v| v.name == member) {
                    Some(variant) => Fields::Declared(names(&variant.fields)),
                    None if static_member => return None,
                    None => Fields::Unknown,
                },
                // Not an enum: a static member of some other type (`Point::origin`,
                // `List::new`). A path naming no type at all is left to the brace literal, which
                // reports the unknown enum exactly as the brace form would.
                None if static_member
                    || qualified.is_some()
                    || registry.resolve_type_id(module, type_name).is_some() =>
                {
                    return None;
                }
                None => Fields::Unknown,
            };
            Some(Construction {
                path: vec![type_name.to_string(), member.to_string()],
                symbol_id: qualified,
                fields,
            })
        }
        CalleeShape::UnitVariant {
            enum_name,
            variant,
            symbol_id,
        } => {
            let declared = symbol_id
                .and_then(|id| registry.enum_info_by_id(id))
                .and_then(|info| info.variants.iter().find(|v| v.name == variant))
                .map(|found| names(&found.fields));
            Some(Construction {
                path: vec![enum_name.to_string(), variant.to_string()],
                symbol_id,
                fields: declared.map_or(Fields::Unknown, Fields::Declared),
            })
        }
    }
}

/// `Type::method` where `method` takes a receiver: a type path names only an associated function
/// (spec.functions.associated-functions.legality-1), so the method is called on a value
/// (metel-core#2356).
fn method_through_type_path(
    type_name: &str,
    member_name: &str,
    receiver: &crate::data::ast::ReceiverKind,
    span: &crate::data::ast::Span,
) -> MetelError {
    let borrow = match receiver {
        crate::data::ast::ReceiverKind::Value => "",
        crate::data::ast::ReceiverKind::Ref => "&",
        crate::data::ast::ReceiverKind::RefMut => "&var ",
    };
    MetelError::type_error(
        TypeErrorCode::T0003,
        format!(
            "`{type_name}::{member_name}` is a method: it takes `{borrow}self`, and a type path names \
             only an associated function; call it on a value, as in `value.{member_name}(..)`"
        ),
        span,
    )
}

fn infer_qualified_type_member(
    qualified: &crate::pipeline::name_resolution::name_resolver::QualifiedPath,
    type_name: &str,
    member_name: &str,
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    let owner = qualified.type_id;
    if let Some(receiver) = ctx
        .registry()
        .method_receiver_kind_by_id(owner, member_name)
    {
        return Err(method_through_type_path(
            type_name,
            member_name,
            receiver,
            span,
        ));
    }
    if let Some(fun_ty) = ctx
        .registry()
        .method_type_by_id(owner, member_name)
        .cloned()
    {
        ctx.record_definition_static_path_of(span, owner, member_name);
        return Ok(fun_ty);
    }
    if let Some(scheme) = ctx
        .registry()
        .method_scheme_by_id(owner, member_name)
        .map(|(scheme, _)| scheme.clone())
    {
        ctx.record_definition_static_path_of(span, owner, member_name);
        return Ok(ctx.instantiate(&scheme));
    }
    if let Some(info) = ctx.registry().enum_info_by_id(owner)
        && let Some(variant) = info.variants.iter().find(|v| v.name == member_name)
    {
        // A unit variant was rewritten to a variant literal before this point, so this is a
        // fieldful one, which has no bare-value form (metel-core#1108).
        let fields = variant
            .fields
            .iter()
            .map(|f| format!("{} = ...", f.name))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!(
                "`{type_name}::{member_name}` is a fieldful variant and has no bare-value form \
                 -- construct it with `{type_name}::{member_name} {{ {fields} }}`, or destructure \
                 it in a `match`"
            ),
            span,
        ));
    }
    Err(MetelError::type_error(
        TypeErrorCode::T0003,
        format!("undefined name `{}`", qualified.original.join("::")),
        span,
    ))
}

/// The first write to a capture that legality-25 rejects in the closure at `span`: a write to a
/// `[&x]` capture, or a write to a by-value capture (listed, or a free name that is an enclosing
/// local when there is no list) in a closure not written `var`. A `&var self` call counts as a
/// write (metel-core#1676). Construction reports the same violations; this finds them while the
/// definition is inferred, which is the only time a generic body is checked (metel-core#1684).
fn closure_capture_write_violation(
    captures: &[crate::data::ast::CaptureSpec],
    params: &[Param],
    body: &crate::data::ast::Block,
    call_mutation: crate::data::types::CallMutation,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Option<super::super::closure_uses::CaptureWriteViolation> {
    use super::super::closure_uses::{
        CaptureWriteViolation, capture_name, collect_closure_body_uses,
    };
    let mut bound = params
        .iter()
        .map(|parameter| parameter.name.clone())
        .collect();
    let mut reads = std::collections::BTreeSet::new();
    let mut writes = std::collections::BTreeSet::new();
    let mut spans = HashMap::new();
    collect_closure_body_uses(body, &mut bound, &mut reads, &mut writes, &mut spans);
    if let Some(method_writes) = ctx.closure_capture_writes().get(span) {
        writes.extend(method_writes.iter().cloned());
    }
    for capture in captures {
        if let crate::data::ast::CaptureSpec::SharedRef { name, .. } = capture
            && writes.contains(name)
        {
            return Some(CaptureWriteViolation {
                name: name.clone(),
                shared_ref: true,
            });
        }
    }
    if call_mutation == crate::data::types::CallMutation::Mutating {
        return None;
    }
    // A `[&var x]` capture is judged by construction, which words its own diagnostic.
    let listed: std::collections::BTreeSet<&str> = captures
        .iter()
        .filter(|capture| !matches!(capture, crate::data::ast::CaptureSpec::MutRef { .. }))
        .map(capture_name)
        .collect();
    writes
        .into_iter()
        .find(|name| {
            if captures.is_empty() {
                ctx.has_local_binding(name)
            } else {
                listed.contains(name.as_str())
            }
        })
        .map(|name| CaptureWriteViolation {
            name,
            shared_ref: false,
        })
}

/// The first by-value capture the closure's body takes something from, with the type of what it
/// takes: the capture itself, one of its fields, or a `once` function it calls.
fn first_consumed_capture(
    captures: &[crate::data::ast::CaptureSpec],
    consumed: &[super::super::closure_uses::ConsumedUse],
    closure: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<Option<(String, InferType)>, MetelError> {
    let owned = |name: &str| {
        captures.iter().any(|capture| {
            matches!(
                capture,
                crate::data::ast::CaptureSpec::Owned { name: n, .. }
                | crate::data::ast::CaptureSpec::Init { name: n, .. }
                | crate::data::ast::CaptureSpec::Clone { name: n, .. } if n == name
            )
        })
    };
    for used in consumed.iter().filter(|used| owned(&used.name)) {
        // A bare `&var` argument is a reborrow of what the capture refers to, which writes through it, so
        // it is `var` evidence (with the permission legality-25 asks for) and not a move of the capture.
        if let Some(slot) = &used.bare_argument
            && let Some(ty) = ctx.lookup(&used.name)
            && matches!(ctx.solve()?.apply(&ty), InferType::MutReference(_))
        {
            // An exclusive reference passed on is reborrowed whatever the parameter is. The reborrow reads
            // where the parameter takes `&`, and writes through the capture otherwise, which is also what
            // a call whose parameters are not known is read as.
            if !matches!(
                bare_argument_parameter(slot, ctx),
                Some(InferType::Reference(_))
            ) {
                ctx.note_capture_write_for(closure, &used.name);
            }
            continue;
        }
        if let Some(ty) = consumed_infer_type(used, ctx)? {
            return Ok(Some((used.name.clone(), ty)));
        }
    }
    if let Some(taken) = ctx
        .closure_capture_receivers(closure)
        .iter()
        .find(|(name, _)| owned(name))
    {
        return Ok(Some(taken.clone()));
    }
    let called: Vec<String> = ctx
        .closure_capture_call_consumes(closure)
        .cloned()
        .collect();
    Ok(called
        .into_iter()
        .filter(|name| owned(name))
        .find_map(|name| ctx.lookup(&name).map(|ty| (name, ty))))
}

/// The type of the parameter that a bare argument meets.
fn bare_argument_parameter(
    slot: &super::super::closure_uses::ArgumentSlot,
    ctx: &InferContext,
) -> Option<InferType> {
    let call = slot.call.as_ref()?;
    let (callee, index) = if slot.method {
        (
            ctx.definition_method_facts().get(call)?.contract.clone(),
            slot.index + 1,
        )
    } else {
        (ctx.definition_call_types().get(call).cloned()?, slot.index)
    };
    let InferType::Fun(params, ..) = callee else {
        return None;
    };
    // The parameter as the callee declares it, and not as the argument filled it in.
    params.get(index).cloned()
}

/// The type of what `used` takes, unless it is reached through a reference, which makes it not the
/// capture's to give away.
fn consumed_infer_type(
    used: &super::super::closure_uses::ConsumedUse,
    ctx: &mut InferContext,
) -> Result<Option<InferType>, MetelError> {
    let Some(mut ty) = ctx.lookup(&used.name) else {
        return Ok(None);
    };
    for (index, label) in used.fields.iter().enumerate() {
        let row = match ctx.solve()?.apply(&ty) {
            InferType::Named(brand, args, ..) | InferType::Residual { brand, args, .. } => {
                ctx.resolve_infer_struct_row(&brand, &args)
            }
            InferType::Record(fields) => Some(fields),
            _ => None,
        };
        match row.into_iter().flatten().find(|(name, _)| name == label) {
            Some((_, field)) => ty = field,
            None if used.shorthand && index + 1 == used.fields.len() => break,
            None => return Ok(None),
        }
    }
    if used.destructured
        && matches!(
            ctx.solve()?.apply(&ty),
            InferType::Reference(_) | InferType::MutReference(_)
        )
    {
        return Ok(None);
    }
    Ok(Some(ty))
}

/// A by-value method takes its receiver, so calling one on a capture, or a field of it, takes that
/// out of the closure's environment (legality-8).
fn note_captured_receiver_use(
    receiver: &Expr,
    call: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    let takes_receiver = ctx
        .definition_method_facts()
        .get(call)
        .is_some_and(|fact| matches!(fact.receiver, crate::data::ast::ReceiverKind::Value));
    if !takes_receiver {
        return Ok(());
    }
    let Some(taken) = ctx
        .definition_expression_types()
        .get(receiver.span())
        .cloned()
    else {
        return Ok(());
    };
    let mut place = receiver;
    loop {
        if let Some(ty) = ctx.definition_expression_types().get(place.span()).cloned()
            && matches!(
                ctx.solve()?.apply(&ty),
                InferType::Reference(_) | InferType::MutReference(_)
            )
        {
            return Ok(());
        }
        match place {
            Expr::Ident(name, _) => {
                ctx.record_capture_receiver(name, &taken);
                return Ok(());
            }
            Expr::FieldAccess { object, .. } => place = object,
            _ => return Ok(()),
        }
    }
}

/// A call that consumes a capture needs the capture by value, whatever the closure's qualifiers.
fn check_reference_captures_not_consumed(
    captures: &[crate::data::ast::CaptureSpec],
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    for name in ctx.closure_capture_call_consumes(span) {
        let by_reference = captures.iter().any(|capture| {
            matches!(
                capture,
                crate::data::ast::CaptureSpec::SharedRef { name: n, .. }
                | crate::data::ast::CaptureSpec::MutRef { name: n, .. } if n == name
            )
        });
        if by_reference {
            return Err(MetelError::type_error(
                TypeErrorCode::T0019,
                super::super::closure_uses::once_call_of_reference_capture_message(name),
                span,
            ));
        }
    }
    Ok(())
}

/// Calling a `once` function consumes it and calling a `var` function mutates it, so either call
/// is such a use of the capture that holds the function (legality-8, legality-25). A function
/// reached through a reference is not held by the capture, and is not counted here.
fn note_captured_callee_use(
    callee: &Expr,
    callee_ty: &InferType,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    let InferType::Fun(_, _, multiplicity, _, mutation) = callee_ty else {
        return Ok(());
    };
    let consumes = *multiplicity == crate::data::types::CallMultiplicity::Once;
    let mutates = *mutation == crate::data::types::CallMutation::Mutating;
    if !consumes && !mutates {
        return Ok(());
    }
    let mut place = callee;
    loop {
        let ty = match (
            ctx.definition_expression_types().get(place.span()).cloned(),
            place,
        ) {
            (Some(ty), _) => Some(ty),
            (None, Expr::Ident(name, _)) => ctx.lookup(name),
            (None, _) => None,
        };
        if let Some(ty) = ty
            && matches!(
                ctx.solve()?.apply(&ty),
                InferType::Reference(_) | InferType::MutReference(_)
            )
        {
            return Ok(());
        }
        match place {
            Expr::Ident(name, _) => {
                if consumes {
                    ctx.record_capture_call_consume(name);
                }
                if mutates {
                    ctx.record_capture_call_mutate(name);
                }
                return Ok(());
            }
            Expr::FieldAccess { object, .. } | Expr::Index { object, .. } => place = object,
            _ => return Ok(()),
        }
    }
}

/// Whether a callee written as a field, element or index chain (`c.go`, `t.0`, `a[i]`) is reached
/// through a shared `&` reference: any step of the chain, from the root binding to the object the
/// callee itself is a member of, has a shared reference type (metel-core#1703). A field that holds
/// a `&` in the middle of the chain is as shared as a root binding of reference type.
fn callee_chain_reaches_shared_reference(
    callee: &Expr,
    ctx: &mut InferContext,
) -> Result<bool, MetelError> {
    let mut object = match callee {
        Expr::FieldAccess { object, .. } | Expr::Index { object, .. } => object.as_ref(),
        _ => return Ok(false),
    };
    loop {
        let recorded = ctx
            .definition_expression_types()
            .get(object.span())
            .cloned();
        let ty = match (recorded, object) {
            (Some(ty), _) => Some(ty),
            (None, Expr::Ident(name, _)) => ctx.lookup(name),
            (None, _) => None,
        };
        if let Some(ty) = ty
            && matches!(ctx.solve()?.apply(&ty), InferType::Reference(_))
        {
            return Ok(true);
        }
        match object {
            Expr::FieldAccess { object: inner, .. } | Expr::Index { object: inner, .. } => {
                object = inner.as_ref();
            }
            _ => return Ok(false),
        }
    }
}

/// A closure literal passed as a call argument is checked against the parameter type, which may be
/// a function type that gives it `once` or `var` (legality-18). Note that type for each such
/// argument and queue the closure's checks, to be judged once the type is solved (metel-core#1684).
/// The order a call's argument constraints are added in: written order, except that the function values passed to
/// one bare type parameter come strongest capability first. A weaker function fits the stronger slot that the first
/// one makes, so the parameter takes the strongest demand among them, whichever is written first (closures
/// legality-18, metel-core#2508).
fn strongest_function_first(arg_tys: &[InferType], params: &[InferType]) -> Vec<usize> {
    use crate::data::types::{CallMultiplicity, CallMutation};
    let strength = |ty: &InferType| match ty {
        InferType::Fun(_, _, CallMultiplicity::Once, ..) => 2,
        InferType::Fun(_, _, _, _, CallMutation::Mutating) => 1,
        _ => 0,
    };
    let mut order: Vec<usize> = (0..arg_tys.len().min(params.len())).collect();
    order.sort_by_key(|&index| match &params[index] {
        InferType::Var(var) if matches!(arg_tys[index], InferType::Fun(..)) => {
            let first = (0..params.len())
                .find(|&other| params[other] == InferType::Var(*var))
                .unwrap_or(index);
            (first, 2 - strength(&arg_tys[index]), index)
        }
        _ => (index, 0, index),
    });
    order
}

fn note_closure_arguments(
    args: &[Expr],
    params: &[InferType],
    call: &crate::data::ast::Span,
    ctx: &mut InferContext,
) {
    for (arg, param) in args.iter().zip(params) {
        note_closure_argument(arg, param, ctx);
        if let Expr::Ident(_, site) | Expr::Closure { span: site, .. } = arg {
            ctx.record_call_ident_argument(call.clone(), site.clone());
        }
    }
}

fn note_closure_argument(arg: &Expr, param: &InferType, ctx: &mut InferContext) {
    if let Expr::Closure { span, .. } = arg {
        ctx.record_closure_expected_type(span.clone(), param.clone());
        ctx.defer_closure_checks(span);
    }
}

/// The positional argument list a keyword-argument call is equivalent to (RFC-0223).
fn keyword_call_positional(
    callee: &Expr,
    args: &[Expr],
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<super::super::keyword_binding::Positional, MetelError> {
    let names = ctx.callee_params_at(callee.span());
    let defaults = ctx.callee_defaults_at(callee.span());
    super::super::keyword_binding::positional_for_call(
        callee,
        args,
        span,
        names.as_deref(),
        defaults.as_deref(),
        ctx.method_params(),
    )
}

/// Whether a positional call leaves out parameters of a callee that declares defaults, without the
/// final `..` (RFC-0248). Such a call goes through binding, whose arity error then names the missing
/// parameters and suggests `..`; binding never succeeds for it, so the call is not bound twice.
fn omits_defaulted_parameters(callee: &Expr, args: &[Expr], ctx: &InferContext) -> bool {
    ctx.callee_defaults_at(callee.span())
        .is_some_and(|defaults| defaults.contains(&true) && args.len() < defaults.len())
}

// Keep RFC-0223 undefined-callee diagnostics independent of constructor syntax.
fn keyword_callee_is_defined(callee: &Expr, ctx: &mut InferContext) -> bool {
    match callee {
        Expr::Ident(name, _) => {
            ctx.callee_params_at(callee.span()).is_some()
                || ctx.lookup(name).is_some()
                || ctx.poly_scheme(name).is_some()
        }
        _ => true,
    }
}

/// The error for a method call that more than one impl of one aspect, for different type arguments, could
/// answer (metel-core#1987).
/// RFC-0082 section 3 with RFC-0228 section 1.4: a projection `X::Item` in a generic callee's signature
/// is, at a call whose arguments make `X` concrete, the `Item` of `X`'s impl of the aspect the bound
/// names (at its arguments). Unresolved here, it was free and took any type the call site wanted
/// (metel-core#2063).
/// RFC-0173 D6(2) for an associated-type equality a callee's bound states (`F: Step<Out = i64>`): a
/// generic body that passes its own parameter `G` there relies on `G::Out` being that type, so its
/// own bounds must say so, as for an aspect bound (metel-core#2375). Where the equality names a
/// type parameter of the callee (`Out = C`), the call solves that parameter to the caller's
/// projection instead. A concrete argument is left to construction's check at the call.
///
/// For a method, `pinned` binds the impl's (fresh) type parameters to the receiver's type
/// arguments, and the equalities an impl's `where` clause states are in the scheme.
fn constrain_call_assoc_equalities(
    callee_name: &str,
    scheme: &crate::pipeline::type_checking::type_engine::TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    pinned: Option<&Substitution>,
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    // A function of this module, still being inferred, has its equalities in the registry only.
    let mut equalities: Vec<(TypeVar, String, String, InferType)> = scheme
        .quantified_vars
        .iter()
        .zip(&scheme.assoc_eq_constraints)
        .flat_map(|(&base, list)| {
            list.iter()
                .map(move |(aspect, assoc, ty)| (base, aspect.clone(), assoc.clone(), ty.clone()))
        })
        .collect();
    if equalities.is_empty()
        && pinned.is_none()
        && let Some(registered) = ctx.registry().fun_assoc_eq_constraints_for(callee_name)
    {
        for (&base, list) in registered {
            for (aspect, assoc, ty) in list {
                equalities.push((base, aspect.clone(), assoc.clone(), ty.clone()));
            }
        }
    }
    if equalities.is_empty() {
        return Ok(());
    }
    let mut renamed = Substitution::new();
    for (from, to) in renaming {
        renamed.bind(*from, InferType::Var(*to));
    }
    if let Some(pinned) = pinned {
        renamed = renamed.compose(pinned);
    }
    let fresh: std::collections::HashSet<TypeVar> = renaming.values().copied().collect();
    for (base, aspect, assoc, expected) in equalities {
        if !renaming.contains_key(&base) {
            continue;
        }
        let solved = ctx.solve()?;
        let argument = match solved.apply(&renamed.apply(&InferType::Var(base))) {
            InferType::Var(argument) => argument,
            // A named argument fixes a callee parameter the equality names (`F: Step<Out = C>` with
            // `F` known to be `Show` gives `C` `Show`'s `Out`, metel-core#2376); a mismatch with a
            // written type is construction's check at the call.
            named @ InferType::Named(..) => {
                if let InferType::Var(parameter) = solved.apply(&renamed.apply(&expected))
                    && fresh.contains(&parameter)
                    && let Ok(base) =
                        crate::pipeline::type_checking::conversions::infer_type_to_type(
                            &named, span,
                        )
                    && let Some(actual) = ctx.registry().impl_assoc_type_of(
                        ctx.current_module_path(),
                        &base,
                        &aspect,
                        None,
                        &assoc,
                    )
                {
                    let actual =
                        crate::pipeline::type_checking::type_engine::type_to_infer(&actual);
                    ctx.add_expected_constraint(InferType::Var(parameter), actual, span.clone());
                }
                continue;
            }
            _ => continue,
        };
        let Some(name) = ctx
            .declared_type_param_name(argument)
            .map(ToOwned::to_owned)
        else {
            continue;
        };
        let expected = solved.apply(&renamed.apply(&expected));
        let names_callee_parameter =
            matches!(&expected, InferType::Var(var) if fresh.contains(var));
        let declared = ctx.declared_assoc_equality_base(argument, &aspect, &assoc);
        if declared.is_none() && !names_callee_parameter {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "type parameter `{name}` does not satisfy required bound \
                     `{aspect}<{assoc} = {expected}>` for generic call to `{callee_name}`: the \
                     bounds of `{name}` do not say what its `{assoc}` is"
                ),
                span,
            ));
        }
        let projection =
            ctx.fresh_assoc_projection_var(declared.unwrap_or(argument), &aspect, &assoc);
        ctx.add_expected_constraint(InferType::Var(projection), expected, span.clone());
    }
    Ok(())
}

fn constrain_call_projections(
    callee_name: &str,
    scheme: &crate::pipeline::type_checking::type_engine::TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    if scheme.assoc_projections.iter().all(Option::is_none) {
        return Ok(());
    }
    // A callee of this module, still being inferred, has its bounds' arguments in the registry only.
    let with_arguments;
    let scheme = match ctx.registry().fun_aspect_arguments_for(callee_name) {
        Some(arguments) if scheme.aspect_arguments.iter().all(Vec::is_empty) => {
            with_arguments = scheme.clone().with_aspect_arguments(arguments);
            &with_arguments
        }
        _ => scheme,
    };
    let solved = ctx.solve()?;
    let mut renamed = Substitution::new();
    for (from, to) in renaming {
        renamed.bind(*from, InferType::Var(*to));
    }
    let mut resolved = Vec::new();
    for (base_pos, aspect, assoc, placeholder) in scheme.assoc_projections.iter().flatten() {
        let base = scheme.quantified_vars[*base_pos];
        let fresh_base = renaming.get(&base).copied().unwrap_or(base);
        let base @ InferType::Named(..) = solved.apply(&InferType::Var(fresh_base)) else {
            continue;
        };
        let Ok(base) = crate::pipeline::type_checking::conversions::infer_type_to_type(
            &base,
            &crate::data::ast::Span::new(0, 0, ""),
        ) else {
            continue;
        };
        let Some(&fresh_placeholder) = renaming.get(placeholder) else {
            continue;
        };
        let arguments = crate::pipeline::type_checking::type_engine::projection_bound_arguments(
            scheme,
            *base_pos,
            aspect,
            |ty| solved.apply(&renamed.apply(ty)),
        );
        if let Some(ty) = ctx.registry().impl_assoc_type_of(
            ctx.current_module_path(),
            &base,
            aspect,
            arguments.as_deref(),
            assoc,
        ) {
            resolved.push((
                fresh_placeholder,
                crate::pipeline::type_checking::type_engine::type_to_infer(&ty),
            ));
        }
    }
    for (placeholder, ty) in resolved {
        ctx.add_expected_constraint(InferType::Var(placeholder), ty, span.clone());
    }
    Ok(())
}

/// The distinct implementations of one aspect, for different type arguments, that each supply the
/// function `X::member` names; empty when there are not two of them or an inherent `member` comes
/// first (RFC-0228).
fn path_call_candidates(
    type_name: &str,
    member: &str,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Vec<crate::pipeline::type_checking::type_engine::AspectMethodVariant> {
    let owner = ctx
        .registry()
        .qualified_path(ctx.current_module_path(), span)
        .map(|path| path.type_id)
        .or_else(|| {
            ctx.registry()
                .resolve_type_id(ctx.current_module_path(), type_name)
        });
    let Some(owner) = owner else {
        return Vec::new();
    };
    if ctx.registry().has_inherent_method(owner, member) {
        return Vec::new();
    }
    let mut distinct: Vec<crate::pipeline::type_checking::type_engine::AspectMethodVariant> =
        Vec::new();
    for variant in ctx.registry().competing_aspect_methods(owner, member) {
        if !distinct
            .iter()
            .any(|seen| seen.aspect == variant.aspect && seen.arguments == variant.arguments)
        {
            distinct.push(variant.clone());
        }
    }
    distinct
}

/// RFC-0228: `X::f(..)`, where `X` implements one aspect for several argument lists and each
/// supplies `f`, calls the implementation whose parameters the arguments fit. Several that fit (an
/// integer literal where two take integers) is `T0013`; none is `T0001`. `None` when the callee is
/// not such a path.
fn infer_path_call_by_arguments(
    callee: &Expr,
    args: &[Expr],
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<Option<InferType>, MetelError> {
    let Expr::Path(segments, _, path_span) = callee else {
        return Ok(None);
    };
    let [type_name, member] = segments.as_slice() else {
        return Ok(None);
    };
    let candidates = path_call_candidates(type_name, member, path_span, ctx);
    if candidates.is_empty() {
        return Ok(None);
    }
    let argument_types: Vec<InferType> = args
        .iter()
        .map(|arg| infer_expr(arg, ctx, fun_generalizations))
        .collect::<Result<_, _>>()?;
    let solved = ctx.solve()?;
    let resolved: Vec<InferType> = argument_types.iter().map(|ty| solved.apply(ty)).collect();
    let fitting: Vec<_> = candidates
        .iter()
        .filter(|candidate| {
            let crate::data::types::Type::Fun(params, ..) = &candidate.ty else {
                return false;
            };
            params.len() == resolved.len()
                && params
                    .iter()
                    .zip(&resolved)
                    .all(|(param, argument)| argument_fits(argument, param, &solved, ctx))
        })
        .cloned()
        .collect();
    match fitting.as_slice() {
        [chosen] => {
            let InferType::Fun(params, ret, ..) =
                crate::pipeline::type_checking::type_engine::type_to_infer(&chosen.ty)
            else {
                return Err(MetelError::internal(format!(
                    "`{type_name}::{member}` is not a function"
                )));
            };
            for (argument, param) in argument_types.into_iter().zip(params) {
                ctx.add_expected_constraint(argument, param, span.clone());
            }
            ctx.record_definition_static_path(path_span, type_name, member);
            Ok(Some(*ret))
        }
        [] => {
            let shown: Vec<String> = resolved.iter().map(ToString::to_string).collect();
            Err(MetelError::type_error(
                TypeErrorCode::T0001,
                format!(
                    "no implementation of `{member}` for `{type_name}` takes ({}); it has {}",
                    shown.join(", "),
                    implementations_listed(&candidates)
                ),
                span,
            ))
        }
        _ => Err(ambiguous_aspect_method(
            type_name, member, &fitting, path_span,
        )),
    }
}

/// Whether an argument of the (partly solved) type `argument` can be passed for `param`: an
/// unsolved literal fits a parameter of its own kind of number, any other unsolved type anything.
fn argument_fits(
    argument: &InferType,
    param: &crate::data::types::Type,
    solved: &crate::pipeline::type_checking::type_engine::Substitution,
    ctx: &InferContext,
) -> bool {
    if let InferType::Var(var) = argument {
        return match ctx.unsolved_literal_kind(solved, *var) {
            Some(true) => param.is_integer(),
            Some(false) => param.is_float(),
            None => true,
        };
    }
    crate::pipeline::type_checking::type_engine::unify(
        argument,
        &crate::pipeline::type_checking::type_engine::type_to_infer(param),
    )
    .is_ok()
}

fn implementations_listed(
    candidates: &[crate::pipeline::type_checking::type_engine::AspectMethodVariant],
) -> String {
    let mut impls: Vec<String> = Vec::new();
    for candidate in candidates {
        let arguments: Vec<String> = candidate
            .arguments
            .iter()
            .map(ToString::to_string)
            .collect();
        let shown = format!("`{}<{}>`", candidate.aspect, arguments.join(", "));
        if !impls.contains(&shown) {
            impls.push(shown);
        }
    }
    impls.join(" and ")
}

pub(crate) fn ambiguous_aspect_method(
    type_name: &str,
    method: &str,
    candidates: &[crate::pipeline::type_checking::type_engine::AspectMethodVariant],
    span: &crate::data::ast::Span,
) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0013,
        format!(
            "ambiguous method call: `{type_name}` implements {} and each provides `{method}`; call it through a bound that names the type arguments",
            implementations_listed(candidates)
        ),
        span,
    )
}

/// The type of the field `field` of a value of type `obj_ty` (the type of `object`): a record or residual, a row
/// extension, a row-bounded type parameter, or a nominal struct. `field` is a label, so it is an integer label's
/// digits for `r.0` on a record (RFC-0151).
fn infer_field_access(
    object: &Expr,
    obj_ty: &InferType,
    field: &String,
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    let obj_ty = obj_ty.clone();
    let obj_ty = ctx
        .registry()
        .resolve_row_views(ctx.current_module_path(), &obj_ty);
    let peeled = peel_all_references(&obj_ty);
    // RFC-0137 (metel-core#857): a Residual resolves field access exactly like
    // Record does -- directly from its own field list, no struct-registry lookup
    // needed (it already carries each projected field's resolved type).
    if let InferType::Record(fields) | InferType::Residual { fields, .. } = &peeled {
        // RFC-0032 / RFC-0109 §8: a residual keeps its brand, so the field's own
        // visibility on the struct still applies wherever the value came from.
        if let InferType::Residual { brand, .. } = &peeled
            && fields.iter().any(|(name, _)| name == field)
            && let Ok((entry, declaring_module, visibility, _)) =
                super::resolve_struct_field_by_identity(ctx, None, brand, field, span)
        {
            check_field_visibility(
                &entry,
                brand,
                ctx.current_module_path(),
                declaring_module.as_ref(),
                visibility.as_ref(),
                span,
                "access",
            )?;
        }
        return fields
            .iter()
            .find(|(name, _)| name == field)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| {
                if let InferType::Residual { brand, .. } = &peeled {
                    let base = match object {
                        Expr::Ident(name, _) => Some(name.as_str()),
                        _ => None,
                    };
                    return residual_field_error(ctx, brand, base, field, "used", span);
                }
                // RFC-0151: an integer label past the end of a tuple row is an index out of bounds.
                let tuple_row = matches!(&peeled, InferType::Record(fields) if crate::data::types::is_dense_tuple_row(fields));
                let message = if tuple_row && field.bytes().all(|byte| byte.is_ascii_digit()) {
                    format!("tuple index `{field}` is out of bounds for {peeled}")
                } else {
                    format!("no field `{field}` on {peeled}")
                };
                MetelError::type_error(TypeErrorCode::T0003, message, span)
            });
    }
    // RFC-0121 remainder (#1306, #1310): a row extension preserves its
    // explicitly declared fields while its tail supplies every other
    // field. Construction has already solved the tail for a concrete
    // value; in an abstract body, a row-bound tail is handled by the
    // ordinary variable path below.
    if let Some(result) = infer_row_extend_field(ctx, &peeled, field, span) {
        return result;
    }
    // Abstract, row-bounded generic type parameter (`<T: { x: f64, .. }>`):
    // resolve `field` against the row bound the same way MethodCall's slow path
    // (below) resolves a method against an aspect bound, instead of falling
    // through to the nominal-struct path, which can't name a struct for a bare
    // TypeVar and would otherwise mislead with "add a type annotation" — no
    // annotation fixes a missing row-bound field.
    let bound_receiver = match &peeled {
        InferType::RowView(source) => source.as_ref(),
        other => other,
    };
    if let InferType::Var(tv) = bound_receiver
        && let Some(result) = resolve_row_bound_field(ctx, *tv, field, span)
    {
        return result;
    }
    if let InferType::Var(tv) = bound_receiver
        && let Some(param) = ctx.declared_type_param_name(*tv)
    {
        // RFC-0173 D2: only a row bound grants a field of a declared parameter.
        return Err(MetelError::type_error(
            TypeErrorCode::T0035,
            format!(
                "field `{field}` is not granted by the declared bounds of type \
                 parameter `{param}`"
            ),
            span,
        ));
    }
    infer_struct_field_access(ctx, &obj_ty, &peeled, field, span)
}

/// The type of the field `field` of a nominal struct value of type `obj_ty` (`peeled` is it without references).
fn infer_struct_field_access(
    ctx: &mut InferContext,
    obj_ty: &InferType,
    peeled: &InferType,
    field: &str,
    span: &crate::data::ast::Span,
) -> Result<InferType, MetelError> {
    let struct_name = named_type_name(obj_ty).ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0002,
            "cannot infer struct type for field access; add a type annotation",
            span,
        )
    })?;
    let type_args = match obj_ty {
        InferType::Named(_, args, ..) => args.clone(),
        InferType::Reference(inner) | InferType::MutReference(inner) => match inner.as_ref() {
            InferType::Named(_, args, ..) => args.clone(),
            _ => vec![],
        },
        _ => vec![],
    };
    // metel-core#1222: the value's own type already carries the
    // declaration's identity (populated when its annotation was
    // resolved from the declaring module, e.g. a function's return
    // type) -- prefer it over a bare-name lookup, which conflates
    // same-named structs declared in different modules.
    let nominal_struct_id = match peeled {
        InferType::Named(_, _, id) => id.get(),
        _ => None,
    };
    let (field_entry, declaring_module, visibility, resolved_type_params) =
        super::resolve_struct_field_by_identity(ctx, nominal_struct_id, &struct_name, field, span)?;
    check_field_visibility(
        &field_entry,
        &struct_name,
        ctx.current_module_path(),
        declaring_module.as_ref(),
        visibility.as_ref(),
        span,
        "access",
    )?;
    let raw_ty = field_entry.ty.clone();
    ctx.record_definition_nominal_field(span.clone(), field_entry.id);
    // For generic structs, substitute declared type params with the resolved args.
    if let Some(type_params) = resolved_type_params {
        let mut remap = Substitution::new();
        for (&tp, arg) in type_params.iter().zip(type_args.iter()) {
            remap.bind(tp, arg.clone());
        }
        Ok(remap.apply(&raw_ty))
    } else {
        Ok(raw_ty)
    }
}

/// A field of a row extension (RFC-0121 remainder, #1306, #1310): its declared fields, then the tail's. `None` when
/// `peeled` is not a row extension.
fn infer_row_extend_field(
    ctx: &mut InferContext,
    peeled: &InferType,
    field: &str,
    span: &crate::data::ast::Span,
) -> Option<Result<InferType, MetelError>> {
    let InferType::RowExtend { fields, tail } = peeled else {
        return None;
    };
    if let Some((_, ty)) = fields.iter().find(|(name, _)| name == field) {
        return Some(Ok(ty.clone()));
    }
    Some(match tail.as_ref() {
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
                    format!("no field `{field}` on {peeled}"),
                    span,
                )
            }),
        InferType::Var(tv) if let Some(result) = resolve_row_bound_field(ctx, *tv, field, span) => {
            result
        }
        InferType::Var(tv) if let Some(param) = ctx.declared_type_param_name(*tv) => {
            Err(MetelError::type_error(
                TypeErrorCode::T0035,
                format!(
                    "field `{field}` is not granted by the declared bounds of type \
                     parameter `{param}`"
                ),
                span,
            ))
        }
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!("no field `{field}` on {peeled}"),
            span,
        )),
    })
}

/// The `T0003` message for a struct's name written where a value is expected. A struct is built by
/// call (RFC-0100 sections 2 and 7): a bare name constructs nothing, even for a zero-field struct,
/// whose bare-name construction (RFC-0106) is retired.
pub(crate) fn struct_name_as_value(name: &str, zero_field: bool) -> String {
    let call = if zero_field {
        format!("{name}()")
    } else {
        format!("{name}(..)")
    };
    format!("`{name}` names a struct, not a value; construct it by call, `{call}`")
}

fn ambiguous_erased_method(
    aspect: &str,
    method: &str,
    span: &crate::data::ast::Span,
) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0003,
        format!("no unambiguous method `{method}` on `dyn {aspect}`"),
        span,
    )
}

fn ambiguous_bound_arguments(aspect: &str, span: &crate::data::ast::Span) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0013,
        format!(
            "ambiguous method call: this type parameter's bounds prove `{aspect}` at more than one list of type arguments; the call names none to choose between them"
        ),
        span,
    )
}

/// RFC-0282: a path call through a type parameter, `T::f`, or a default body's `Self::f`, which the
/// alias pass made `[Self, "..as A", f]`. Both name a function without a receiver that an aspect
/// declares: one in `T`'s bounds, or `A` and the aspects it requires. The function is typed from
/// that declaration with `Self` standing for `T` or the implementing type. `None` for any other path.
fn infer_aspect_function_path(
    segments: &[String],
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<Option<InferType>, MetelError> {
    let Some(path) = aspect_path_head(segments, ctx) else {
        return Ok(None);
    };
    let (aspect, def) = declaring_aspect_function(&path, span, ctx)?;
    let ty = aspect_function_type(&path, &aspect, &def, span, ctx)?;
    // The path names a function value the declaring aspect owns; a generic body's abstract form
    // reads it as that static member.
    let module = ctx.current_module_path().to_vec();
    if let Some(aspect_id) = ctx.registry().resolve_type_id(&module, &aspect) {
        ctx.record_definition_static_path_of(span, aspect_id, &path.member);
    }
    Ok(Some(ty))
}

/// What an aspect-function path (`T::f`, `[Self, "..as A", f]`) is written through.
struct AspectPathHead {
    head: String,
    member: String,
    /// What `Self` stands for in the declaration: `T`, or the implementing type.
    self_ty: InferType,
    /// Where `f` is looked for, in order, without repeats.
    aspects: Vec<String>,
    /// `A` of a default body's `[Self, "..as A", f]`.
    qualifying: Option<String>,
    /// `T` of `T::f`.
    bound_var: Option<TypeVar>,
}

fn aspect_path_head(segments: &[String], ctx: &mut InferContext) -> Option<AspectPathHead> {
    let module = ctx.current_module_path().to_vec();
    let mut path =
        if let Some((head, aspect, member)) = crate::data::ast::split_aspect_qualified(segments) {
            let mut aspects = vec![aspect.to_string()];
            aspects.extend(ctx.registry().aspect_super_closure(&module, aspect));
            AspectPathHead {
                head: head.to_string(),
                member: member.to_string(),
                self_ty: implementing_self_type(&module, ctx),
                aspects,
                qualifying: Some(aspect.to_string()),
                bound_var: None,
            }
        } else if let [head, member] = segments
            && let Some(tv) = ctx.type_params().get(head.as_str()).copied()
        {
            let mut aspects = Vec::new();
            for bound in ctx.bounds_for_type_var(tv).unwrap_or_default() {
                if let Some(name) = bound.aspect_name() {
                    aspects.push(name.to_string());
                    aspects.extend(ctx.registry().aspect_super_closure(&module, name));
                }
            }
            AspectPathHead {
                head: head.clone(),
                member: member.clone(),
                self_ty: InferType::Var(tv),
                aspects,
                qualifying: None,
                bound_var: Some(tv),
            }
        } else {
            return None;
        };
    let mut seen = std::collections::HashSet::new();
    path.aspects.retain(|aspect| seen.insert(aspect.clone()));
    Some(path)
}

/// The type whose implementation a default body is checked for, as `Self` there: a generic type
/// stands for some instance of itself. Without one, the body's own `Self`, or a fresh variable.
fn implementing_self_type(module: &[String], ctx: &mut InferContext) -> InferType {
    let Some(target) = ctx.current_self_type().map(str::to_string) else {
        return match ctx.type_params().get("Self") {
            Some(tv) => InferType::Var(*tv),
            None => ctx.fresh_var(),
        };
    };
    if let Some(primitive) = super::primitive_type_from_name(&target) {
        return InferType::Concrete(primitive);
    }
    let id = ctx.registry().resolve_type_id(module, &target);
    let arity = id
        .and_then(|id| {
            ctx.registry()
                .struct_generic_names_by_id(id)
                .map(Vec::len)
                .or_else(|| {
                    ctx.registry()
                        .enum_info_by_id(id)
                        .map(|info| info.type_params.len())
                })
        })
        .unwrap_or(0);
    let arguments = (0..arity).map(|_| ctx.fresh_var()).collect();
    InferType::Named(target, arguments, crate::data::types::NominalId(id))
}

/// The one aspect among `path.aspects` that declares `path.member`, with that declaration: an error
/// when none does (`T0003`), when more than one does (`T0013`), or when it takes a receiver (`T0003`).
fn declaring_aspect_function(
    path: &AspectPathHead,
    span: &crate::data::ast::Span,
    ctx: &InferContext,
) -> Result<(String, crate::data::ast::AspectMethod), MetelError> {
    let module = ctx.current_module_path();
    let (head, member) = (&path.head, &path.member);
    let declaring: Vec<(String, crate::data::ast::AspectMethod)> = path
        .aspects
        .iter()
        .filter_map(|aspect| {
            let def = ctx
                .registry()
                .aspect_method_defs_in(module, aspect)?
                .iter()
                .find(|def| def.name == *member)?;
            Some((aspect.clone(), def.clone()))
        })
        .collect();
    let (aspect, def) = match declaring.as_slice() {
        [] => {
            let searched = match &path.qualifying {
                Some(aspect) => format!("neither `{aspect}` nor an aspect it requires"),
                None => format!("no aspect in the bounds of `{head}`"),
            };
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!(
                    "unresolved path `{head}::{member}`: {searched} declares a function `{member}`"
                ),
                span,
            ));
        }
        [(aspect, def)] => (aspect.clone(), def.clone()),
        [(first, _), (second, _), ..] => {
            return Err(MetelError::type_error(
                TypeErrorCode::T0013,
                format!(
                    "ambiguous call `{head}::{member}`: both `{first}` and `{second}` declare a function `{member}`"
                ),
                span,
            ));
        }
    };
    if let Some(receiver) = def.params.first().and_then(|param| param.receiver.as_ref()) {
        let receiver = match receiver {
            crate::data::ast::ReceiverKind::Ref => "&self",
            crate::data::ast::ReceiverKind::RefMut => "&var self",
            crate::data::ast::ReceiverKind::Value => "self",
        };
        return Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!(
                "`{head}::{member}` is a method of `{aspect}`: it takes `{receiver}`, and a path through `{head}` names only a function without a receiver; call it on a value, as in `value.{member}(..)`"
            ),
            span,
        ));
    }
    Ok((aspect, def))
}

/// `def`'s function type, with `Self` standing for `path.self_ty` and, for `T: A<..>`, the
/// aspect's parameters for the bound's arguments. Two bounds on `A` with different arguments make
/// the call ambiguous (`T0013`), as two aspects declaring `f` do.
fn aspect_function_type(
    path: &AspectPathHead,
    aspect: &str,
    def: &crate::data::ast::AspectMethod,
    span: &crate::data::ast::Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    let module = ctx.current_module_path().to_vec();
    let mut generics: std::collections::HashMap<String, TypeVar> = std::collections::HashMap::new();
    let self_var = ctx.fresh_type_var_raw();
    generics.insert("Self".to_string(), self_var);
    let aspect_generics = ctx
        .registry()
        .aspect_entry_in(&module, aspect)
        .map(|entry| entry.generics.clone())
        .unwrap_or_default();
    for name in aspect_generics
        .iter()
        .chain(def.generics.iter().map(|generic| &generic.name))
    {
        generics.insert(name.clone(), ctx.fresh_type_var_raw());
    }
    if let Some(tv) = path.bound_var
        && !aspect_generics.is_empty()
    {
        match ctx.aspect_type_arguments_for(tv, aspect).as_slice() {
            [] => {}
            [arguments] => {
                for (name, argument) in aspect_generics.iter().zip(arguments) {
                    if let Some(var) = generics.get(name) {
                        ctx.add_constraint(InferType::Var(*var), argument.clone(), span.clone());
                    }
                }
            }
            [first, second, ..] => {
                let spell = |arguments: &Vec<InferType>| {
                    let arguments: Vec<String> =
                        arguments.iter().map(ToString::to_string).collect();
                    format!("`{aspect}<{}>`", arguments.join(", "))
                };
                return Err(MetelError::type_error(
                    TypeErrorCode::T0013,
                    format!(
                        "ambiguous call `{}::{}`: the bounds {} and {} both declare it",
                        path.head,
                        path.member,
                        spell(first),
                        spell(second)
                    ),
                    span,
                ));
            }
        }
    }
    // A bare associated-type name in the declaration is `T::Name`, the projection through the bound,
    // which the bound's equality pins, as for a method call through it (metel-core#2063, #2535).
    if let Some(tv) = path.bound_var {
        let assoc_names: Vec<String> = ctx
            .aspect_assoc_type_decls(aspect)
            .into_iter()
            .flatten()
            .map(|decl| decl.name.clone())
            .collect();
        for assoc in assoc_names {
            let projection = ctx.fresh_assoc_projection_var(tv, aspect, &assoc);
            generics.entry(assoc).or_insert(projection);
        }
    }
    let mut params = Vec::with_capacity(def.params.len());
    for param in &def.params {
        params.push(match &param.type_ann {
            Some(ann) => super::type_expr_to_infer_with_ctx(ann, &generics, ctx),
            None => ctx.fresh_var(),
        });
    }
    let ret = match &def.return_type {
        Some(ann) => super::type_expr_to_infer_with_ctx(ann, &generics, ctx),
        None => InferType::unit(),
    };
    ctx.add_constraint(InferType::Var(self_var), path.self_ty.clone(), span.clone());
    Ok(InferType::fun(params, ret))
}
