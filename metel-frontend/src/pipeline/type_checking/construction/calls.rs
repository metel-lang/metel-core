use super::{
    AssocResolveCtx, ConstructCtx, Expr, GenericBound, GenericScope, HashMap, InferType,
    MetelError, MethodDispatch, RowConstraint, Span, Substitution, SymbolId, Type,
    TypeDefinitionRegistry, TypeErrorCode, TypeExpr, TypeScheme, TypeVar, TypeVarGenerator,
    TypedExpr, construct_expr, infer_type_to_type, maybe_dyn_coerce,
    reject_dynamic_array_where_sized_expected, type_engine, type_expr_to_infer_by_identity,
    type_to_infer, unify,
};
use crate::identity::{BindingSpans, TypeParamId};
use crate::pipeline::type_checking::type_engine::{
    AspectTypeArguments, InstanceSolution, InstanceSupply,
};

fn is_through_shared_reference(expr: &TypedExpr) -> bool {
    match expr {
        TypedExpr::FieldAccess { object, .. } | TypedExpr::Index { object, .. } => {
            matches!(object.ty(), Type::Reference(_)) || is_through_shared_reference(object)
        }
        _ => matches!(expr.ty(), Type::Reference(_)),
    }
}

/// A by-value method takes its receiver, so calling one on a non-`Copy` capture, or a field of it,
/// takes that out of the closure's environment (legality-8).
pub(super) fn note_captured_receiver(call: &TypedExpr, ctx: &mut ConstructCtx) {
    let TypedExpr::MethodCall {
        receiver, method, ..
    } = call
    else {
        return;
    };
    let takes_receiver = matches!(
        ctx.method_receiver_kind(receiver.ty(), method),
        Some(crate::data::ast::ReceiverKind::Value)
    );
    if !takes_receiver || ctx.registry.type_is_copy(ctx.current_module, receiver.ty()) {
        return;
    }
    let mut place = receiver.as_ref();
    loop {
        if matches!(place.ty(), Type::Reference(_) | Type::MutReference(_)) {
            return;
        }
        match place {
            TypedExpr::Ident(name, Some(binding), ..) => {
                ctx.note_taken_capture(*binding, name);
                return;
            }
            TypedExpr::FieldAccess { object, .. } => place = object,
            _ => return,
        }
    }
}

/// Calling a `once` function consumes it and calling a `var` function mutates it, so either call
/// is such a use of the capture that holds the function (legality-8, legality-25). A function
/// reached through a reference is not held by the capture.
fn note_called_capture(callee: &TypedExpr, once: bool, var: bool, ctx: &mut ConstructCtx) {
    if !once && !var {
        return;
    }
    let mut place = callee;
    loop {
        if matches!(place.ty(), Type::Reference(_) | Type::MutReference(_)) {
            return;
        }
        match place {
            TypedExpr::Ident(name, Some(binding), ..) => {
                ctx.note_called_capture(*binding, name, once, var);
                return;
            }
            TypedExpr::FieldAccess { object, .. } | TypedExpr::Index { object, .. } => {
                place = object;
            }
            _ => return,
        }
    }
}

/// Whether a call constructs a struct or a variant (RFC-0100 sections 2, 5 and 7), and as what
/// brace literal, decided from what this pass can look up -- the same decision inference makes
/// from its own context (`inference::expressions::inferred_construction`). This pass decides for
/// itself because a generic body is reconstructed at run time with no inference facts to read.
pub(super) fn construction_of(
    callee: &Expr,
    ctx: &ConstructCtx,
) -> Option<super::super::construction_call::Construction> {
    use super::super::construction_call::{CalleeShape, Construction, Fields, callee_shape};
    let entry_names = |fields: &Vec<type_engine::FieldEntry>| {
        fields.iter().map(|f| f.name.clone()).collect::<Vec<_>>()
    };
    match callee_shape(callee)? {
        CalleeShape::Name { name, symbol_id } => {
            let declared = match symbol_id {
                Some(id) => ctx.registry.raw_struct_env().get(&id).map(entry_names),
                None if ctx.has_struct_named(name) => Some(
                    ctx.get_struct_fields(name)
                        .map(|fields| fields.iter().map(|(n, _, _)| n.clone()).collect())
                        .or_else(|| {
                            ctx.written_type_id(name)
                                .and_then(|id| ctx.registry.raw_struct_env().get(&id))
                                .map(entry_names)
                        })
                        .unwrap_or_default(),
                ),
                None => None,
            };
            if let Some(declared) = declared {
                return Some(Construction {
                    path: vec![name.to_string()],
                    symbol_id,
                    fields: Fields::Declared(declared),
                });
            }
            // An unqualified variant, resolved against the expected type (RFC-0111) -- unless the
            // name resolved to a lexical binding, which takes precedence (RFC-0100 section 7).
            (symbol_id.is_none()
                && ctx.identity.binding_spans.get(callee.span()).is_none()
                && ctx.can_be_unqualified_variant(name))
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
            if ctx.generic_param_names.contains_key(type_name) {
                return None;
            }
            let qualified = ctx.qualified_type_id(path_span);
            let owner = qualified.or_else(|| ctx.written_type_id(type_name));
            let static_member = owner.is_some_and(|id| {
                ctx.registry.method_scheme_by_id(id, member).is_some()
                    || ctx.registry.method_type_by_id(id, member).is_some()
            }) || ctx
                .concrete_method_with_id(type_name, qualified, member)
                .is_some();
            let fields = match owner.and_then(|id| ctx.registry.enum_info_by_id(id)) {
                Some(info) => match info.variants.iter().find(|v| v.name == member) {
                    Some(variant) => Fields::Declared(entry_names(&variant.fields)),
                    None if static_member => return None,
                    None => Fields::Unknown,
                },
                // Not an enum: a static member of some other type. A path naming no type at all
                // is left to the brace literal, which reports the unknown enum.
                None if static_member || owner.is_some() => return None,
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
                .and_then(|id| ctx.registry.enum_info_by_id(id))
                .and_then(|info| info.variants.iter().find(|v| v.name == variant))
                .map(|found| entry_names(&found.fields));
            Some(Construction {
                path: vec![enum_name.to_string(), variant.to_string()],
                symbol_id,
                fields: declared.map_or(Fields::Unknown, Fields::Declared),
            })
        }
    }
}

/// A construction call (RFC-0100) typed as the brace literal it is equivalent to.
fn construct_construction(
    construction: &super::super::construction_call::Construction,
    callee: &Expr,
    type_args: &[TypeExpr],
    args: &[Expr],
    span: &Span,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let synthetic = construction.literal(callee, args, span)?;
    // `Pair::<i64>(1, 2)`: explicit type arguments have no brace-literal equivalent to carry them,
    // so they become the expected type -- what `let p: Pair<i64> := ..;` would give the literal.
    match construction.type_name() {
        Some(type_name) if !type_args.is_empty() => {
            let resolved_args: Vec<Type> = type_args
                .iter()
                .map(|te| explicit_type_argument(te, span, ctx))
                .collect::<Result<_, _>>()?;
            let nominal = crate::data::types::NominalId(
                construction
                    .symbol_id
                    .or_else(|| ctx.type_symbol_id(type_name)),
            );
            let turbofish_ty = Type::Named(type_name.to_string(), resolved_args, nominal);
            construct_expr(&synthetic, Some(&turbofish_ty), ctx)
        }
        _ => construct_expr(&synthetic, expected_ty, ctx),
    }
}

/// RFC-0161 (metel-core#2136): the method a call calls on a callee of type `ty`, when `ty`, or the type
/// it borrows, is not a function type but implements a callable aspect.
fn callable_method_of(ty: &Type, ctx: &ConstructCtx) -> Option<&'static str> {
    let inner = match ty {
        Type::Reference(inner) | Type::MutReference(inner) => inner.as_ref(),
        other => other,
    };
    ctx.registry
        .callable_method(ctx.current_module, &type_to_infer(inner))
}

/// See [`construct_call`]: the plain call to `X::f`, whose callee then names the implementation whose
/// parameter types are the arguments' and takes its function type.
fn construct_path_call_by_arguments(
    (callee, type_args, args, span, expected_ty): (
        &Expr,
        &[TypeExpr],
        &[Expr],
        &Span,
        Option<&Type>,
    ),
    owner: crate::identity::SymbolId,
    member: &str,
    ctx: &mut ConstructCtx,
    input_first: bool,
) -> Result<TypedExpr, MetelError> {
    let variants = ctx
        .registry
        .competing_aspect_methods(owner, member)
        .to_vec();
    let mut call =
        construct_call_plain(callee, type_args, args, span, expected_ty, ctx, input_first)?;
    let TypedExpr::Call {
        callee: typed_callee,
        args: typed_args,
        ty: call_ty,
        ..
    } = &mut call
    else {
        return Ok(call);
    };
    let argument_types: Vec<&Type> = typed_args.iter().map(TypedExpr::ty).collect();
    let chosen = variants.iter().find(|variant| {
        matches!(&variant.ty, Type::Fun(params, ..)
            if params.len() == argument_types.len()
                && params.iter().zip(&argument_types).all(|(param, argument)| param == *argument))
    });
    let Some(chosen) = chosen else {
        return Err(MetelError::internal(format!(
            "no implementation of `{member}` takes the arguments inference chose it for"
        )));
    };
    let aspect_id = ctx
        .registry
        .resolve_type_id(ctx.current_module, &chosen.aspect)
        .ok_or_else(|| MetelError::internal(format!("unknown aspect `{}`", chosen.aspect)))?;
    if let TypedExpr::Path { aspect, ty, .. } = typed_callee.as_mut() {
        *aspect = Some(crate::data::typed_ast::AspectSelection {
            aspect_id,
            arguments: chosen.arguments.iter().map(ToString::to_string).collect(),
        });
        *ty = chosen.ty.clone();
    }
    if let Type::Fun(_, ret, ..) = &chosen.ty {
        *call_ty = ret.as_ref().clone();
    }
    Ok(call)
}

/// Build a typed Call expression.
///
/// For polymorphic callees (Idents in `scheme_ids` whose type still contains free
/// vars), re-instantiate the scheme against the concrete argument types using
/// local unification. This is the Pass 2 counterpart of the inline
/// solve-and-generalize done in `infer_fun_decl`.
// arch-implements: ["arch.move-check.requirement-3"]
pub(super) fn construct_call(
    callee: &Expr,
    type_args: &[TypeExpr],
    args: &[Expr],
    span: &Span,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
    input_first: bool,
) -> Result<TypedExpr, MetelError> {
    // RFC-0100 (metel-core#2199/#2201): a call that constructs a struct or a variant is typed as
    // the brace literal it is equivalent to. The unified namespace (metel-core#2198) guarantees a
    // name is never both a type and a function, so no argument-shape heuristic participates.
    if let Some(construction) = construction_of(callee, ctx) {
        return construct_construction(
            &construction,
            callee,
            type_args,
            args,
            span,
            expected_ty,
            ctx,
        );
    }
    // RFC-0282: `T::f` or a default body's `Self::f` whose implementation is generic has a scheme,
    // not a signature: the call instantiates it as the written path to the implementing type
    // would, and the callee still names the aspect's implementation.
    if let Expr::Path(segments, segment_spans, path_span) = callee
        && let Some(function) =
            super::expressions::resolve_aspect_function(segments, path_span, ctx)?
        && function.declared.is_none()
    {
        let plain = Expr::Path(
            vec![function.owner_name, function.member],
            segment_spans.clone(),
            path_span.clone(),
        );
        let mut call =
            construct_call(&plain, type_args, args, span, expected_ty, ctx, input_first)?;
        if let TypedExpr::Call { callee, .. } = &mut call
            && let TypedExpr::Path { aspect, .. } = callee.as_mut()
        {
            *aspect = function.aspect;
        }
        return Ok(call);
    }
    // RFC-0228: `X::f(..)` through one of several impls of an aspect runs the one whose
    // parameters the arguments have, as inference chose it.
    if let Expr::Path(segments, _, path_span) = callee
        && let [type_name, member] = segments.as_slice()
        && let Some(owner) = ctx
            .qualified_type_id(path_span)
            .or_else(|| ctx.written_type_id(type_name))
        && !ctx.registry.has_inherent_method(owner, member)
        && !ctx
            .registry
            .competing_aspect_methods(owner, member)
            .is_empty()
        && !ctx.generic_param_names.contains_key(type_name)
    {
        return construct_path_call_by_arguments(
            (callee, type_args, args, span, expected_ty),
            owner,
            member,
            ctx,
            input_first,
        );
    }
    construct_call_plain(callee, type_args, args, span, expected_ty, ctx, input_first)
}

/// [`construct_call`] past its construction, `T::f` and by-arguments forms.
// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn construct_call_plain(
    callee: &Expr,
    type_args: &[TypeExpr],
    args: &[Expr],
    span: &Span,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
    input_first: bool,
) -> Result<TypedExpr, MetelError> {
    let order = crate::data::typed_ast::CallOrder::from_input_first(input_first);
    // RFC-0161 (metel-core#2136): a local whose type implements the callable aspects is called through
    // the strongest one it implements. Any other callee is checked once it is constructed, below.
    if let Expr::Ident(_, ident_span) = callee
        && let Some(ty) = ctx.lookup_at(ident_span)
        && let Some(method) = callable_method_of(ty, ctx)
    {
        let call = super::super::callable_call::as_method_call(callee, args, span, method);
        return construct_expr(&call, expected_ty, ctx);
    }
    // For monomorphic callee identifiers already in scope, extract param types as hints so
    // inherently ambiguous args (bare `[]`, `None`) can resolve without requiring ascription.
    // Generic (scheme-based) callees need arg types first for instantiation — no hints there.
    let param_hints: Vec<Option<Type>> = match callee {
        Expr::Ident(_, ident_span) => match ctx.lookup_at(ident_span) {
            Some(Type::Fun(params, ..)) if params.len() == args.len() => {
                params.iter().map(|p| Some(p.clone())).collect()
            }
            _ => vec![None; args.len()],
        },
        Expr::ResolvedPath { symbol_id, .. } => match ctx.lookup_resolved(*symbol_id) {
            Some(Type::Fun(params, ..)) if params.len() == args.len() => {
                params.iter().map(|p| Some(p.clone())).collect()
            }
            _ => vec![None; args.len()],
        },
        _ => vec![None; args.len()],
    };

    let typed_args: Vec<TypedExpr> = args
        .iter()
        .zip(param_hints.iter())
        .map(|(a, hint)| {
            let typed = construct_expr(a, hint.as_ref(), ctx)?;
            reject_dynamic_array_where_sized_expected(hint.as_ref(), &typed)?;
            Ok(typed)
        })
        .collect::<Result<_, _>>()?;
    let arg_types: Vec<&Type> = typed_args
        .iter()
        .map(crate::data::typed_ast::TypedExpr::ty)
        .collect();

    // Resolve explicit type args once, outside the match.
    let explicit_tys: Option<Vec<Type>> = if type_args.is_empty() {
        None
    } else {
        Some(
            type_args
                .iter()
                .map(|te| explicit_type_argument(te, span, ctx))
                .collect::<Result<_, _>>()?,
        )
    };

    // RFC-0282: the types this call passes for the callee's evidence parameters (metel-core#2482).
    let mut type_arguments: Vec<Type> = Vec::new();
    let (typed_callee, fun_ty) = match callee {
        Expr::Ident(name, ident_span) if ctx.lookup_at(ident_span).is_none() => {
            let scheme = ctx.scheme_at(ident_span).ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("undefined name `{name}`"),
                    ident_span,
                )
            })?;
            let (concrete, var_map) = match &explicit_tys {
                Some(tys) => instantiate_scheme_with_turbofish(
                    scheme,
                    tys,
                    span,
                    ctx.registry,
                    ctx.current_module,
                )?,
                None => {
                    match instantiate_scheme_for_call(
                        scheme,
                        &arg_types,
                        span,
                        &mut ctx.type_var_gen,
                        ctx.registry,
                        ctx.current_module,
                    ) {
                        Ok(result) => result,
                        Err(e) => {
                            // Arg-based instantiation failed (e.g. zero-arg generic call
                            // whose only free type variable appears in the return type).
                            // Try resolving it from the expected type via unification,
                            // same fallback as the qualified-path call branch below.
                            match expected_ty {
                                Some(expected) => instantiate_scheme_with_expected_ret(
                                    scheme,
                                    &arg_types,
                                    expected,
                                    span,
                                    &mut ctx.type_var_gen,
                                    ctx.registry,
                                    ctx.current_module,
                                )
                                .map_err(|_| e)?,
                                None => return Err(e),
                            }
                        }
                    }
                }
            };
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
            check_fun_call_assoc_eq(name, &var_map, span, ctx.registry, ctx.current_module)?;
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
            type_arguments = evidence_type_arguments(scheme, &var_map, span)?;
            check_fun_call_neg_bounds(name, &var_map, span, ctx.registry, ctx.current_module)?;
            check_scheme_neg_bounds(
                name,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            let typed = TypedExpr::Ident(
                name.clone(),
                ctx.binding_id_at(ident_span),
                concrete.clone(),
                ident_span.clone(),
            );
            (typed, concrete)
        }
        // Qualified static constructors like `List::new` / `List::from`: the scheme registered
        // under the type's identity and the member name.
        Expr::Path(segments, _, path_span)
            if ctx.type_member_scheme(segments, path_span).is_some() =>
        {
            let joined = segments.join("::");
            let (scheme, _) = ctx.type_member_scheme(segments, path_span).unwrap();
            let (concrete, var_map) = match &explicit_tys {
                Some(tys) => instantiate_scheme_with_turbofish(
                    scheme,
                    tys,
                    span,
                    ctx.registry,
                    ctx.current_module,
                )?,
                None => {
                    match instantiate_scheme_for_call(
                        scheme,
                        &arg_types,
                        span,
                        &mut ctx.type_var_gen,
                        ctx.registry,
                        ctx.current_module,
                    ) {
                        Ok(result) => result,
                        Err(e) => {
                            // Arg-based instantiation failed (e.g. zero-arg generic constructor).
                            // Try resolving the return type from the expected type via unification.
                            match expected_ty {
                                Some(expected) => instantiate_scheme_with_expected_ret(
                                    scheme,
                                    &arg_types,
                                    expected,
                                    span,
                                    &mut ctx.type_var_gen,
                                    ctx.registry,
                                    ctx.current_module,
                                )
                                .map_err(|_| e)?,
                                None => return Err(e),
                            }
                        }
                    }
                }
            };
            check_fun_call_bounds(
                &joined,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            check_scheme_bounds(
                &joined,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            check_fun_call_assoc_eq(&joined, &var_map, span, ctx.registry, ctx.current_module)?;
            check_fun_call_aspect_arguments(
                &joined,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
            )?;
            check_scheme_assoc_eq(
                &joined,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
            )?;
            check_scheme_aspect_arguments(
                &joined,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
            )?;
            type_arguments = evidence_type_arguments(scheme, &var_map, span)?;
            check_fun_call_neg_bounds(&joined, &var_map, span, ctx.registry, ctx.current_module)?;
            check_scheme_neg_bounds(
                &joined,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            // metel-core#1093: identity only for the clean 2-segment shape
            // (`Type::member`), matching `expressions.rs`'s own boundary —
            // `None` for anything module-qualified, never guessed.
            let type_id = match segments.as_slice() {
                [type_name, _] => ctx
                    .qualified_type_id(path_span)
                    .or_else(|| ctx.type_symbol_id(type_name)),
                _ => None,
            };
            let typed = TypedExpr::Path {
                segments: segments.clone(),
                type_id,
                variant_id: None,
                aspect: None,
                ty: concrete.clone(),
                span: path_span.clone(),
            };
            (typed, concrete)
        }
        Expr::ResolvedPath {
            resolved,
            symbol_id,
            original: _,
            span: rspan,
        } if ctx.lookup_resolved(*symbol_id).is_none()
            && ctx.resolved_scheme(*symbol_id).is_some() =>
        {
            let scheme = ctx.resolved_scheme(*symbol_id).unwrap();
            let (concrete, var_map) = match &explicit_tys {
                Some(tys) => instantiate_scheme_with_turbofish(
                    scheme,
                    tys,
                    span,
                    ctx.registry,
                    ctx.current_module,
                )?,
                None => instantiate_scheme_for_call(
                    scheme,
                    &arg_types,
                    span,
                    &mut ctx.type_var_gen,
                    ctx.registry,
                    ctx.current_module,
                )?,
            };
            check_fun_call_bounds(
                resolved,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            check_scheme_bounds(
                resolved,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            check_fun_call_assoc_eq(resolved, &var_map, span, ctx.registry, ctx.current_module)?;
            check_fun_call_aspect_arguments(
                resolved,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
            )?;
            check_scheme_assoc_eq(
                resolved,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
            )?;
            check_scheme_aspect_arguments(
                resolved,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
            )?;
            type_arguments = evidence_type_arguments(scheme, &var_map, span)?;
            check_fun_call_neg_bounds(resolved, &var_map, span, ctx.registry, ctx.current_module)?;
            check_scheme_neg_bounds(
                resolved,
                scheme,
                &var_map,
                span,
                ctx.registry,
                ctx.current_module,
                ctx.identity.binding_spans,
            )?;
            let typed = TypedExpr::Ident(
                resolved.clone(),
                symbol_id.map(crate::identity::BindingId::Global),
                concrete.clone(),
                rspan.clone(),
            );
            (typed, concrete)
        }
        _ => {
            let typed = construct_expr(callee, None, ctx)?;
            let ty = typed.ty().clone();
            if let Some(method) = callable_method_of(&ty, ctx) {
                let call = super::super::callable_call::as_method_call(callee, args, span, method);
                return construct_expr(&call, expected_ty, ctx);
            }
            (typed, ty)
        }
    };

    // Re-construct args with the now-known concrete param types as hints if
    // pre-construction defaulting diverged (e.g. unsuffixed integer literals in
    // turbofish calls: clamp::<i32>(5, 0, 10) would have built I64 args).
    let fun_ty_for_hints = match &fun_ty {
        Type::Reference(inner) | Type::MutReference(inner)
            if matches!(inner.as_ref(), Type::Fun(..)) =>
        {
            inner.as_ref()
        }
        other => other,
    };
    let typed_args = if let Type::Fun(params, ..) = fun_ty_for_hints {
        if params.len() == typed_args.len()
            && typed_args
                .iter()
                .zip(params.iter())
                .any(|(a, p)| a.ty() != p)
        {
            args.iter()
                .zip(params.iter())
                .map(|(a, p)| construct_expr(a, Some(p), ctx))
                .collect::<Result<_, _>>()?
        } else {
            typed_args
        }
    } else {
        typed_args
    };

    // RFC-0008 §6: coerce each argument to `dyn Aspect` where its param
    // declares one. Argument-passing doesn't go through
    // `maybe_singleton_coerce`/`maybe_dyn_coerce`'s usual let/return/tail call
    // sites at all — it's enforced by the plain `Type` equality check just
    // below instead, so this is the one place that needs its own explicit
    // coercion pass. A no-op for every param that isn't `Type::Dyn` (or
    // already matches).
    let typed_args = if let Type::Fun(params, ..) = fun_ty_for_hints {
        typed_args
            .into_iter()
            .zip(params.iter())
            .map(|(arg, p)| {
                let arg_span = arg.span().clone();
                maybe_dyn_coerce(p, arg, &arg_span, ctx)
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        typed_args
    };

    // RFC-0219: a `copy fun(T): U` parameter takes only a function value proved copyable. `unify` accepts the
    // other direction, so the first-order requirement is checked here, where the parameter and the argument are
    // known.
    if let Type::Fun(params, ..) = fun_ty_for_hints {
        for (arg, param) in typed_args.iter().zip(params.iter()) {
            // `unify` leaves the capability of a function alone while its result type was still a variable,
            // so a `var` or `once` function for a slot that asks for less is caught here, where both types
            // are known (closures legality-18 and legality-29).
            if !type_engine::function_capability_fits(
                &type_to_infer(param),
                &type_to_infer(arg.ty()),
            ) {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!(
                        "argument type mismatch: expected `{param}`, got `{}`; the argument needs more \
                         of the capability chain (reusable, `var`, `once`) than the parameter allows",
                        arg.ty()
                    ),
                    arg.span(),
                ));
            }
            if let (
                Type::Fun(.., crate::data::types::UseMultiplicity::Copy, _),
                Type::Fun(.., crate::data::types::UseMultiplicity::Move, _),
            ) = (param, arg.ty())
            {
                return Err(super::copy_requirement_error(param, arg.ty(), arg.span()));
            }
        }
    }

    // #775: turbofish pins each quantified var directly from the explicit
    // `::<T>` types, bypassing the unification against actual argument types
    // that an inferred call gets for free inside instantiate_scheme_for_call.
    // Nothing downstream checked the arguments actually agree with those
    // pinned types, so a real mismatch (`identity::<i64>("hello")`) was
    // silently accepted. The reconstruction-with-hints step above already
    // resolves the one legitimate case that can *look* like a mismatch here
    // — an unsuffixed integer literal defaulted before the turbofish type was
    // known (`clamp::<i32>(5, 0, 10)`) — so check for a real mismatch after
    // it runs, not before: `construct_expr` doesn't coerce a value to a hint
    // it structurally can't satisfy, so anything still disagreeing here is
    // genuine, not a literal that just needed the hint.
    if explicit_tys.is_some()
        && let Type::Fun(params, ..) = fun_ty_for_hints
        && params.len() == typed_args.len()
        && typed_args
            .iter()
            .zip(params.iter())
            .any(|(arg, param)| unify(&type_to_infer(arg.ty()), &type_to_infer(param)).is_err())
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            "argument type mismatch",
            span,
        ));
    }

    // Auto-deref: calling through a &Fun or &mut Fun is allowed.
    let fun_ty_inner = match &fun_ty {
        Type::Reference(inner) | Type::MutReference(inner)
            if matches!(inner.as_ref(), Type::Fun(..)) =>
        {
            inner.as_ref()
        }
        other => other,
    };
    match fun_ty_inner {
        Type::Fun(params, ret, call_multiplicity, _, call_mutation) => {
            if *call_multiplicity == crate::data::types::CallMultiplicity::Once
                && matches!(fun_ty, Type::Reference(_) | Type::MutReference(_))
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0019,
                    super::super::closure_uses::ONCE_CALL_THROUGH_REFERENCE,
                    span,
                ));
            }
            if !matches!(fun_ty, Type::Reference(_) | Type::MutReference(_)) {
                note_called_capture(
                    &typed_callee,
                    *call_multiplicity == crate::data::types::CallMultiplicity::Once,
                    *call_mutation == crate::data::types::CallMutation::Mutating,
                    ctx,
                );
            }
            if *call_mutation == crate::data::types::CallMutation::Mutating
                && is_through_shared_reference(&typed_callee)
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0029,
                    super::super::closure_uses::VAR_CALL_THROUGH_SHARED_REFERENCE,
                    span,
                ));
            }
            if params.len() != typed_args.len() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0004,
                    format!(
                        "expected {} argument(s), got {}",
                        params.len(),
                        typed_args.len()
                    ),
                    span,
                ));
            }
            Ok(TypedExpr::Call {
                order,
                callee: Box::new(typed_callee),
                args: typed_args,
                ty: *ret.clone(),
                callee_id: ctx.resolved_callee_id(callee),
                type_arguments,
                span: span.clone(),
            })
        }
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0001,
            "called a non-function value",
            span,
        )),
    }
}

/// Check that the concrete types instantiated for a function's generic type params
/// satisfy the aspect bounds declared on that function. Emits T0012 on the call span.
pub(super) fn check_fun_call_bounds(
    fun_name: &str,
    scheme: &TypeScheme,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    spans: &BindingSpans,
) -> Result<(), MetelError> {
    let bounds_map = registry.fun_bounds_for(fun_name);
    let record_kinds = registry.fun_record_kinds_for(fun_name);
    let projection_tail_constraints = registry.fun_projection_tail_constraints_for(fun_name);
    let open_row_params = registry.fun_open_row_params_for(fun_name);
    let generic_types_by_name = GenericArgs::from_scheme(scheme, var_to_type, spans);
    for (tv, concrete) in var_to_type {
        let bounds = bounds_map
            .and_then(|map| map.get(tv))
            .map_or(&[][..], Vec::as_slice);
        let record_kind = record_kinds
            .and_then(|map| map.get(tv))
            .copied()
            .unwrap_or(false);
        let is_open_row_param = open_row_params.is_some_and(|vars| vars.contains(tv));
        if let Some((expected_brand, row)) = projection_tail_constraints.and_then(|map| map.get(tv))
        {
            check_projection_tail_constraint(
                concrete,
                expected_brand,
                row,
                span,
                registry,
                current_module,
                &generic_types_by_name,
            )?;
            if is_open_row_param {
                check_width_subtyping(concrete, row, span, registry, current_module)?;
            }
        }
        if bounds.is_empty() && !record_kind {
            continue;
        }
        check_type_satisfies_bounds(
            concrete,
            bounds,
            record_kind,
            fun_name,
            span,
            registry,
            current_module,
            &generic_types_by_name,
        )?;
        if is_open_row_param {
            for bound in bounds {
                if let GenericBound::Row(row) = bound {
                    check_width_subtyping(concrete, row, span, registry, current_module)?;
                }
            }
        }
    }
    Ok(())
}

/// RFC-0179: an open-row-tailed parameter (`{ x, ..R }` / `Handle.{ fd, ..R }`) takes its
/// argument *by value and whole*. The callee owns the fields the parameter does not name and
/// may move, return or drop them, so nothing is forgotten at the call and the remainder needs
/// no `Copy` bound (this replaces RFC-0121 §4's width-subtyping rule).
///
/// The one thing left to check is a nominal argument whose type has a `Deinit` impl: dropping
/// it inside the callee would need drop dispatch against a narrowed residual, which is not
/// implemented (RFC-0137 §5, #949), so that case is rejected with its own code. A plain record
/// that merely contains a `Deinit` value is not affected, because dropping a whole value is
/// ordinary.
fn check_width_subtyping(
    concrete: &Type,
    _row: &RowConstraint,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    if matches!(concrete, Type::Named(..))
        && registry.type_satisfies_aspect(current_module, concrete, "Deinit")
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0036,
            format!(
                "passing `{concrete}` by value to an open row parameter would drop a narrowed \
                 `{concrete}`; drop dispatch against a narrowed residual is not implemented \
                 (RFC-0137 §5, #949)"
            ),
            span,
        ));
    }
    Ok(())
}

/// Try instantiating one candidate method scheme against the receiver's
/// concrete type args and constructing the call's arguments against it,
/// running the same bound/neg-bound/assoc-eq checks an ordinary single-scheme
/// resolution would. Returns `Err` if this particular candidate doesn't apply
/// (wrong arg count, bounds not satisfied, ...) -- the caller tries the next
/// candidate rather than surfacing this as the final error.
#[allow(clippy::too_many_arguments)]
// clippy-allow: one instantiation of a method scheme: receiver, explicit and expected types, arguments, then
// the bound and equality checks, in the order each needs the last
#[allow(clippy::too_many_lines)]
pub(super) fn try_generic_method_scheme(
    scheme: &TypeScheme,
    struct_tvars: &[TypeVar],
    receiver_type_args: &[Type],
    explicit_method_tys: Option<&[Type]>,
    expected_ret: Option<&Type>,
    args: &[Expr],
    method: &str,
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<(Type, Vec<TypedExpr>, Vec<Type>), MetelError> {
    let mut subst = Substitution::new();
    for (&tv, concrete) in struct_tvars.iter().zip(receiver_type_args.iter()) {
        subst.bind(tv, type_to_infer(concrete));
    }
    if let Some(explicit) = explicit_method_tys {
        // The method's own parameters, in variable (declaration) order, an evidence parameter the
        // signature does not mention included (RFC-0282, metel-core#2500).
        let free: Vec<TypeVar> = {
            let mut fv: Vec<TypeVar> = type_engine::free_vars(&scheme.ty)
                .into_iter()
                .chain(
                    scheme
                        .evidence_positions()
                        .into_iter()
                        .filter_map(|position| scheme.quantified_vars.get(position).copied()),
                )
                .filter(|v| !struct_tvars.contains(v))
                .collect();
            fv.sort();
            fv.dedup();
            fv
        };
        if explicit.len() != free.len() {
            return Err(MetelError::type_error(
                TypeErrorCode::T0004,
                format!(
                    "expected {} type argument(s), got {}",
                    free.len(),
                    explicit.len()
                ),
                span,
            ));
        }
        for (tv, concrete_ty) in free.iter().zip(explicit.iter()) {
            subst.bind(*tv, type_to_infer(concrete_ty));
        }
    }
    let partial_params: Vec<InferType> = match subst.apply(&scheme.ty) {
        InferType::Fun(p, ..) => p,
        _ => return Err(MetelError::internal("method scheme is not a function type")),
    };
    let typed_args: Vec<TypedExpr> = args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            // params[0] is self; arguments line up with params[1..].
            let hint = partial_params
                .get(i + 1)
                .and_then(|it| infer_type_to_type(&subst.apply(it), span).ok());
            let typed = construct_expr(a, hint.as_ref(), ctx)?;
            reject_dynamic_array_where_sized_expected(hint.as_ref(), &typed)?;
            // RFC-0008 §6: coerce to `dyn Aspect` where the (now-substituted,
            // e.g. `List<dyn Shape>.push`'s `T` -> `dyn Shape`) param hint
            // calls for one. Slice 2 wired this into every other
            // expected-type site but missed generic method-call arguments —
            // this is that gap, metel-core#864.
            match &hint {
                Some(h) => maybe_dyn_coerce(h, typed, span, ctx),
                None => Ok(typed),
            }
        })
        .collect::<Result<_, _>>()?;
    let values = typed_args.iter().map(|arg| type_to_infer(arg.ty()));
    type_engine::bind_expected_found(
        &mut subst,
        partial_params.iter().skip(1).zip(values),
        ctx.registry,
        ctx.current_module,
    );
    // RFC-0121 §2: derive an impl's `Rest` from the receiver's `R`. This path
    // instantiates the scheme in place (no renaming), so the map is the identity.
    if !scheme.row_remainders.is_empty() {
        let identity: HashMap<TypeVar, TypeVar> =
            scheme.quantified_vars.iter().map(|&v| (v, v)).collect();
        backfill_row_remainders(
            scheme,
            &identity,
            &mut subst,
            span,
            ctx.registry,
            ctx.current_module,
        )?;
    }
    // A parameter named only in the result (`fun s(&self) -> C`) takes the type the call is expected to have,
    // as a generic function's does (`instantiate_scheme_with_expected_ret`); where the two do not unify (a
    // coercion), the expected type says nothing.
    if let (Some(expected), InferType::Fun(_, ret, ..)) = (expected_ret, &scheme.ty)
        && let Ok(found) = type_engine::unify(&subst.apply(ret), &type_to_infer(expected))
    {
        subst = subst.compose(&found);
    }
    let mut var_to_type: HashMap<TypeVar, Type> = HashMap::new();
    for &tv in &scheme.quantified_vars {
        if let Ok(t) = infer_type_to_type(&subst.apply(&InferType::Var(tv)), span) {
            var_to_type.insert(tv, t);
        }
    }
    bind_from_assoc_eq(
        scheme,
        &mut var_to_type,
        &mut subst,
        ctx.registry,
        ctx.current_module,
    );
    bind_from_aspect_arguments(
        scheme,
        &mut var_to_type,
        &mut subst,
        span,
        ctx.registry,
        ctx.current_module,
    );
    check_scheme_bounds(
        method,
        scheme,
        &var_to_type,
        span,
        ctx.registry,
        ctx.current_module,
        ctx.identity.binding_spans,
    )?;
    check_scheme_neg_bounds(
        method,
        scheme,
        &var_to_type,
        span,
        ctx.registry,
        ctx.current_module,
        ctx.identity.binding_spans,
    )?;
    check_scheme_equalities(
        method,
        scheme,
        &var_to_type,
        span,
        ctx.registry,
        ctx.current_module,
    )?;
    let method_fun_ty = infer_type_to_type(&subst.apply(&scheme.ty), span)?;
    let type_arguments = evidence_type_arguments(scheme, &var_to_type, span)?;
    Ok((method_fun_ty, typed_args, type_arguments))
}

/// A method call resolved against one of its candidate schemes.
pub(super) struct GenericMethodCall {
    pub ty: Type,
    pub args: Vec<TypedExpr>,
    /// The aspect of the winning candidate, if it belongs to one.
    pub aspect: Option<String>,
    /// The winner's index into the candidates.
    pub index: usize,
    /// The types the call passes for the method's evidence parameters (metel-core#2500).
    pub type_arguments: Vec<Type>,
}

/// Resolve a method call against every candidate scheme registered for
/// `method` (issue #272: more than one exists when different aspects register
/// the same method name for the same/overlapping generic or structural
/// target -- coherence rejects that pair upfront unless their bounds are
/// provably disjoint, so at most one candidate's bounds can ever actually be
/// satisfied by a given concrete instantiation). Returns the first candidate
/// whose bounds the receiver's concrete type args satisfy, along with the
/// winning candidate's owning aspect name (if any); if none do, propagates the
/// last candidate's error (matching plain single-candidate behavior when
/// there's exactly one, the overwhelmingly common case).
///
/// The caller uses the returned aspect name to stamp the call site's
/// `MethodDispatch` with the specific aspect that was actually selected here,
/// rather than leaving it `Dynamic` -- a later, per-program (not per-call-
/// site) pass would otherwise have no way to reproduce this same bound-based
/// choice and could dispatch to the wrong candidate at runtime.
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_generic_method_call(
    candidates: &[(TypeScheme, Vec<TypeVar>, Option<String>)],
    receiver_type_args: &[Type],
    explicit_method_tys: Option<&[Type]>,
    expected_ret: Option<&Type>,
    args: &[Expr],
    method: &str,
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<GenericMethodCall, MetelError> {
    let mut last_err = None;
    for (index, (scheme, struct_tvars, aspect_name)) in candidates.iter().enumerate() {
        match try_generic_method_scheme(
            scheme,
            struct_tvars,
            receiver_type_args,
            explicit_method_tys,
            expected_ret,
            args,
            method,
            span,
            ctx,
        ) {
            // The winner's index into `candidates`, so a caller can say *which* impl's
            // method it chose (metel-core#1322), not only which aspect it belongs to.
            Ok((ty, args, type_arguments)) => {
                return Ok(GenericMethodCall {
                    ty,
                    args,
                    aspect: aspect_name.clone(),
                    index,
                    type_arguments,
                });
            }
            Err(e) => last_err = Some(e),
        }
    }
    Err(last_err.expect("resolve_generic_method_call requires a non-empty candidate list"))
}

/// Resolve `aspect_name` to its stable `SymbolId`, the same lookup
/// `construct_impl_decl` uses for `TypedImplBlock::aspect_id`. `None` if no
/// resolver context is available (single-program path) or the name doesn't
/// resolve -- callers fall back to `MethodDispatch::Dynamic` in that case,
/// same as before this existed.
pub(super) fn resolve_aspect_id(ctx: &ConstructCtx, aspect_name: &str) -> Option<SymbolId> {
    ctx.written_type_id(aspect_name)
}

/// The `MethodDispatch` to stamp for a generic/structural method call once
/// `resolve_generic_method_call` has already picked the correct candidate
/// (issue #272): `Aspect { aspect_id }` when the winner belongs to a resolvable
/// aspect, so the evaluator dispatches to that exact aspect impl rather than
/// re-deriving (and potentially mis-deriving) the choice itself; `Dynamic`
/// otherwise, unchanged from prior behavior.
pub(super) fn dispatch_for_resolved_method(
    ctx: &ConstructCtx,
    aspect_name: Option<&str>,
) -> MethodDispatch {
    aspect_name
        .and_then(|name| resolve_aspect_id(ctx, name))
        .map_or(MethodDispatch::Dynamic, |aspect_id| {
            MethodDispatch::Aspect { aspect_id }
        })
}

/// Enforce the aspect bounds carried ON a scheme (`TypeScheme::bounds`,
/// positional per quantified var). This is how bounds on prelude/imported
/// schemes are checked — the TypeVar-keyed `fun_bounds` registry above only
/// matches schemes from the defining module.
pub(super) fn check_scheme_bounds(
    fun_name: &str,
    scheme: &TypeScheme,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    spans: &BindingSpans,
) -> Result<(), MetelError> {
    let generic_types_by_name = GenericArgs::from_scheme(scheme, var_to_type, spans);
    for (index, tv) in scheme.quantified_vars.iter().enumerate() {
        let bounds = scheme.bounds.get(index).map_or(&[][..], Vec::as_slice);
        let record_kind = scheme.record_kinds.get(index).copied().unwrap_or(false);
        if bounds.is_empty() && !record_kind {
            continue;
        }
        let Some(concrete) = var_to_type.get(tv) else {
            continue;
        };
        check_type_satisfies_bounds(
            concrete,
            bounds,
            record_kind,
            fun_name,
            span,
            registry,
            current_module,
            &generic_types_by_name,
        )?;
        if scheme.open_row_params.get(index).copied().unwrap_or(false) {
            for bound in bounds {
                if let GenericBound::Row(row) = bound {
                    check_width_subtyping(concrete, row, span, registry, current_module)?;
                }
            }
        }
    }
    Ok(())
}

/// The associated-type equalities and the aspect type arguments a scheme's bounds name.
fn check_scheme_equalities(
    fun_name: &str,
    scheme: &TypeScheme,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    check_scheme_assoc_eq(
        fun_name,
        scheme,
        var_to_type,
        span,
        registry,
        current_module,
    )?;
    check_scheme_aspect_arguments(
        fun_name,
        scheme,
        var_to_type,
        span,
        registry,
        current_module,
    )
}

/// metel-core#1984: a bound that names an aspect type argument (`X: Conv<i64>`) is satisfied only by an impl
/// with that argument. Where no declared impl settles it (a built-in impl, or an impl parameter only its
/// bounds determine) and no argument list is recorded for the type, nothing is said.
pub(super) fn check_fun_call_aspect_arguments(
    fun_name: &str,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let Some(arguments) = registry.fun_aspect_arguments_for(fun_name) else {
        return Ok(());
    };
    let bounds = arguments
        .iter()
        .flat_map(|((tv, aspect), lists)| lists.iter().map(move |expected| (tv, aspect, expected)))
        .collect();
    check_aspect_arguments(
        fun_name,
        bounds,
        var_to_type,
        span,
        registry,
        current_module,
    )
}

/// The same check where a generic type is constructed (`Box(f = l)` for `struct Box<T: Conv<i64>>`): the type
/// arguments the fields gave satisfy the bounds at the arguments they name (RFC-0228, metel-core#2315).
pub(super) fn check_type_aspect_arguments(
    type_name: &str,
    arguments: &AspectTypeArguments,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let bounds = arguments
        .iter()
        .flat_map(|((tv, aspect), lists)| lists.iter().map(move |expected| (tv, aspect, expected)))
        .collect();
    check_aspect_arguments(
        type_name,
        bounds,
        var_to_type,
        span,
        registry,
        current_module,
    )
}

/// The same check from the scheme a caller in another module sees (metel-core#1988): the arguments a bound
/// names travel with the scheme, aligned with its quantified variables, because the by-name table keys
/// type variables the export renamed.
pub(super) fn check_scheme_aspect_arguments(
    fun_name: &str,
    scheme: &TypeScheme,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let bounds = scheme
        .quantified_vars
        .iter()
        .zip(&scheme.aspect_arguments)
        .flat_map(|(tv, bounds)| {
            bounds
                .iter()
                .map(move |(aspect, expected)| (tv, aspect, expected))
        })
        .collect();
    check_aspect_arguments(
        fun_name,
        bounds,
        var_to_type,
        span,
        registry,
        current_module,
    )
}

/// A bound of a scheme that names aspect arguments: the bounded variable, the aspect, the arguments.
type ArgumentBound<'a> = (&'a TypeVar, &'a String, &'a Vec<InferType>);

/// Check the bounds of one call together. An argument the call does not otherwise determine is fixed by
/// the only instance the bounded type has, and every bound naming it has to agree (metel-core#2327). Where a
/// type has several instances, or only generic or conditional impls, such a bound is not decided here.
fn check_aspect_arguments(
    fun_name: &str,
    mut open: Vec<ArgumentBound<'_>>,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let mut solved = Substitution::new();
    for (var, ty) in var_to_type {
        solved.bind(*var, type_to_infer(ty));
    }
    loop {
        let before = open.len();
        let mut still_open = Vec::new();
        for bound in open {
            if !settle_aspect_arguments(
                fun_name,
                bound,
                &mut solved,
                var_to_type,
                span,
                registry,
                current_module,
            )? {
                still_open.push(bound);
            }
        }
        if still_open.is_empty() {
            return Ok(());
        }
        if still_open.len() == before {
            return undetermined_aspect_arguments(
                fun_name,
                &still_open,
                var_to_type,
                span,
                registry,
                current_module,
            );
        }
        open = still_open;
    }
}

/// RFC-0228 section 2: a bound whose aspect arguments nothing at the call fixes, on a type that
/// implements the aspect at several argument lists, leaves the call without one instance: `T0002`.
fn undetermined_aspect_arguments(
    fun_name: &str,
    open: &[ArgumentBound<'_>],
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    for (tv, aspect, _) in open {
        let Some(concrete) = var_to_type.get(tv) else {
            continue;
        };
        let instances = known_instances(registry, current_module, concrete, aspect);
        if instances.len() < 2 {
            continue;
        }
        let found: Vec<_> = instances
            .iter()
            .map(|instance| written_instance(aspect, instance))
            .collect();
        return Err(MetelError::type_error(
            TypeErrorCode::T0002,
            format!(
                "cannot determine the arguments of the bound `{aspect}` on `{concrete}` at this call of `{fun_name}`: it implements {}, and nothing in the call says which",
                found.join(" and ")
            ),
            span,
        ));
    }
    Ok(())
}

/// Check one bound, if what is known determines it or the type's only instance does. `false` leaves it
/// for a later pass.
fn settle_aspect_arguments(
    fun_name: &str,
    (tv, aspect, expected): ArgumentBound<'_>,
    solved: &mut Substitution,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<bool, MetelError> {
    let Some(concrete) = var_to_type.get(tv) else {
        return Ok(true);
    };
    let pattern: Vec<_> = expected
        .iter()
        .map(|argument| solved.apply(argument))
        .collect();
    if let Ok(wanted) = pattern
        .iter()
        .map(|argument| infer_type_to_type(argument, span))
        .collect::<Result<Vec<_>, _>>()
    {
        compare_aspect_arguments(
            fun_name,
            (concrete, aspect, &wanted),
            span,
            registry,
            current_module,
        )?;
        return Ok(true);
    }
    // The type's impls decide it, conditional and generic ones through what their conditions fix
    // (`L<F>: CallOnce<A, R>` takes `A` and `R` from `F: Call<A, R>`).
    let Some(aspect_id) = registry.resolve_type_id(current_module, aspect) else {
        return Ok(false);
    };
    match registry.solve_instance(&type_to_infer(concrete), aspect_id, &pattern) {
        InstanceSolution::Solved(step) => {
            *solved = solved.compose(&step);
            Ok(true)
        }
        InstanceSolution::Undecided => Ok(false),
        InstanceSolution::Refused => {
            let instances = known_instances(registry, current_module, concrete, aspect);
            let implemented = if instances.is_empty() {
                String::new()
            } else {
                let found: Vec<_> = instances
                    .iter()
                    .map(|instance| written_instance(aspect, instance))
                    .collect();
                format!("; it implements {}", found.join(", "))
            };
            Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "`{concrete}` does not implement `{aspect}` at the arguments the bounds of `{fun_name}` need{implemented}"
                ),
                span,
            ))
        }
    }
}

/// The argument lists at which `concrete` is known to implement `aspect` without choosing among generic
/// or conditional impls.
fn known_instances(
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    concrete: &Type,
    aspect: &str,
) -> Vec<Vec<Type>> {
    if let Type::Dyn { type_args, .. } = concrete {
        return vec![type_args.clone()];
    }
    if let Some(instance) = registry.function_aspect_instance(current_module, concrete, aspect) {
        return vec![instance];
    }
    registry
        .unconditional_aspect_impl_arguments(current_module, concrete, aspect)
        .map_or_else(Vec::new, |lists| {
            lists
                .iter()
                .filter(|list| !list.is_empty())
                .cloned()
                .collect()
        })
}

fn written_instance(aspect: &str, arguments: &[Type]) -> String {
    let shown: Vec<String> = arguments.iter().map(ToString::to_string).collect();
    format!("{aspect}<{}>", shown.join(", "))
}

/// What the declared impls say about `concrete: aspect<wanted>`, conditional and generic ones included.
fn declared_instance(
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    concrete: &Type,
    aspect: &str,
    wanted: &[Type],
) -> InstanceSupply {
    let Some(aspect_id) = registry.resolve_type_id(current_module, aspect) else {
        return InstanceSupply::Untracked;
    };
    let arguments: Vec<_> = wanted.iter().map(type_to_infer).collect();
    registry.aspect_instance_supply(&type_to_infer(concrete), aspect_id, &arguments)
}

fn compare_aspect_arguments(
    fun_name: &str,
    (concrete, aspect, wanted): (&Type, &str, &Vec<Type>),
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let recorded: &[Vec<Type>] = if let Type::Dyn { type_args, .. } = concrete {
        std::slice::from_ref(type_args)
    } else {
        registry
            .unconditional_aspect_impl_arguments(current_module, concrete, aspect)
            .map_or(&[], Vec::as_slice)
    };
    if recorded.contains(wanted) {
        return Ok(());
    }
    let supply = if matches!(concrete, Type::Dyn { .. }) {
        InstanceSupply::Untracked
    } else {
        declared_instance(registry, current_module, concrete, aspect, wanted)
    };
    let refused = match supply {
        InstanceSupply::Supplied => false,
        InstanceSupply::Refused => true,
        InstanceSupply::Untracked => !recorded.iter().all(Vec::is_empty),
    };
    if !refused {
        return Ok(());
    }
    let wanted_text: Vec<String> = wanted.iter().map(ToString::to_string).collect();
    let found: Vec<String> = recorded
        .iter()
        .filter(|candidate| !candidate.is_empty())
        .map(|candidate| {
            let shown: Vec<String> = candidate.iter().map(ToString::to_string).collect();
            format!("{aspect}<{}>", shown.join(", "))
        })
        .collect();
    let implemented = if found.is_empty() {
        String::new()
    } else {
        format!("; it implements {}", found.join(", "))
    };
    Err(MetelError::type_error(
        TypeErrorCode::T0012,
        format!(
            "`{concrete}` does not implement `{aspect}<{}>` (required by `{fun_name}`){implemented}",
            wanted_text.join(", ")
        ),
        span,
    ))
}

/// RFC-0082 §4: enforce associated-type equality constraints from `fun_bounds`.
pub(super) fn check_fun_call_assoc_eq(
    fun_name: &str,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let Some(eq_map) = registry.fun_assoc_eq_constraints_for(fun_name) else {
        return Ok(());
    };
    for (tv, constraints) in eq_map {
        let Some(concrete) = var_to_type.get(tv) else {
            continue;
        };
        for (aspect, assoc, expected_infer) in constraints {
            let identity = match concrete {
                Type::Named(_, _, identity) => identity.clone(),
                _ => crate::data::types::NominalId::NONE,
            };
            let Some(actual_ty) = registry.impl_assoc_type_for(
                current_module,
                &concrete.to_string(),
                &identity,
                aspect,
                assoc,
            ) else {
                continue;
            };
            // Substitute the expected type through var_to_type.
            let expected_subst = match expected_infer {
                InferType::Var(v) => {
                    if let Some(t) = var_to_type.get(v) {
                        type_to_infer(t)
                    } else {
                        continue; // still free — skip comparison
                    }
                }
                other => other.clone(),
            };
            let expected_ty = match expected_subst {
                InferType::Concrete(t) => t,
                InferType::Named(n, ..) => {
                    Type::Named(n, vec![], crate::data::types::NominalId::NONE)
                }
                _ => continue,
            };
            if *actual_ty != expected_ty {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!(
                        "associated type equality constraint violated: `{aspect}::{assoc}` \
                         is `{actual_ty}` but expected `{expected_ty}`"
                    ),
                    span,
                ));
            }
        }
    }
    Ok(())
}

/// RFC-0082 §4: enforce associated-type equality constraints from a scheme's
/// `assoc_eq_constraints` field.
/// Fix a variable that only an associated-type equality names from the projection it equals: with the
/// receiver's `F` known to be `Show`, `F: Step<Out = C>` gives `C` `Show`'s `Step::Out` (metel-core#2376).
/// A method's construction has no expected type, so a parameter named only in its result is fixed here.
fn bind_from_assoc_eq(
    scheme: &TypeScheme,
    var_to_type: &mut HashMap<TypeVar, Type>,
    subst: &mut Substitution,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) {
    for (tv, constraints) in scheme
        .quantified_vars
        .iter()
        .zip(&scheme.assoc_eq_constraints)
    {
        let Some(concrete) = var_to_type.get(tv).cloned() else {
            continue;
        };
        for (aspect, assoc, expected) in constraints {
            let InferType::Var(variable) = expected else {
                continue;
            };
            if var_to_type.contains_key(variable) {
                continue;
            }
            let actual = match &concrete {
                Type::Named(..) => {
                    registry.impl_assoc_type_of(current_module, &concrete, aspect, None, assoc)
                }
                _ => registry
                    .impl_assoc_type_for(
                        current_module,
                        &concrete.to_string(),
                        &crate::data::types::NominalId::NONE,
                        aspect,
                        assoc,
                    )
                    .cloned(),
            };
            if let Some(actual) = actual {
                subst.bind(*variable, type_to_infer(&actual));
                var_to_type.insert(*variable, actual);
            }
        }
    }
}

/// Fix a variable that only the aspect arguments of a bound name from the instance the bounded type's
/// implementations give: `extend<A, R, F: Call<.{ .0: A }, R>> Logged<F>` with `F` known takes `A` and `R` from
/// `F`'s `Call` instance (metel-core#2327, metel-core#2376). A variable no single instance fixes stays open, for
/// the checks after this to report.
fn bind_from_aspect_arguments(
    scheme: &TypeScheme,
    var_to_type: &mut HashMap<TypeVar, Type>,
    subst: &mut Substitution,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) {
    // A variable one bound fixes can be the bounded type of another: settle until nothing changes.
    for _ in 0..=scheme.quantified_vars.len() {
        let mut changed = false;
        for (tv, bounds) in scheme.quantified_vars.iter().zip(&scheme.aspect_arguments) {
            let Some(concrete) = var_to_type.get(tv).cloned() else {
                continue;
            };
            for (aspect, expected) in bounds {
                let pattern: Vec<InferType> = expected
                    .iter()
                    .map(|argument| subst.apply(argument))
                    .collect();
                if pattern
                    .iter()
                    .all(|argument| type_engine::free_vars(argument).is_empty())
                {
                    continue;
                }
                let Some(aspect_id) = registry.resolve_type_id(current_module, aspect) else {
                    continue;
                };
                if let InstanceSolution::Solved(step) =
                    registry.solve_instance(&type_to_infer(&concrete), aspect_id, &pattern)
                {
                    *subst = subst.compose(&step);
                    changed = true;
                }
            }
        }
        if !changed {
            return;
        }
        for &tv in &scheme.quantified_vars {
            if let Ok(t) = infer_type_to_type(&subst.apply(&InferType::Var(tv)), span) {
                var_to_type.insert(tv, t);
            }
        }
    }
}

pub(super) fn check_scheme_assoc_eq(
    _fun_name: &str,
    scheme: &TypeScheme,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    if scheme.assoc_eq_constraints.is_empty() {
        return Ok(());
    }
    for (tv, constraints) in scheme
        .quantified_vars
        .iter()
        .zip(&scheme.assoc_eq_constraints)
    {
        if constraints.is_empty() {
            continue;
        }
        let Some(concrete) = var_to_type.get(tv) else {
            continue;
        };
        for (aspect, assoc, expected_infer) in constraints {
            let identity = match concrete {
                Type::Named(_, _, identity) => identity.clone(),
                _ => crate::data::types::NominalId::NONE,
            };
            let Some(actual_ty) = registry.impl_assoc_type_for(
                current_module,
                &concrete.to_string(),
                &identity,
                aspect,
                assoc,
            ) else {
                continue;
            };
            let expected_subst = match expected_infer {
                InferType::Var(v) => {
                    if let Some(t) = var_to_type.get(v) {
                        type_to_infer(t)
                    } else {
                        continue;
                    }
                }
                other => other.clone(),
            };
            let expected_ty = match expected_subst {
                InferType::Concrete(t) => t,
                InferType::Named(n, ..) => {
                    Type::Named(n, vec![], crate::data::types::NominalId::NONE)
                }
                _ => continue,
            };
            if *actual_ty != expected_ty {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!(
                        "associated type equality constraint violated: `{aspect}::{assoc}` \
                         is `{actual_ty}` but expected `{expected_ty}`"
                    ),
                    span,
                ));
            }
        }
    }
    Ok(())
}

/// The concrete types a bound check resolves written generic names to: each declared parameter, by
/// the identity recorded at the written name (ADR-0067).
pub(super) struct GenericArgs<'a> {
    spans: Option<&'a BindingSpans>,
    by_id: HashMap<TypeParamId, Type>,
}

impl<'a> GenericArgs<'a> {
    /// No parameter is in scope.
    pub(super) fn none() -> Self {
        Self {
            spans: None,
            by_id: HashMap::new(),
        }
    }

    /// The parameters of a scheme, each with the type it was instantiated to.
    pub(super) fn from_scheme(
        scheme: &TypeScheme,
        var_to_type: &HashMap<TypeVar, Type>,
        spans: &'a BindingSpans,
    ) -> Self {
        let by_id = scheme
            .quantified_vars
            .iter()
            .zip(&scheme.param_ids)
            .filter_map(|(tv, id)| Some(((*id)?, var_to_type.get(tv)?.clone())))
            .collect();
        Self {
            spans: Some(spans),
            by_id,
        }
    }

    /// The declared parameters of a `struct` or `enum`, each with the type argument at its position.
    pub(super) fn from_declaration(
        spans: &'a BindingSpans,
        declared: &[(String, TypeParamId)],
        args: impl IntoIterator<Item = Type>,
    ) -> Self {
        Self {
            spans: Some(spans),
            by_id: declared.iter().map(|(_, id)| *id).zip(args).collect(),
        }
    }
}

pub(super) fn resolve_row_field_type(
    ty: &TypeExpr,
    generic_types_by_name: &GenericArgs<'_>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<Type, MetelError> {
    let mut by_id = HashMap::new();
    let mut subst = Substitution::new();
    let mut next = 0u32;
    let mut fresh = |concrete: &Type| {
        let tv = TypeVar(next);
        next += 1;
        subst.bind(tv, type_to_infer(concrete));
        tv
    };
    for (id, concrete) in &generic_types_by_name.by_id {
        by_id.insert(*id, fresh(concrete));
    }
    let assoc_ctx = AssocResolveCtx {
        registry,
        current_module,
        current_aspect: None,
        local_types: &[],
    };
    let no_names = HashMap::new();
    let scope = match generic_types_by_name.spans {
        Some(spans) => GenericScope::ById {
            spans,
            vars: &by_id,
            names: None,
        },
        None => GenericScope::ByName(&no_names),
    };
    let inferred = type_expr_to_infer_by_identity(ty, scope, None, &assoc_ctx);
    infer_type_to_type(&subst.apply(&inferred), span)
}

pub(super) fn row_bound_error_prefix(bound: &GenericBound) -> String {
    match bound {
        GenericBound::Row(_) => format!("row bound `{bound}`"),
        GenericBound::Aspect(name) => format!("bound `{name}`"),
        GenericBound::AllFields { aspects, .. } => {
            format!("the field-wise bound `..R: {}`", aspects.join(" + "))
        }
    }
}

/// The structural field list a row bound checks against, for any value that
/// carries one -- an anonymous record (`Type::Record`, fields already
/// concrete), a narrowed struct/record residual (`Type::Residual`, fields
/// already concrete, RFC-0137), or a whole named record (`Type::Named`,
/// fields resolved from the registry's declared field templates with the
/// type's own generic arguments substituted in, the same way
/// `try_generic_method_scheme` resolves a generic receiver's method scheme
/// above). `None` for any other shape; callers only reach this after
/// `check_record_kind_requirement` has already rejected anything ineligible,
/// so `None` here just means "no row bound to check," never "unsoundly
/// skipped."
/// RFC-0254 (row-extraction legality-1): the extracted row of a concrete type, `..T`, which is also
/// the interface row a row bound checks (RFC-0243, row-bounds legality-4). A struct's is its public
/// fields in every module; a reference's is its referent's; an anonymous record's, its fields; a
/// residual's, its present fields that are public in its brand; any other type's is empty.
fn extracted_row(
    concrete: &Type,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    span: &Span,
) -> Vec<(String, Type)> {
    match concrete {
        Type::Reference(inner) | Type::MutReference(inner) => {
            extracted_row(inner, registry, current_module, span)
        }
        Type::Named(name, _, id) => {
            let fields = structural_fields_for_row_check(concrete, registry, current_module, span)
                .unwrap_or_default();
            let id = struct_id(registry, current_module, name, Some(id));
            public_fields_only(fields, id, registry)
        }
        Type::Residual { brand, fields, .. } => {
            let id = struct_id(registry, current_module, brand, None);
            public_fields_only(fields.clone(), id, registry)
        }
        _ => structural_fields_for_row_check(concrete, registry, current_module, span)
            .unwrap_or_default(),
    }
}

/// The struct a nominal type names: by its own identity where it carries one (a block-local type is
/// not found by name), otherwise by `name` in `current_module`.
fn struct_id(
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    name: &str,
    nominal: Option<&crate::data::types::NominalId>,
) -> Option<SymbolId> {
    match nominal.and_then(crate::data::types::NominalId::get) {
        Some(id) if registry.struct_fields_by_id(id).is_some() => Some(id),
        _ => registry
            .projection_struct_fields(current_module, name)
            .map(|(id, _, _)| id),
    }
}

/// `fields` kept to those declared `pub` on the struct `id`.
fn public_fields_only(
    fields: Vec<(String, Type)>,
    id: Option<SymbolId>,
    registry: &TypeDefinitionRegistry,
) -> Vec<(String, Type)> {
    let public: Vec<&str> = id
        .and_then(|id| registry.struct_fields_by_id(id))
        .map(|entries| {
            entries
                .iter()
                .filter(|f| f.visibility == crate::data::ast::Visibility::Public)
                .map(|f| f.name.as_str())
                .collect()
        })
        .unwrap_or_default();
    fields
        .into_iter()
        .filter(|(label, _)| public.contains(&label.as_str()))
        .collect()
}

/// RFC-0243 (open-rows legality-3, row-binders legality-6): an anonymous-row parameter, owned or
/// borrowed, accepts no nominal value. A struct or residual converts to its anonymous row only by
/// an owned spread, `.{ ..v }`.
fn check_anonymous_row_argument(concrete: &Type, span: &Span) -> Result<(), MetelError> {
    if !matches!(concrete, Type::Named(..) | Type::Residual { .. }) {
        return Ok(());
    }
    Err(MetelError::type_error(
        TypeErrorCode::T0001,
        format!(
            "expected an anonymous record, found `{concrete}`: an anonymous-row parameter accepts no nominal value; \
             convert it with an owned spread, `.{{ ..value }}`"
        ),
        span,
    ))
}

/// RFC-0243 (row-bounds legality-10): how a row-bound error names the row it checked, and what it
/// says about a label that row lacks. A nominal type's row is its public row. Inside the type's own
/// module a missing label that is a private field is pointed at; outside it the error says only that
/// there is no public field of that name.
struct RowSubject {
    owner: String,
    brand: Option<(String, Option<crate::data::types::NominalId>)>,
}

impl RowSubject {
    fn record() -> Self {
        Self {
            owner: "the record".to_string(),
            brand: None,
        }
    }

    fn of(concrete: &Type) -> Self {
        match concrete {
            Type::Reference(inner) | Type::MutReference(inner) => Self::of(inner),
            Type::Record(_) | Type::OpenRecord { .. } | Type::SymbolicRow { .. } => Self::record(),
            Type::Named(name, _, nominal) => Self {
                owner: format!("the public row of `{concrete}`"),
                brand: Some((name.clone(), Some(nominal.clone()))),
            },
            Type::Residual { brand, .. } => Self {
                owner: format!("the public row of `{concrete}`"),
                brand: Some((brand.clone(), None)),
            },
            other => Self {
                owner: format!("the row of `{other}`"),
                brand: None,
            },
        }
    }

    fn owner_has(&self) -> String {
        format!("{} has", self.owner)
    }

    fn has(&self, labels: &[&str]) -> String {
        if labels.is_empty() {
            format!("{} has no fields", self.owner)
        } else {
            format!("{} has: {}", self.owner, labels.join(", "))
        }
    }

    fn missing_note(
        &self,
        label: &str,
        registry: &TypeDefinitionRegistry,
        current_module: &[String],
    ) -> String {
        let Some((brand, nominal)) = &self.brand else {
            return String::new();
        };
        let Some(id) = struct_id(registry, current_module, brand, nominal.as_ref()) else {
            return String::new();
        };
        let Some(fields) = registry.struct_fields_by_id(id) else {
            return String::new();
        };
        let private = fields
            .iter()
            .any(|f| f.name == label && f.visibility != crate::data::ast::Visibility::Public);
        let home = registry
            .struct_declaring_module_by_id(id)
            .is_some_and(|home| home.as_slice() == current_module);
        if private && home {
            format!(
                "\n       note: field `{label}` of `{brand}` is private, and a row bound sees only public fields; declare it `pub {label}` to make it part of the row"
            )
        } else {
            format!("\n       note: `{brand}` has no public field `{label}`")
        }
    }
}

fn structural_fields_for_row_check(
    concrete: &Type,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    span: &Span,
) -> Option<Vec<(String, Type)>> {
    match concrete {
        Type::Record(fields) | Type::OpenRecord { fields, .. } | Type::Residual { fields, .. } => {
            Some(fields.clone())
        }
        Type::SymbolicRow { .. } => Some(Vec::new()),
        Type::Named(name, args, nominal) => {
            let id = struct_id(registry, current_module, name, Some(nominal))?;
            // `struct_type_params_by_id` has no entry at all for a non-generic
            // struct/record (never registered, not registered-as-empty) --
            // that's zero type params, not a resolution failure.
            let type_params: &[TypeVar] = registry
                .struct_type_params_by_id(id)
                .map_or(&[][..], Vec::as_slice);
            let field_templates = registry.struct_fields_by_id(id)?;
            let mut subst = Substitution::new();
            for (&tv, concrete_arg) in type_params.iter().zip(args.iter()) {
                subst.bind(tv, type_to_infer(concrete_arg));
            }
            let mut fields: Vec<(String, Type)> = field_templates
                .iter()
                .filter_map(|f| {
                    infer_type_to_type(&subst.apply(&f.ty), span)
                        .ok()
                        .map(|ty| (f.name.clone(), ty))
                })
                .collect();
            fields.sort_by(|a, b| crate::data::types::label_cmp(&a.0, &b.0));
            Some(fields)
        }
        _ => None,
    }
}

// clippy-allow: the subject is the row-bound error's own context (the checked type), not more state
#[allow(clippy::too_many_arguments)]
pub(super) fn check_positive_row_bound(
    record_fields: &[(String, Type)],
    subject: Option<&Type>,
    row: &RowConstraint,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    generic_types_by_name: &GenericArgs<'_>,
) -> Result<(), MetelError> {
    let bound = GenericBound::Row(row.clone());
    let subject = subject.map_or_else(RowSubject::record, RowSubject::of);
    let actual_labels: Vec<&str> = record_fields
        .iter()
        .map(|(label, _)| label.as_str())
        .collect();
    if !row.open && record_fields.len() != row.fields.len() {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!(
                "{} requires exactly these labels, but {}",
                row_bound_error_prefix(&bound),
                subject.has(&actual_labels)
            ),
            span,
        ));
    }
    for required in &row.fields {
        let Ok(index) = record_fields
            .binary_search_by(|(label, _)| label.as_str().cmp(required.label.as_str()))
        else {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "{} requires label `{}`, but {}{}",
                    row_bound_error_prefix(&bound),
                    required.label,
                    subject.has(&actual_labels),
                    subject.missing_note(&required.label, registry, current_module)
                ),
                span,
            ));
        };
        if let Some(expected_ty_expr) = &required.ty {
            let expected_ty = resolve_row_field_type(
                expected_ty_expr,
                generic_types_by_name,
                span,
                registry,
                current_module,
            )?;
            let actual_ty = &record_fields[index].1;
            if actual_ty != &expected_ty {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!(
                        "{} requires label `{}` to have type `{expected_ty}`, but it is `{actual_ty}`",
                        row_bound_error_prefix(&bound),
                        required.label
                    ),
                    span,
                ));
            }
        }
    }
    Ok(())
}

/// RFC-0121 installment 2: `Handle.{ fd, ..R }` as a `fun_decl` parameter's
/// type. Unlike a row bound (RFC-0118/0120, `record`-kind only), this is
/// RFC-0117/0137's existing residual-projection/narrowing mechanism with an
/// open tail: it accepts a plain `struct`'s residual too, as long as the
/// concrete argument's own brand matches the one named in the projection
/// (`Handle`) and its *current* row has at least the named fields.
pub(super) fn check_projection_tail_constraint(
    concrete: &Type,
    expected_brand: &str,
    row: &RowConstraint,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    generic_types_by_name: &GenericArgs<'_>,
) -> Result<(), MetelError> {
    let actual_brand = match concrete {
        Type::Named(name, ..) => name.as_str(),
        Type::Residual { brand, .. } => brand.as_str(),
        other => {
            return Err(MetelError::type_error(
                TypeErrorCode::T0001,
                format!("expected `{expected_brand}` (or a residual of it), found `{other}`"),
                span,
            ));
        }
    };
    if actual_brand != expected_brand {
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            format!("expected `{expected_brand}` (or a residual of it), found `{actual_brand}`"),
            span,
        ));
    }
    let Some(fields) = structural_fields_for_row_check(concrete, registry, current_module, span)
    else {
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            format!("cannot resolve `{expected_brand}`'s current fields"),
            span,
        ));
    };
    // A projection tail checks the representation row: name it as a record, not a public row.
    check_positive_row_bound(
        &fields,
        None,
        row,
        span,
        registry,
        current_module,
        generic_types_by_name,
    )
}

pub(super) fn check_negative_row_bound(
    record_fields: &[(String, Type)],
    subject: &Type,
    row: &RowConstraint,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    generic_types_by_name: &GenericArgs<'_>,
) -> Result<(), MetelError> {
    let bound = GenericBound::Row(row.clone());
    let subject = RowSubject::of(subject);
    for forbidden in &row.fields {
        let Ok(index) = record_fields
            .binary_search_by(|(label, _)| label.as_str().cmp(forbidden.label.as_str()))
        else {
            continue;
        };
        let actual_ty = &record_fields[index].1;
        let matches = if let Some(expected_ty_expr) = &forbidden.ty {
            let expected_ty = resolve_row_field_type(
                expected_ty_expr,
                generic_types_by_name,
                span,
                registry,
                current_module,
            )?;
            actual_ty == &expected_ty
        } else {
            true
        };
        if matches {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "negative row bound `!{}` is not satisfied because {} label `{}`",
                    bound,
                    subject.owner_has(),
                    forbidden.label
                ),
                span,
            ));
        }
    }
    Ok(())
}

/// RFC-0123 `where ..R: Aspect`, concrete case: every field of the argument
/// outside `except` (the labels the parameter already names) must satisfy each
/// aspect. Vacuous on an empty remainder.
fn check_all_fields(
    record_fields: &[(String, Type)],
    aspects: &[String],
    except: &[String],
    fun_name: &str,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    for (label, ty) in record_fields
        .iter()
        .filter(|(label, _)| !except.contains(label))
    {
        for aspect in aspects {
            let holds = (registry.is_copy_aspect(current_module, aspect)
                && matches!(
                    ty,
                    Type::Fun(_, _, _, crate::data::types::UseMultiplicity::Copy, _)
                ))
                || registry.type_satisfies_aspect(current_module, ty, aspect);
            if !holds {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!(
                        "field `{label}` of type `{ty}` does not implement `{aspect}` \
                         (required of every field by `where all .. : {aspect}` on `{fun_name}`)"
                    ),
                    span,
                ));
            }
        }
    }
    Ok(())
}

/// Check one concrete type against a set of required bounds. Aspect bounds are
/// checked against the impl registry; row bounds are handled structurally.
fn check_symbolic_row_entitlements(
    concrete: &Type,
    bounds: &[GenericBound],
    negative: bool,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    generic_types_by_name: &GenericArgs<'_>,
) -> Result<(), MetelError> {
    let Some(Type::SymbolicRow {
        field_aspects,
        excluded_labels,
        forbidden_fields,
        ..
    }) = concrete.row_tail()
    else {
        return Ok(());
    };
    for bound in bounds {
        let holds = match bound {
            GenericBound::AllFields { aspects, .. } => {
                aspects.iter().all(|aspect| field_aspects.contains(aspect))
            }
            GenericBound::Row(row) if negative => {
                let mut holds = true;
                for field in &row.fields {
                    let ty = field
                        .ty
                        .as_ref()
                        .map(|annotation| {
                            resolve_row_field_type(
                                annotation,
                                generic_types_by_name,
                                span,
                                registry,
                                current_module,
                            )
                        })
                        .transpose()?;
                    holds &= excluded_labels.contains(&field.label)
                        || forbidden_fields.contains(&(field.label.clone(), ty));
                }
                holds
            }
            GenericBound::Row(row) => row.open,
            GenericBound::Aspect(_) => true,
        };
        if !holds {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!("symbolic row `{concrete}` does not grant required bound `{bound}`"),
                span,
            ));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)] // threads registry + module + generic map through bound checking
#[allow(clippy::too_many_lines)] // structural/reference Copy diagnostics extend the central bound checker
pub(super) fn check_type_satisfies_bounds(
    concrete: &Type,
    bounds: &[GenericBound],
    _record_kind: bool,
    fun_name: &str,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    generic_types_by_name: &GenericArgs<'_>,
) -> Result<(), MetelError> {
    check_symbolic_row_entitlements(
        concrete,
        bounds,
        false,
        span,
        registry,
        current_module,
        generic_types_by_name,
    )?;
    // RFC-0243 (row-bounds legality-4): every type meets a row bound through its interface row,
    // its public fields, the same in every module; `where ..T: A` (RFC-0254) walks the same row.
    if bounds
        .iter()
        .any(|bound| !matches!(bound, GenericBound::Aspect(_)))
    {
        let record_fields = extracted_row(concrete, registry, current_module, span);
        for bound in bounds {
            if let GenericBound::Row(row) = bound
                && row.anonymous
            {
                check_anonymous_row_argument(concrete, span)?;
            }
            match bound {
                GenericBound::Row(row) => check_positive_row_bound(
                    &record_fields,
                    Some(concrete),
                    row,
                    span,
                    registry,
                    current_module,
                    generic_types_by_name,
                )?,
                GenericBound::AllFields {
                    aspects, except, ..
                } => check_all_fields(
                    &record_fields,
                    aspects,
                    except,
                    fun_name,
                    span,
                    registry,
                    current_module,
                )?,
                GenericBound::Aspect(_) => {}
            }
        }
    }

    if let Type::Dyn {
        aspect, aspect_id, ..
    } = concrete
    {
        for bound in bounds.iter().filter_map(GenericBound::aspect_name) {
            if registry.erased_aspect_supports_bound(current_module, aspect, *aspect_id, bound) {
                continue;
            }
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "`{concrete}` does not supply the full `{bound}` interface required by `{fun_name}`"
                ),
                span,
            ));
        }
        return Ok(());
    }

    let type_name = match concrete {
        Type::Named(n, ..) => n.clone(),
        Type::Array(elem) => {
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                if !registry.type_satisfies_aspect(current_module, concrete, aspect) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!(
                            "`{concrete}` does not implement `{aspect}` (required by `{fun_name}`)\n       hint: arrays implement `{aspect}` only when their element type `{elem}` does"
                        ),
                        span,
                    ));
                }
            }
            return Ok(());
        }
        Type::SizedArray(elem, _) => {
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                if !registry.type_satisfies_aspect(current_module, concrete, aspect) {
                    let message = if registry.is_copy_aspect(current_module, aspect) {
                        format!(
                            "`{concrete}` does not implement `{aspect}` (required by `{fun_name}`)\n       hint: fixed-size arrays implement `{aspect}` only when their element type `{elem}` does"
                        )
                    } else {
                        format!(
                            "`{concrete}` does not implement `{aspect}` (required by `{fun_name}`)"
                        )
                    };
                    return Err(MetelError::type_error(TypeErrorCode::T0012, message, span));
                }
            }
            return Ok(());
        }
        Type::Reference(_) | Type::MutReference(_) | Type::Fun(..) => {
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                if !registry.type_satisfies_aspect(current_module, concrete, aspect) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!(
                            "`{concrete}` does not implement `{aspect}` (required by `{fun_name}`)"
                        ),
                        span,
                    ));
                }
            }
            return Ok(());
        }
        // RFC-0211: a residual satisfies a bound only by the rules of its own section; a bound it fails is `T0012`
        // with the cause named.
        Type::Residual { brand, .. } => {
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                if !registry.type_satisfies_aspect(current_module, concrete, aspect) {
                    let note = registry.residual_unsatisfied_note(current_module, brand, aspect);
                    let note = if note.is_empty() {
                        String::new()
                    } else {
                        format!("\n       note: {note}")
                    };
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!(
                            "`{concrete}` does not implement `{aspect}` (required by `{fun_name}`){note}"
                        ),
                        span,
                    ));
                }
            }
            return Ok(());
        }
        Type::Record(_) | Type::OpenRecord { .. } | Type::SymbolicRow { .. } => {
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                if !registry.type_satisfies_aspect(current_module, concrete, aspect) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!(
                            "`{concrete}` does not implement `{aspect}` (required by `{fun_name}`)\n       hint: an anonymous record satisfies the auto-derived aspects field-wise, and an aspect only through an `extend` on a record target whose row it has (`extend<R: {{ .. }}> {{ ..R }}: {aspect}`); otherwise declare a `struct` and implement `{aspect}` there"
                        ),
                        span,
                    ));
                }
            }
            return Ok(());
        }
        other => match super::super::inference::primitive_type_name(other) {
            Some(n) => n,
            None => return Ok(()),
        },
    };
    for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
        if !registry.type_satisfies_aspect(current_module, concrete, aspect) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!("`{type_name}` does not implement `{aspect}` (required by `{fun_name}`)"),
                span,
            ));
        }
    }
    Ok(())
}

/// Check that a concrete type does NOT satisfy a set of negative bounds.
#[allow(clippy::too_many_arguments)] // mirrors check_type_satisfies_bounds' parameter list
pub(super) fn check_type_does_not_satisfy_bound(
    concrete: &Type,
    neg_bounds: &[GenericBound],
    _record_kind: bool,
    fun_name: &str,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    generic_types_by_name: &GenericArgs<'_>,
) -> Result<(), MetelError> {
    check_symbolic_row_entitlements(
        concrete,
        neg_bounds,
        true,
        span,
        registry,
        current_module,
        generic_types_by_name,
    )?;
    // RFC-0243: a negative row bound, too, sees only the interface row.
    if neg_bounds
        .iter()
        .any(|bound| matches!(bound, GenericBound::Row(_)))
    {
        let record_fields = extracted_row(concrete, registry, current_module, span);
        for bound in neg_bounds {
            if let GenericBound::Row(row) = bound {
                check_negative_row_bound(
                    &record_fields,
                    concrete,
                    row,
                    span,
                    registry,
                    current_module,
                    generic_types_by_name,
                )?;
            }
        }
    }

    // Unlike `check_type_satisfies_bounds` above, this doesn't need a per-shape
    // hint message (the negative-bound loop below never had one, even for
    // `Type::Named`) — only a display string, so every structural shape can
    // share one arm via `Type`'s own `Display` impl. Without these arms, any
    // `concrete` that isn't `Type::Named` or a recognized primitive — every
    // tuple, array, record, reference, and function type — fell through to
    // `None => return Ok(())` below and skipped the aspect check entirely
    // (#632). Observable today for tuples, fixed-size arrays, and shared
    // references, which really are `Copy` — a `T: !Copy` bound silently
    // accepted them. Records and function types aren't classified `Copy` by
    // `type_satisfies_aspect` either way (confirmed: the positive `T: Copy`
    // path already rejects both), so this closes the same hole for whichever
    // aspect they do end up satisfying, without changing today's behavior for
    // either shape.
    let type_name = match concrete {
        Type::Named(n, ..) => n.clone(),
        Type::Array(_)
        | Type::SizedArray(_, _)
        | Type::Reference(_)
        | Type::MutReference(_)
        | Type::Fun(..)
        | Type::Record(_) => concrete.to_string(),
        other => match super::super::inference::primitive_type_name(other) {
            Some(n) => n,
            None => return Ok(()),
        },
    };
    for aspect in neg_bounds.iter().filter_map(GenericBound::aspect_name) {
        if registry.type_satisfies_aspect(current_module, concrete, aspect) {
            if aspect == "Deinit" && registry.type_is_copy(current_module, concrete) {
                continue;
            }
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "`{type_name}` implements `{aspect}`; `!{aspect}` bound not satisfied (required by `{fun_name}`)"
                ),
                span,
            ));
        }
    }
    Ok(())
}

/// Check negative bounds via the TypeVar-keyed registry (module-local, same
/// lifetime as `fun_bounds`).
pub(super) fn check_fun_call_neg_bounds(
    fun_name: &str,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    let bounds_map = registry.neg_fun_bounds_for(fun_name);
    let record_kinds = registry.fun_record_kinds_for(fun_name);
    let generic_types_by_name = GenericArgs::none();
    for (tv, concrete) in var_to_type {
        let bounds = bounds_map
            .and_then(|map| map.get(tv))
            .map_or(&[][..], Vec::as_slice);
        let record_kind = record_kinds
            .and_then(|map| map.get(tv))
            .copied()
            .unwrap_or(false);
        if bounds.is_empty() && !record_kind {
            continue;
        }
        check_type_does_not_satisfy_bound(
            concrete,
            bounds,
            record_kind,
            fun_name,
            span,
            registry,
            current_module,
            &generic_types_by_name,
        )?;
    }
    Ok(())
}

/// Check negative bounds carried ON a scheme (`TypeScheme::neg_bounds`,
/// positional per quantified var). Handles imported/prelude schemes whose
/// TypeVar-keyed `neg_fun_bounds` registry entry may not exist locally.
pub(super) fn check_scheme_neg_bounds(
    fun_name: &str,
    scheme: &TypeScheme,
    var_to_type: &HashMap<TypeVar, Type>,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
    spans: &BindingSpans,
) -> Result<(), MetelError> {
    let generic_types_by_name = GenericArgs::from_scheme(scheme, var_to_type, spans);
    for (index, tv) in scheme.quantified_vars.iter().enumerate() {
        let bounds = scheme.neg_bounds.get(index).map_or(&[][..], Vec::as_slice);
        let record_kind = scheme.record_kinds.get(index).copied().unwrap_or(false);
        if bounds.is_empty() && !record_kind {
            continue;
        }
        let Some(concrete) = var_to_type.get(tv) else {
            continue;
        };
        check_type_does_not_satisfy_bound(
            concrete,
            bounds,
            record_kind,
            fun_name,
            span,
            registry,
            current_module,
            &generic_types_by_name,
        )?;
    }
    Ok(())
}

/// For each bare type parameter in `params` that receives two or more function-typed arguments, the
/// parameter bound to the join of those arguments: the strongest call capability and mutation, and `Copy` only
/// if every one is. A parameter that receives one function value, or other types, is left to unification.
fn join_function_arguments(params: &[InferType], arg_types: &[&Type]) -> Substitution {
    use crate::data::types::{CallMultiplicity, CallMutation, UseMultiplicity};
    let mut joined: Vec<(TypeVar, Type, usize)> = Vec::new();
    for (param, arg) in params.iter().zip(arg_types.iter()) {
        let (InferType::Var(var), Type::Fun(arg_params, ret, call, usage, mutation)) =
            (param, *arg)
        else {
            continue;
        };
        match joined.iter_mut().find(|(seen, ..)| seen == var) {
            None => joined.push((*var, (*arg).clone(), 1)),
            Some((_, Type::Fun(params, _, j_call, j_use, j_mutation), count)) => {
                if params.len() != arg_params.len() {
                    continue;
                }
                if *call == CallMultiplicity::Once {
                    *j_call = CallMultiplicity::Once;
                }
                if *usage == UseMultiplicity::Move {
                    *j_use = UseMultiplicity::Move;
                }
                if *mutation == CallMutation::Mutating {
                    *j_mutation = CallMutation::Mutating;
                }
                let _ = ret;
                *count += 1;
            }
            Some(_) => {}
        }
    }
    let mut subst = Substitution::new();
    for (var, ty, count) in joined {
        if count > 1 {
            subst.bind(var, type_to_infer(&ty));
        }
    }
    subst
}

/// A scheme's renaming as a substitution, for types written in the scheme's own variables.
fn renaming_substitution(renaming: &HashMap<TypeVar, TypeVar>) -> Substitution {
    let mut substitution = Substitution::new();
    for (from, to) in renaming {
        substitution.bind(*from, InferType::Var(*to));
    }
    substitution
}

/// A written type argument (`f::<U>`, `Pair::<U>(..)`) as a type. In a generic body rebuilt for a
/// call, a type parameter of that body is its fresh variable, solved through the body's
/// substitution (RFC-0282, metel-core#2482).
fn explicit_type_argument(
    te: &crate::data::ast::TypeExpr,
    span: &Span,
    ctx: &ConstructCtx,
) -> Result<Type, MetelError> {
    super::super::conversions::resolved_to_type(&ctx.type_expr_to_infer_ctx(te), ctx.subst, span)
}

/// The types a call passes for `scheme`'s evidence parameters, read from the call's instantiation
/// (RFC-0282 decision 1, metel-core#2482). Inference rejects a call that does not name one, so a
/// missing type here is an internal error.
fn evidence_type_arguments(
    scheme: &TypeScheme,
    var_map: &HashMap<TypeVar, Type>,
    span: &Span,
) -> Result<Vec<Type>, MetelError> {
    scheme
        .evidence_positions()
        .into_iter()
        .map(|position| {
            scheme
                .quantified_vars
                .get(position)
                .and_then(|var| var_map.get(var))
                .cloned()
                .ok_or_else(|| {
                    MetelError::internal(format!(
                        "a call at {}:{}:{} does not name the type of an evidence parameter",
                        span.filename, span.line, span.col
                    ))
                })
        })
        .collect()
}

pub(super) fn instantiate_scheme_for_call(
    scheme: &TypeScheme,
    arg_types: &[&Type],
    span: &Span,
    type_var_gen: &mut TypeVarGenerator,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(Type, HashMap<TypeVar, Type>), MetelError> {
    let (instance, renaming) = type_engine::instantiate_with_renaming(scheme, type_var_gen);

    let InferType::Fun(params, ret, call_mult, use_mult, call_mutation) = instance else {
        return Err(MetelError::internal("scheme type is not a function"));
    };

    // A bare type parameter that several function values flow into takes the strongest capability among
    // them, whichever argument comes first (closures legality-18).
    let mut subst = join_function_arguments(&params, arg_types);
    for (param, arg_ty) in params.iter().zip(arg_types.iter()) {
        let arg_infer = type_to_infer(arg_ty);
        let applied = subst.apply(param);
        let s = registry
            .dyn_arguments_from_impl(current_module, &arg_infer, &applied)
            .or_else(|| type_engine::unify_dyn_boundary(&arg_infer, &applied))
            .or_else(|| registry.callable_object_boundary(current_module, &arg_infer, &applied))
            .unwrap_or_else(|| {
                type_engine::unify_expected_found(&applied, &arg_infer, registry, current_module)
            })
            .map_err(|_| {
                MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!("argument type mismatch: expected `{applied}`, got `{arg_infer}`"),
                    span,
                )
            })?;
        // RFC-0219: `unify` accepts a move-only function where a `copy` one is expected (the orientation of a
        // scheme check is not fixed there), so the first-order requirement is checked here, where the
        // expected parameter and the actual argument are known.
        if let (
            InferType::Fun(_, _, _, crate::data::types::UseMultiplicity::Copy, _),
            InferType::Fun(_, _, _, crate::data::types::UseMultiplicity::Move, _),
        ) = (&applied, &arg_infer)
        {
            return Err(super::copy_requirement_error(&applied, &arg_infer, span));
        }
        subst = subst.compose(&s);
    }

    // RFC-0082 backfill: for each projection in the scheme, resolve the base
    // type param to a concrete type and bind the projection's placeholder var
    // to the concrete associated type from the impl.
    for proj in scheme.assoc_projections.iter().flatten() {
        let (base_pos, aspect, assoc, placeholder_tv) = proj;
        let base_orig = scheme.quantified_vars[*base_pos];
        let fresh_base = renaming.get(&base_orig).copied().unwrap_or(base_orig);
        let renamed = renaming_substitution(&renaming);
        let arguments = type_engine::projection_bound_arguments(scheme, *base_pos, aspect, |ty| {
            subst.apply(&renamed.apply(ty))
        });
        if let base @ InferType::Named(..) = subst.apply(&InferType::Var(fresh_base))
            && let Ok(base) = infer_type_to_type(&base, &Span::new(0, 0, ""))
            && let Some(concrete_ty) = registry.impl_assoc_type_of(
                current_module,
                &base,
                aspect,
                arguments.as_deref(),
                assoc,
            )
            && let Some(fresh_placeholder) = renaming.get(placeholder_tv)
        {
            subst.bind(*fresh_placeholder, InferType::Concrete(concrete_ty));
        }
    }

    backfill_assoc_eq_parameters(scheme, &renaming, &mut subst, registry, current_module);

    // RFC-0121 §2 backfill: derive each decomposition equation's `Rest` from `R`.
    backfill_row_remainders(
        scheme,
        &renaming,
        &mut subst,
        span,
        registry,
        current_module,
    )?;
    // RFC-0037 backfill: for each opaque-return quantified var, bind its fresh
    // copy to the concrete type recorded at definition time. This lets the
    // `infer_type_to_type` calls below succeed using the known concrete type
    // rather than requiring ordinary substitution to have resolved it.
    for (i, opaque) in scheme.opaque_returns.iter().enumerate() {
        if let Some((_aspect, concrete_ty)) = opaque
            && let Some(&orig_tv) = scheme.quantified_vars.get(i)
            && let Some(&fresh_tv) = renaming.get(&orig_tv)
        {
            subst.bind(fresh_tv, InferType::Concrete(concrete_ty.clone()));
        }
    }

    let concrete_params: Vec<Type> = params
        .iter()
        .map(|p| infer_type_to_type(&subst.apply(p), span))
        .collect::<Result<_, _>>()?;
    let concrete_ret = infer_type_to_type(
        &registry.resolve_row_views(current_module, &subst.apply(&ret)),
        span,
    )?;

    // Build original-quantified-var → concrete-type mapping for bound checking.
    let mut var_to_concrete: HashMap<TypeVar, Type> = HashMap::new();
    for (orig_var, fresh_var) in &renaming {
        if let Ok(t) = infer_type_to_type(&subst.apply(&InferType::Var(*fresh_var)), span) {
            var_to_concrete.insert(*orig_var, t);
        }
    }

    Ok((
        Type::Fun(
            concrete_params,
            Box::new(concrete_ret),
            call_mult,
            use_mult,
            call_mutation,
        ),
        var_to_concrete,
    ))
}

/// A type parameter only an associated-type equality names (`get<C, F: Step<Out = C>>`) takes the
/// associated type of the implementation its base resolved to at the call: `get(&Show())` gives `C`
/// `Show`'s `Step::Out` (metel-core#2376). A parameter the arguments already fixed is left for the
/// equality check.
fn backfill_assoc_eq_parameters(
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    subst: &mut Substitution,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) {
    for (base, equalities) in scheme
        .quantified_vars
        .iter()
        .zip(&scheme.assoc_eq_constraints)
    {
        let Some(&fresh_base) = renaming.get(base) else {
            continue;
        };
        let base @ InferType::Named(..) = subst.apply(&InferType::Var(fresh_base)) else {
            continue;
        };
        let Ok(base) = infer_type_to_type(&base, &Span::new(0, 0, "")) else {
            continue;
        };
        for (aspect, assoc, expected) in equalities {
            let InferType::Var(parameter) = expected else {
                continue;
            };
            let Some(&fresh_parameter) = renaming.get(parameter) else {
                continue;
            };
            if !matches!(
                subst.apply(&InferType::Var(fresh_parameter)),
                InferType::Var(_)
            ) {
                continue;
            }
            if let Some(actual) =
                registry.impl_assoc_type_of(current_module, &base, aspect, None, assoc)
            {
                subst.bind(fresh_parameter, InferType::Concrete(actual));
            }
        }
    }
}

/// RFC-0121 §2 (row decomposition): once a call has resolved `R` of a
/// `where R = { labels.., ..Rest }` equation to a closed record, `Rest` *is* that
/// record minus `labels`. Unifies the derived record with whatever `Rest` already
/// is -- unresolved (the usual case) simply binds it, while a conflicting
/// annotation (`let r: Session<{ other: i64 }> := authenticate(s)`) is rejected.
///
/// An `R` whose fields aren't structurally known here (still a type variable, or
/// not a record) leaves `Rest` alone, same as `check_width_subtyping`'s skip.
pub(super) fn backfill_row_remainders(
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    subst: &mut Substitution,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    // Quantifier order is not dependency order. A chain of n equations needs
    // at most n passes, including intermediates absent from the signature.
    for _ in 0..scheme.row_remainders.len() {
        backfill_row_remainders_pass(scheme, renaming, subst, span, registry, current_module)?;
    }
    Ok(())
}

fn backfill_row_remainders_pass(
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    subst: &mut Substitution,
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    for (i, (r_pos, removed)) in scheme
        .row_remainders
        .iter()
        .enumerate()
        .flat_map(|(index, equations)| equations.iter().map(move |equation| (index, equation)))
    {
        let (Some(&rest_orig), Some(&r_orig)) = (
            scheme.quantified_vars.get(i),
            scheme.quantified_vars.get(*r_pos),
        ) else {
            continue;
        };
        let (Some(&fresh_rest), Some(&fresh_r)) = (renaming.get(&rest_orig), renaming.get(&r_orig))
        else {
            continue;
        };
        let Ok(r_ty) = infer_type_to_type(&subst.apply(&InferType::Var(fresh_r)), span) else {
            continue;
        };
        let Some(fields) = structural_fields_for_row_check(&r_ty, registry, current_module, span)
        else {
            continue;
        };
        let mut remaining: Vec<(String, Type)> = fields
            .into_iter()
            .filter(|(label, _)| !removed.contains(label))
            .collect();
        remaining.sort_by(|a, b| crate::data::types::label_cmp(&a.0, &b.0));
        let derived = type_to_infer(&Type::with_row_tail(
            remaining,
            r_ty.row_tail().cloned().map(Box::new),
        ));
        let s = type_engine::unify(&subst.apply(&InferType::Var(fresh_rest)), &derived).map_err(
            |_| {
                MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!(
                        "row decomposition mismatch: `{r_ty}` minus {} does not match the \
                         expected remainder (RFC-0121 §2)",
                        removed
                            .iter()
                            .map(|l| format!("`{l}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    span,
                )
            },
        )?;
        *subst = subst.compose(&s);
    }
    Ok(())
}

pub(super) fn instantiate_scheme_with_turbofish(
    scheme: &TypeScheme,
    explicit_types: &[Type],
    span: &Span,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(Type, HashMap<TypeVar, Type>), MetelError> {
    if explicit_types.len() != scheme.quantified_vars.len() {
        return Err(MetelError::type_error(
            TypeErrorCode::T0004,
            format!(
                "expected {} type argument(s), got {}",
                scheme.quantified_vars.len(),
                explicit_types.len()
            ),
            span,
        ));
    }
    let mut subst = Substitution::new();
    let mut var_to_concrete: HashMap<TypeVar, Type> = HashMap::new();
    for (&qvar, concrete_ty) in scheme.quantified_vars.iter().zip(explicit_types.iter()) {
        subst.bind(qvar, type_to_infer(concrete_ty));
        var_to_concrete.insert(qvar, concrete_ty.clone());
    }
    // RFC-0082 backfill: bind projection placeholder vars to their concrete associated types.
    for proj in scheme.assoc_projections.iter().flatten() {
        let (base_pos, aspect, assoc, placeholder_tv) = proj;
        let arguments = type_engine::projection_bound_arguments(scheme, *base_pos, aspect, |ty| {
            subst.apply(ty)
        });
        if let Some(base @ Type::Named(..)) =
            var_to_concrete.get(&scheme.quantified_vars[*base_pos])
            && let Some(concrete_ty) = registry.impl_assoc_type_of(
                current_module,
                base,
                aspect,
                arguments.as_deref(),
                assoc,
            )
        {
            subst.bind(*placeholder_tv, InferType::Concrete(concrete_ty));
        }
    }
    // RFC-0037 backfill: bind opaque-return vars to their concrete types.
    for (i, opaque) in scheme.opaque_returns.iter().enumerate() {
        if let Some((_aspect, concrete_ty)) = opaque
            && let Some(&orig_tv) = scheme.quantified_vars.get(i)
        {
            subst.bind(orig_tv, InferType::Concrete(concrete_ty.clone()));
        }
    }
    let instantiated = subst.apply(&scheme.ty);
    let concrete_ty = infer_type_to_type(&instantiated, span)?;
    Ok((concrete_ty, var_to_concrete))
}

/// Instantiate a scheme by unifying its return type with `expected_ret`.
/// Used for zero-arg generic constructors (e.g. `List::new()`) where T cannot
/// be inferred from arguments but is known from the enclosing let annotation.
pub(super) fn instantiate_scheme_with_expected_ret(
    scheme: &TypeScheme,
    arg_types: &[&Type],
    expected_ret: &Type,
    span: &Span,
    type_var_gen: &mut TypeVarGenerator,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(Type, HashMap<TypeVar, Type>), MetelError> {
    let (instance, renaming) = type_engine::instantiate_with_renaming(scheme, type_var_gen);
    let InferType::Fun(params, ret, call_mult, use_mult, call_mutation) = instance else {
        return Err(MetelError::internal("scheme type is not a function"));
    };
    let mut subst = Substitution::new();
    for (param, arg_ty) in params.iter().zip(arg_types.iter()) {
        let applied = subst.apply(param);
        // `unify` accepts a `dyn Aspect`/concrete-type pairing as a coercion
        // (RFC-0008 §6) -- see the comment in `instantiate_scheme_for_call`.
        let s = type_engine::unify_expected_found(
            &applied,
            &type_to_infer(arg_ty),
            registry,
            current_module,
        )
        .map_err(|_| {
            MetelError::type_error(TypeErrorCode::T0001, "argument type mismatch", span)
        })?;
        subst = subst.compose(&s);
    }
    let applied_ret = subst.apply(&ret);
    let s = type_engine::unify(&applied_ret, &type_to_infer(expected_ret)).map_err(|_| {
        MetelError::type_error(
            TypeErrorCode::T0001,
            "return type does not match annotation",
            span,
        )
    })?;
    subst = subst.compose(&s);
    // RFC-0082 backfill: bind projection placeholder vars to their concrete associated types.
    for proj in scheme.assoc_projections.iter().flatten() {
        let (base_pos, aspect, assoc, placeholder_tv) = proj;
        let base_orig = scheme.quantified_vars[*base_pos];
        let fresh_base = renaming.get(&base_orig).copied().unwrap_or(base_orig);
        let renamed = renaming_substitution(&renaming);
        let arguments = type_engine::projection_bound_arguments(scheme, *base_pos, aspect, |ty| {
            subst.apply(&renamed.apply(ty))
        });
        if let base @ InferType::Named(..) = subst.apply(&InferType::Var(fresh_base))
            && let Ok(base) = infer_type_to_type(&base, &Span::new(0, 0, ""))
            && let Some(concrete_ty) = registry.impl_assoc_type_of(
                current_module,
                &base,
                aspect,
                arguments.as_deref(),
                assoc,
            )
            && let Some(fresh_placeholder) = renaming.get(placeholder_tv)
        {
            subst.bind(*fresh_placeholder, InferType::Concrete(concrete_ty));
        }
    }
    // RFC-0121 §2 backfill: derive each decomposition equation's `Rest` from `R`.
    backfill_row_remainders(
        scheme,
        &renaming,
        &mut subst,
        span,
        registry,
        current_module,
    )?;
    // RFC-0037 backfill: bind opaque-return vars to their concrete types.
    for (i, opaque) in scheme.opaque_returns.iter().enumerate() {
        if let Some((_aspect, concrete_ty)) = opaque
            && let Some(&orig_tv) = scheme.quantified_vars.get(i)
            && let Some(&fresh_tv) = renaming.get(&orig_tv)
        {
            subst.bind(fresh_tv, InferType::Concrete(concrete_ty.clone()));
        }
    }
    let concrete_params: Vec<Type> = params
        .iter()
        .map(|p| infer_type_to_type(&subst.apply(p), span))
        .collect::<Result<_, _>>()?;
    let concrete_ret = infer_type_to_type(&subst.apply(&ret), span)?;
    let mut var_to_concrete: HashMap<TypeVar, Type> = HashMap::new();
    for (orig_var, fresh_var) in &renaming {
        if let Ok(t) = infer_type_to_type(&subst.apply(&InferType::Var(*fresh_var)), span) {
            var_to_concrete.insert(*orig_var, t);
        }
    }
    Ok((
        Type::Fun(
            concrete_params,
            Box::new(concrete_ret),
            call_mult,
            use_mult,
            call_mutation,
        ),
        var_to_concrete,
    ))
}
