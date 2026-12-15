use super::patterns::infer_pattern;
use super::{
    AspectMethod, AssocResolveCtx, Decl, Expr, FunDecl, FunGeneralization, GenericBound, HashMap,
    InferContext, InferType, MetelError, NativeFunTyResult, Polarity, Substitution, Type,
    TypeErrorCode, TypeExpr, TypeVar, ann_to_infer, aspect_impl_method_signature_matches,
    build_assoc_projection_map, check_copy_impl_eligibility, closed_nominal_target,
    collect_fun_assoc_eq_constraints, collect_fun_row_exclusions, collect_fun_type_var_bounds,
    collect_fun_type_var_bounds_in_scope, collect_fun_type_var_record_kinds,
    collect_negative_fun_type_var_bounds, collect_open_record_param_vars,
    collect_open_record_param_vars_with, constrain_at_declared_boundary, dyn_array_elem_ann,
    free_vars, fun_generic_map, generalize, infer_block, infer_dyn_array_literal, infer_expr,
    infer_stmt, infer_type_to_type, native_fun_ty, open_record_param_narrows,
    open_record_param_remainders, open_record_param_type, open_record_row_tail,
    primitive_type_from_name, type_expr_to_infer_with_assoc_ctx, type_expr_to_infer_with_ctx,
    type_expr_to_infer_with_generics, type_expr_to_infer_with_generics_and_self,
    type_expr_to_infer_with_self, type_to_infer,
};
use crate::pipeline::type_checking::type_engine::{
    AspectTypeArguments, RowDecompositions, merge_aspect_arguments,
};
use std::collections::HashSet;

// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
// arch-implements: ["arch.type-construction.requirement-9"]
// arch-implements: ["arch.type-inference.requirement-5"]
pub(super) fn infer_decl(
    decl: &Decl,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    match decl {
        Decl::Let(ld) => {
            let val_ty = if let (Expr::Array(elems, arr_span), Some(elem_ann)) =
                (&ld.value, ld.type_ann.as_ref().and_then(dyn_array_elem_ann))
            {
                let elem_ty = ann_to_infer(elem_ann, ctx);
                infer_dyn_array_literal(elems, &elem_ty, arr_span, ctx, fun_generalizations)?
            } else if let (Expr::RecordLiteral { spread: None, .. }, Some(ann)) =
                (&ld.value, &ld.type_ann)
            {
                let expected = ann_to_infer(ann, ctx);
                super::infer_annotated_dyn_fields(&ld.value, &expected, ctx, fun_generalizations)?
            } else {
                infer_expr(&ld.value, ctx, fun_generalizations)?
            };
            if ld.type_ann.is_none() {
                defer_closure_checks(&ld.value, ctx);
            }
            if let Expr::Closure { span, .. } = &ld.value {
                ctx.record_let_literal(ld.span.clone(), ld.name.clone(), span.clone());
            }
            // RFC-0137 slice 2: a `let n := h.name;` initializer partially moves a
            // struct field, narrowing `h` for the rest of the block.
            ctx.note_consumed_infer(&ld.value);
            let bound_ty = if let Some(ann) = &ld.type_ann {
                let declared = ann_to_infer(ann, ctx);
                ctx.record_definition_binding_type(ld.span.clone(), declared.clone());
                // RFC-0053 §4 (metel-core#757): `[T; N]` coerces to `T[]`,
                // never the reverse. `unify()` stays bidirectional for
                // Array/SizedArray -- it's shared by many symmetric/
                // structural unification call sites unrelated to
                // actual-vs-expected coercion checking, and an earlier
                // attempt that made it asymmetric there broke 5+ existing
                // fixtures (a match-pattern exhaustiveness case among them --
                // the array-literal bypass that attempt needed to add here,
                // to route around its own breaking change, itself broke a
                // *different* case by skipping `constrain_at_declared_boundary`
                // entirely for every array literal). So: check this one
                // direction explicitly and narrowly instead, skipped for a
                // literal (`[1, 2, 3]`) since a literal's Pass-1 type is
                // always `Array` regardless of context -- construction
                // validates a literal against its expected `[T; N]` shape
                // separately, and only a non-literal RHS (a plain identifier
                // already carrying a genuine `Array` type) is what this needs
                // to catch.
                if !matches!(&ld.value, Expr::Array(_, _))
                    && let (InferType::Array(_), InferType::SizedArray(_, n)) = (&val_ty, &declared)
                {
                    return Err(MetelError::type_error(
                        crate::data::error::TypeErrorCode::T0001,
                        format!(
                            "expected a fixed-size array of {n} element(s), got a dynamically-sized array"
                        ),
                        &ld.span,
                    ));
                }
                constrain_at_declared_boundary(ctx, val_ty.clone(), declared, ld.span.clone())
            } else {
                val_ty.clone()
            };
            // metel-core#736 / RFC-0138: a bare reference to an already-declared
            // generic function (`let alias = identity;`) is, for this purpose, the
            // same shape as a closure literal -- `identity` was already auto-
            // instantiated with fresh vars by the `ctx.lookup` inside `infer_expr`
            // above, so re-generalizing that (still fully free, since nothing else
            // constrained it) below reconstructs a scheme equivalent to `identity`'s
            // own, under `alias`'s name.
            let is_generic_fn_ref = matches!(&ld.value, Expr::Ident(name, _)
                if ctx.poly_scheme(name).is_some_and(|s| !s.quantified_vars.is_empty()));
            // RFC-0196: inference never invents polymorphism. A `let`-bound closure has one type,
            // fixed by its uses. Generalization at a `let` is kept for exactly two forms whose
            // polymorphism is written or declared: a bare reference to an already-generic function
            // (above), and a closure with a written open-record parameter, whose `..` is the user's
            // own row variable. If the resolved type still has free variables they are quantified
            // into a polymorphic scheme so each call site gets a fresh instantiation.
            let writes_open_row = match &ld.value {
                Expr::Closure { params, .. } => params
                    .iter()
                    .any(|p| p.type_ann.as_ref().is_some_and(names_open_row)),
                _ => false,
            };
            if (writes_open_row || is_generic_fn_ref) && ld.type_ann.is_none() {
                let solved = ctx.solve()?;
                let partial_subst = ctx.default_literal_vars(&solved);
                let resolved_ty = partial_subst.apply(&val_ty);
                // Against the environment as solved so far, not as it was before the initializer
                // was inferred (metel-core#1688).
                let mut env_fvs = ctx.env_free_vars_under(|ty| partial_subst.apply(ty));
                // Only the variables the annotation introduced are quantified: the types of the
                // closure's other parameters were inferred, so they stay one type.
                if let (Expr::Closure { params, .. }, InferType::Fun(param_tys, ..)) =
                    (&ld.value, &resolved_ty)
                {
                    for (param, ty) in params.iter().zip(param_tys) {
                        if !param.type_ann.as_ref().is_some_and(names_open_row) {
                            env_fvs.extend(free_vars(ty));
                        }
                    }
                }
                let scheme = generalize(resolved_ty.clone(), &env_fvs);
                if !scheme.quantified_vars.is_empty() {
                    ctx.bind_poly(&ld.name, scheme);
                    fun_generalizations.push(FunGeneralization {
                        name: ld.name.clone(),
                        span: ld.span.clone(),
                        fun_ty: resolved_ty,
                        env_fvs,
                        name_map: HashMap::new(),
                        bounds: HashMap::new(),
                        neg_bounds: HashMap::new(),
                        record_kinds: HashMap::new(),
                        assoc_projections: HashMap::new(),
                        assoc_eq: HashMap::new(),
                        aspect_arguments: AspectTypeArguments::new(),
                        opaque_returns: HashMap::new(),
                        row_remainders: HashMap::new(),
                        row_view_consumes: HashSet::new(),
                        open_row_params: HashSet::new(),
                        evidence_vars: Vec::new(),
                    });
                    return Ok(InferType::unit());
                }
            }
            // RFC-0196: a `let`-bound closure is no longer generalized, so inside a generic function its
            // parameter types come from Pass 1 facts that this interpreter's reconstruction of a generic
            // body does not keep (LIMIT-EVALUATION-001). The language infers them (closures legality-26);
            // requiring them written is an interim limit of this implementation (metel-core#2513, removed
            // by metel-core#2528). Say so at the definition rather than as an internal error when the
            // function is first instantiated.
            if ld.type_ann.is_none()
                && ctx.in_generic_body()
                && let Expr::Closure { params, .. } = &ld.value
                && let Some(param) = params.iter().find(|p| p.type_ann.is_none())
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0002,
                    format!(
                        "closure parameter `{}` of `{}` has no written type; inside a generic function this implementation cannot infer a closure parameter yet, so it must be annotated (metel-core#2528)",
                        param.name, ld.name
                    ),
                    &param.span,
                ));
            }
            // RFC-0196: a closure bound by a top-level `let` is determined by its own initializer.
            // Otherwise its type would come from whichever function the checker reaches first, a
            // signature read off other declarations.
            if ld.type_ann.is_none()
                && ctx.at_module_level()
                && matches!(&ld.value, Expr::Closure { .. })
            {
                let solved = ctx.solve()?;
                let partial_subst = ctx.default_literal_vars(&solved);
                if !free_vars(&partial_subst.apply(&val_ty)).is_empty() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0002,
                        format!(
                            "the type of `{}` is not determined by its initializer; annotate its parameters",
                            ld.name
                        ),
                        &ld.span,
                    ));
                }
            }
            // RFC-0196: remember a `let`-bound closure that stayed monomorphic, for the diagnostic that
            // names it when it is used at a second type.
            ctx.forget_monomorphic_closure(&ld.name);
            if ld.type_ann.is_none()
                && let Expr::Closure {
                    captures,
                    params,
                    body,
                    ..
                } = &ld.value
            {
                let mut bound: std::collections::BTreeSet<String> =
                    params.iter().map(|p| p.name.clone()).collect();
                let mut reads = std::collections::BTreeSet::new();
                let mut writes = std::collections::BTreeSet::new();
                let mut spans = HashMap::new();
                super::super::closure_uses::collect_closure_body_uses(
                    body,
                    &mut bound,
                    &mut reads,
                    &mut writes,
                    &mut spans,
                );
                let captures_nothing = captures.is_empty()
                    && !reads.union(&writes).any(|name| ctx.has_local_binding(name));
                ctx.remember_monomorphic_closure(&ld.name, captures_nothing);
            }
            ctx.bind_mono(&ld.name, bound_ty, false);
            Ok(InferType::unit())
        }
        Decl::LetPattern(decl) => {
            let value_ty = infer_expr(&decl.value, ctx, fun_generalizations)?;
            ctx.note_consumed_infer(&decl.value);
            let solved = ctx.solve()?.apply(&value_ty);
            let resolved = super::super::construction::resolve_nested_patterns(
                &decl.pattern,
                &solved,
                &super::patterns::InferPatternTypes(ctx),
            );
            infer_pattern(&resolved, &value_ty, decl.mutable, ctx)?;
            super::patterns::retain_nested_match_patterns(&resolved, ctx);
            Ok(InferType::unit())
        }
        Decl::Mut(md) => {
            let val_ty = if let (Expr::Array(elems, arr_span), Some(elem_ann)) =
                (&md.value, md.type_ann.as_ref().and_then(dyn_array_elem_ann))
            {
                let elem_ty = ann_to_infer(elem_ann, ctx);
                infer_dyn_array_literal(elems, &elem_ty, arr_span, ctx, fun_generalizations)?
            } else if let (Expr::RecordLiteral { spread: None, .. }, Some(ann)) =
                (&md.value, &md.type_ann)
            {
                let expected = ann_to_infer(ann, ctx);
                super::infer_annotated_dyn_fields(&md.value, &expected, ctx, fun_generalizations)?
            } else {
                infer_expr(&md.value, ctx, fun_generalizations)?
            };
            if md.type_ann.is_none() {
                defer_closure_checks(&md.value, ctx);
            }
            ctx.note_consumed_infer(&md.value);
            let bound_ty = if let Some(ann) = &md.type_ann {
                let declared = ann_to_infer(ann, ctx);
                ctx.record_definition_binding_type(md.span.clone(), declared.clone());
                // RFC-0053 §4 (metel-core#757): see the matching check in
                // `Decl::Let` above for the full rationale.
                if !matches!(&md.value, Expr::Array(_, _))
                    && let (InferType::Array(_), InferType::SizedArray(_, n)) = (&val_ty, &declared)
                {
                    return Err(MetelError::type_error(
                        crate::data::error::TypeErrorCode::T0001,
                        format!(
                            "expected a fixed-size array of {n} element(s), got a dynamically-sized array"
                        ),
                        &md.span,
                    ));
                }
                constrain_at_declared_boundary(ctx, val_ty, declared, md.span.clone())
            } else {
                val_ty
            };
            ctx.bind_mono(&md.name, bound_ty, true);
            Ok(InferType::unit())
        }
        Decl::Fun(fd) => {
            infer_fun_decl(fd, ctx, fun_generalizations)?;
            Ok(InferType::unit())
        }
        Decl::Struct(_) | Decl::Enum(_) | Decl::Aspect(_) => Ok(InferType::unit()),
        Decl::Impl(ib) => {
            if matches!(
                &ib.target_type,
                TypeExpr::Record(_) | TypeExpr::OpenRecord(..) | TypeExpr::RecordProjection { .. }
            ) {
                if ib.aspect_name.is_none() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        "anonymous records cannot have inherent methods; declare a `struct` if you need methods",
                        &ib.span,
                    ));
                }
                if let Some(aspect_name) = &ib.aspect_name {
                    if aspect_name == "Deinit" {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0001,
                            "anonymous records cannot implement `Deinit`; teardown logic requires a nominal type",
                            &ib.span,
                        ));
                    }
                    if ctx
                        .registry()
                        .aspect_declaring_module(aspect_name)
                        .is_some_and(|module| module.as_slice() != ctx.current_module_path())
                    {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0014,
                            format!(
                                "`{aspect_name}` is not local to this module and cannot be implemented for an anonymous record; declare a `struct` and implement it there"
                            ),
                            &ib.span,
                        ));
                    }
                }
            }
            // Structural blanket impl targets (`T[]`) have no nominal head. As in
            // construction, keep a nominal target name only when one exists; generic
            // structural impl bodies are inferred against their own type-parameter map.
            crate::pipeline::type_checking::reject_unregisterable_impl_target(ib)?;
            // Same classification as construction, but keyed on the *last*
            // segment — inference's registries are, and unifying the spelling
            // would change what they look up.
            let target_name = crate::pipeline::type_checking::impl_target_head(&ib.target_type)
                .map(|name| name.rsplit("::").next().unwrap_or(name).to_string())
                .unwrap_or_default();
            if let Some(aspect_name) = &ib.aspect_name {
                super::check_aspect_row_arguments(ib, aspect_name, ctx)?;
            }
            if ib.polarity == Polarity::Positive
                && let Some(aspect_name) = &ib.aspect_name
            {
                if ctx
                    .registry()
                    .is_copy_aspect(ctx.current_module_path(), aspect_name)
                {
                    check_copy_impl_eligibility(ib, &target_name, ctx)?;
                } else if ib.from_clause && aspect_name == "Clone" {
                    // `derives Clone` (RFC-0207): every field must be `Clone`, judged at the field.
                    super::check_fields_have_aspect(ib, &target_name, ctx, "Clone")?;
                }
                // An exclusion the aspect's declaration states (`aspect A: !B`, RFC-0213 section 3): a
                // closed nominal target that already has the other aspect cannot be granted this one.
                if let Some(concrete_target) = closed_nominal_target(ib, &target_name) {
                    for partner in ctx
                        .registry()
                        .exclusion_partners(ctx.current_module_path(), aspect_name)
                    {
                        if ctx.registry().type_satisfies_aspect(
                            ctx.current_module_path(),
                            &concrete_target,
                            &partner,
                        ) {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0001,
                                format!(
                                    "`{target_name}` cannot implement both `{aspect_name}` and `{partner}`"
                                ),
                                &ib.span,
                            ));
                        }
                    }
                }
            }
            let mut inherited_defaults = vec![];
            // A negative impl (RFC-0081, issue #264) is a declaration of
            // non-implementation, not a real impl with missing overrides — it must
            // not be required to provide the aspect's methods, nor inherit its
            // default bodies. The parser already enforces `ib.methods.is_empty()`
            // for a negative impl; without this guard that empty method list would
            // otherwise look exactly like every required method being missing.
            if ib.polarity == Polarity::Positive
                && let Some(aspect_name) = &ib.aspect_name
            {
                if let Some(methods) = ctx.aspect_method_defs(aspect_name).cloned() {
                    let provided: std::collections::HashSet<&str> =
                        ib.methods.iter().map(|m| m.name.as_str()).collect();
                    let declared: std::collections::HashSet<&str> =
                        methods.iter().map(|m| m.name.as_str()).collect();
                    let provided_assoc: std::collections::HashSet<&str> =
                        ib.assoc_type_defs.iter().map(|d| d.name.as_str()).collect();
                    let missing_assoc_type = ctx
                        .registry()
                        .aspect_assoc_type_decls(aspect_name)
                        .is_some_and(|decls| {
                            decls
                                .iter()
                                .any(|decl| !provided_assoc.contains(decl.name.as_str()))
                        });
                    for method in &ib.methods {
                        let declared_method = methods
                            .iter()
                            .find(|declared_method| declared_method.name == method.name);
                        if !declared.contains(method.name.as_str()) {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0001,
                                format!(
                                    "`{}::{}` is not declared by aspect `{}`; put it in an inherent `extend {}` block instead",
                                    target_name, method.name, aspect_name, target_name
                                ),
                                &method.span,
                            ));
                        }
                        if !missing_assoc_type
                            && !declared_method.is_some_and(|declared_method| {
                                aspect_impl_method_signature_matches(
                                    method,
                                    declared_method,
                                    ib,
                                    aspect_name,
                                    &target_name,
                                    ctx,
                                )
                            })
                        {
                            // An omitted return type is `()` (RFC-0193), never the aspect's.
                            let omitted_return = (method.return_type.is_none()
                                && declared_method
                                    .is_some_and(|declared| declared.return_type.is_some()))
                            .then(|| {
                                format!(
                                    ": `{}` has no return type, so it returns `()`, but the aspect declares one; write it after the parameter list",
                                    method.name
                                )
                            });
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0012,
                                format!(
                                    "`{}::{}` does not match the signature declared by aspect `{}`{}",
                                    target_name,
                                    method.name,
                                    aspect_name,
                                    omitted_return.unwrap_or_default()
                                ),
                                &method.span,
                            ));
                        }
                    }
                    for method in methods {
                        if provided.contains(method.name.as_str()) {
                            continue;
                        }
                        if method.default_body.is_none() {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0012,
                                format!(
                                    "`{}` does not implement `{}::{}` required by aspect `{}`",
                                    target_name, target_name, method.name, aspect_name
                                ),
                                &ib.span,
                            ));
                        }
                        inherited_defaults.push(method);
                    }
                }
                // RFC-0082 §2: check that the impl defines all associated types
                // declared by the aspect. §1.1: if the declaration has a bound,
                // the concrete binding must satisfy it.
                // TODO(#241): generic impls are skipped above; assoc-type
                // completeness for blanket impls is #241's job.
                if let Some(assoc_decls) = ctx.aspect_assoc_type_decls(aspect_name).cloned() {
                    let provided_assoc: std::collections::HashMap<&str, &TypeExpr> = ib
                        .assoc_type_defs
                        .iter()
                        .map(|d| (d.name.as_str(), &d.ty))
                        .collect();
                    for decl in &assoc_decls {
                        if let Some(concrete_ty_expr) = provided_assoc.get(decl.name.as_str()) {
                            // §1.1: if the declaration has a bound, check the
                            // concrete binding satisfies it.
                            for bound in &decl.bounds {
                                if let Some(bound_aspect) = bound.aspect_name()
                                    && bound.polarity == Polarity::Positive
                                {
                                    let concrete_infer = type_expr_to_infer_with_self(
                                        concrete_ty_expr,
                                        &target_name,
                                    );
                                    // Check that the concrete type satisfies the
                                    // bound aspect. For concrete target types the
                                    // concrete binding is also concrete, so we can
                                    // check via the registry's impl_aspect_env.
                                    let concrete_name = match &concrete_infer {
                                        InferType::Concrete(t) => Some(format!("{t}")),
                                        InferType::Named(n, ..) => Some(n.clone()),
                                        _ => None,
                                    };
                                    if let Some(name) = concrete_name {
                                        // Check if this name matches one of the impl's own generic parameters
                                        if let Some(gp) =
                                            ib.generics.iter().find(|p| p.name == name)
                                        {
                                            // This is the impl's own generic parameter - check its declared bounds
                                            let param_bounds = gp
                                                .bounds
                                                .iter()
                                                .filter(|b| b.polarity == Polarity::Positive)
                                                .filter_map(|b| {
                                                    b.aspect_name().map(ToOwned::to_owned)
                                                })
                                                .collect::<Vec<_>>();

                                            if param_bounds.contains(&bound_aspect.to_string()) {
                                                // The bound is satisfied by the impl's own parameter bounds
                                                continue;
                                            }
                                            return Err(MetelError::type_error(
                                                TypeErrorCode::T0012,
                                                format!(
                                                    "associated type `{}` bound `{}` is not satisfied by `{}`",
                                                    decl.name, bound_aspect, name
                                                ),
                                                &ib.span,
                                            ));
                                        }
                                        // Original behavior for concrete types
                                        if !ctx.registry().impl_aspect_env_has(
                                            ctx.current_module_path(),
                                            &name,
                                            bound_aspect,
                                        ) {
                                            return Err(MetelError::type_error(
                                                TypeErrorCode::T0012,
                                                format!(
                                                    "associated type `{}` bound `{}` is not satisfied by `{}`",
                                                    decl.name, bound_aspect, name
                                                ),
                                                &ib.span,
                                            ));
                                        }
                                    }
                                }
                            }
                        } else {
                            // Missing associated type definition → T0017.
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0017,
                                format!(
                                    "`{}` does not define associated type `{}` required by aspect `{}`",
                                    target_name, decl.name, aspect_name
                                ),
                                &ib.span,
                            ));
                        }
                    }
                }
            }
            let record_target = super::super::registry::record_target_row(ib).is_some();
            for method in &ib.methods {
                if record_target {
                    super::structural_definitions::infer_record_definition(
                        method,
                        ib,
                        ctx,
                        fun_generalizations,
                    )?;
                } else {
                    infer_impl_method(method, ib, &target_name, ctx, fun_generalizations)?;
                }
                ctx.retain_definition_snapshot(&method.span)?;
            }
            // `inherited_defaults` is only ever populated inside the `Some(aspect_name)`
            // branch above, so this is always `Some` when the loop body runs.
            if let Some(aspect_name) = ib.aspect_name.as_deref().filter(|_| !record_target) {
                for method in &inherited_defaults {
                    infer_default_aspect_method(
                        method,
                        &target_name,
                        aspect_name,
                        ctx,
                        fun_generalizations,
                    )?;
                }
            }
            Ok(InferType::unit())
        }
        Decl::TypeAlias(_) => unreachable!("RFC-0160 type aliases are expanded before inference"),
        Decl::Stmt(stmt) => infer_stmt(stmt, ctx, fun_generalizations),
    }
}

/// Check whether a `TypeExpr` tree contains any `ImplAspect` nodes (RFC-0037).
/// Used to decide whether the return-type conversion needs opaque-return handling.
pub(super) fn type_expr_contains_impl_aspect(te: &TypeExpr) -> bool {
    match te {
        TypeExpr::ImplAspect { .. } => true,
        TypeExpr::Named(_, args, _) => args.iter().any(type_expr_contains_impl_aspect),
        TypeExpr::Record(fields) => fields
            .iter()
            .any(|(_, ty)| type_expr_contains_impl_aspect(ty)),
        TypeExpr::Array(elem)
        | TypeExpr::SizedArray(elem, _)
        | TypeExpr::Reference(elem)
        | TypeExpr::MutReference(elem) => type_expr_contains_impl_aspect(elem),
        TypeExpr::Fun {
            params,
            return_type: ret,
            ..
        } => {
            params.iter().any(type_expr_contains_impl_aspect)
                || ret
                    .as_ref()
                    .is_some_and(|r| type_expr_contains_impl_aspect(r))
        }
        TypeExpr::DynAspect { bound, .. } => type_expr_contains_impl_aspect(bound),
        TypeExpr::RowArgLiteral(inner) => type_expr_contains_impl_aspect(inner),
        // RFC-0121 item 2 (metel-core#1310): a `Session<..R>` row splice
        // contains no `ImplAspect` of its own either, same as the others
        // here -- unlike `OpenRecord`/`OpenRecordProjection`, it *can*
        // appear in a return-type annotation, parsed before
        // `projections::check` gets a chance to reject it.
        TypeExpr::Projection { .. } | TypeExpr::RecordProjection { .. } | TypeExpr::RowArg(_) => {
            false
        }
        TypeExpr::OpenRecord(fields, _) => fields
            .iter()
            .any(|(_, ty)| type_expr_contains_impl_aspect(ty)),
        // RFC-0121 installment 2: same restriction as `OpenRecord` above.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!("OpenRecordProjection cannot appear in a return-type annotation")
        }
    }
}

/// Recursively rewrite a `TypeExpr`, replacing each `ImplAspect { bound, .. }`
/// with `Named(placeholder_name, [])`. Returns the rewritten tree plus a list
/// of `(placeholder_name, aspect_name)` pairs, one per replaced node (RFC-0037).
pub(super) fn rewrite_impl_aspect_returns(
    te: &TypeExpr,
    counter: &mut usize,
    replacements: &mut Vec<(String, String)>,
) -> TypeExpr {
    match te {
        TypeExpr::ImplAspect { bound, span, .. } => {
            let aspect_name = match bound.as_ref() {
                TypeExpr::Named(name, _, _) => name.clone(),
                _ => String::new(),
            };
            let placeholder = format!("_OpaqueRet{counter}");
            *counter += 1;
            replacements.push((placeholder.clone(), aspect_name));
            TypeExpr::Named(placeholder, vec![], span.clone().into())
        }
        TypeExpr::Named(name, args, span) => TypeExpr::Named(
            name.clone(),
            args.iter()
                .map(|a| rewrite_impl_aspect_returns(a, counter, replacements))
                .collect(),
            span.clone(),
        ),
        TypeExpr::Record(fields) => TypeExpr::Record(
            fields
                .iter()
                .map(|(name, ty)| {
                    (
                        name.clone(),
                        rewrite_impl_aspect_returns(ty, counter, replacements),
                    )
                })
                .collect(),
        ),
        TypeExpr::Array(elem) => TypeExpr::Array(Box::new(rewrite_impl_aspect_returns(
            elem,
            counter,
            replacements,
        ))),
        TypeExpr::SizedArray(elem, n) => TypeExpr::SizedArray(
            Box::new(rewrite_impl_aspect_returns(elem, counter, replacements)),
            *n,
        ),
        TypeExpr::Reference(elem) => TypeExpr::Reference(Box::new(rewrite_impl_aspect_returns(
            elem,
            counter,
            replacements,
        ))),
        TypeExpr::MutReference(elem) => TypeExpr::MutReference(Box::new(
            rewrite_impl_aspect_returns(elem, counter, replacements),
        )),
        TypeExpr::Fun {
            params,
            return_type: ret,
            call_multiplicity,
            call_mutation,
            use_multiplicity,
        } => TypeExpr::Fun {
            params: params
                .iter()
                .map(|p| rewrite_impl_aspect_returns(p, counter, replacements))
                .collect(),
            return_type: ret
                .as_ref()
                .map(|r| Box::new(rewrite_impl_aspect_returns(r, counter, replacements))),
            call_multiplicity: *call_multiplicity,
            call_mutation: *call_mutation,
            use_multiplicity: *use_multiplicity,
        },
        TypeExpr::DynAspect {
            bound,
            markers,
            span,
        } => TypeExpr::DynAspect {
            bound: Box::new(rewrite_impl_aspect_returns(bound, counter, replacements)),
            markers: markers.clone(),
            span: span.clone(),
        },
        TypeExpr::OpenRecord(fields, tail) => TypeExpr::OpenRecord(
            fields
                .iter()
                .map(|(name, ty)| {
                    (
                        name.clone(),
                        rewrite_impl_aspect_returns(ty, counter, replacements),
                    )
                })
                .collect(),
            tail.clone(),
        ),
        // RFC-0121 installment 2: same restriction as `OpenRecord` above.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!("OpenRecordProjection cannot appear in a return-type annotation")
        }
        // RFC-0121 item 2 (metel-core#1310), representation-only slice:
        // `Session<..R>` -- unlike `OpenRecord`/`OpenRecordProjection`, this
        // *can* appear in a return-type annotation. A row splice has no
        // `ImplAspect` nested inside it to rewrite, so it passes through
        // unchanged, like `RecordProjection` above.
        TypeExpr::Projection { .. } | TypeExpr::RecordProjection { .. } | TypeExpr::RowArg(_) => {
            te.clone()
        }
        // RFC-0180: the payload is an ordinary record type; rewrite inside it.
        TypeExpr::RowArgLiteral(inner) => TypeExpr::RowArgLiteral(Box::new(
            rewrite_impl_aspect_returns(inner, counter, replacements),
        )),
    }
}

/// RFC-0173 D1: a declared type parameter is rigid in its own definition. After the
/// body is solved, each declared parameter must still be an unbound variable, and
/// distinct from every other declared parameter; a parameter that resolved to a
/// concrete type, or collapsed into another parameter, was used as something its
/// declaration does not say it is.
///
/// The solved substitution only tells us *that* the collapse happened, not which
/// expression caused it, so the error is reported at the function. Equalities the
/// declared bounds state (a row equation, an associated-type binding) are held in side
/// tables and never unify the two parameters, so they do not trip this check.
pub(super) fn check_declared_parameters_rigid(
    span: &crate::data::ast::Span,
    params: &[(&str, TypeVar)],
    resolve: &dyn Fn(&InferType) -> InferType,
    origin: &dyn Fn(TypeVar) -> Option<crate::data::ast::Span>,
) -> Result<(), MetelError> {
    let mut seen: Vec<(TypeVar, &str)> = Vec::new();
    for &(name, tv) in params {
        match resolve(&InferType::Var(tv)) {
            InferType::Var(resolved) => {
                if let Some((_, other)) = seen.iter().find(|(v, _)| *v == resolved) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        format!(
                            "expected type parameter `{name}`, found type parameter `{other}`: \
                             declared type parameters are opaque inside their own definition, so \
                             `{other}` and `{name}` cannot be the same type"
                        ),
                        &origin(tv).unwrap_or_else(|| span.clone()),
                    ));
                }
                seen.push((resolved, name));
            }
            concrete => {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!(
                        "expected `{concrete}`, found type parameter `{name}`: a declared type \
                         parameter is opaque inside its own definition"
                    ),
                    &origin(tv).unwrap_or_else(|| span.clone()),
                ));
            }
        }
    }
    Ok(())
}

/// RFC-0173 D1 for an associated type: a projection of a declared parameter (`G::Out`) that the
/// declaration's bounds do not fix is as opaque as the parameter. After the body is solved it must
/// still be a variable, and not one of the declared parameters (metel-core#2375); otherwise the
/// body took `G::Out` to be a particular type, which only some instantiations satisfy.
fn check_open_projections_rigid(
    span: &crate::data::ast::Span,
    declared: &[(&str, TypeVar)],
    projections: &[(TypeVar, String, String, TypeVar)],
    resolve: &dyn Fn(&InferType) -> InferType,
    ctx: &InferContext,
) -> Result<(), MetelError> {
    for (base, aspect, assoc, placeholder) in projections {
        let base_resolved = resolve(&InferType::Var(*base));
        let Some((name, _)) = declared
            .iter()
            .find(|(_, var)| resolve(&InferType::Var(*var)) == base_resolved)
        else {
            continue;
        };
        if ctx
            .declared_assoc_equality_base(*base, aspect, assoc)
            .is_some()
        {
            continue;
        }
        let found = match resolve(&InferType::Var(*placeholder)) {
            InferType::Var(var) => match declared.iter().find(|(_, declared_var)| {
                resolve(&InferType::Var(*declared_var)) == InferType::Var(var)
            }) {
                Some((other, _)) => format!("type parameter `{other}`"),
                None => continue,
            },
            concrete => format!("`{concrete}`"),
        };
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            format!(
                "expected {found}, found `{name}::{assoc}`: the bounds of `{name}` do not say what \
                 its `{aspect}::{assoc}` is, so it is opaque inside its own definition; state it in \
                 the bound, as in `{name}: {aspect}<{assoc} = ..>`"
            ),
            &ctx.rigidity_origin(*placeholder)
                .cloned()
                .unwrap_or_else(|| span.clone()),
        ));
    }
    Ok(())
}

/// RFC-0173 D1: associated-type bindings in a generic declaration are facts of
/// the body check, not merely obligations deferred to a concrete call.  Each
/// `T: Aspect<Item = X>` therefore constrains the same projection placeholder
/// used by body annotations and aspect-method return types.
fn install_assoc_eq_facts(
    ctx: &mut InferContext,
    constraints: &HashMap<TypeVar, Vec<(String, String, InferType)>>,
    span: &crate::data::ast::Span,
) {
    for (&base, equalities) in constraints {
        for (aspect, assoc, expected) in equalities {
            ctx.declare_assoc_equality(base, aspect, assoc);
            let projection = ctx.fresh_assoc_projection_var(base, aspect, assoc);
            ctx.add_constraint(InferType::Var(projection), expected.clone(), span.clone());
        }
    }
}

pub(in crate::pipeline::type_checking) fn collect_aspect_type_arguments<'a>(
    generics: impl Iterator<Item = &'a crate::data::ast::GenericParam>,
    clauses: impl Iterator<Item = &'a crate::data::ast::WhereClause>,
    generic_map: &HashMap<String, TypeVar>,
) -> AspectTypeArguments {
    collect_polarized_aspect_arguments(generics, clauses, generic_map, Polarity::Positive)
}

pub(super) fn collect_polarized_aspect_arguments<'a>(
    generics: impl Iterator<Item = &'a crate::data::ast::GenericParam>,
    clauses: impl Iterator<Item = &'a crate::data::ast::WhereClause>,
    generic_map: &HashMap<String, TypeVar>,
    polarity: Polarity,
) -> AspectTypeArguments {
    let mut arguments = AspectTypeArguments::new();
    let mut collect = |name: &str, bounds: &[crate::data::ast::Bound]| {
        let Some(&tv) = generic_map.get(name) else {
            return;
        };
        for bound in bounds {
            if bound.polarity != polarity {
                continue;
            }
            let crate::data::ast::BoundHead::Aspect(TypeExpr::Named(aspect, args, _)) = &bound.head
            else {
                continue;
            };
            arguments.entry((tv, aspect.clone())).or_default().push(
                args.iter()
                    .map(|arg| type_expr_to_infer_with_generics(arg, generic_map))
                    .collect(),
            );
        }
    };
    for generic in generics {
        collect(&generic.name, &generic.bounds);
    }
    for clause in clauses {
        for constraint in &clause.constraints {
            collect(&constraint.name, &constraint.bounds);
        }
    }
    arguments
}

fn inherited_aspect_type_arguments(
    target: &str,
    generic_map: &HashMap<String, TypeVar>,
    ctx: &InferContext,
) -> AspectTypeArguments {
    let mut remap = Substitution::new();
    if let (Some(params), Some(names)) = (
        ctx.get_struct_type_params(target),
        ctx.struct_generic_names_for(target),
    ) {
        for (&param, name) in params.iter().zip(names) {
            if let Some(&argument) = generic_map.get(name) {
                remap.bind(param, InferType::Var(argument));
            }
        }
    }
    ctx.registry()
        .type_param_aspect_arguments_for(ctx.current_module_path(), target)
        .into_iter()
        .flatten()
        .filter_map(|((param, aspect), lists)| {
            let InferType::Var(argument) = remap.apply(&InferType::Var(*param)) else {
                return None;
            };
            Some((
                (argument, aspect.clone()),
                lists
                    .iter()
                    .map(|args| args.iter().map(|arg| remap.apply(arg)).collect())
                    .collect(),
            ))
        })
        .collect()
}

fn collect_row_view_consumes(actual: &InferType, expected: &InferType, out: &mut HashSet<TypeVar>) {
    match (actual, expected) {
        (InferType::Var(var), InferType::RowView(source)) if source.as_ref() == actual => {
            out.insert(*var);
        }
        _ => {}
    }
}

/// Whether `Self` is the implementing type of a target with no type parameters: a primitive, or a
/// struct or enum declared without generics.
fn self_target_is_concrete(ctx: &InferContext) -> bool {
    ctx.current_self_type().is_some_and(|target| {
        ctx.registry()
            .struct_generic_names_for(ctx.current_module_path(), target)
            .is_none_or(Vec::is_empty)
    })
}

/// The T0003 message for a nested function that names `name`, a type parameter of `enclosing`.
/// `Self` under a generic target is that target, which names the block's own parameters; a nested
/// function cannot use those yet (metel-core#2498).
fn enclosing_type_parameter_message(
    name: &str,
    enclosing: &str,
    nested: &str,
    ctx: &InferContext,
) -> String {
    match ctx.current_self_type().filter(|_| name == "Self") {
        Some(target) => format!(
            "`Self` here is the generic target `{target}`, whose type parameters a nested function \
             cannot use; declare a type parameter on `{nested}` in its place, or use a closure"
        ),
        None => format!(
            "`{name}` is a type parameter of `{enclosing}`; declare `<{name}>` on `{nested}`"
        ),
    }
}

/// RFC-0195: a `fun` declared inside another function is an item, not a value with an
/// environment. Its body does not see the locals of the enclosing function (parameters,
/// `let`/`var` bindings, `self`, a closure's captures) and its signature does not see the
/// enclosing function's type parameters. Naming one is `T0003`; the closure is the fix.
fn reject_enclosing_names(fun: &FunDecl, ctx: &InferContext) -> Result<(), MetelError> {
    let own_generics: HashSet<&str> = fun.generics.iter().map(|g| g.name.as_str()).collect();
    let mut outer = ctx.enclosing_type_param_names();
    outer.retain(|name| !own_generics.contains(name));
    // `Self` keeps its meaning in a nested function: under a target with no type parameters it
    // is that type, which the nested function can name (RFC-0282 decision 4, metel-core#2483).
    if self_target_is_concrete(ctx) {
        outer.remove("Self");
    }
    let enclosing = ctx.enclosing_fun_name().unwrap_or("the enclosing function");
    let mut names: Vec<&str> = outer.iter().copied().collect();
    names.sort_unstable();
    for name in names {
        let single = HashSet::from([name]);
        let in_signature = fun
            .params
            .iter()
            .filter_map(|p| p.type_ann.as_ref())
            .chain(fun.return_type.as_ref())
            .any(|te| super::mentions_type_param(te, &single));
        if in_signature {
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                enclosing_type_parameter_message(name, enclosing, &fun.name, ctx),
                &fun.span,
            ));
        }
    }
    if fun.native.is_some() {
        return Ok(());
    }
    let mut bound: std::collections::BTreeSet<String> =
        fun.params.iter().map(|p| p.name.clone()).collect();
    let mut reads = std::collections::BTreeSet::new();
    let mut writes = std::collections::BTreeSet::new();
    let mut spans = HashMap::new();
    super::super::closure_uses::collect_closure_body_uses(
        &fun.body,
        &mut bound,
        &mut reads,
        &mut writes,
        &mut spans,
    );
    for name in reads.union(&writes) {
        if ctx.is_enclosing_local_value(name) {
            let span = spans.get(name).unwrap_or(&fun.span);
            let capture = if writes.contains(name) {
                format!("[&var {name}] var")
            } else {
                format!("[{name}]")
            };
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!(
                    "`{}` is a function and cannot use `{name}`, a local of `{enclosing}`; bind a closure that captures it (`let {} := {capture} || {{ ... }};`) or pass `{name}` as a parameter",
                    fun.name, fun.name
                ),
                span,
            ));
        }
    }
    Ok(())
}

/// Whether a written type names an open row (`{ x: T, .. }` or an anonymous `Builder<..>`): the one
/// annotation that lets a closure stay polymorphic (RFC-0196).
fn names_open_row(te: &TypeExpr) -> bool {
    match te {
        TypeExpr::OpenRecord(..) | TypeExpr::OpenRecordProjection { .. } | TypeExpr::RowArg(_) => {
            true
        }
        TypeExpr::Named(_, args, _) => args.iter().any(names_open_row),
        TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner) => names_open_row(inner),
        _ => false,
    }
}

/// RFC-0193: a named declaration writes the type of every parameter (a receiver excepted).
fn unannotated_parameter(owner: &str, param: &crate::data::ast::Param) -> MetelError {
    let name = &param.name;
    MetelError::type_error(
        TypeErrorCode::T0010,
        format!(
            "parameter `{name}` of `{owner}` has no type; write `{name}: <Type>`, or, if it is used at several types, make `{owner}` generic (`fun {owner}<T>({name}: T)`)"
        ),
        &param.span,
    )
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
// limit: ["LIMIT-TYPE-INFERENCE-007"]
pub(super) fn infer_fun_decl(
    fun: &FunDecl,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<(), MetelError> {
    reject_enclosing_names(fun, ctx)?;
    // Native functions have no Metel body to infer. Validate and record their
    // annotated signature for the construction pass; dispatch is by NativeKey.
    if fun.native.is_some() {
        let NativeFunTyResult {
            fun_ty,
            bounds,
            neg_bounds,
            record_kinds,
            assoc_eq,
            open_row_params,
        } = native_fun_ty(fun, ctx)?;
        let env_fvs = ctx.env_free_vars();
        if !bounds.is_empty() {
            ctx.register_fun_bounds(fun.name.clone(), bounds.clone());
        }
        if !record_kinds.is_empty() {
            ctx.register_fun_record_kinds(fun.name.clone(), record_kinds.clone());
        }
        if !open_row_params.is_empty() {
            ctx.register_fun_open_row_params(fun.name.clone(), open_row_params.clone());
        }
        if !neg_bounds.is_empty() {
            ctx.register_neg_fun_bounds(fun.name.clone(), neg_bounds.clone());
        }
        if !assoc_eq.is_empty() {
            ctx.register_fun_assoc_eq_constraints(fun.name.clone(), assoc_eq.clone());
        }
        ctx.bind_poly(
            &fun.name,
            generalize(fun_ty.clone(), &env_fvs)
                .with_bounds(&bounds)
                .with_neg_bounds(&neg_bounds)
                .with_record_kinds(&record_kinds)
                .with_assoc_eq_constraints(&assoc_eq)
                .with_open_row_params(&open_row_params),
        );
        fun_generalizations.push(FunGeneralization {
            name: fun.name.clone(),
            span: fun.span.clone(),
            fun_ty,
            env_fvs,
            name_map: HashMap::new(),
            bounds,
            neg_bounds,
            record_kinds,
            assoc_projections: HashMap::new(),
            assoc_eq,
            aspect_arguments: AspectTypeArguments::new(),
            opaque_returns: HashMap::new(),
            row_remainders: HashMap::new(),
            row_view_consumes: HashSet::new(),
            open_row_params,
            evidence_vars: Vec::new(),
        });
        return Ok(());
    }

    // For generic functions, create fresh type variables for each parameter name.
    let generic_map = fun_generic_map(fun, ctx);
    let rigidity_tracking_checkpoint = ctx.rigidity_tracking_checkpoint();
    ctx.track_rigidity_parameters(generic_map.values().copied());

    // RFC-0121 installment 1: an open-row-tailed parameter (`{ x: f64, ..R }`)
    // desugars to its own anonymous, record-kinded, row-bounded `TypeVar` --
    // fold its bound/record-kind entries in *before* registration below, so
    // every call site checks it exactly as it would a declared
    // `<T: { x: f64, .. }>` parameter.
    let (
        open_record_param_vars,
        open_record_bounds,
        open_record_record_kinds,
        open_record_projection_tail_constraints,
    ) = collect_open_record_param_vars(fun, ctx)?;
    ctx.track_anonymous_rows(
        fun.generics
            .iter()
            .filter(|generic| generic.row_binder)
            .filter_map(|generic| generic_map.get(&generic.name).copied())
            .chain(open_record_record_kinds.keys().copied()),
    );
    // These branded projection fields constrain only the body receiver's
    // abstract shape. Keep a copy for the definition artifact; adding them to
    // the caller-visible scheme would turn the nominal width check into a
    // structural row requirement.
    let definition_projection_tail_constraints = open_record_projection_tail_constraints.clone();

    // Collect merged bounds (inline + where clause) per TypeVar, register for call-site checking.
    let mut type_var_bounds = collect_fun_type_var_bounds(fun, &generic_map);
    type_var_bounds.extend(open_record_bounds);
    if !type_var_bounds.is_empty() {
        ctx.register_fun_bounds(fun.name.clone(), type_var_bounds.clone());
    }
    let mut type_var_record_kinds = collect_fun_type_var_record_kinds(fun, &generic_map);
    type_var_record_kinds.extend(open_record_record_kinds);
    if !type_var_record_kinds.is_empty() {
        ctx.register_fun_record_kinds(fun.name.clone(), type_var_record_kinds.clone());
    }
    // RFC-0121 §4: only by-value open-row parameters need the width-subtyping
    // `Copy` check at their call sites. Borrowed rows retain the same row facts
    // but do not transfer ownership from the argument.
    ctx.register_fun_open_row_params(
        fun.name.clone(),
        open_record_param_vars
            .iter()
            .filter(|(index, _)| open_record_param_narrows(fun.params[**index].type_ann.as_ref()))
            .map(|(_, var)| *var)
            .collect(),
    );
    if !open_record_projection_tail_constraints.is_empty() {
        ctx.register_fun_projection_tail_constraints(
            fun.name.clone(),
            open_record_projection_tail_constraints.clone(),
        );
    }
    let neg_type_var_bounds = collect_negative_fun_type_var_bounds(fun, &generic_map);
    if !neg_type_var_bounds.is_empty() {
        ctx.register_neg_fun_bounds(fun.name.clone(), neg_type_var_bounds.clone());
    }
    let assoc_eq_by_var = collect_fun_assoc_eq_constraints(fun, &generic_map);
    let row_exclusions = collect_fun_row_exclusions(fun, &generic_map);
    let mut row_decompositions: RowDecompositions = fun
        .where_clause
        .iter()
        .flat_map(|where_clause| where_clause.row_equations.iter())
        .filter_map(|equation| {
            let &source = generic_map.get(equation.var.as_str())?;
            let tail = equation
                .tail
                .var
                .as_deref()
                .and_then(|name| generic_map.get(name).copied());
            let fields = equation
                .fields
                .iter()
                .map(|(label, ty)| {
                    (
                        label.clone(),
                        type_expr_to_infer_with_ctx(ty, &generic_map, ctx),
                    )
                })
                .collect();
            Some((source, (fields, tail)))
        })
        .collect();
    ctx.register_fun_aspect_arguments(
        fun.name.clone(),
        collect_aspect_type_arguments(fun.generics.iter(), fun.where_clause.iter(), &generic_map),
    );
    if !assoc_eq_by_var.is_empty() {
        ctx.register_fun_assoc_eq_constraints(fun.name.clone(), assoc_eq_by_var.clone());
    }

    let te_to_infer = |te: &TypeExpr, ctx: &mut InferContext| -> Result<InferType, MetelError> {
        // RFC-0082 §2 abstract-case: T::AssocType where T is a generic param.
        if let TypeExpr::Projection {
            base,
            assoc_name,
            span: proj_span,
            ..
        } = te
            && let TypeExpr::Named(ref n, _, _) = **base
            && let Some(&base_tv) = generic_map.get(n.as_str())
        {
            // Find the aspect(s) that declare this assoc type.
            let mut matching_aspects: Vec<String> = Vec::new();
            if let Some(bounds) = type_var_bounds.get(&base_tv) {
                for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                    if let Some(decls) = ctx.aspect_assoc_type_decls(aspect)
                        && decls.iter().any(|d| d.name == *assoc_name)
                    {
                        matching_aspects.push(aspect.to_string());
                    }
                }
            }
            if matching_aspects.len() > 1 {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0013,
                    format!(
                        "ambiguous associated type `{assoc_name}`: multiple aspects declare it: {}",
                        matching_aspects.join(", ")
                    ),
                    proj_span,
                ));
            }
            if let Some(aspect) = matching_aspects.into_iter().next() {
                return Ok(InferType::Var(
                    ctx.fresh_assoc_projection_var(base_tv, &aspect, assoc_name),
                ));
            }
            // Fallback: named placeholder
            return Ok(InferType::Named(
                format!("{n}::{assoc_name}"),
                vec![],
                crate::data::types::NominalId::NONE,
            ));
        }
        Ok(type_expr_to_infer_with_ctx(te, &generic_map, ctx))
    };

    // #740 part B: swap the assoc-projection log in *before* resolving the
    // signature (params and return type), not just before the body. A
    // `T::AssocType` return-type annotation (e.g. `unwrap<T: Container>(c: &T)
    // -> T::Item`) mints its projection placeholder here, via `te_to_infer`'s
    // abstract-case branch above -- before this swap used to run, that
    // recording landed in whatever log preceded this function (or was lost
    // entirely at the top level) instead of this function's own isolated log,
    // so `build_assoc_projection_map` below never saw it and the scheme's
    // `assoc_projections` came back empty. The instantiation-time backfill in
    // `instantiate_scheme_for_call` (construction.rs) was always correct; it
    // just never had anything to backfill, since the projection was never
    // attached to the scheme in the first place -- which is exactly why this
    // failed with "cannot infer type" even for `let r = unwrap(&b);` calls
    // whose argument fully determines every type involved.
    let (saved_assoc_memo, saved_assoc_log) = ctx.swap_assoc_projections();

    let param_types: Vec<InferType> = fun
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if let Some(&tv) = open_record_param_vars.get(&i) {
                let ann = p
                    .type_ann
                    .as_ref()
                    .expect("an open-row parameter must have a type annotation");
                Ok(open_record_param_type(ann, tv))
            } else if let Some(ann) = &p.type_ann {
                // an anonymous row argument (`b: Builder<..>`) is "any row": a fresh,
                // nameless type variable, quantified by generalization like any other
                // free variable of the signature (metel-core#1310)
                te_to_infer(ann, ctx).map(|ty| freshen_anonymous_row_args(&ty, ctx))
            } else {
                Err(unannotated_parameter(&fun.name, p))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;

    // An open-record parameter is represented by a fresh value type variable
    // carrying the row-bound kind. Preserve its declared tail as a body-local
    // decomposition so row facts on `R` (including `!{label}` and `where`
    // equations) remain available when the parameter value itself is spread
    // or destructured.
    for (index, param) in fun.params.iter().enumerate() {
        let (Some((fields, tail)), Some(&source)) = (
            param.type_ann.as_ref().and_then(open_record_row_tail),
            open_record_param_vars.get(&index),
        ) else {
            continue;
        };
        let tail_var = tail
            .var
            .as_deref()
            .and_then(|name| generic_map.get(name).copied());
        let fields: Vec<_> = fields
            .iter()
            .map(|(label, ty)| {
                (
                    label.clone(),
                    type_expr_to_infer_with_ctx(ty, &generic_map, ctx),
                )
            })
            .collect();
        row_decompositions.insert(source, (fields, tail_var));
    }

    // RFC-0037: return-position `impl Aspect`. When the return-type annotation
    // contains `ImplAspect` nodes (top-level or nested in Tuple/Array/etc.),
    // rewrite them into fresh anonymous type-param names, create marker TypeVars
    // for each, and record them for post-solve opaque-return processing.
    let mut pending_opaque_returns: Vec<(TypeVar, String)> = Vec::new();
    let ret_ty = if let Some(ann) = &fun.return_type {
        if type_expr_contains_impl_aspect(ann) {
            let mut rw_counter = 0usize;
            let mut replacements: Vec<(String, String)> = Vec::new();
            let rewritten = rewrite_impl_aspect_returns(ann, &mut rw_counter, &mut replacements);
            let mut extended_map = generic_map.clone();
            for (placeholder, aspect_name) in &replacements {
                let tv = ctx.fresh_type_var_raw();
                extended_map.insert(placeholder.clone(), tv);
                pending_opaque_returns.push((tv, aspect_name.clone()));
            }
            freshen_anonymous_row_args(
                &type_expr_to_infer_with_generics(&rewritten, &extended_map),
                ctx,
            )
        } else {
            te_to_infer(ann, ctx).map(|ty| freshen_anonymous_row_args(&ty, ctx))?
        }
    } else {
        // RFC-0193: an absent return type means `()`; the body is checked against it.
        InferType::unit()
    };

    let env_fvs = ctx.env_free_vars();

    ctx.push_scope();
    ctx.enter_enclosing_fun(&fun.name);
    let saved_flow = ctx.flow_enter_body();
    for (param, pt) in fun.params.iter().zip(param_types.iter()) {
        ctx.bind_mono(&param.name, pt.clone(), false);
    }

    // Build initial name_map from original TypeVars; will be resolved post-solve below.
    let orig_name_map: HashMap<TypeVar, String> =
        generic_map.iter().map(|(n, &tv)| (tv, n.clone())).collect();
    let saved_type_params = ctx.swap_type_params(generic_map.clone());
    let saved_aspect_arguments = ctx.enter_aspect_type_arguments(collect_aspect_type_arguments(
        fun.generics.iter(),
        fun.where_clause.iter(),
        &generic_map,
    ));
    ctx.record_definition_aspect_arguments(
        fun.span.clone(),
        collect_polarized_aspect_arguments(
            fun.generics.iter(),
            fun.where_clause.iter(),
            &generic_map,
            Polarity::Negative,
        ),
    );
    let saved_tp_bounds = ctx.swap_type_param_bounds(type_var_bounds.clone());
    let saved_neg_tp_bounds = ctx.swap_negative_type_param_bounds(neg_type_var_bounds.clone());
    let saved_row_exclusions = ctx.swap_row_exclusions(row_exclusions);
    let saved_row_decompositions = ctx.swap_row_decompositions(row_decompositions);
    install_assoc_eq_facts(ctx, &assoc_eq_by_var, &fun.span);
    let saved_projection_tail_constraints =
        ctx.swap_projection_tail_constraints(open_record_projection_tail_constraints);
    let saved_row_field_vars = ctx.swap_row_field_vars();
    let saved_ret = ctx.push_return_type(ret_ty.clone());
    // Generic calls made in this body can introduce an unresolved symbolic
    // `Rest = R minus labels` fact.  Keep a checkpoint so those facts can be
    // generalized with this declaration instead of leaking into its enclosing
    // inference context or being left for construction to rediscover.
    let row_remainder_checkpoint = ctx.row_remainder_checkpoint();
    let row_view_checkpoint = ctx.row_view_consume_checkpoint();
    let body_ty = infer_block(&fun.body, ctx, fun_generalizations)?;

    let return_span = fun
        .body
        .tail
        .as_ref()
        .map_or_else(|| fun.body.span.clone(), |tail| tail.span().clone());
    if fun.return_type.is_none() && fun.native.is_none() {
        // RFC-0193: remember the function so a `()` mismatch at its tail reads "no return type".
        let closure_help = ctx.is_closure_rewrite_candidate(&fun.name).then(|| {
            let params = fun
                .params
                .iter()
                .zip(&param_types)
                .map(|(p, ty)| format!("{}: {ty}", p.name))
                .collect::<Vec<_>>()
                .join(", ");
            format!("let {} := |{params}| {{ ... }};", fun.name)
        });
        ctx.note_omitted_return(&return_span, &fun.name, closure_help);
    }
    constrain_at_declared_boundary(ctx, body_ty, ret_ty.clone(), return_span.clone());

    ctx.pop_return_type(saved_ret);
    ctx.restore_row_field_vars(saved_row_field_vars);
    ctx.swap_row_exclusions(saved_row_exclusions);
    ctx.swap_row_decompositions(saved_row_decompositions);
    ctx.swap_projection_tail_constraints(saved_projection_tail_constraints);
    ctx.swap_negative_type_param_bounds(saved_neg_tp_bounds);
    ctx.swap_type_param_bounds(saved_tp_bounds);
    ctx.swap_type_params(saved_type_params);
    ctx.restore_aspect_type_arguments(saved_aspect_arguments);
    // Capture the projection log recorded during this function's body BEFORE restoring.
    let body_assoc_log = ctx.take_recorded_assoc_projections();
    ctx.restore_assoc_projections(saved_assoc_memo, saved_assoc_log);
    ctx.flow_exit_body(saved_flow);
    ctx.leave_enclosing_fun();
    ctx.pop_scope();

    let fun_ty = InferType::fun(param_types, ret_ty);

    if let Some(pre_reg) = ctx.lookup(&fun.name) {
        ctx.add_constraint(pre_reg, fun_ty.clone(), fun.span.clone());
    }

    // Inline solve-and-generalize: future call sites look up this function via the
    // poly_env and get a fresh instantiation per call, avoiding constraint conflicts
    // when the same polymorphic function is called at different types.
    let solved = ctx.solve()?;
    let partial_subst = ctx.default_literal_vars(&solved);
    let propagated_row_remainders = ctx.take_row_remainder_facts_since(row_remainder_checkpoint);
    let mut row_view_consumes: HashSet<TypeVar> = ctx
        .take_row_view_consumes_since(row_view_checkpoint)
        .into_iter()
        .filter_map(|var| match partial_subst.apply(&InferType::Var(var)) {
            InferType::Var(var) => Some(var),
            _ => None,
        })
        .collect();
    for (span, boundaries) in ctx.definition_value_boundaries() {
        if span.filename == fun.body.span.filename
            && span.start >= fun.body.span.start
            && span.end <= fun.body.span.end
        {
            for (actual, expected) in boundaries {
                collect_row_view_consumes(
                    &partial_subst.apply(actual),
                    &partial_subst.apply(expected),
                    &mut row_view_consumes,
                );
            }
        }
    }
    let declared: Vec<(&str, TypeVar)> = fun
        .generics
        .iter()
        .filter_map(|gp| generic_map.get(&gp.name).map(|&tv| (gp.name.as_str(), tv)))
        .collect();
    check_declared_parameters_rigid(
        &fun.span,
        &declared,
        &|ty| partial_subst.apply(ty),
        &|var| ctx.rigidity_origin(var).cloned(),
    )?;
    check_open_projections_rigid(
        &fun.span,
        &declared,
        &body_assoc_log,
        &|ty| partial_subst.apply(ty),
        ctx,
    )?;
    ctx.restore_rigidity_tracking(rigidity_tracking_checkpoint);

    // RFC-0037: process pending opaque-return markers. For each marker, check
    // whether the body's own solve resolved it to a concrete type (unlinked case)
    // or left it as a free Var (linked case, e.g. `fun transform(x: impl A) ->
    // impl A { x }` where the return is tied to a generic param).
    //
    // Unlinked markers are "re-abstracted": the concrete type is recorded in
    // `opaque_map` (keyed by a fresh placeholder TypeVar), and a re-abstraction
    // substitution prevents `partial_subst` from collapsing the marker in
    // `resolved_ty`. This makes the function appear polymorphic (the placeholder
    // is quantified by `generalize`) while the recorded concrete type lets
    // construction (Pass 2) backfill the concrete type at each call site.
    let mut opaque_map: HashMap<TypeVar, (String, Type)> = HashMap::new();
    let mut reabstraction = Substitution::new();
    for (marker_tv, aspect_name) in &pending_opaque_returns {
        let resolved_marker = partial_subst.apply(&InferType::Var(*marker_tv));
        #[allow(clippy::match_same_arms)]
        // Var and the wildcard document distinct, deliberate no-ops
        match &resolved_marker {
            InferType::Var(_) => {
                // Linked case: marker is still a free var (tied to a generic
                // param). Ordinary generalize/bind_poly handles it — the caller
                // can name the concrete type here, which is correct (the callee
                // returns the same value the caller handed in).
            }
            InferType::Concrete(_) | InferType::Named(..) => {
                // Unlinked case: marker collapsed to a concrete type during the
                // body's own solve. Convert to a `Type` for recording.
                let Ok(concrete_ty) = infer_type_to_type(&resolved_marker, &fun.span) else {
                    // The concrete type still has free vars (mixed case:
                    // real generics + opaque return). Not in the RFC's
                    // examples — skip opaque handling, let it fall through
                    // to ordinary generic behavior.
                    continue;
                };
                // Verify the aspect bound at definition time (RFC-0037 §1.1):
                // the concrete type must implement the declared aspect.
                if !ctx.registry().type_satisfies_aspect(
                    ctx.current_module_path(),
                    &concrete_ty,
                    aspect_name,
                ) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        format!(
                            "return type `{concrete_ty}` does not implement `{aspect_name}` \
                             (required by `{}` return type `impl {aspect_name}`)",
                            fun.name
                        ),
                        &fun.span,
                    ));
                }
                let placeholder_tv = ctx.fresh_type_var_raw();
                reabstraction.bind(*marker_tv, InferType::Var(placeholder_tv));
                opaque_map.insert(placeholder_tv, (aspect_name.clone(), concrete_ty));
            }
            _ => {}
        }
    }

    let resolved_ty = if opaque_map.is_empty() {
        partial_subst.apply(&fun_ty)
    } else {
        // Compose re-abstraction (self, wins on overlap) with partial_subst
        // (other), then apply the combined substitution to fun_ty. The marker
        // vars are rebound to fresh placeholders that partial_subst cannot
        // resolve, so they survive as free vars for `generalize` to quantify.
        reabstraction
            .compose(&partial_subst.to_substitution())
            .apply(&fun_ty)
    };

    let evidence_vars =
        evidence_type_params(
            fun,
            &generic_map,
            &type_var_bounds,
            ctx,
            |var| match partial_subst.apply(&InferType::Var(var)) {
                InferType::Var(resolved) if !env_fvs.contains(&resolved) => Some(resolved),
                _ => None,
            },
        );
    let mut scheme = generalize(resolved_ty.clone(), &env_fvs).with_evidence_vars(&evidence_vars);
    let names_by_var: HashMap<TypeVar, String> = orig_name_map
        .iter()
        .filter_map(
            |(&original, name)| match partial_subst.apply(&InferType::Var(original)) {
                InferType::Var(resolved) => Some((resolved, name.clone())),
                _ => None,
            },
        )
        .collect();
    scheme.param_names = scheme
        .quantified_vars
        .iter()
        .map(|var| names_by_var.get(var).cloned().unwrap_or_default())
        .collect();
    reject_unreachable_type_parameter_calls(
        &fun.generics,
        &fun.body,
        &scheme.param_names.iter().map(String::as_str).collect(),
        &fun.name,
    )?;
    // Keep declared bounds on the locally callable scheme as well as in the
    // registry.  Construction has historically consulted the latter, but the
    // definition-time forwarding check instantiates this scheme directly.
    let scheme_bounds = remap_bounds_through(&type_var_bounds, |var| {
        partial_subst.apply(&InferType::Var(var))
    });
    let scheme_neg_bounds: HashMap<TypeVar, Vec<GenericBound>> = neg_type_var_bounds
        .iter()
        .filter_map(
            |(original, bounds)| match partial_subst.apply(&InferType::Var(*original)) {
                InferType::Var(resolved) => Some((resolved, bounds.clone())),
                _ => None,
            },
        )
        .collect();
    scheme = scheme
        .with_bounds(&scheme_bounds)
        .with_neg_bounds(&scheme_neg_bounds);
    // Attach assoc_projections if any projections were recorded during body inference.
    // `proj_map` is already keyed by the FINAL (post-`partial_subst`) TypeVar (see
    // `build_assoc_projection_map`), so it's carried into `FunGeneralization` as-is,
    // with no further remapping needed -- unlike `bounds`/`neg_bounds` below, which
    // are collected pre-solve and must still be remapped through `partial_subst`.
    let proj_map = if body_assoc_log.is_empty() {
        HashMap::new()
    } else {
        build_assoc_projection_map(&body_assoc_log, &partial_subst.to_substitution(), &scheme)
    };
    let scheme = if proj_map.is_empty() {
        scheme
    } else {
        scheme.with_assoc_projections(&proj_map)
    };
    // RFC-0037: attach opaque-return metadata so the locally-bound scheme
    // (used by Pass 1 call-site instantiation) carries the same identity
    // info as the cross-module-exported scheme.
    let scheme = if opaque_map.is_empty() {
        scheme
    } else {
        scheme.with_opaque_returns(&opaque_map)
    };
    // RFC-0121 §2: `where R = { labels.., ..Rest }` makes `Rest` derivable from `R`.
    // Remapped through `partial_subst` like the maps above. A `Rest` the body has
    // unified with `R` (generics are not rigid) is no longer a separate var, so
    // there is nothing left to derive and the entry is dropped.
    let mut row_remainders: HashMap<TypeVar, Vec<(TypeVar, Vec<String>)>> = fun
        .where_clause
        .iter()
        .flat_map(|wc| wc.row_equations.iter())
        .filter_map(|eq| {
            let rest_name = eq.tail.var.as_deref()?;
            let (&r_tv, &rest_tv) = (
                generic_map.get(eq.var.as_str())?,
                generic_map.get(rest_name)?,
            );
            let (InferType::Var(r), InferType::Var(rest)) = (
                partial_subst.apply(&InferType::Var(r_tv)),
                partial_subst.apply(&InferType::Var(rest_tv)),
            ) else {
                return None;
            };
            (r != rest).then(|| {
                let labels = eq.fields.iter().map(|(label, _)| label.clone()).collect();
                (rest, (r, labels))
            })
        })
        .fold(HashMap::new(), |mut map, (rest, source)| {
            map.entry(rest).or_default().push(source);
            map
        });
    for (remainder, (source, labels)) in
        open_record_param_remainders(fun, &open_record_param_vars, &generic_map)
    {
        if let (InferType::Var(source), InferType::Var(remainder)) = (
            partial_subst.apply(&InferType::Var(source)),
            partial_subst.apply(&InferType::Var(remainder)),
        ) && source != remainder
        {
            row_remainders
                .entry(remainder)
                .or_default()
                .push((source, labels));
        }
    }
    // A generic call inside this body may have imposed the same equation without
    // spelling it in this declaration.  Retain it on the generalized scheme so a
    // later generic caller receives the typed fact as well.  Concrete equations
    // have already fired during `solve`; only two still-abstract, distinct
    // parameters belong in the scheme.
    for fact in propagated_row_remainders {
        let (InferType::Var(source), InferType::Var(remainder)) = (
            partial_subst.apply(&InferType::Var(fact.source)),
            partial_subst.apply(&InferType::Var(fact.remainder)),
        ) else {
            continue;
        };
        if source != remainder {
            row_remainders
                .entry(remainder)
                .or_default()
                .push((source, fact.removed));
        }
    }
    let open_row_params: HashSet<TypeVar> = open_record_param_vars
        .iter()
        .filter(|(index, _)| open_record_param_narrows(fun.params[**index].type_ann.as_ref()))
        .filter_map(
            |(_, orig_tv)| match partial_subst.apply(&InferType::Var(*orig_tv)) {
                InferType::Var(final_tv) => Some(final_tv),
                _ => None,
            },
        )
        .collect();
    let mut scheme = scheme
        .with_row_remainders(&row_remainders)
        .with_row_view_consumes(&row_view_consumes)
        .with_record_kinds(&type_var_record_kinds)
        .with_bounds(&scheme_bounds)
        .with_neg_bounds(&scheme_neg_bounds)
        .with_open_row_params(&open_row_params);
    scheme.param_names = scheme
        .quantified_vars
        .iter()
        .map(|var| names_by_var.get(var).cloned().unwrap_or_default())
        .collect();
    let mut definition_scheme = definition_body_scheme(
        &scheme,
        &generic_map,
        &fun.generics,
        &type_var_bounds,
        &partial_subst.to_substitution(),
    )
    .with_neg_bounds(&scheme_neg_bounds)
    .with_record_kinds(&type_var_record_kinds)
    .with_row_remainders(&row_remainders)
    .with_open_row_params(&open_row_params);
    if !definition_projection_tail_constraints.is_empty() {
        let mut retained_bounds: HashMap<_, _> = definition_scheme
            .quantified_vars
            .iter()
            .enumerate()
            .map(|(index, variable)| {
                (
                    *variable,
                    definition_scheme
                        .bounds
                        .get(index)
                        .cloned()
                        .unwrap_or_default(),
                )
            })
            .collect();
        for (original, (_, row)) in &definition_projection_tail_constraints {
            if let InferType::Var(variable) = partial_subst.apply(&InferType::Var(*original))
                && let Some(bounds) = retained_bounds.get_mut(&variable)
            {
                bounds.push(GenericBound::Row(row.clone()));
            }
        }
        definition_scheme = definition_scheme.with_bounds(&retained_bounds);
    }
    ctx.bind_poly(fun.name.clone(), scheme);

    // After solving, the original TypeVars may have been unified with others.
    // Remap name_map through partial_subst so quantified_vars (which are in the
    // resolved type) have correct names.
    let name_map: HashMap<TypeVar, String> = orig_name_map
        .into_iter()
        .filter_map(|(orig_tv, name)| {
            match partial_subst.apply(&InferType::Var(orig_tv)) {
                InferType::Var(final_tv) => Some((final_tv, name)),
                _ => None, // var was solved to a concrete type; no longer generic
            }
        })
        .collect();
    let bounds = remap_bounds_through(&type_var_bounds, |var| {
        partial_subst.apply(&InferType::Var(var))
    });
    let neg_bounds: HashMap<TypeVar, Vec<GenericBound>> = neg_type_var_bounds
        .iter()
        .filter_map(
            |(orig_tv, b)| match partial_subst.apply(&InferType::Var(*orig_tv)) {
                InferType::Var(final_tv) => Some((final_tv, b.clone())),
                _ => None,
            },
        )
        .collect();
    let record_kinds: HashMap<TypeVar, bool> = type_var_record_kinds
        .iter()
        .filter_map(
            |(orig_tv, is_record)| match partial_subst.apply(&InferType::Var(*orig_tv)) {
                InferType::Var(final_tv) => Some((final_tv, *is_record)),
                _ => None,
            },
        )
        .collect();
    // Remap equality constraints (RFC-0082 §4) the same way as bounds/neg_bounds:
    // keyed by the ORIGINAL declared TypeVar (from collect_fun_assoc_eq_constraints),
    // re-keyed to the FINAL post-solve TypeVar so it lines up with `resolved_ty`'s
    // free vars (what `generalize` re-quantifies over). Each constraint's expected
    // `InferType` is also substituted, since it may itself reference another
    // generic param (the `U` in `Deref<Target = U>`, RFC-0082 §3a's escape hatch).
    let assoc_eq: HashMap<TypeVar, Vec<(String, String, InferType)>> = assoc_eq_by_var
        .iter()
        .filter_map(
            |(orig_tv, constraints)| match partial_subst.apply(&InferType::Var(*orig_tv)) {
                InferType::Var(final_tv) => Some((
                    final_tv,
                    constraints
                        .iter()
                        .map(|(aspect, assoc, ty)| {
                            (aspect.clone(), assoc.clone(), partial_subst.apply(ty))
                        })
                        .collect(),
                )),
                _ => None,
            },
        )
        .collect();
    let definition_projections = build_assoc_projection_map(
        &body_assoc_log,
        &partial_subst.to_substitution(),
        &definition_scheme,
    );
    let definition_scheme = definition_scheme
        .with_neg_bounds(&neg_bounds)
        .with_record_kinds(&record_kinds)
        .with_assoc_eq_constraints(&assoc_eq)
        .with_assoc_projections(&definition_projections)
        .with_opaque_returns(&opaque_map);
    let definition_scheme = retain_body_projections(
        definition_scheme,
        &body_assoc_log,
        &partial_subst.to_substitution(),
    );
    ctx.record_definition_template(fun.span.clone(), definition_scheme, fun.generics.clone());
    // Store resolved_ty (post-solve) so the re-generalization in check_impl uses the
    // already-solved type and is not perturbed by a now-empty final substitution.
    fun_generalizations.push(FunGeneralization {
        name: fun.name.clone(),
        span: fun.span.clone(),
        fun_ty: resolved_ty,
        env_fvs,
        name_map,
        bounds,
        neg_bounds,
        record_kinds,
        assoc_projections: proj_map,
        assoc_eq,
        aspect_arguments: collect_aspect_type_arguments(
            fun.generics.iter(),
            fun.where_clause.iter(),
            &generic_map,
        ),
        opaque_returns: opaque_map,
        row_remainders,
        row_view_consumes,
        open_row_params,
        evidence_vars,
    });
    Ok(())
}

/// The source names of a method scheme's quantified variables: the impl's type parameters, then the
/// method's own (`method_vars`, solved, in declaration order), which shadow them. `Self` is not a
/// name a body writes as a type parameter path, and a variable no parameter declares has no name.
fn method_scheme_param_names(
    scheme: &crate::pipeline::type_checking::TypeScheme,
    impl_generics: &HashMap<String, TypeVar>,
    method: &FunDecl,
    method_vars: &[TypeVar],
    solved: impl Fn(TypeVar) -> Option<TypeVar>,
) -> Vec<String> {
    let mut names: HashMap<TypeVar, String> = impl_generics
        .iter()
        .filter(|(name, _)| name.as_str() != "Self")
        .filter_map(|(name, &var)| Some((solved(var)?, name.clone())))
        .collect();
    for (generic, &var) in method.generics.iter().zip(method_vars) {
        names.insert(var, generic.name.clone());
    }
    scheme
        .quantified_vars
        .iter()
        .map(|var| names.get(var).cloned().unwrap_or_default())
        .collect()
}

/// A scheme's aspect arguments, rekeyed to the variables the solved signature quantifies.
fn solved_aspect_arguments(
    declared: &AspectTypeArguments,
    solve: impl Fn(&InferType) -> InferType,
) -> AspectTypeArguments {
    declared
        .iter()
        .map(|((var, aspect), lists)| {
            let var = match solve(&InferType::Var(*var)) {
                InferType::Var(solved) => solved,
                _ => *var,
            };
            (
                (var, aspect.clone()),
                lists
                    .iter()
                    .map(|arguments| arguments.iter().map(&solve).collect())
                    .collect(),
            )
        })
        .collect()
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
pub(super) fn infer_impl_method(
    method: &FunDecl,
    ib: &crate::data::ast::ImplBlock,
    target_name: &str,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<(), MetelError> {
    // Row-bound field annotations are kept as syntax. Give enclosing binders
    // displaced by this method a distinct name so those annotations still
    // resolve in the enclosing scope when the body uses a bound.
    let original_impl = ib;
    let enclosing = super::structural_binders::enclosing_definition(method, ib);
    let ib = enclosing.as_ref();
    let array_target_generic_name = match &ib.target_type {
        TypeExpr::Array(inner) => match inner.as_ref() {
            TypeExpr::Named(name, args, _) if args.is_empty() => ib
                .generics
                .iter()
                .find(|gp| gp.name == *name)
                .map(|_| name.as_str()),
            _ => None,
        },
        _ => None,
    };
    // A blanket implementation such as `extend<T> T: Aspect` has no nominal
    // receiver identity. Keep its target as the declaration's TypeVar rather
    // than manufacturing a Named("T") placeholder: the abstract-body handoff
    // must preserve its bound facts without looking the spelling up later.
    let structural_target_generic_name = match &ib.target_type {
        TypeExpr::Named(name, arguments, _)
            if arguments.is_empty()
                && ib.generics.iter().any(|generic| {
                    !generic.is_row && !generic.is_record && generic.name == *name
                }) =>
        {
            Some(name.as_str())
        }
        _ => None,
    };
    let method_generics = fun_generic_map(method, ctx);
    let mut impl_generics = HashMap::new();
    if let Some(name) = structural_target_generic_name {
        impl_generics.insert(name.to_string(), ctx.fresh_type_var_raw());
    }
    // RFC-0173 D1: the method's own declared parameters, checked rigid after the body
    // is solved. The enclosing parameters are tracked separately.
    let method_declared: Vec<(&str, TypeVar)> = method
        .generics
        .iter()
        .filter_map(|g| {
            method_generics
                .get(&g.name)
                .map(|&tv| (g.name.as_str(), tv))
        })
        .collect();
    // RFC-0121 item 6: an open-row-tailed parameter (`{ x, ..R }`) on a method
    // desugars exactly as on a free function -- its own fresh, record-kinded,
    // row-bounded `TypeVar` standing for the whole parameter -- but its bound
    // and kind travel on the method's *scheme* (methods have no name-keyed
    // registry tables) so the call site's `check_scheme_bounds` sees them.
    let (open_param_vars, open_bounds, open_record_kinds, _open_projection_tails) =
        collect_open_record_param_vars_with(method, &ib.generics, || ctx.fresh_type_var_raw())?;
    let mut method_own_tvars: Vec<TypeVar> = method
        .generics
        .iter()
        .filter_map(|g| method_generics.get(&g.name).copied())
        .collect();
    method_own_tvars.extend(open_param_vars.values().copied());
    ctx.track_anonymous_rows(open_record_kinds.keys().copied());

    // Seed with the target struct/enum's generic params so that type annotations
    // referencing e.g. `T` in `impl SortedList<T>` resolve to TypeVars and
    // aspect methods on bounded params are available in the body.
    let mut struct_bounds = open_bounds.clone();
    // Ordered TypeVars for the struct's generic params (same order as struct type args).
    let mut struct_tvars_ordered: Vec<TypeVar> = Vec::new();
    if let Some(names) = ctx.struct_generic_names_for(target_name).cloned() {
        let bounds_by_pos: Option<Vec<Vec<GenericBound>>> =
            ctx.get_type_param_bounds(target_name).cloned();
        for (i, name) in names.iter().enumerate() {
            if !impl_generics.contains_key(name) {
                let tv = ctx.fresh_type_var_raw();
                impl_generics.insert(name.clone(), tv);
                struct_tvars_ordered.push(tv);
                if let Some(ref bp) = bounds_by_pos
                    && let Some(b) = bp.get(i)
                    && !b.is_empty()
                {
                    struct_bounds.insert(tv, b.clone());
                }
            }
        }
        if let TypeExpr::Named(_, target_args, _) = &ib.target_type {
            for (argument, &variable) in target_args.iter().zip(&struct_tvars_ordered) {
                if let Some(name) = super::super::registry::impl_target_param_name(ib, argument) {
                    impl_generics.insert(name.to_string(), variable);
                }
            }
        }
    } else if let Some(name) = array_target_generic_name
        && !impl_generics.contains_key(name)
    {
        let tv = ctx.fresh_type_var_raw();
        impl_generics.insert(name.to_string(), tv);
        struct_tvars_ordered.push(tv);
    }
    if let Some(name) = structural_target_generic_name
        && let Some(&tv) = impl_generics.get(name)
        && !struct_tvars_ordered.contains(&tv)
    {
        struct_tvars_ordered.push(tv);
    }

    // RFC-0121 item 2: an `extend<R, Rest> Session<..R>` block names its own
    // row generics. A row splice in the target (`..R`) is the struct's param at that
    // position, whatever the impl calls it; a row generic the target doesn't splice
    // (`Rest`) is an extra var, pinned at a call by its decomposition equation.
    // The equation also bounds `R`, exactly as it does on a free function.
    let mut impl_row_remainders: HashMap<TypeVar, Vec<(TypeVar, Vec<String>)>> = HashMap::new();
    // The same Row bounds, kept apart: `struct_bounds` is moved into the context for
    // the body, but the scheme built afterwards needs them too.
    let mut impl_row_bounds: HashMap<TypeVar, Vec<GenericBound>> = HashMap::new();
    // Any other impl parameter the target does not name (`C` in `extend<C, F> W<F> where F: Step<Out = C>`)
    // is a variable too, rigid in the body like a declared parameter, rather than a nominal named `C`
    // (metel-core#2376).
    for g in &ib.generics {
        if !impl_generics.contains_key(&g.name) {
            let tv = ctx.fresh_type_var_raw();
            impl_generics.insert(g.name.clone(), tv);
        }
    }
    if ib.generics.iter().any(|g| g.is_row) {
        for eq in ib
            .where_clause
            .iter()
            .flat_map(|wc| wc.row_equations.iter())
        {
            let Some(&r_tv) = impl_generics.get(eq.var.as_str()) else {
                continue;
            };
            let row_bound =
                GenericBound::Row(crate::pipeline::type_checking::type_engine::RowConstraint {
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
                });
            struct_bounds
                .entry(r_tv)
                .or_default()
                .push(row_bound.clone());
            impl_row_bounds.entry(r_tv).or_default().push(row_bound);
            if let Some(&rest_tv) = eq
                .tail
                .var
                .as_deref()
                .and_then(|name| impl_generics.get(name))
                && rest_tv != r_tv
            {
                impl_row_remainders
                    .entry(rest_tv)
                    .or_default()
                    .push((r_tv, eq.fields.iter().map(|(l, _)| l.clone()).collect()));
            }
        }
    }

    // metel-core#1444: `where ..R: A` on an impl whose target takes `R` as a row argument.
    for (var, bound) in
        crate::pipeline::type_checking::registry::impl_nominal_row_arg_all_fields(ib)
    {
        if let Some(&r_tv) = impl_generics.get(var.as_str()) {
            struct_bounds.entry(r_tv).or_default().push(bound.clone());
            impl_row_bounds.entry(r_tv).or_default().push(bound);
        }
    }

    // RFC-0173 D1: the parameters declared by the enclosing struct are rigid in an
    // impl body only when the target names those parameters. A concrete target such as
    // `extend Box<i64>` is allowed to resolve Box's parameter to `i64`, whereas
    // `extend Box<T>` must not let its body collapse `T` to a concrete type. An
    // argument-less generic target likewise ranges over the struct's parameters.
    let mut enclosing_declared: Vec<(String, TypeVar)> = Vec::new();
    if let Some(names) = ctx.struct_generic_names_for(target_name).cloned() {
        let target_args = match &ib.target_type {
            TypeExpr::Named(_, args, _) => Some(args.as_slice()),
            _ => None,
        };
        for (i, name) in names.iter().enumerate() {
            let Some(&tv) = struct_tvars_ordered.get(i) else {
                continue;
            };
            let target_names_parameter = target_args.is_none_or(|args| {
                args.is_empty()
                    || matches!(args.get(i), Some(TypeExpr::Named(arg, inner, _))
                        if inner.is_empty() && arg == name)
            });
            if target_names_parameter {
                enclosing_declared.push((name.clone(), tv));
            }
        }
    }
    // An impl's own generics can alias a target parameter (for example
    // `extend<T> Box<T>`). Keep one entry per TypeVar so that alias is checked once.
    for (generic, original) in ib.generics.iter().zip(&original_impl.generics) {
        if let Some(&tv) = impl_generics.get(&generic.name)
            && !enclosing_declared
                .iter()
                .any(|(_, declared_tv)| *declared_tv == tv)
        {
            enclosing_declared.push((original.name.clone(), tv));
        }
    }

    // RFC-0036 §2.2: compute impl-level bounds (from the impl block's own
    // where clause / inline bounds) and merge them into `struct_bounds` so that
    // method dispatch and type annotations inside the body can see impl-level
    // constraints (e.g. `impl<T: Display> Greet for Box1<T>` needs `T: Display`
    // visible when resolving `self.value.to_string()`).
    let generic_names_for_impl: Vec<String> = if let Some(name) = array_target_generic_name {
        vec![name.to_string()]
    } else if let Some(name) = structural_target_generic_name {
        vec![name.to_string()]
    } else {
        ctx.struct_generic_names_for(target_name)
            .cloned()
            .unwrap_or_default()
    };
    let synth = super::super::registry::synth_generics_for_impl(
        &super::super::registry::impl_target_param_names(ib, &generic_names_for_impl),
        &ib.generics,
    );
    let impl_bounds: Vec<Vec<GenericBound>> =
        super::super::registry::collect_type_param_bounds(&synth, ib.where_clause.as_ref());
    let impl_neg_bounds: Vec<Vec<GenericBound>> =
        super::super::registry::collect_negative_type_param_bounds(
            &synth,
            ib.where_clause.as_ref(),
        );
    // RFC-0121 item 5: impl-level record kinds, positional like the bounds above,
    // so a row/record bound on the impl's own generic is checkable at a call.
    let impl_record_kinds: Vec<bool> =
        super::super::registry::collect_type_param_record_kinds(&synth, ib.where_clause.as_ref());

    // Merge impl-level bounds into struct_bounds (union: keep any existing
    // struct-level bounds and add the impl's).
    for (i, tv) in struct_tvars_ordered.iter().enumerate() {
        if let Some(ib_bounds) = impl_bounds.get(i)
            && !ib_bounds.is_empty()
        {
            struct_bounds
                .entry(*tv)
                .or_default()
                .extend(ib_bounds.iter().cloned());
        }
    }

    let mut generic_map = impl_generics.clone();
    generic_map.extend(method_generics);
    let method_own_neg_bounds = collect_negative_fun_type_var_bounds(method, &generic_map);
    let mut method_own_record_kinds = collect_fun_type_var_record_kinds(method, &generic_map);
    method_own_record_kinds.extend(open_record_kinds);

    let mut method_own_bounds =
        collect_fun_type_var_bounds_in_scope(method, &ib.generics, &generic_map);
    for (&tv, bounds) in &method_own_bounds {
        struct_bounds
            .entry(tv)
            .or_default()
            .extend(bounds.iter().cloned());
    }
    method_own_bounds.extend(open_bounds);

    // Include struct TypeVars in self type so call-site unification resolves correctly.
    // For a primitive target (`impl Display for i64`) the self type must be the
    // concrete primitive, since call sites produce `Concrete(Type::I64)` and the
    // unifier has no Named↔Concrete bridge (METEL-181).
    let self_ty = if let Some(element_tv) = struct_tvars_ordered
        .first()
        .copied()
        .filter(|_| array_target_generic_name.is_some())
    {
        InferType::Array(Box::new(InferType::Var(element_tv)))
    } else if let Some(name) = structural_target_generic_name
        && let Some(&tv) = impl_generics.get(name)
    {
        InferType::Var(tv)
    } else if let Some(prim) = primitive_type_from_name(target_name) {
        InferType::Concrete(prim)
    } else {
        // The declaration's receiver identity must survive into the abstract
        // body; consumers cannot recover it by resolving a placeholder's name.
        InferType::Named(
            target_name.to_string(),
            struct_tvars_ordered
                .iter()
                .map(|&tv| InferType::Var(tv))
                .collect(),
            crate::data::types::NominalId(
                ctx.registry()
                    .resolve_type_id(ctx.current_module_path(), target_name),
            ),
        )
    };

    // #740/#774 (revised): `Self` is not a name special-cased per call site -- it is
    // this method's own type parameter, always instantiated to `self_ty`. Binding it
    // into `generic_map`/`struct_bounds` the same way an ordinary bound generic
    // (`T: Container`) already is lets every existing generic-param-aware path
    // (the `T::AssocType` abstract case just below, `fresh_assoc_projection_var`,
    // aspect-bound checking) resolve `Self::AssocType` for free, with no bespoke
    // "if n == Self" branch of its own -- and, unlike that branch (which only ever
    // covered this function's own param/return-type resolution), also reaches a
    // body-internal `let x: Self::Item = ...;` statement's annotation, resolved
    // through the ordinary `ann_to_infer` path, which already has its own
    // `ctx.type_params()`-based abstract-case check for exactly this shape.
    let self_type_var = ctx.fresh_type_var_raw();
    generic_map.insert("Self".to_string(), self_type_var);
    if let Some(aspect) = &ib.aspect_name {
        struct_bounds
            .entry(self_type_var)
            .or_default()
            .push(GenericBound::Aspect(aspect.clone()));
    }
    ctx.add_constraint(
        InferType::Var(self_type_var),
        self_ty.clone(),
        ib.span.clone(),
    );

    let te_to_infer = |te: &TypeExpr,
                       ctx: &mut InferContext,
                       names: &HashMap<String, TypeVar>|
     -> Result<InferType, MetelError> {
        // RFC-0082 §2 abstract-case: T::AssocType where T is a generic param -- `Self`
        // included, now that it's bound into `generic_map` above like any other.
        if let TypeExpr::Projection {
            base,
            assoc_name,
            span: proj_span,
            ..
        } = te
            && let TypeExpr::Named(ref n, _, _) = **base
            && let Some(&base_tv) = names.get(n.as_str())
        {
            let mut matching_aspects: Vec<String> = Vec::new();
            if let Some(bounds) = struct_bounds.get(&base_tv) {
                for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                    if let Some(decls) = ctx.aspect_assoc_type_decls(aspect)
                        && decls.iter().any(|d| d.name == *assoc_name)
                    {
                        matching_aspects.push(aspect.to_string());
                    }
                }
            }
            if matching_aspects.len() > 1 {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0013,
                    format!(
                        "ambiguous associated type `{assoc_name}`: multiple aspects declare it: {}",
                        matching_aspects.join(", ")
                    ),
                    proj_span,
                ));
            }
            if let Some(aspect) = matching_aspects.into_iter().next() {
                return Ok(InferType::Var(
                    ctx.fresh_assoc_projection_var(base_tv, &aspect, assoc_name),
                ));
            }
            return Ok(InferType::Named(
                format!("{n}::{assoc_name}"),
                vec![],
                crate::data::types::NominalId::NONE,
            ));
        }
        Ok({
            // #774: `type_expr_to_infer_with_self`/`_with_generics_and_self` resolve
            // `Self` correctly but carry no `AssocResolveCtx` (so no registry access),
            // which `Self.{ field }` needs to look up the target struct's actual
            // fields -- unlike `Self::AssocType`, handled entirely above via the
            // abstract-case branch and `fresh_assoc_projection_var`, a record
            // projection's resolution genuinely lives in `conversions.rs` and needs
            // both pieces of context at once. Still needs `self_ty_name` explicitly:
            // `resolve_record_projection_type` looks up a struct's fields by name
            // directly, not through `generic_map`'s TypeVar indirection the way an
            // ordinary `Named` lookup now can for `Self`.
            let assoc_ctx = AssocResolveCtx {
                registry: ctx.registry(),
                current_module: ctx.current_module_path(),
                current_aspect: ib.aspect_name.as_deref(),
                local_types: &[],
            };
            type_expr_to_infer_with_assoc_ctx(te, names, Some(target_name), &assoc_ctx)
        })
    };

    // The aspect's type arguments, as the impl applies it (metel-core#1987).
    let variant_arguments: Option<Vec<crate::data::types::Type>> =
        if ib.polarity == crate::data::ast::Polarity::Positive && ib.aspect_type_args.is_empty() {
            // An aspect without arguments is recorded too (`register_aspect_method_variants`).
            Some(Vec::new())
        } else if ib.polarity == crate::data::ast::Polarity::Positive {
            ib.aspect_type_args
                .iter()
                .map(
                    |argument| match te_to_infer(argument, ctx, &impl_generics) {
                        Ok(InferType::Concrete(ty)) => Some(ty),
                        Ok(InferType::Named(name, args, id)) if args.is_empty() => {
                            Some(crate::data::types::Type::Named(name, vec![], id))
                        }
                        _ => None,
                    },
                )
                .collect()
        } else {
            None
        };
    // #740 part B: swap the assoc-projection log in *before* resolving the
    // signature (params and return type), the same fix and for the same reason
    // as `infer_fun_decl`'s own swap above -- a `T::AssocType` return-type
    // annotation records its projection placeholder while `param_types`/`ret_ty`
    // are computed below, and that needs to land in this method's own isolated
    // log rather than whatever preceded it (or nothing, at the top level), or
    // `build_assoc_projection_map` never sees it and the scheme's
    // `assoc_projections` comes back empty regardless of what the body itself
    // does. Applies uniformly to native methods too (taken/restored below,
    // after the `if`) since a native method's signature is exactly as capable
    // of naming a projection as a non-native one's, even with no body to swap
    // around on its own.
    let (saved_assoc_memo, saved_assoc_log) = ctx.swap_assoc_projections();
    let mut anonymous_row_vars = Vec::new();
    let param_types: Vec<InferType> = method
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if p.name == "self" {
                Ok(self_ty.clone())
            } else if let (Some(ann), Some(&tv)) = (&p.type_ann, open_param_vars.get(&i)) {
                Ok(open_record_param_type(ann, tv))
            } else if let Some(ann) = &p.type_ann {
                te_to_infer(ann, ctx, &generic_map).map(|ty| {
                    freshen_anonymous_row_args_with_vars(&ty, ctx, &mut anonymous_row_vars)
                })
            } else {
                Err(unannotated_parameter(&method.name, p))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    method_own_tvars.extend(anonymous_row_vars.iter().copied());
    let ret_ty = method.return_type.as_ref().map_or_else(
        || Ok(InferType::unit()),
        |t| {
            te_to_infer(t, ctx, &generic_map)
                .map(|ty| freshen_anonymous_row_args_with_vars(&ty, ctx, &mut anonymous_row_vars))
        },
    )?;
    method_own_tvars.extend(anonymous_row_vars.iter().copied());

    let method_assoc_eq = collect_fun_assoc_eq_constraints(method, &generic_map);
    // metel-core#2288: the impl's own equalities hold in the body and are checked at every call.
    let mut method_assoc_eq_with_impl =
        super::collect_assoc_eq_constraints(&ib.generics, ib.where_clause.as_ref(), &impl_generics);
    for (tv, equalities) in &method_assoc_eq {
        method_assoc_eq_with_impl
            .entry(*tv)
            .or_default()
            .extend(equalities.iter().cloned());
    }
    for equation in method
        .where_clause
        .iter()
        .flat_map(|clause| &clause.row_equations)
    {
        if let Some((&source, &remainder)) = generic_map.get(&equation.var).zip(
            equation
                .tail
                .var
                .as_ref()
                .and_then(|name| generic_map.get(name)),
        ) && source != remainder
        {
            impl_row_remainders.entry(remainder).or_default().push((
                source,
                equation
                    .fields
                    .iter()
                    .map(|(label, _)| label.clone())
                    .collect(),
            ));
        }
    }
    let mut negative_bounds = method_own_neg_bounds.clone();
    for (tv, bounds) in struct_tvars_ordered.iter().zip(&impl_neg_bounds) {
        negative_bounds
            .entry(*tv)
            .or_default()
            .extend(bounds.iter().cloned());
    }
    let mut row_decompositions = RowDecompositions::new();
    for (clause, names) in [
        (ib.where_clause.as_ref(), &impl_generics),
        (method.where_clause.as_ref(), &generic_map),
    ] {
        for equation in clause.into_iter().flat_map(|clause| &clause.row_equations) {
            let Some(&source) = names.get(&equation.var) else {
                continue;
            };
            let tail = equation
                .tail
                .var
                .as_ref()
                .and_then(|name| names.get(name).copied());
            let fields = equation
                .fields
                .iter()
                .map(|(label, ty)| te_to_infer(ty, ctx, names).map(|ty| (label.clone(), ty)))
                .collect::<Result<Vec<_>, _>>()?;
            row_decompositions.insert(source, (fields, tail));
        }
    }
    for (index, param) in method.params.iter().enumerate() {
        let (Some((fields, tail)), Some(&source)) = (
            param.type_ann.as_ref().and_then(open_record_row_tail),
            open_param_vars.get(&index),
        ) else {
            continue;
        };
        let tail = tail
            .var
            .as_ref()
            .and_then(|name| generic_map.get(name).copied());
        let fields = fields
            .iter()
            .map(|(label, ty)| te_to_infer(ty, ctx, &generic_map).map(|ty| (label.clone(), ty)))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(tail) = tail {
            impl_row_remainders.entry(tail).or_default().push((
                source,
                fields.iter().map(|(label, _)| label.clone()).collect(),
            ));
        }
        row_decompositions.insert(source, (fields, tail));
    }
    let mut method_row_exclusions = collect_fun_row_exclusions(method, &generic_map);
    for equation in ib
        .where_clause
        .iter()
        .flat_map(|where_clause| where_clause.row_equations.iter())
    {
        if let Some(tail) = &equation.tail.var
            && let Some(&tv) = impl_generics.get(tail)
        {
            method_row_exclusions
                .entry(tv)
                .or_default()
                .extend(equation.fields.iter().map(|(label, _)| label.clone()));
        }
    }

    let definition_names = generic_map.clone();
    let definition_bounds = struct_bounds.clone();
    let definition_negative_bounds = negative_bounds.clone();
    let mut definition_generics = Vec::new();
    for generic in method.generics.iter().chain(&ib.generics).chain(&synth) {
        if !definition_generics
            .iter()
            .any(|existing: &crate::data::ast::GenericParam| existing.name == generic.name)
        {
            definition_generics.push(generic.clone());
        }
    }
    ctx.track_anonymous_rows(
        ib.generics
            .iter()
            .filter(|g| g.row_binder)
            .filter_map(|g| impl_generics.get(&g.name).copied())
            .chain(
                method
                    .generics
                    .iter()
                    .filter(|g| g.row_binder)
                    .filter_map(|g| generic_map.get(&g.name).copied()),
            ),
    );
    let rigidity_tracking_checkpoint = ctx.rigidity_tracking_checkpoint();
    ctx.track_rigidity_parameters(generic_map.values().chain(impl_generics.values()).copied());
    // The arguments the block's and the method's own bounds name, which a call has to meet.
    let mut declared_arguments =
        collect_aspect_type_arguments(ib.generics.iter(), ib.where_clause.iter(), &impl_generics);
    merge_aspect_arguments(
        &mut declared_arguments,
        collect_aspect_type_arguments(
            method.generics.iter(),
            method.where_clause.iter(),
            &generic_map,
        ),
    );
    // Native methods have no Metel body; their signature comes entirely from
    // annotations (METEL-181). Skip body inference but still register the
    // method scheme below so call sites resolve.
    let row_remainder_checkpoint = ctx.row_remainder_checkpoint();
    let method_row_view_checkpoint = ctx.row_view_consume_checkpoint();
    if method.native.is_none() {
        ctx.push_scope();
        ctx.enter_enclosing_fun(&method.name);
        let saved_flow = ctx.flow_enter_body();
        for (p, pt) in method.params.iter().zip(param_types.iter()) {
            let is_mutable =
                p.mutable || matches!(p.receiver, Some(crate::data::ast::ReceiverKind::RefMut));
            ctx.bind_mono(&p.name, pt.clone(), is_mutable);
        }
        let mut aspect_arguments =
            inherited_aspect_type_arguments(target_name, &impl_generics, ctx);
        merge_aspect_arguments(
            &mut aspect_arguments,
            collect_aspect_type_arguments(
                ib.generics.iter(),
                ib.where_clause.iter(),
                &impl_generics,
            ),
        );
        merge_aspect_arguments(
            &mut aspect_arguments,
            collect_aspect_type_arguments(
                method.generics.iter(),
                method.where_clause.iter(),
                &generic_map,
            ),
        );
        // The impl's own aspect is a bound on `Self` (`struct_bounds` above): its type arguments belong to
        // that bound, or a method of `extend<T> T: Conv<i64>` has the bound `Self: Conv` with no argument and
        // its abstract signature is not retained (metel-core#1994).
        if let Some(aspect) = &ib.aspect_name
            && !ib.aspect_type_args.is_empty()
        {
            aspect_arguments.insert(
                (self_type_var, aspect.clone()),
                vec![
                    ib.aspect_type_args
                        .iter()
                        .map(|argument| type_expr_to_infer_with_generics(argument, &impl_generics))
                        .collect(),
                ],
            );
        }
        let saved_aspect_arguments = ctx.enter_aspect_type_arguments(aspect_arguments);
        let mut negative_aspect_arguments = collect_polarized_aspect_arguments(
            ib.generics.iter(),
            ib.where_clause.iter(),
            &impl_generics,
            Polarity::Negative,
        );
        merge_aspect_arguments(
            &mut negative_aspect_arguments,
            collect_polarized_aspect_arguments(
                method.generics.iter(),
                method.where_clause.iter(),
                &generic_map,
                Polarity::Negative,
            ),
        );
        ctx.record_definition_aspect_arguments(method.span.clone(), negative_aspect_arguments);
        let saved_type_params = ctx.swap_type_params(generic_map);
        let saved_tp_bounds = ctx.swap_type_param_bounds(struct_bounds);
        let saved_negative_bounds = ctx.swap_negative_type_param_bounds(negative_bounds);
        let saved_row_exclusions = ctx.swap_row_exclusions(method_row_exclusions);
        let saved_row_decompositions = ctx.swap_row_decompositions(row_decompositions);
        install_assoc_eq_facts(ctx, &method_assoc_eq_with_impl, &method.span);
        let saved_row_field_vars = ctx.swap_row_field_vars();
        let saved_ret = ctx.push_return_type(ret_ty.clone());
        // A generic impl's copy of a default body keeps its aspect-qualified `Self` paths (RFC-0282).
        let saved_self = ctx.swap_self_type(Some(target_name.to_string()));
        let body_ty = infer_block(&method.body, ctx, fun_generalizations);
        ctx.swap_self_type(saved_self);
        let body_ty = body_ty?;
        let return_span = method
            .body
            .tail
            .as_ref()
            .map_or_else(|| method.body.span.clone(), |tail| tail.span().clone());
        if method.return_type.is_none() && method.native.is_none() {
            ctx.note_omitted_return(&return_span, &method.name, None);
        }
        constrain_at_declared_boundary(ctx, body_ty, ret_ty.clone(), return_span);
        ctx.pop_return_type(saved_ret);
        ctx.restore_row_field_vars(saved_row_field_vars);
        ctx.swap_row_exclusions(saved_row_exclusions);
        ctx.swap_row_decompositions(saved_row_decompositions);
        ctx.swap_type_param_bounds(saved_tp_bounds);
        ctx.swap_negative_type_param_bounds(saved_negative_bounds);
        ctx.swap_type_params(saved_type_params);
        ctx.restore_aspect_type_arguments(saved_aspect_arguments);
        ctx.flow_exit_body(saved_flow);
        ctx.leave_enclosing_fun();
        ctx.pop_scope();
    }
    let body_assoc_log = ctx.take_recorded_assoc_projections();
    ctx.restore_assoc_projections(saved_assoc_memo, saved_assoc_log);

    let solved = ctx.solve()?;
    let partial_subst = ctx.default_literal_vars(&solved);
    let propagated_row_remainders = ctx.take_row_remainder_facts_since(row_remainder_checkpoint);
    let mut method_row_view_consumes: HashSet<TypeVar> = ctx
        .take_row_view_consumes_since(method_row_view_checkpoint)
        .into_iter()
        .filter_map(|var| match partial_subst.apply(&InferType::Var(var)) {
            InferType::Var(var) => Some(var),
            _ => None,
        })
        .collect();
    for (span, boundaries) in ctx.definition_value_boundaries() {
        if span.filename == method.body.span.filename
            && span.start >= method.body.span.start
            && span.end <= method.body.span.end
        {
            for (actual, expected) in boundaries {
                collect_row_view_consumes(
                    &partial_subst.apply(actual),
                    &partial_subst.apply(expected),
                    &mut method_row_view_consumes,
                );
            }
        }
    }
    let mut declared = method_declared;
    for (name, tv) in &enclosing_declared {
        if !declared.iter().any(|(_, declared_tv)| *declared_tv == *tv) {
            declared.push((name, *tv));
        }
    }
    check_declared_parameters_rigid(
        &method.span,
        &declared,
        &|ty| partial_subst.apply(ty),
        &|var| ctx.rigidity_origin(var).cloned(),
    )?;
    check_open_projections_rigid(
        &method.span,
        &declared,
        &body_assoc_log,
        &|ty| partial_subst.apply(ty),
        ctx,
    )?;
    ctx.restore_rigidity_tracking(rigidity_tracking_checkpoint);
    let fun_ty = InferType::fun(param_types, ret_ty);
    let resolved_fun_ty = partial_subst.apply(&fun_ty);

    // Map each struct type-param TypeVar through the solution: body inference
    // (e.g. a `self.value` field access) may have unified the original param var
    // with a fresh representative, so `struct_tvars_ordered` can be stale. The
    // scheme is generalized from `resolved_fun_ty`, so its quantified vars and the
    // `struct_tvars` we hand to the call site must use the *resolved* representatives.
    let struct_tvars_resolved: Vec<TypeVar> = struct_tvars_ordered
        .iter()
        .map(|&tv| match partial_subst.apply(&InferType::Var(tv)) {
            InferType::Var(v) => v,
            _ => tv,
        })
        .collect();

    // If the resolved method type still has free TypeVars from the struct's generic params
    // *or the method's own* (#746 -- a method's own generic, e.g. `fun describe<U:
    // Aspect>`, must keep this method polymorphic even on an otherwise concrete target,
    // exactly as a free function with the same bound would stay polymorphic; missing
    // the method-own half here used to let `resolved_fun_ty` register as a plain
    // concrete `Type` in `method_env` whenever the struct itself had no generics,
    // silently dropping the method's own bound from call-site checking, then failing
    // with a confusing internal error when its body was later constructed at the
    // wrong (unconditional) time instead of per call site),
    // store it as a polymorphic scheme so Pass 2 can instantiate it per call site.
    let struct_tvars_free: std::collections::HashSet<TypeVar> =
        struct_tvars_resolved.iter().copied().collect();
    let method_tvars_resolved: Vec<TypeVar> = method_own_tvars
        .iter()
        .map(|&tv| match partial_subst.apply(&InferType::Var(tv)) {
            InferType::Var(v) => v,
            _ => tv,
        })
        .collect();
    let method_tvars_free: std::collections::HashSet<TypeVar> =
        method_tvars_resolved.iter().copied().collect();
    // RFC-0282 decision 1 (metel-core#2500): a method's own type parameter that carries evidence
    // stays in the method scheme even where the signature does not mention it; a call passes it.
    let mentioned = free_vars(&resolved_fun_ty);
    // `method_tvars_resolved` starts with the method's declared parameters, in order.
    let method_evidence: Vec<TypeVar> = method
        .generics
        .iter()
        .zip(method_own_tvars.iter().zip(&method_tvars_resolved))
        .filter(|(generic, (original, var))| {
            !generic.is_row
                && !generic.is_record
                && !mentioned.contains(var)
                && method_own_bounds
                    .get(original)
                    .is_some_and(|bounds| bounds_declare_receiverless_function(bounds, ctx))
        })
        .map(|(_, (_, var))| *var)
        .collect();
    let determined: std::collections::HashSet<&str> = method
        .generics
        .iter()
        .zip(&method_tvars_resolved)
        .filter(|(_, var)| mentioned.contains(var) || method_evidence.contains(var))
        .map(|(generic, _)| generic.name.as_str())
        .collect();
    reject_unreachable_type_parameter_calls(
        &method.generics,
        &method.body,
        &determined,
        &method.name,
    )?;
    // Definition retention is independent of whether call sites need a
    // polymorphic method scheme. A structural target or a body-only parameter
    // can otherwise lose its artifact merely because it has no caller quantifier.
    let definition_subst = partial_subst.to_substitution();
    let negative_grants = definition_negative_bounds
        .iter()
        .filter_map(
            |(variable, bounds)| match definition_subst.apply(&InferType::Var(*variable)) {
                InferType::Var(variable) => Some((variable, bounds.clone())),
                _ => None,
            },
        )
        .collect();
    let definition_kinds = definition_generics
        .iter()
        .filter(|generic| generic.is_record || generic.is_row)
        .filter_map(|generic| definition_names.get(&generic.name))
        .filter_map(
            |variable| match definition_subst.apply(&InferType::Var(*variable)) {
                InferType::Var(variable) => Some((variable, true)),
                _ => None,
            },
        )
        .collect();
    let definition_remainders = impl_row_remainders
        .iter()
        .flat_map(|(remainder, sources)| sources.iter().map(move |source| (remainder, source)))
        .filter_map(|(remainder, (source, removed))| {
            let (InferType::Var(remainder), InferType::Var(source)) = (
                definition_subst.apply(&InferType::Var(*remainder)),
                definition_subst.apply(&InferType::Var(*source)),
            ) else {
                return None;
            };
            (remainder != source).then(|| (remainder, (source, removed.clone())))
        })
        .fold(HashMap::new(), |mut equations, (remainder, equation)| {
            equations
                .entry(remainder)
                .or_insert_with(Vec::new)
                .push(equation);
            equations
        });
    let definition_scheme = definition_body_scheme(
        &generalize(resolved_fun_ty.clone(), &HashSet::new()),
        &definition_names,
        &definition_generics,
        &definition_bounds,
        &definition_subst,
    )
    .with_neg_bounds(&negative_grants)
    .with_record_kinds(&definition_kinds)
    .with_row_remainders(&definition_remainders);
    let definition_scheme =
        retain_body_projections(definition_scheme, &body_assoc_log, &definition_subst);
    ctx.record_definition_template(
        method.span.clone(),
        definition_scheme,
        definition_generics.clone(),
    );
    if !method_evidence.is_empty()
        || (!struct_tvars_free.is_empty() || !method_tvars_free.is_empty())
            && free_vars(&resolved_fun_ty)
                .iter()
                .any(|v| struct_tvars_free.contains(v) || method_tvars_free.contains(v))
    {
        let mut scheme = generalize(resolved_fun_ty, &std::collections::HashSet::new())
            .with_evidence_vars(&method_evidence);
        // RFC-0036 §2.2: attach impl-level bounds keyed by resolved tvars so
        // use-site checking can verify the concrete receiver satisfies them.
        let mut by_var: std::collections::HashMap<TypeVar, Vec<GenericBound>> = impl_bounds
            .iter()
            .enumerate()
            .filter_map(|(i, bounds)| {
                if bounds.is_empty() {
                    return None;
                }
                let resolved_tv = struct_tvars_resolved.get(i)?;
                Some((*resolved_tv, bounds.clone()))
            })
            .collect();
        let mut by_neg_var: std::collections::HashMap<TypeVar, Vec<GenericBound>> = impl_neg_bounds
            .iter()
            .enumerate()
            .filter_map(|(i, bounds)| {
                if bounds.is_empty() {
                    return None;
                }
                let resolved_tv = struct_tvars_resolved.get(i)?;
                Some((*resolved_tv, bounds.clone()))
            })
            .collect();
        // #746: also attach the method's *own* bounds (e.g. `U: Display2` on
        // `fun describe<U: Display2>`), keyed by U's *resolved* TypeVar --
        // otherwise a bound violated at the call site (`f.describe(bad_arg)`)
        // was never checked at all, only failing later, confusingly, when
        // the body was reconstructed at call time.
        for (tv, bounds) in &method_own_bounds {
            let resolved_tv = match partial_subst.apply(&InferType::Var(*tv)) {
                InferType::Var(v) => v,
                _ => *tv,
            };
            by_var
                .entry(resolved_tv)
                .or_default()
                .extend(bounds.clone());
        }
        // RFC-0121 §2: the impl's `where R = { .. }` row bound.
        for (tv, bounds) in &impl_row_bounds {
            if let InferType::Var(resolved_tv) = partial_subst.apply(&InferType::Var(*tv)) {
                by_var
                    .entry(resolved_tv)
                    .or_default()
                    .extend(bounds.iter().cloned());
            }
        }
        for (tv, bounds) in &method_own_neg_bounds {
            let resolved_tv = match partial_subst.apply(&InferType::Var(*tv)) {
                InferType::Var(v) => v,
                _ => *tv,
            };
            by_neg_var
                .entry(resolved_tv)
                .or_default()
                .extend(bounds.clone());
        }
        // A method's own `record T: { x, .. }` parameter needs its record
        // kind on the scheme too: `check_record_kind_requirement` rejects any
        // row bound whose parameter isn't record-kinded, so without this a
        // method's own row bound could never be satisfied at a call site.
        let mut record_kinds_by_var: std::collections::HashMap<TypeVar, bool> =
            std::collections::HashMap::new();
        for (tv, is_record) in &method_own_record_kinds {
            if *is_record {
                let resolved_tv = match partial_subst.apply(&InferType::Var(*tv)) {
                    InferType::Var(v) => v,
                    _ => *tv,
                };
                record_kinds_by_var.insert(resolved_tv, true);
            }
        }
        for (i, is_record) in impl_record_kinds.iter().enumerate() {
            if *is_record && let Some(tv) = struct_tvars_resolved.get(i) {
                record_kinds_by_var.insert(*tv, true);
            }
        }
        // RFC-0121 §2: same as the registry-built scheme -- an impl equation's `R` is
        // row-bounded, so it must be record-kinded for the bound to be checked.
        for (r_tv, _) in impl_row_remainders.values().flatten() {
            if let InferType::Var(r) = partial_subst.apply(&InferType::Var(*r_tv)) {
                record_kinds_by_var.insert(r, true);
            }
        }
        let open_row_vars: std::collections::HashSet<TypeVar> = open_param_vars
            .iter()
            .filter(|(index, _)| {
                open_record_param_narrows(method.params[**index].type_ann.as_ref())
            })
            .map(|(_, tv)| match partial_subst.apply(&InferType::Var(*tv)) {
                InferType::Var(v) => v,
                _ => *tv,
            })
            .collect();
        let mut assoc_eq_by_var: HashMap<TypeVar, Vec<(String, String, InferType)>> =
            HashMap::new();
        for (tv, equalities) in &method_assoc_eq_with_impl {
            let InferType::Var(resolved_tv) = partial_subst.apply(&InferType::Var(*tv)) else {
                continue;
            };
            assoc_eq_by_var
                .entry(resolved_tv)
                .or_default()
                .extend(equalities.iter().map(|(aspect, assoc, ty)| {
                    (aspect.clone(), assoc.clone(), partial_subst.apply(ty))
                }));
        }
        scheme = scheme
            .with_bounds(&by_var)
            .with_neg_bounds(&by_neg_var)
            .with_assoc_eq_constraints(&assoc_eq_by_var)
            .with_record_kinds(&record_kinds_by_var)
            .with_open_row_params(&open_row_vars)
            .with_aspect_arguments(&solved_aspect_arguments(&declared_arguments, |ty| {
                partial_subst.apply(ty)
            }));
        // RFC-0121 §2: remap the impl's `Rest` derivations through the solved
        // substitution; a `Rest` the body unified with `R` is no longer separate.
        let mut row_remainders: HashMap<TypeVar, Vec<(TypeVar, Vec<String>)>> = impl_row_remainders
            .iter()
            .flat_map(|(rest, sources)| sources.iter().map(move |source| (rest, source)))
            .filter_map(|(rest_tv, (r_tv, labels))| {
                let (InferType::Var(rest), InferType::Var(r)) = (
                    partial_subst.apply(&InferType::Var(*rest_tv)),
                    partial_subst.apply(&InferType::Var(*r_tv)),
                ) else {
                    return None;
                };
                (rest != r).then(|| (rest, (r, labels.clone())))
            })
            .fold(HashMap::new(), |mut map, (rest, source)| {
                map.entry(rest).or_default().push(source);
                map
            });
        for fact in propagated_row_remainders {
            let (InferType::Var(source), InferType::Var(remainder)) = (
                partial_subst.apply(&InferType::Var(fact.source)),
                partial_subst.apply(&InferType::Var(fact.remainder)),
            ) else {
                continue;
            };
            if source != remainder {
                row_remainders
                    .entry(remainder)
                    .or_default()
                    .push((source, fact.removed));
            }
        }
        scheme = scheme
            .with_row_remainders(&row_remainders)
            .with_row_view_consumes(&method_row_view_consumes);
        // RFC-0282: a rebuilt body resolves `T::f` through the scheme's parameter names, for the
        // impl's type parameters and the method's own alike (metel-core#2500).
        scheme.param_names = method_scheme_param_names(
            &scheme,
            &impl_generics,
            method,
            &method_tvars_resolved,
            |var| match partial_subst.apply(&InferType::Var(var)) {
                InferType::Var(resolved) => Some(resolved),
                _ => None,
            },
        );
        scheme = scheme
            .with_bounds(&by_var)
            .with_neg_bounds(&by_neg_var)
            .with_assoc_eq_constraints(&assoc_eq_by_var)
            .with_record_kinds(&record_kinds_by_var);
        let scheme = if body_assoc_log.is_empty() {
            scheme
        } else {
            let proj_map = build_assoc_projection_map(
                &body_assoc_log,
                &partial_subst.to_substitution(),
                &scheme,
            );
            scheme.with_assoc_projections(&proj_map)
        };
        let definition_scheme = definition_body_scheme(
            &scheme,
            &definition_names,
            &definition_generics,
            &definition_bounds,
            &partial_subst.to_substitution(),
        );
        let definition_scheme = retain_body_projections(
            definition_scheme,
            &body_assoc_log,
            &partial_subst.to_substitution(),
        );
        ctx.record_definition_template(method.span.clone(), definition_scheme, definition_generics);
        if array_target_generic_name.is_some() {
            ctx.register_array_method_scheme(
                method.name.clone(),
                scheme.clone(),
                struct_tvars_resolved.clone(),
            );
            ctx.register_array_method_scheme_variant(
                method.name.clone(),
                scheme,
                struct_tvars_resolved,
                ib.aspect_name.clone(),
                method.span.clone(),
            );
        } else {
            ctx.register_method_scheme(
                target_name,
                method.name.clone(),
                scheme.clone(),
                struct_tvars_resolved.clone(),
            );
            ctx.register_method_scheme_variant(
                target_name,
                method.name.clone(),
                scheme,
                struct_tvars_resolved,
                ib.aspect_name.clone(),
                method.span.clone(),
            );
        }
    } else if array_target_generic_name.is_some() {
        ctx.register_array_method(method.name.clone(), resolved_fun_ty);
    } else {
        if let (Some(aspect), Some(arguments)) = (&ib.aspect_name, variant_arguments) {
            ctx.register_aspect_method_variant_of(
                target_name,
                method,
                aspect,
                arguments,
                &resolved_fun_ty,
            );
        }
        ctx.register_method(
            target_name,
            method.name.clone(),
            resolved_fun_ty,
            ib.aspect_name.is_none(),
        );
    }
    if let Some(receiver) = method.params.first().and_then(|p| p.receiver.clone()) {
        ctx.register_local_method_receiver(
            target_name,
            &method.name,
            &method.span,
            receiver,
            ib.aspect_name.is_none(),
        );
    }
    Ok(())
}

/// Carry each declared variable's bounds to the variable it was solved to. Two
/// declared variables can solve to one (an open-row parameter `.{ R }` and its
/// tail `R`), so their bounds are merged, never one overwriting the other: an
/// overwrite in hash order made `where R: Copy` vanish in some runs
/// (metel-core#2469). A variable solved to a row view keeps only its field-wise
/// bounds; one solved to anything else is no longer generic and is dropped.
fn remap_bounds_through(
    bounds: &HashMap<TypeVar, Vec<GenericBound>>,
    resolve: impl Fn(TypeVar) -> InferType,
) -> HashMap<TypeVar, Vec<GenericBound>> {
    let mut originals: Vec<_> = bounds.keys().copied().collect();
    originals.sort_unstable();
    let mut merged: HashMap<TypeVar, Vec<GenericBound>> = HashMap::new();
    for original in originals {
        let declared = &bounds[&original];
        let (resolved, kept): (TypeVar, Vec<GenericBound>) = match resolve(original) {
            InferType::Var(resolved) => (resolved, declared.clone()),
            InferType::RowView(source) => {
                let InferType::Var(resolved) = *source else {
                    continue;
                };
                (resolved, field_wise_beyond(declared, &[]))
            }
            // `.{ .n: i64, R }` solves to `R` extended by `.n`. A field-wise bound
            // on the parameter (`where R: Copy`, kept as "every field except
            // `.n`") is a bound on `R` once the extension's labels are taken out.
            extension @ InferType::RowExtend { .. } => {
                let mut labels = Vec::new();
                let mut tail = extension;
                let resolved = loop {
                    match tail {
                        InferType::Var(resolved) => break Some(resolved),
                        InferType::RowView(source) => tail = *source,
                        InferType::RowExtend {
                            fields,
                            tail: inner,
                        } => {
                            labels.extend(fields.into_iter().map(|(label, _)| label));
                            tail = *inner;
                        }
                        // A closed row has no tail left generic.
                        _ => break None,
                    }
                };
                let Some(resolved) = resolved else { continue };
                (resolved, field_wise_beyond(declared, &labels))
            }
            _ => continue,
        };
        merged.entry(resolved).or_default().extend(kept);
    }
    merged
}

/// The field-wise bounds of `declared`, with the given labels (fields a row
/// extension supplies itself) removed from each bound's exceptions.
fn field_wise_beyond(declared: &[GenericBound], labels: &[String]) -> Vec<GenericBound> {
    declared
        .iter()
        .filter_map(|bound| match bound {
            GenericBound::AllFields {
                aspects,
                except,
                interface,
            } => Some(GenericBound::AllFields {
                aspects: aspects.clone(),
                except: except
                    .iter()
                    .filter(|label| !labels.contains(label))
                    .cloned()
                    .collect(),
                interface: *interface,
            }),
            _ => None,
        })
        .collect()
}

pub(super) fn retain_body_projections(
    mut scheme: crate::pipeline::type_checking::type_engine::TypeScheme,
    projections: &crate::pipeline::type_checking::type_engine::AssocProjectionLog,
    subst: &Substitution,
) -> crate::pipeline::type_checking::type_engine::TypeScheme {
    // Body-only projections are definition parameters, not caller quantifiers.
    // Preserve their base/projection relationship and the associated member's
    // declared bounds even when its result never appears in the signature.
    for (base, aspect, member, placeholder) in projections {
        let (InferType::Var(base), InferType::Var(projected)) = (
            subst.apply(&InferType::Var(*base)),
            subst.apply(&InferType::Var(*placeholder)),
        ) else {
            continue;
        };
        let Some(base_index) = scheme.quantified_vars.iter().position(|var| *var == base) else {
            continue;
        };
        let index = if let Some(index) = scheme
            .quantified_vars
            .iter()
            .position(|var| *var == projected)
        {
            index
        } else {
            let index = scheme.quantified_vars.len();
            scheme.quantified_vars.push(projected);
            index
        };
        scheme
            .param_names
            .resize(scheme.quantified_vars.len(), String::new());
        scheme
            .assoc_projections
            .resize(scheme.quantified_vars.len(), None);
        let projection = (base_index, aspect.clone(), member.clone(), projected);
        if !scheme.body_projections.contains(&projection) {
            scheme.body_projections.push(projection.clone());
        }
        scheme.assoc_projections[index] = Some(projection);
    }
    scheme
}

pub(super) fn definition_body_scheme(
    call_scheme: &crate::pipeline::type_checking::type_engine::TypeScheme,
    names: &HashMap<String, TypeVar>,
    generics: &[crate::data::ast::GenericParam],
    body_bounds: &HashMap<TypeVar, Vec<GenericBound>>,
    subst: &Substitution,
) -> crate::pipeline::type_checking::type_engine::TypeScheme {
    let mut scheme = call_scheme.clone();
    let mut resolved_names = HashMap::new();
    for generic in generics {
        if let Some(var) = names.get(&generic.name)
            && let InferType::Var(resolved) = subst.apply(&InferType::Var(*var))
        {
            resolved_names
                .entry(resolved)
                .or_insert_with(|| generic.name.clone());
        }
    }
    // A declared parameter can occur only in a row grant or a body operation.
    // Retaining it here must not add a new caller-visible quantifier.
    let mut declared: Vec<_> = resolved_names.keys().copied().collect();
    declared.sort();
    for variable in declared {
        if !scheme.quantified_vars.contains(&variable) {
            scheme.quantified_vars.push(variable);
        }
    }
    scheme.param_names = scheme
        .quantified_vars
        .iter()
        .map(|var| resolved_names.get(var).cloned().unwrap_or_default())
        .collect();
    // Call-site bounds omit inherited struct requirements checked on the receiver.
    // Definition consumers need those body grants, without strengthening callers.
    let mut named_variables: Vec<_> = names.iter().collect();
    named_variables.sort_by_key(|(name, _)| *name);
    for (index, var) in scheme.quantified_vars.iter().enumerate() {
        let mut seen = HashSet::new();
        let mut grants = named_variables
            .iter()
            .filter(|(_, original)| {
                seen.insert(**original)
                    && subst.apply(&InferType::Var(**original)) == InferType::Var(*var)
            })
            .flat_map(|(_, original)| body_bounds.get(original).into_iter().flatten().cloned())
            .collect::<Vec<_>>();
        for (_, original) in &named_variables {
            if matches!(subst.apply(&InferType::Var(**original)), InferType::RowView(source) if source.as_ref() == &InferType::Var(*var))
            {
                grants.extend(
                    body_bounds
                        .get(original)
                        .into_iter()
                        .flatten()
                        .filter(|b| matches!(b, GenericBound::AllFields { .. }))
                        .cloned(),
                );
            }
        }
        if scheme.bounds.len() <= index {
            scheme.bounds.resize(index + 1, Vec::new());
        }
        for grant in grants {
            if !scheme.bounds[index].iter().any(|existing| {
                matches!((&grant, existing),
                (GenericBound::Aspect(a), GenericBound::Aspect(b)) if a == b)
            }) {
                scheme.bounds[index].push(grant);
            }
        }
    }
    scheme
}

pub(super) fn infer_default_aspect_method(
    method: &AspectMethod,
    target_name: &str,
    aspect_name: &str,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<(), MetelError> {
    let generic_map: HashMap<String, TypeVar> = method
        .generics
        .iter()
        .map(|g| (g.name.clone(), ctx.fresh_type_var_raw()))
        .collect();

    // RFC-0082 §1.2: a bare associated-type name in the aspect's own default
    // method body (e.g. `Item` in `fun get_twice(self) -> Item { ... }`) must
    // resolve to this impl's concrete binding, same as register_default_aspect_method
    // does for the pre-registered signature -- this is the SEPARATE conversion that
    // actually type-checks the default body itself against its declared return type.
    let te_to_infer = |te: &TypeExpr, ctx: &InferContext| -> InferType {
        if let TypeExpr::Named(n, args, _) = te
            && args.is_empty()
            && ctx
                .registry()
                .aspect_assoc_type_decls(aspect_name)
                .is_some_and(|decls| decls.iter().any(|d| d.name == *n))
            && let Some(concrete) = ctx.registry().impl_assoc_type(
                ctx.current_module_path(),
                target_name,
                aspect_name,
                n,
            )
        {
            return type_to_infer(concrete);
        }
        if generic_map.is_empty() {
            type_expr_to_infer_with_self(te, target_name)
        } else {
            type_expr_to_infer_with_generics_and_self(te, &generic_map, target_name)
        }
    };

    // For a primitive target the `self` type must be the concrete primitive, so
    // an inherited default method unifies with call sites that produce
    // `Concrete(Type::I64)` (METEL-149 / METEL-181). User structs stay `Named`.
    let self_ty = match primitive_type_from_name(target_name) {
        Some(prim) => InferType::Concrete(prim),
        None => InferType::Named(
            target_name.to_string(),
            vec![],
            crate::data::types::NominalId(
                ctx.registry()
                    .resolve_type_id(ctx.current_module_path(), target_name),
            ),
        ),
    };
    let param_types: Vec<InferType> = method
        .params
        .iter()
        .map(|p| {
            if p.name == "self" {
                Ok(self_ty.clone())
            } else if let Some(ann) = &p.type_ann {
                Ok(te_to_infer(ann, ctx))
            } else {
                Err(unannotated_parameter(&method.name, p))
            }
        })
        .collect::<Result<Vec<_>, MetelError>>()?;
    let ret_ty = method
        .return_type
        .as_ref()
        .map_or_else(InferType::unit, |ann| te_to_infer(ann, ctx));
    let body = method
        .default_body
        .as_ref()
        .ok_or_else(|| MetelError::internal("missing aspect default body"))?;
    let patched = crate::data::ast::with_impl_type(body, target_name);
    let body = patched.as_ref().unwrap_or(body);

    ctx.push_scope();
    ctx.enter_enclosing_fun(&method.name);
    let saved_flow = ctx.flow_enter_body();
    for (p, pt) in method.params.iter().zip(param_types.iter()) {
        let is_mutable =
            p.mutable || matches!(p.receiver, Some(crate::data::ast::ReceiverKind::RefMut));
        ctx.bind_mono(&p.name, pt.clone(), is_mutable);
    }
    let saved_type_params = ctx.swap_type_params(generic_map);
    let saved_self = ctx.swap_self_type(Some(target_name.to_string()));
    let saved_ret = ctx.push_return_type(ret_ty.clone());
    let body_ty = infer_block(body, ctx, fun_generalizations)?;
    constrain_at_declared_boundary(ctx, body_ty, ret_ty.clone(), body.span.clone());
    ctx.pop_return_type(saved_ret);
    ctx.swap_self_type(saved_self);
    ctx.swap_type_params(saved_type_params);
    ctx.flow_exit_body(saved_flow);
    ctx.leave_enclosing_fun();
    ctx.pop_scope();

    let solved = ctx.solve()?;
    let partial_subst = ctx.default_literal_vars(&solved);
    let fun_ty = InferType::fun(param_types, ret_ty);
    let resolved_fun_ty = partial_subst.apply(&fun_ty);
    ctx.register_method(target_name, method.name.clone(), resolved_fun_ty, false);
    Ok(())
}

/// Replace every anonymous-row placeholder in `ty` (see `ANONYMOUS_ROW_PLACEHOLDER`) by a
/// fresh type variable of its own, so each `..` in a signature is an independent row.
fn freshen_anonymous_row_args(ty: &InferType, ctx: &mut InferContext) -> InferType {
    let mut vars = Vec::new();
    freshen_anonymous_row_args_with_vars(ty, ctx, &mut vars)
}

fn freshen_anonymous_row_args_with_vars(
    ty: &InferType,
    ctx: &mut InferContext,
    vars: &mut Vec<TypeVar>,
) -> InferType {
    match ty {
        InferType::Named(name, args, id) => {
            if args.is_empty() && name == super::super::conversions::ANONYMOUS_ROW_PLACEHOLDER {
                let var = ctx.fresh_var();
                vars.push(match var {
                    InferType::Var(tv) => tv,
                    _ => unreachable!(),
                });
                return var;
            }
            InferType::Named(
                name.clone(),
                args.iter()
                    .map(|a| freshen_anonymous_row_args_with_vars(a, ctx, vars))
                    .collect(),
                id.clone(),
            )
        }
        InferType::Array(inner) => InferType::Array(Box::new(
            freshen_anonymous_row_args_with_vars(inner, ctx, vars),
        )),
        InferType::SizedArray(inner, n) => InferType::SizedArray(
            Box::new(freshen_anonymous_row_args_with_vars(inner, ctx, vars)),
            *n,
        ),
        InferType::Reference(inner) => InferType::Reference(Box::new(
            freshen_anonymous_row_args_with_vars(inner, ctx, vars),
        )),
        InferType::MutReference(inner) => InferType::MutReference(Box::new(
            freshen_anonymous_row_args_with_vars(inner, ctx, vars),
        )),
        other => other.clone(),
    }
}

/// A closure bound with no annotation has no expected function type to take `once` or `var` from,
/// so a capture it consumes without `once` (legality-8) or writes without `var` (legality-25) is a
/// violation as written (metel-core#1684). It is reported after
/// the capture-classification checks, in the order legality-19 fixes. A closure passed where a
/// function type is expected is judged by construction, which knows that type.
fn defer_closure_checks(value: &Expr, ctx: &mut InferContext) {
    if let Expr::Closure { span, .. } = value {
        ctx.defer_closure_checks(span);
    }
}

/// RFC-0282 decision 1: whether `bounds`, with the aspects they require, declare a function without
/// a receiver. Such a type parameter carries evidence: a call passes the type it stands for.
pub(super) fn bounds_declare_receiverless_function(
    bounds: &[GenericBound],
    ctx: &InferContext,
) -> bool {
    let module = ctx.current_module_path();
    let registry = ctx.registry();
    bounds
        .iter()
        .filter_map(GenericBound::aspect_name)
        .flat_map(|aspect| {
            std::iter::once(aspect.to_string()).chain(registry.aspect_super_closure(module, aspect))
        })
        .any(|aspect| {
            registry
                .aspect_method_defs_in(module, &aspect)
                .is_some_and(|defs| {
                    defs.iter().any(|def| {
                        def.params
                            .first()
                            .is_none_or(|param| param.receiver.is_none())
                    })
                })
        })
}

/// The solved variables of `fun`'s declared type parameters that carry evidence (RFC-0282 decision
/// 1), each through `solved`, which gives `None` for one that is not free to quantify. The scheme
/// keeps them even where the signature does not mention them (metel-core#2482).
fn evidence_type_params(
    fun: &FunDecl,
    generic_map: &HashMap<String, TypeVar>,
    type_var_bounds: &HashMap<TypeVar, Vec<GenericBound>>,
    ctx: &InferContext,
    solved: impl Fn(TypeVar) -> Option<TypeVar>,
) -> Vec<TypeVar> {
    fun.generics
        .iter()
        .filter(|generic| !generic.is_row && !generic.is_record)
        .filter_map(|generic| generic_map.get(&generic.name).copied())
        .filter(|var| {
            type_var_bounds
                .get(var)
                .is_some_and(|bounds| bounds_declare_receiverless_function(bounds, ctx))
        })
        .filter_map(solved)
        .collect()
}

/// RFC-0282: `T::f` runs in a generic body rebuilt for the call's types, recovered from the arguments,
/// the result and the evidence a call passes. A type parameter in `generics` that is none of
/// `determined` cannot be named by any call, so a `T::f` through it is rejected here (`T0002`) rather
/// than failing when the body is rebuilt. Every evidence parameter of a function or a method is in
/// its scheme (metel-core#2482, metel-core#2500), so this is a safety net.
fn reject_unreachable_type_parameter_calls(
    generics: &[crate::data::ast::GenericParam],
    body: &crate::data::ast::Block,
    determined: &std::collections::HashSet<&str>,
    fun_name: &str,
) -> Result<(), MetelError> {
    let mut found: Option<(String, String, crate::data::ast::Span)> = None;
    crate::data::decl_walk::for_each_expression(body, &mut |expr| {
        if found.is_none()
            && let crate::data::ast::Expr::Path(segments, _, span) = expr
            && let [head, member] = segments.as_slice()
            && generics
                .iter()
                .any(|generic| generic.name == *head && !generic.is_row && !generic.is_record)
            && !determined.contains(head.as_str())
        {
            found = Some((head.clone(), member.clone(), span.clone()));
        }
    });
    match found {
        Some((head, member, span)) => Err(MetelError::type_error(
            TypeErrorCode::T0002,
            format!(
                "cannot call `{head}::{member}`: `{head}` occurs in no parameter and not in the result of `{fun_name}`, so no call says what it stands for"
            ),
            &span,
        )),
        None => Ok(()),
    }
}
