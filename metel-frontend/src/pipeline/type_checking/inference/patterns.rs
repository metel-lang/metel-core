use super::{
    Expr, FunGeneralization, GenericBound, InferContext, InferType, MatchExpr, MetelError, Pattern,
    Span, Type, TypeErrorCode, TypeVar, infer_block, infer_enum_variant_pattern, infer_expr,
    infer_literal, infer_struct_pattern, type_expr_to_infer_with_generics,
};

pub(super) fn infer_match(
    m: &MatchExpr,
    ctx: &mut InferContext,
    fun_generalizations: &mut Vec<FunGeneralization>,
) -> Result<InferType, MetelError> {
    let raw_scrutinee_ty = infer_expr(&m.scrutinee, ctx, fun_generalizations)?;
    // RFC-0108: a `&T`/`&mut T` scrutinee matches against `T`'s own patterns —
    // peel reference layers before pattern inference, the same way method-call
    // receiver resolution already does. Applying the current substitution first
    // resolves a scrutinee var to its reference shape where solve order allows
    // (matching `Expr::Index`'s own peel), then peels every layer.
    let scrutinee_ty = peel_all_references(&ctx.solve()?.apply(&raw_scrutinee_ty));
    // RFC-0107: resolve bare variant patterns against the scrutinee's enum in Pass 1
    // too, so a one-segment fieldful pattern (`Some { value }`) doesn't hit
    // `infer_pattern`'s two-segment path assertion, and a bare no-field variant
    // (`Red`) is typed as the variant rather than a spurious binding.
    let scrutinee_named_ty = match &scrutinee_ty {
        InferType::Named(name, ..) | InferType::Concrete(Type::Named(name, ..)) => {
            Some(name.clone())
        }
        _ => None,
    };
    let scrutinee_variants: Option<(String, Vec<(String, bool)>)> =
        scrutinee_named_ty.clone().and_then(|name| {
            let by_id = super::scrutinee_nominal_id(&scrutinee_ty)
                .filter(|id| ctx.registry().declared_type_name(*id) == Some(name.as_str()))
                .and_then(|id| ctx.registry().enum_info_by_id(id));
            by_id.or_else(|| ctx.get_enum(&name)).map(|info| {
                (
                    name.clone(),
                    info.variants
                        .iter()
                        .map(|v| (v.name.clone(), v.fields.is_empty()))
                        .collect(),
                )
            })
        });
    // RFC-0032 §4/§5, RFC-0034 §5: same idea, for a struct rather than an enum -- a
    // name can't be both, so this and `scrutinee_variants` above are mutually
    // exclusive by construction.
    let scrutinee_struct_name: Option<String> =
        scrutinee_named_ty.filter(|name| ctx.get_struct_fields(name).is_some());
    let result_var = ctx.fresh_var();
    let mut arm_tys = Vec::with_capacity(m.arms.len());
    // metel-core#958: each arm's row-narrowing move state forks from the state
    // before the `match`, and the arms join afterward — so a later arm never
    // sees an earlier arm's partial move, and a move in any arm still narrows
    // the binding for the code after the `match` (the join is the union).
    let entry_flow = ctx.flow_ref().clone();
    let mut joined_flow = entry_flow.clone();
    let mut any_arm = false;
    for arm in &m.arms {
        let pattern = if let Some((enum_name, variants)) = &scrutinee_variants {
            super::super::construction::resolve_bare_variant(&arm.pattern, enum_name, variants)
        } else if let Some(struct_name) = &scrutinee_struct_name {
            super::super::construction::resolve_struct_pattern(&arm.pattern, struct_name)
        } else {
            arm.pattern.clone()
        };
        let pattern = super::super::construction::resolve_nested_patterns(
            &pattern,
            &scrutinee_ty,
            &InferPatternTypes(ctx),
        );
        *ctx.flow_mut() = entry_flow.clone();
        ctx.push_scope();
        infer_pattern(&pattern, &scrutinee_ty, false, ctx)?;
        retain_match_pattern(&pattern, &scrutinee_ty, &arm.span, ctx);
        if let Some(guard) = &arm.guard {
            let g = infer_expr(guard, ctx, fun_generalizations)?;
            ctx.add_constraint(g, InferType::bool(), arm.span.clone());
        }
        let arm_ty = infer_block(&arm.body, ctx, fun_generalizations)?;
        arm_tys.push((arm_ty, arm.span.clone()));
        ctx.pop_scope();
        joined_flow.union_from(ctx.flow_ref());
        any_arm = true;
    }
    if any_arm {
        *ctx.flow_mut() = joined_flow;
    }
    let sides: Vec<_> = arm_tys.iter().map(|(ty, _)| ty.clone()).collect();
    if let Some(shared) = super::join_siblings(ctx, &sides)? {
        ctx.add_constraint(result_var.clone(), shared.clone(), m.span.clone());
        for (ty, span) in arm_tys {
            ctx.add_expected_constraint(ty, shared.clone(), span);
        }
    } else {
        for (ty, span) in arm_tys {
            ctx.add_constraint(ty, result_var.clone(), span);
        }
    }
    Ok(result_var)
}

fn retain_match_pattern(pattern: &Pattern, ty: &InferType, span: &Span, ctx: &mut InferContext) {
    use super::super::type_engine::{DefinitionMatchPattern, DefinitionMatchPatternKind};
    let mut fact = DefinitionMatchPattern {
        kind: DefinitionMatchPatternKind::Wildcard,
        bindings: Vec::new(),
        enum_variants: Vec::new(),
    };
    match pattern {
        Pattern::Wildcard(_) => {}
        Pattern::Literal(literal, _) => {
            fact.kind = DefinitionMatchPatternKind::Literal(literal.clone());
        }
        Pattern::Binding(name, binding_span) => {
            fact.kind = DefinitionMatchPatternKind::Binding;
            fact.bindings
                .push((None, name.clone(), binding_span.clone(), ty.clone()));
        }
        Pattern::Array { .. } => {
            fact.kind = DefinitionMatchPatternKind::Array;
        }
        Pattern::Record { .. } => {
            fact.kind = DefinitionMatchPatternKind::Record;
        }
        Pattern::Struct {
            name,
            fields,
            field_spans,
            ..
        } => {
            if !retain_struct_match_pattern(name, fields, field_spans, ctx, &mut fact) {
                return;
            }
        }
        Pattern::EnumVariant {
            path,
            fields,
            field_spans,
            ..
        } => {
            let [owner, name] = path.as_slice() else {
                return;
            };
            let Some(info) = ctx.get_enum(owner) else {
                return;
            };
            let Some(variant) = info.variants.iter().find(|variant| variant.name == *name) else {
                return;
            };
            let Some(id) = variant.id else {
                return;
            };
            let Some(variants) = info
                .variants
                .iter()
                .map(|variant| variant.id)
                .collect::<Option<Vec<_>>>()
            else {
                return;
            };
            if fields.len() != field_spans.len() {
                return;
            }
            for (field, field_span) in fields.iter().zip(field_spans) {
                let Some(id) = variant
                    .fields
                    .iter()
                    .find(|entry| entry.name == *field)
                    .and_then(|entry| entry.id)
                else {
                    return;
                };
                let Some(ty) = ctx.lookup_mono_raw(field) else {
                    return;
                };
                fact.bindings
                    .push((Some(id), field.clone(), field_span.clone(), ty));
            }
            fact.kind = DefinitionMatchPatternKind::Variant(id);
            fact.enum_variants = variants;
        }
    }
    ctx.record_definition_match_pattern(span.clone(), fact);
    retain_nested_match_patterns(pattern, ctx);
}

/// RFC-0151 (metel-core#2041): an enum-variant or struct pattern nested in a record or array pattern keeps its own
/// fact, keyed by its span, so a generic body can retain it. Its bindings are already bound in `ctx`.
pub(super) fn retain_nested_match_patterns(pattern: &Pattern, ctx: &mut InferContext) {
    let sub_patterns: Vec<&Pattern> = match pattern {
        Pattern::Record { nested, .. } => nested.iter().map(|(_, sub)| sub).collect(),
        Pattern::Array { elems, .. } => elems.iter().collect(),
        _ => return,
    };
    for sub in sub_patterns {
        if matches!(sub, Pattern::EnumVariant { .. } | Pattern::Struct { .. }) {
            // The type argument is read only for a plain binding, which a nested variant or struct is not.
            retain_match_pattern(sub, &InferType::unit(), sub.span(), ctx);
        } else {
            retain_nested_match_patterns(sub, ctx);
        }
    }
}

fn retain_struct_match_pattern(
    name: &str,
    fields: &[String],
    field_spans: &[Span],
    ctx: &InferContext,
    fact: &mut super::super::type_engine::DefinitionMatchPattern,
) -> bool {
    use super::super::type_engine::DefinitionMatchPatternKind;
    let Some(id) = ctx
        .registry()
        .resolve_type_id(ctx.current_module_path(), name)
    else {
        return false;
    };
    let Some(declared_fields) = ctx.registry().struct_fields_by_id(id) else {
        return false;
    };
    if fields.len() != field_spans.len() {
        return false;
    }
    for (field, field_span) in fields.iter().zip(field_spans) {
        let Some(field_id) = declared_fields
            .iter()
            .find(|entry| entry.name == *field)
            .and_then(|entry| entry.id)
        else {
            return false;
        };
        let Some(field_ty) = ctx.lookup_mono_raw(field) else {
            return false;
        };
        fact.bindings
            .push((Some(field_id), field.clone(), field_span.clone(), field_ty));
    }
    fact.kind = DefinitionMatchPatternKind::Struct(id);
    true
}

#[allow(clippy::too_many_lines)]
pub(super) fn infer_pattern(
    pattern: &Pattern,
    scrutinee_ty: &InferType,
    mutable: bool,
    ctx: &mut InferContext,
) -> Result<(), MetelError> {
    let span = pattern_span(pattern);
    match pattern {
        Pattern::Wildcard(_) => {}
        Pattern::Literal(lit, _) => {
            let lit_ty = infer_literal(lit, ctx);
            ctx.add_constraint(scrutinee_ty.clone(), lit_ty, span.clone());
        }
        Pattern::Binding(name, _) => {
            ctx.bind_mono(name, scrutinee_ty.clone(), mutable);
        }
        Pattern::EnumVariant {
            path,
            fields,
            field_spans: _,
            rest: _,
            span: pat_span,
        } => {
            let [enum_name, variant_name] = path.as_slice() else {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("unresolved pattern path `{}`", path.join("::")),
                    pat_span,
                ));
            };
            infer_enum_variant_pattern(
                enum_name,
                variant_name,
                fields,
                scrutinee_ty,
                pat_span,
                ctx,
            )?;
        }
        Pattern::Struct {
            name,
            fields,
            field_spans: _,
            rest,
            span: pat_span,
        } => {
            infer_struct_pattern(name, fields, *rest, scrutinee_ty, pat_span, ctx)?;
        }
        Pattern::Record {
            fields,
            labels,
            ignored_fields,
            nested,
            field_spans: _,
            rest,
            rest_binding,
            span: pat_span,
        } => {
            if rest_binding.is_some()
                && matches!(
                    scrutinee_ty,
                    InferType::Reference(_) | InferType::MutReference(_)
                )
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    "record remainder patterns require an owned scrutinee; borrowing the remainder is not supported",
                    pat_span,
                ));
            }
            let mut named_fields: Vec<String> =
                labels.iter().chain(ignored_fields).cloned().collect();
            // Record rows are canonicalized by label; preserve that invariant when
            // bound and discarded pattern fields are stored in separate lists.
            named_fields.sort_by(|a, b| crate::data::types::label_cmp(a, b));
            // A remainder binding needs a decomposition, but field presence is a
            // separate requirement: diagnose an unproven selected field first.
            // Otherwise an unconstrained row reports only that its remainder is
            // indeterminate, hiding the actionable missing-presence error.
            let peeled = peel_all_references(&ctx.solve()?.apply(scrutinee_ty));
            if rest_binding.is_some() {
                let row_tail = match &peeled {
                    InferType::Var(tv) => Some((*tv, Vec::<String>::new())),
                    InferType::RowExtend { fields, tail } => match tail.as_ref() {
                        InferType::Var(tv) => {
                            Some((*tv, fields.iter().map(|(label, _)| label.clone()).collect()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((tv, already_known)) = row_tail {
                    for field_name in &named_fields {
                        if already_known.iter().any(|label| label == field_name) {
                            continue;
                        }
                        match resolve_row_bound_field(ctx, tv, field_name, pat_span) {
                            Some(Ok(_)) => {}
                            _ if collect_remainder_facts(&peeled, pat_span, ctx).is_ok_and(
                                |facts| facts.fields.iter().any(|(name, _)| name == field_name),
                            ) => {}
                            Some(Err(_)) | None => {
                                return Err(MetelError::type_error(
                                    TypeErrorCode::T0012,
                                    format!("field `{field_name}` is not known to be present"),
                                    pat_span,
                                ));
                            }
                        }
                    }
                }
            }
            // RFC-0254 (row-bounds legality-7): a pattern against a declared type parameter reads
            // it as a place: it ends in `..` even under a closed bound (an exact public row says
            // nothing of private fields) and takes nothing out, so it binds no remainder.
            let read_only = super::read_only_param(ctx, scrutinee_ty);
            if let Some(param) = &read_only
                && (rest_binding.is_some() || !*rest)
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!(
                        "a record pattern against the type parameter `{param}` reads it in place: \
                         end it with `..`{}",
                        if rest_binding.is_some() {
                            ", which binds nothing -- a remainder would take fields out of it"
                        } else {
                            ", even under a closed bound, whose row says nothing of private fields"
                        }
                    ),
                    pat_span,
                ));
            }
            let remainder_ty = rest_binding
                .as_ref()
                .map(|_| infer_record_remainder(&named_fields, scrutinee_ty, pat_span, ctx))
                .transpose()?;
            // #646: an abstract, row-bounded generic type parameter (`<T:
            // { x: f64, .. }>`) has no concrete field count for `unify`'s exact-match
            // `InferType::Record` arm to check against -- resolve it the same way
            // `resolve_row_bound_field` already does for field access, instead of
            // falling into that unify path (which would either reject a legitimate
            // row-bound match or, worse, silently demand fields the bound never
            // promised).
            let row_bounds = if let InferType::Var(tv) = &peeled {
                ctx.bounds_for_type_var(*tv).map(|bounds| {
                    bounds
                        .into_iter()
                        .filter(|b| matches!(b, GenericBound::Row(_)))
                        .collect::<Vec<_>>()
                })
            } else {
                None
            }
            .filter(|rows| !rows.is_empty());

            if let Some((rest_name, _)) = rest_binding {
                let facts = collect_remainder_facts(&peeled, pat_span, ctx)?;
                for (field_name, binder) in labels.iter().zip(fields) {
                    let field_ty = facts
                        .fields
                        .iter()
                        .find(|(name, _)| name == field_name)
                        .map(|(_, ty)| ty.clone())
                        .ok_or_else(|| {
                            MetelError::type_error(
                                TypeErrorCode::T0012,
                                format!("field `{field_name}` is not known to be present"),
                                pat_span,
                            )
                        })?;
                    ctx.bind_mono(binder, field_ty, mutable);
                }
                if let Some(rest_ty) = remainder_ty {
                    ctx.bind_mono(rest_name, rest_ty, mutable);
                }
            } else if let Some(row_bounds) = row_bounds {
                let InferType::Var(tv) = &peeled else {
                    unreachable!("row_bounds is only Some when peeled is a Var")
                };
                let is_open = row_bounds
                    .iter()
                    .any(|b| matches!(b, GenericBound::Row(row) if row.open));
                if *rest {
                    // Non-binding rest: permits fields the pattern doesn't name,
                    // including ones the bound itself never lists (an open bound's
                    // "possibly more" is exactly this — unnamed and undiscoverable).
                } else if is_open {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0001,
                        "a record pattern can't exhaustively match an open row bound -- \
                         its full field set isn't known here; add a trailing `..`",
                        pat_span,
                    ));
                } else {
                    let bound_fields: Vec<&str> = row_bounds
                        .iter()
                        .filter_map(|b| match b {
                            GenericBound::Row(row) => Some(row),
                            GenericBound::Aspect(_) | GenericBound::AllFields { .. } => None,
                        })
                        .flat_map(|row| row.fields.iter().map(|f| f.label.as_str()))
                        .collect();
                    let missing: Vec<&str> = bound_fields
                        .iter()
                        .filter(|name| !named_fields.iter().any(|f| f == *name))
                        .copied()
                        .collect();
                    if !missing.is_empty() {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0001,
                            format!(
                                "record pattern does not name field(s) {} of the row-bounded \
                                 type parameter -- name them or add `..`",
                                missing.join(", ")
                            ),
                            pat_span,
                        ));
                    }
                }
                for (field_name, binder) in labels.iter().zip(fields) {
                    match resolve_row_bound_field(ctx, *tv, field_name, pat_span) {
                        Some(Ok(field_ty)) => ctx.bind_mono(binder, field_ty, mutable),
                        Some(Err(error)) => return Err(error),
                        None => unreachable!("row bound already confirmed present above"),
                    }
                }
                for field_name in ignored_fields {
                    match resolve_row_bound_field(ctx, *tv, field_name, pat_span) {
                        Some(Ok(_)) => {}
                        Some(Err(_)) => {
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0012,
                                format!("field `{field_name}` is not known to be present"),
                                pat_span,
                            ));
                        }
                        None => unreachable!("row bound already confirmed present above"),
                    }
                }
                if let (Some((rest_name, _)), Some(rest_ty)) = (rest_binding, remainder_ty) {
                    ctx.bind_mono(rest_name, rest_ty, mutable);
                }
            } else if *rest || matches!(&peeled, InferType::Named(..) | InferType::Residual { .. })
            {
                let record_fields = match &peeled {
                    InferType::Record(record_fields) => record_fields.clone(),
                    InferType::Named(name, args, nominal) => {
                        nominal_record_fields(name, args, nominal, pat_span, ctx)?
                    }
                    InferType::Residual {
                        brand,
                        args,
                        fields,
                    } => residual_pattern_fields(brand, args, fields, pat_span, ctx)?,
                    _ => {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0012,
                            "record pattern remainder requires a known record row",
                            pat_span,
                        ));
                    }
                };
                if !*rest && record_fields.len() != named_fields.len() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        "record pattern must name every field or include a remainder",
                        pat_span,
                    ));
                }
                for (field_name, binder) in labels.iter().zip(fields) {
                    let Some((_, field_ty)) =
                        record_fields.iter().find(|(name, _)| name == field_name)
                    else {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0012,
                            format!("field `{field_name}` is not known to be present"),
                            pat_span,
                        ));
                    };
                    ctx.bind_mono(binder, field_ty.clone(), mutable);
                }
                for field_name in ignored_fields {
                    if !record_fields.iter().any(|(name, _)| name == field_name) {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0012,
                            format!("field `{field_name}` is not known to be present"),
                            pat_span,
                        ));
                    }
                }
            } else {
                let field_vars: Vec<(String, InferType)> = named_fields
                    .iter()
                    .map(|name| (name.clone(), ctx.fresh_var()))
                    .collect();
                ctx.add_constraint(
                    scrutinee_ty.clone(),
                    InferType::Record(field_vars.clone()),
                    pat_span.clone(),
                );
                for (name, ty) in field_vars {
                    if let Some(position) = labels.iter().position(|label| *label == name) {
                        ctx.bind_mono(&fields[position], ty, mutable);
                    }
                }
            }
            // RFC-0151: a sub-pattern matches the value its generated binder holds.
            for (binder, sub_pattern) in nested {
                let field_ty = ctx.lookup_local_type(binder).ok_or_else(|| {
                    MetelError::internal("record sub-pattern binder was not bound")
                })?;
                infer_pattern(sub_pattern, &field_ty, mutable, ctx)?;
            }
        }
        Pattern::Array {
            elems,
            rest,
            span: pat_span,
        } => {
            let elem_var = ctx.fresh_var();
            if rest.is_some() {
                // Rest pattern: scrutinee must be an Array or SizedArray, bind rest as Array
                ctx.add_constraint(
                    scrutinee_ty.clone(),
                    InferType::Array(Box::new(elem_var.clone())),
                    pat_span.clone(),
                );
                if let Some((rest_name, _)) = rest {
                    ctx.bind_mono(
                        rest_name,
                        InferType::Array(Box::new(elem_var.clone())),
                        false,
                    );
                }
            } else {
                // Exact pattern: scrutinee must be [T; N] where N = elems.len()
                let n = elems.len() as u64;
                // Keep an already-known length mismatch for construction's
                // exhaustiveness check (T0008), rather than turning it into
                // an earlier unification mismatch (T0001). This preserves the
                // diagnostic for exact-count patterns while literals now retain
                // their intrinsic `[T; N]` type during inference.
                let resolved = ctx
                    .solve()
                    .map_or_else(|_| scrutinee_ty.clone(), |subst| subst.apply(scrutinee_ty));
                if !matches!(resolved, InferType::SizedArray(_, actual) if actual != n) {
                    ctx.add_constraint(
                        scrutinee_ty.clone(),
                        InferType::SizedArray(Box::new(elem_var.clone()), n),
                        pat_span.clone(),
                    );
                }
            }
            for pat in elems {
                infer_pattern(pat, &elem_var, false, ctx)?;
            }
        }
    }
    Ok(())
}

fn infer_record_remainder(
    fields: &[String],
    scrutinee_ty: &InferType,
    span: &Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    let solved = ctx.solve()?.apply(scrutinee_ty);
    let facts = collect_remainder_facts(&solved, span, ctx)?;
    let shape = if let Some(tail) = &facts.tail {
        InferType::RowExtend {
            fields: facts.fields.clone(),
            tail: Box::new(tail.clone()),
        }
    } else {
        InferType::Record(facts.fields.clone())
    };
    ctx.record_definition_record_shape(span.clone(), shape);
    let remainder = build_remainder_type(fields, &solved, &facts, span, ctx)?;
    // RFC-0243 (metel-core#2138): the rest of a struct, or of a residual of one, keeps the brand: a
    // residual of its type.
    Ok(match (&solved, remainder) {
        (
            InferType::Named(brand, args, _) | InferType::Residual { brand, args, .. },
            InferType::Record(fields),
        ) => InferType::Residual {
            brand: brand.clone(),
            args: args.clone(),
            fields,
        },
        (_, remainder) => remainder,
    })
}

/// The fields a record pattern sees on a residual: its present fields, under the same access rule
/// as for the whole struct ([`nominal_record_fields`]).
pub(super) fn residual_pattern_fields(
    brand: &str,
    args: &[InferType],
    fields: &[(String, InferType)],
    span: &Span,
    ctx: &InferContext,
) -> Result<Vec<(String, InferType)>, MetelError> {
    nominal_record_fields(brand, args, &crate::data::types::NominalId::NONE, span, ctx)?;
    Ok(fields.to_vec())
}

struct CollectedRemainderFacts {
    fields: Vec<(String, InferType)>,
    tail: Option<InferType>,
    saw_decomposition: bool,
}

fn collect_remainder_facts(
    solved: &InferType,
    span: &Span,
    ctx: &mut InferContext,
) -> Result<CollectedRemainderFacts, MetelError> {
    let mut known_fields = Vec::new();
    let mut tail = None;
    let mut saw_decomposition = false;
    let mut current = match solved {
        InferType::Named(name, args, nominal) => {
            InferType::Record(nominal_record_fields(name, args, nominal, span, ctx)?)
        }
        InferType::Residual {
            brand,
            args,
            fields,
        } => InferType::Record(residual_pattern_fields(brand, args, fields, span, ctx)?),
        other => other.clone(),
    };
    let mut visited = std::collections::HashSet::new();
    loop {
        match current {
            InferType::RowView(source) => {
                current = *source;
            }
            InferType::Record(mut row_fields) => {
                known_fields.append(&mut row_fields);
                break;
            }
            InferType::RowExtend {
                mut fields,
                tail: next,
            } => {
                known_fields.append(&mut fields);
                match *next {
                    InferType::RowView(source) => {
                        current = *source;
                    }
                    InferType::Var(tv) => {
                        if !visited.insert(tv) {
                            tail = Some(InferType::Var(tv));
                            break;
                        }
                        if let Some((mut decomposed, next_tail)) =
                            ctx.row_decomposition_for_type_var(tv)
                        {
                            saw_decomposition = true;
                            known_fields.append(&mut decomposed);
                            if let Some(next_tv) = next_tail {
                                current = InferType::Var(next_tv);
                                continue;
                            }
                            return Err(MetelError::type_error(
                                TypeErrorCode::T0012,
                                "the row facts do not determine the remainder type; name the open tail in a row equation",
                                span,
                            ));
                        }
                        tail = Some(InferType::Var(tv));
                        break;
                    }
                    other => {
                        current = other;
                    }
                }
            }
            InferType::Var(tv) => {
                if !visited.insert(tv) {
                    tail = Some(InferType::Var(tv));
                    break;
                }
                if let Some((mut decomposed, next_tail)) = ctx.row_decomposition_for_type_var(tv) {
                    saw_decomposition = true;
                    known_fields.append(&mut decomposed);
                    if let Some(next_tv) = next_tail {
                        current = InferType::Var(next_tv);
                        continue;
                    }
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0012,
                        "the row facts do not determine the remainder type; name the open tail in a row equation",
                        span,
                    ));
                }
                if saw_decomposition {
                    // A named tail is an opaque row, not an empty closed record.
                    // Presence-only bounds on that tail do not enumerate it.
                    tail = Some(InferType::Var(tv));
                } else {
                    known_fields.extend(collect_closed_row_bound_fields(tv, span, ctx)?);
                }
                break;
            }
            other => {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0012,
                    format!("record remainder pattern requires a record, got `{other}`"),
                    span,
                ));
            }
        }
    }
    Ok(CollectedRemainderFacts {
        fields: known_fields,
        tail,
        saw_decomposition,
    })
}

fn collect_closed_row_bound_fields(
    tv: TypeVar,
    span: &Span,
    ctx: &mut InferContext,
) -> Result<Vec<(String, InferType)>, MetelError> {
    let rows = ctx
        .bounds_for_type_var(tv)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|bound| match bound {
            GenericBound::Row(row) => Some(row),
            GenericBound::Aspect(_) | GenericBound::AllFields { .. } => None,
        })
        .collect::<Vec<_>>();
    if rows.iter().any(|row| row.open) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            "the field is known to exist, but the remainder type cannot be determined; add a row decomposition",
            span,
        ));
    }
    let mut fields = Vec::new();
    for field in rows.iter().flat_map(|row| &row.fields) {
        let ty = match resolve_row_bound_field(ctx, tv, &field.label, span) {
            Some(Ok(ty)) => ty,
            _ => InferType::Var(ctx.fresh_row_field_var(tv, &field.label)),
        };
        if !fields.iter().any(|(name, _)| name == &field.label) {
            fields.push((field.label.clone(), ty));
        }
    }
    Ok(fields)
}

fn build_remainder_type(
    fields: &[String],
    solved: &InferType,
    facts: &CollectedRemainderFacts,
    span: &Span,
    ctx: &mut InferContext,
) -> Result<InferType, MetelError> {
    let mut remaining = facts
        .fields
        .iter()
        .filter(|(name, _)| !fields.contains(name))
        .cloned()
        .collect::<Vec<_>>();
    for name in fields {
        if !known_fields_has_field(&remaining, name)
            && !facts.fields.iter().any(|(known, _)| known == name)
        {
            let is_entitled = match &solved {
                InferType::Var(tv) => resolve_row_bound_field(ctx, *tv, name, span).is_some(),
                InferType::RowExtend { tail, .. } => match &**tail {
                    InferType::Var(tv) => resolve_row_bound_field(ctx, *tv, name, span).is_some(),
                    _ => false,
                },
                _ => false,
            };
            let message = if is_entitled {
                format!(
                    "field `{name}` is known to exist, but the remainder type cannot be determined; add a row decomposition"
                )
            } else {
                format!("field `{name}` is not known to be present in this record")
            };
            return Err(MetelError::type_error(TypeErrorCode::T0012, message, span));
        }
    }
    remaining.sort_by(|(left, _), (right, _)| left.cmp(right));
    Ok(match &facts.tail {
        Some(tail) if remaining.is_empty() && !facts.saw_decomposition => InferType::RowExtend {
            fields: vec![],
            tail: Box::new(tail.clone()),
        },
        Some(tail) => InferType::RowExtend {
            fields: remaining,
            tail: Box::new(tail.clone()),
        },
        None => InferType::Record(remaining),
    })
}

/// RFC-0254 (open-rows legality-6, -7): a struct value spread is shorthand for the field accesses it
/// stands for, written where it is: it reaches every field field access reaches there (all of them
/// inside the declaring module, the public ones elsewhere). A borrowed source keeps its value (its
/// reached fields are copied; the caller checks they are `Copy`). An owned source has its reached
/// fields moved, so it must reach every one, and the value is consumed with its brand forgotten:
/// the explicit conversion to an anonymous record. An owned spread of a `Deinit` type would break up
/// a value its destructor needs, and is rejected.
pub(super) fn struct_spread_fields(
    name: &str,
    args: &[InferType],
    nominal_id: Option<crate::identity::symbols::SymbolId>,
    through_reference: bool,
    span: &Span,
    ctx: &InferContext,
) -> Result<Vec<(String, InferType)>, MetelError> {
    let declared: Vec<String> = nominal_id
        .and_then(|id| ctx.registry().struct_fields_by_id(id))
        .or_else(|| ctx.get_struct_fields(name))
        .map(|fields| fields.iter().map(|f| f.name.clone()).collect())
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0012,
                format!("cannot determine the fields of `{name}`"),
                span,
            )
        })?;
    let mut reached = Vec::new();
    let mut left_behind = Vec::new();
    let mut type_params = None;
    for field in &declared {
        let (entry, declaring_module, visibility, params) =
            super::resolve_struct_field_by_identity(ctx, nominal_id, name, field, span)?;
        type_params = type_params.or(params);
        if super::check_field_visibility(
            &entry,
            name,
            ctx.current_module_path(),
            declaring_module.as_ref(),
            visibility.as_ref(),
            span,
            "spread",
        )
        .is_ok()
        {
            reached.push((entry.name.clone(), entry.ty.clone()));
        } else {
            left_behind.push(entry.name.clone());
        }
    }
    if !through_reference {
        if let Some(field) = left_behind.first() {
            return Err(MetelError::type_error(
                TypeErrorCode::T0009,
                format!(
                    "spreading an owned `{name}` here would leave its private field `{field}` behind; \
                     spread a borrow, `.{{ ..&value }}`, to copy the fields reachable here"
                ),
                span,
            ));
        }
        let ty = InferType::Named(
            name.to_string(),
            args.to_vec(),
            crate::data::types::NominalId::NONE,
        );
        if ctx.registry().infer_type_satisfies_aspect(
            ctx.current_module_path(),
            &ty,
            "Deinit",
            &ctx.current_aspect_assumptions(),
        ) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "cannot spread an owned `{name}`: it implements `Deinit`, whose destructor needs \
                     the whole value; spread a borrow, `.{{ ..&value }}`, to copy its fields"
                ),
                span,
            ));
        }
    }
    let mut subst = super::Substitution::new();
    for (param, arg) in type_params.unwrap_or_default().iter().zip(args) {
        subst.bind(*param, arg.clone());
    }
    let mut fields: Vec<(String, InferType)> = reached
        .into_iter()
        .map(|(label, ty)| (label, subst.apply(&ty)))
        .collect();
    fields.sort_by(|(left, _), (right, _)| crate::data::types::label_cmp(left, right));
    Ok(fields)
}

/// RFC-0254 (open-rows legality-6, -7): a residual's spread reaches its present fields that field
/// access reaches here; an owned one must reach them all, as for a whole struct.
pub(super) fn residual_spread_fields(
    brand: &str,
    fields: Vec<(String, InferType)>,
    through_reference: bool,
    span: &Span,
    ctx: &InferContext,
) -> Result<Vec<(String, InferType)>, MetelError> {
    let mut reached = Vec::new();
    for (label, ty) in fields {
        let visible = match super::resolve_struct_field_by_identity(ctx, None, brand, &label, span)
        {
            Ok((entry, declaring_module, visibility, _)) => super::check_field_visibility(
                &entry,
                brand,
                ctx.current_module_path(),
                declaring_module.as_ref(),
                visibility.as_ref(),
                span,
                "spread",
            )
            .is_ok(),
            // A record brand (or one this module cannot name) keeps its present fields.
            Err(_) => true,
        };
        if visible {
            reached.push((label, ty));
        } else if !through_reference {
            return Err(MetelError::type_error(
                TypeErrorCode::T0009,
                format!(
                    "spreading an owned `{brand}` here would leave its private field `{label}` \
                     behind; spread a borrow, `.{{ ..&value }}`, to copy the fields reachable here"
                ),
                span,
            ));
        }
    }
    Ok(reached)
}

/// A field of `brand` that a projection tail's row does not name and that field access cannot
/// reach here: what makes the tail opaque (RFC-0253, open-rows legality-8).
pub(super) fn hidden_remaining_field(
    brand: &str,
    row: &crate::pipeline::type_checking::type_engine::RowConstraint,
    span: &Span,
    ctx: &InferContext,
) -> Option<String> {
    let declared: Vec<String> = ctx
        .get_struct_fields(brand)?
        .iter()
        .map(|f| f.name.clone())
        .collect();
    declared.into_iter().find(|field| {
        !row.fields.iter().any(|named| named.label == *field)
            && super::resolve_struct_field_by_identity(ctx, None, brand, field, span).is_ok_and(
                |(entry, declaring_module, visibility, _)| {
                    super::check_field_visibility(
                        &entry,
                        brand,
                        ctx.current_module_path(),
                        declaring_module.as_ref(),
                        visibility.as_ref(),
                        span,
                        "spread",
                    )
                    .is_err()
                },
            )
    })
}

pub(super) fn nominal_record_fields(
    name: &str,
    args: &[InferType],
    nominal: &crate::data::types::NominalId,
    span: &Span,
    ctx: &InferContext,
) -> Result<Vec<(String, InferType)>, MetelError> {
    // RFC-0243 (metel-core#2138): a record pattern decomposes a struct where every one of its
    // fields is accessible, all of them inside the declaring module and the public ones elsewhere.
    // The struct is found by the value's own identity first: its name need not be in scope here
    // (a value returned from another module), and a block-local type is not found by name.
    let registry = ctx.registry();
    let id = nominal
        .get()
        .filter(|id| registry.struct_fields_by_id(*id).is_some())
        .or_else(|| {
            registry
                .projection_struct_fields(ctx.current_module_path(), name)
                .map(|(id, _, _)| id)
        });
    let Some((id, fields)) = id.and_then(|id| Some((id, registry.struct_fields_by_id(id)?))) else {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!(
                "`{name}` is not a struct; a record pattern decomposes only anonymous records and structs"
            ),
            span,
        ));
    };
    let home = registry
        .struct_declaring_module_by_id(id)
        .is_none_or(|home| home.as_slice() == ctx.current_module_path());
    if !home
        && let Some(field) = fields
            .iter()
            .find(|field| field.visibility != crate::data::ast::Visibility::Public)
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0009,
            format!(
                "cannot decompose `{name}` outside its module: its field `{}` is private",
                field.name
            ),
            span,
        ));
    }
    let params = registry
        .struct_type_params_by_id(id)
        .cloned()
        .unwrap_or_default();
    let mut subst = super::Substitution::new();
    for (param, arg) in params.iter().zip(args) {
        subst.bind(*param, arg.clone());
    }
    let assumptions = ctx.current_aspect_assumptions();
    let ty = InferType::Named(name.to_string(), args.to_vec(), nominal.clone());
    if ctx.registry().infer_type_satisfies_aspect(
        ctx.current_module_path(),
        &ty,
        "Deinit",
        &assumptions,
    ) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!("cannot decompose `{name}` because it implements `Deinit`"),
            span,
        ));
    }
    Ok(fields
        .iter()
        .map(|field| (field.name.clone(), subst.apply(&field.ty)))
        .collect())
}

fn known_fields_has_field(fields: &[(String, InferType)], name: &str) -> bool {
    fields.iter().any(|(known, _)| known == name)
}

pub(super) fn pattern_span(pattern: &Pattern) -> &Span {
    match pattern {
        Pattern::Wildcard(s)
        | Pattern::Binding(_, s)
        | Pattern::Literal(_, s)
        | Pattern::EnumVariant { span: s, .. }
        | Pattern::Struct { span: s, .. }
        | Pattern::Record { span: s, .. }
        | Pattern::Array { span: s, .. } => s,
    }
}

pub(super) fn named_type_name(ty: &InferType) -> Option<String> {
    match ty {
        InferType::Named(name, ..) => Some(name.clone()),
        InferType::Reference(inner) | InferType::MutReference(inner) => named_type_name(inner),
        InferType::Concrete(c) => primitive_type_name(c),
        _ => None,
    }
}

pub(super) fn record_projection_base_expr(path: &[String], span: &Span) -> Expr {
    if path.len() == 1 {
        Expr::Ident(path[0].clone(), span.clone())
    } else {
        // Synthesised for inference; no per-segment spans (module-segment
        // go-to-definition reads the parser's own `Expr::Path`, metel-core#1070).
        Expr::Path(path.to_vec(), Vec::new(), span.clone())
    }
}

/// Peels every reference layer of a chain (RFC-0067a §3's auto-deref chain
/// guarantee applies to method dispatch the same as field access — mirrors
/// `named_type_name`'s own recursion, which already handles arbitrary depth).
pub(super) fn peel_all_references(ty: &InferType) -> InferType {
    match ty {
        InferType::Reference(inner) | InferType::MutReference(inner) => peel_all_references(inner),
        other => other.clone(),
    }
}

/// Resolve `field` against `tv`'s row bound(s), for an abstract, row-bounded generic
/// type parameter (`<T: { x: f64, .. }>`) — the read and write sides of field
/// access share this exact lookup, mirroring how `MethodCall`'s slow path resolves a
/// method against an aspect bound instead of a concrete receiver type.
///
/// Returns `None` when `tv` has no row bound at all, so the caller falls through to
/// the nominal-struct path unchanged. Returns `Some(Ok(_))` when the field is listed
/// (typed or untyped), and `Some(Err(_))` when a row bound exists but doesn't list
/// `field` — a dedicated error instead of the generic, misleading "add a type
/// annotation" T0002 the nominal-struct fallback would otherwise produce, since no
/// annotation fixes a missing row-bound field.
pub(super) fn resolve_row_bound_field(
    ctx: &mut InferContext,
    tv: TypeVar,
    field: &str,
    span: &Span,
) -> Option<Result<InferType, MetelError>> {
    if ctx.row_excludes_field(tv, field) {
        return Some(Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!("no field `{field}` on the derived row remainder"),
            span,
        )));
    }
    // RFC-0121 installment 2: `Handle.{ fd, ..R }` desugars into its own
    // parallel side-table (`fun_projection_tail_constraints`), never into the
    // ordinary bounds table `bounds_for_type_var` below reads -- see that
    // table's own doc comment for why. Check it first and independently, so
    // field access on a `Handle.{ fd, ..R }`-typed parameter works the same
    // way an ordinary row-bounded generic parameter's does.
    if let Some((brand, row)) = ctx.projection_tail_constraint_for_type_var(tv) {
        return Some(if row.fields.iter().any(|f| f.label == *field) {
            let var = ctx.fresh_row_field_var(tv, field);
            // The anchor declares the field's type: a field of a non-generic brand has that type
            // now, so a method call on it finds its receiver (metel-core#2238).
            if let Ok((entry, _, _, params)) =
                super::resolve_struct_field_by_identity(ctx, None, &brand, field, span)
                && params.as_ref().is_none_or(Vec::is_empty)
            {
                ctx.add_constraint(InferType::Var(var), entry.ty, span.clone());
            }
            Ok(InferType::Var(var))
        } else {
            Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!(
                    "no field `{field}` on `{brand}.{{ {} }}`",
                    row.fields
                        .iter()
                        .map(|f| f.label.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                span,
            ))
        });
    }
    let bounds = ctx.bounds_for_type_var(tv)?;
    for bound in &bounds {
        if let GenericBound::Row(row) = bound
            && let Some(row_field) = row.fields.iter().find(|f| f.label == *field)
        {
            return Some(Ok(match &row_field.ty {
                Some(type_expr) => type_expr_to_infer_with_generics(type_expr, ctx.type_params()),
                None => InferType::Var(ctx.fresh_row_field_var(tv, field)),
            }));
        }
    }
    if bounds.iter().any(|b| matches!(b, GenericBound::Row(_))) {
        let is_open = bounds
            .iter()
            .any(|b| matches!(b, GenericBound::Row(row) if row.open));
        let mut msg = format!(
            "no field `{field}` on type parameter (bounds: {})",
            bounds
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" + ")
        );
        if is_open {
            msg.push_str(
                "\n       hint: an open row bound only makes its explicitly listed fields \
                 accessible; a caller's extra fields aren't reachable from inside the \
                 function yet",
            );
        }
        return Some(Err(MetelError::type_error(TypeErrorCode::T0003, msg, span)));
    }
    None
}

/// Whether a `&mut self` method call through this receiver type has write access
/// *somewhere* along the chain — true the moment a `MutReference` layer is found,
/// regardless of how many shared `Reference` layers wrap it from the outside (a
/// shared reference to a `&mut T` still carries that inner `&mut T`'s own write
/// capability; reading it out doesn't downgrade it). All-`Reference` chains with
/// no `MutReference` anywhere have no write access at all.
/// Whether the receiver is reached *through a shared reference* — a reference
/// chain, none of whose layers grants mutable access.
///
/// Distinct from `!chain_provides_mut_access`, which is also true of an owned
/// receiver. An owned receiver may still be mutated when its binding is `var`,
/// so it must fall through to the binding check rather than be rejected here.
pub(super) fn is_shared_reference_chain(ty: &InferType) -> bool {
    matches!(ty, InferType::Reference(_)) && !chain_provides_mut_access(ty)
}

pub(super) fn chain_provides_mut_access(ty: &InferType) -> bool {
    match ty {
        InferType::MutReference(_) => true,
        InferType::Reference(inner) => chain_provides_mut_access(inner),
        _ => false,
    }
}

/// Canonical registry name for a primitive [`Type`], or `None` for non-primitive
/// types (tuples, arrays, functions, …). This is the single source of truth for
/// mapping a concrete primitive to the string key used in method and aspect-impl
/// registries.
pub(in crate::pipeline::type_checking) fn primitive_type_name(ty: &Type) -> Option<String> {
    let name = match ty {
        Type::Str => "String",
        Type::Boolean => "boolean",
        Type::Char => "Char",
        Type::I8 => "i8",
        Type::I16 => "i16",
        Type::I32 => "i32",
        Type::I64 => "i64",
        Type::U8 => "u8",
        Type::U16 => "u16",
        Type::U32 => "u32",
        Type::U64 => "u64",
        Type::F32 => "f32",
        Type::F64 => "f64",
        _ => return None,
    };
    Some(name.to_string())
}

/// Inverse of [`primitive_type_name`]: the concrete primitive [`Type`] for a
/// registry name, or `None` if the name is not a primitive. Used so that an
/// `impl` whose target is a primitive (e.g. `impl Display for i64`) builds its
/// `self` type as `Concrete(I64)` — matching what call sites produce — rather
/// than `Named("i64", [])`, which the unifier cannot bridge.
pub(in crate::pipeline::type_checking) fn primitive_type_from_name(name: &str) -> Option<Type> {
    let ty = match name {
        "String" => Type::Str,
        "boolean" => Type::Boolean,
        "Char" => Type::Char,
        "i8" => Type::I8,
        "i16" => Type::I16,
        "i32" => Type::I32,
        "i64" => Type::I64,
        "u8" => Type::U8,
        "u16" => Type::U16,
        "u32" => Type::U32,
        "u64" => Type::U64,
        "f32" => Type::F32,
        "f64" => Type::F64,
        _ => return None,
    };
    Some(ty)
}

pub(super) fn builtin_pattern_method_type(
    recv_ty: &InferType,
    method: &str,
    arg_tys: &[InferType],
    span: &Span,
) -> Option<Result<InferType, MetelError>> {
    let recv_ty = peel_all_references(recv_ty);
    let _ = span;
    if matches!(recv_ty, InferType::Array(_) | InferType::SizedArray(_, _))
        && method == "len"
        && arg_tys.is_empty()
    {
        return Some(Ok(InferType::int()));
    }

    None
}

/// `PatternTypes` over the inference types of Pass 1 (RFC-0151, metel-core#2053).
pub(super) struct InferPatternTypes<'a>(pub &'a InferContext);

impl InferPatternTypes<'_> {
    fn named_record_field(
        &self,
        ty: &InferType,
        args: Vec<InferType>,
        label: &str,
    ) -> Option<InferType> {
        let id = super::scrutinee_nominal_id(ty)?;
        let fields = self.0.registry().struct_fields_by_id(id)?;
        let mut remap = super::super::type_engine::Substitution::new();
        if let Some(params) = self.0.registry().raw_struct_type_params().get(&id) {
            for (&param, arg) in params.iter().zip(args) {
                remap.bind(param, arg);
            }
        }
        fields
            .iter()
            .find(|field| field.name == label)
            .map(|field| remap.apply(&field.ty))
    }
}

impl super::super::construction::PatternTypes<InferType> for InferPatternTypes<'_> {
    fn kind(&self, ty: &InferType) -> super::super::construction::NominalPatternKind {
        use super::super::construction::NominalPatternKind;
        let (InferType::Named(name, ..) | InferType::Concrete(Type::Named(name, ..))) = ty else {
            return NominalPatternKind::Other;
        };
        let by_id = super::scrutinee_nominal_id(ty)
            .filter(|id| self.0.registry().declared_type_name(*id) == Some(name.as_str()))
            .and_then(|id| self.0.registry().enum_info_by_id(id));
        if let Some(info) = by_id.or_else(|| self.0.get_enum(name)) {
            NominalPatternKind::Enum(
                name.clone(),
                info.variants
                    .iter()
                    .map(|v| (v.name.clone(), v.fields.is_empty()))
                    .collect(),
            )
        } else if self.0.get_struct_fields(name).is_some() {
            NominalPatternKind::Struct(name.clone())
        } else {
            NominalPatternKind::Other
        }
    }

    fn field(&self, ty: &InferType, label: &str) -> Option<InferType> {
        match ty {
            InferType::Record(fields) | InferType::RowExtend { fields, .. } => fields
                .iter()
                .find(|(name, _)| name == label)
                .map(|(_, ty)| ty.clone()),
            InferType::Concrete(Type::Record(fields)) => fields
                .iter()
                .find(|(name, _)| name == label)
                .map(|(_, ty)| InferType::Concrete(ty.clone())),
            // A named record's declared fields, with its type arguments substituted (metel-core#2054).
            InferType::Named(_, args, _) => self.named_record_field(ty, args.clone(), label),
            InferType::Concrete(Type::Named(_, args, _)) => self.named_record_field(
                ty,
                args.iter()
                    .map(super::super::type_engine::type_to_infer)
                    .collect(),
                label,
            ),
            _ => None,
        }
    }

    fn element(&self, ty: &InferType) -> Option<InferType> {
        match ty {
            InferType::Array(item) | InferType::SizedArray(item, _) => Some(item.as_ref().clone()),
            _ => None,
        }
    }
}
