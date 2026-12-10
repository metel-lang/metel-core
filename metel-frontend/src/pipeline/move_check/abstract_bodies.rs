//! Ownership of retained definition-time operations (ADR-0063).

use std::collections::{HashMap, HashSet};

use crate::data::abstract_body::{
    AbstractBinding, AbstractBlock, AbstractBodyPreparation, AbstractBound, AbstractCaptureMode,
    AbstractClosure, AbstractExpr, AbstractExprKind, AbstractFieldSelection, AbstractMatchPattern,
    AbstractParameterFacts, AbstractParameterId, AbstractPassingMode, AbstractPlace,
    AbstractReceiverMode, AbstractRecordPattern, AbstractStatement, AbstractType,
};
use crate::data::typed_ast::TypedFunDecl;
use crate::data::types::{CallMultiplicity, Type, UseMultiplicity};
use crate::identity::BindingId;

use super::{Checker, FlowState, MoveCause, MoveViolationKind, Place, Projection};

#[derive(Clone)]
struct Environment<'a> {
    facts: &'a [AbstractParameterFacts],
    nominal_ownership: &'a [crate::data::abstract_body::AbstractNominalOwnership],
    module: &'a [String],
    types: HashMap<BindingId, AbstractType>,
    names: HashMap<String, String>,
    borrowed_captures: HashSet<BindingId>,
    /// See [`FlowState::mark_reusable_capture`].
    reusable_captures: HashSet<BindingId>,
    /// The by-value captures of a closure that is neither `var` nor `once`, which nothing may write.
    reading_captures: HashSet<BindingId>,
    /// The captures a closure holds by `[&x]`, which cannot authorize a write.
    shared_captures: HashSet<BindingId>,
    borrowed_array_bindings: HashSet<BindingId>,
    /// The written names of the definition's type parameters, for messages.
    parameter_names: HashMap<AbstractParameterId, String>,
}

impl Environment<'_> {
    /// `ty` as a message writes it: a parameter by its name, a nominal with its arguments.
    fn render(&self, ty: &AbstractType) -> String {
        match ty {
            AbstractType::Parameter(id) => self
                .parameter_names
                .get(id)
                .cloned()
                .unwrap_or_else(|| "_".to_string()),
            AbstractType::Named {
                name, arguments, ..
            } => {
                let head = name.rsplit("::").next().unwrap_or(name);
                if arguments.is_empty() {
                    head.to_string()
                } else {
                    let shown: Vec<String> = arguments.iter().map(|a| self.render(a)).collect();
                    format!("{head}<{}>", shown.join(", "))
                }
            }
            AbstractType::Concrete(ty) => ty.to_string(),
            AbstractType::Closure { .. } => "a closure".to_string(),
            AbstractType::Reference(inner) => format!("&{}", self.render(inner)),
            AbstractType::MutReference(inner) => format!("&var {}", self.render(inner)),
            _ => "_".to_string(),
        }
    }

    fn bind(&mut self, binding: &AbstractBinding, state: &mut FlowState) {
        let key = binding_key(binding.identity);
        self.names.insert(key.clone(), binding.name.clone());
        self.types.insert(binding.identity, binding.ty.clone());
        state.bind(&key);
    }

    fn parameter(&self, id: AbstractParameterId) -> Result<&AbstractParameterFacts, String> {
        self.facts
            .iter()
            .find(|facts| facts.parameter == id)
            .ok_or_else(|| "abstract parameter has no retained fact environment".to_string())
    }

    fn equal_parameter_facts(
        &self,
        id: AbstractParameterId,
    ) -> Result<Vec<&AbstractParameterFacts>, String> {
        self.parameter(id)?;
        Ok(crate::data::abstract_body::equal_parameter_facts(
            self.facts, id,
        ))
    }

    fn present_fields(ty: &AbstractType) -> Option<&[(String, AbstractType)]> {
        match ty {
            AbstractType::Record(fields) | AbstractType::Residual { fields, .. } => Some(fields),
            _ => None,
        }
    }
}

impl Checker<'_> {
    /// Analyse a generic definition from its retained abstract body. When that cannot
    /// complete the body is recorded as unanalysed, so `--move-check` fails with `I0011`
    /// rather than passing on a partial result (ADR-0063).
    // arch-implements: ["arch.move-check.requirement-6", "arch.move-check.requirement-10"]
    pub(super) fn analyze_generic_definition(&mut self, fun: &TypedFunDecl, module: &[String]) {
        if !self.check_retained_abstract_body(fun, module) {
            let reason = self.report.abstract_body_fallbacks.last().map_or_else(
                || "abstract analysis did not complete".to_string(),
                |fallback| fallback.reason.clone(),
            );
            self.record_skipped_generic_body(&fun.span, reason);
        }
        // A function declared in the body sees none of the enclosing bindings (RFC-0195), so each is
        // analysed on its own, whether or not the enclosing body could be (ADR-0068).
        for nested in &fun.nested_definitions {
            self.analyze_generic_definition(nested, module);
        }
    }

    pub(super) fn check_retained_abstract_body(
        &mut self,
        fun: &TypedFunDecl,
        module: &[String],
    ) -> bool {
        let body = match &fun.abstract_body {
            Some(AbstractBodyPreparation::Typed(body)) => body,
            other => {
                let reason = match other {
                    Some(AbstractBodyPreparation::Pending { reason }) => reason.clone(),
                    // Type checking reports it as T0008 before move checking runs.
                    Some(AbstractBodyPreparation::NonExhaustiveMatch { .. }) => {
                        "a match misses a case (T0008)".to_string()
                    }
                    _ => "definition has no retained abstract body".to_string(),
                };
                return self.record_abstract_fallback(
                    fun,
                    super::AbstractBodyFallbackStage::Preparation,
                    reason,
                );
            }
        };
        let Some(signature) = &fun.abstract_signature else {
            return self.record_abstract_fallback(
                fun,
                super::AbstractBodyFallbackStage::Preparation,
                "definition has no retained abstract signature".to_string(),
            );
        };
        let Some(facts) = signature.facts.as_deref() else {
            return self.record_abstract_fallback(
                fun,
                super::AbstractBodyFallbackStage::Preparation,
                "definition has no retained abstract fact environment".to_string(),
            );
        };
        let combined: Vec<AbstractParameterFacts>;
        let facts = if body.local_parameters.is_empty() {
            facts
        } else {
            combined = facts
                .iter()
                .chain(&body.local_parameters)
                .cloned()
                .collect();
            &combined
        };
        let mut env = Environment {
            facts,
            nominal_ownership: &body.nominal_ownership,
            module,
            types: HashMap::new(),
            names: body
                .binding_names
                .iter()
                .map(|(binding, name)| (binding_key(*binding), name.clone()))
                .collect(),
            borrowed_captures: HashSet::new(),
            reusable_captures: HashSet::new(),
            reading_captures: HashSet::new(),
            shared_captures: HashSet::new(),
            borrowed_array_bindings: HashSet::new(),
            parameter_names: signature
                .parameters
                .iter()
                .filter_map(|parameter| Some((parameter.id, parameter.name.clone()?)))
                .collect(),
        };
        let mark = self.report.mark();
        // A definition's exits cannot reach a loop surrounding its declaration.
        let enclosing_loops = std::mem::take(&mut self.loop_frames);
        let mut state = FlowState::default();
        state.push_scope();
        for (parameter, source) in body.parameters.iter().zip(&fun.params) {
            env.bind(parameter, &mut state);
            // Inference retains bare Self even for a borrowed receiver. Ownership
            // must preserve the receiver declaration's access, not grant ownership.
            if matches!(
                source.receiver,
                Some(crate::data::ast::ReceiverKind::Ref | crate::data::ast::ReceiverKind::RefMut)
            ) {
                env.borrowed_captures.insert(parameter.identity);
            }
        }
        let result = self.check_abstract_block(&body.block, &mut env, &mut state);
        self.loop_frames = enclosing_loops;
        if let Err(reason) = result {
            // No partial analysis is presented as a complete ownership result.
            self.report.rewind_to(mark);
            return self.record_abstract_fallback(
                fun,
                super::AbstractBodyFallbackStage::Ownership,
                reason,
            );
        }
        for violation in &mut self.report.violations[mark.violations..] {
            if let Some(name) = env.names.get(violation.use_place.root()) {
                violation.binding.clone_from(name);
                violation.use_place = display_place(&violation.use_place, name);
                violation.moved_place = display_place(&violation.moved_place, name);
            }
        }
        self.report
            .checked_abstract_generic_bodies
            .push(fun.span.clone());
        true
    }

    fn record_abstract_fallback(
        &mut self,
        fun: &TypedFunDecl,
        stage: super::AbstractBodyFallbackStage,
        reason: String,
    ) -> bool {
        self.report
            .abstract_body_fallbacks
            .push(super::AbstractBodyFallback {
                span: fun.span.clone(),
                stage,
                reason,
            });
        false
    }

    fn check_abstract_block(
        &mut self,
        block: &AbstractBlock,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        state.push_scope();
        for statement in &block.statements {
            self.check_abstract_statement(statement, env, state)?;
        }
        if let Some(tail) = &block.tail {
            self.consume_abstract_expr(tail, env, state, MoveCause::Other)?;
        }
        state.pop_scope();
        Ok(())
    }

    fn check_abstract_statement(
        &mut self,
        statement: &AbstractStatement,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if state.diverged {
            return Ok(());
        }
        match statement {
            AbstractStatement::DestructureRecord { pattern, value, .. } => {
                self.check_abstract_record_pattern(pattern, value, env, state)?;
            }
            AbstractStatement::Bind { binding, value, .. } => {
                self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
                env.bind(binding, state);
            }
            AbstractStatement::Expr(expression) => {
                self.observe_abstract_expr(expression, env, state)?;
            }
            AbstractStatement::While {
                condition, body, ..
            } => self.check_abstract_loop(Some(condition), body, env, state)?,
            AbstractStatement::ForIn {
                binding,
                iterable,
                mode,
                body,
                ..
            } => {
                self.check_abstract_for_in(binding, iterable, *mode, body, env, state)?;
            }
            AbstractStatement::For {
                init,
                condition,
                step,
                body,
                ..
            } => {
                state.push_scope();
                if let Some(init) = init {
                    self.check_abstract_statement(init, env, state)?;
                }
                if state.diverged {
                    state.pop_scope();
                    return Ok(());
                }
                let mut result = Ok(());
                self.check_loop_body(
                    env.module,
                    state,
                    condition
                        .as_ref()
                        .is_some_and(|condition| condition.ty != AbstractType::Never),
                    |checker, _, state| {
                        if result.is_ok() {
                            result = checker.check_abstract_for_pass(
                                condition.as_deref(),
                                step.as_deref(),
                                body,
                                env,
                                state,
                            );
                        }
                    },
                );
                state.pop_scope();
                result?;
            }
        }
        Ok(())
    }

    fn check_abstract_for_pass(
        &mut self,
        condition: Option<&AbstractExpr>,
        step: Option<&AbstractExpr>,
        body: &AbstractBlock,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if let Some(condition) = condition {
            self.observe_abstract_expr(condition, env, state)?;
        }
        if state.diverged {
            return Ok(());
        }
        let step_scope = state.clone();
        self.check_abstract_block(body, env, state)?;
        // Continue states must pass through the step before becoming back edges.
        // Break and return states must never execute it.
        let frame = self
            .loop_frames
            .last_mut()
            .ok_or("for loop has no flow frame")?;
        let continued = frame.continue_reached;
        frame.continue_reached = false;
        let back_edge = std::mem::take(&mut frame.back_edge);
        if continued {
            if state.diverged {
                // Back-edge unions contain moves, not binding/scope metadata.
                *state = step_scope;
                state.clear_moved();
                state.union_from(&back_edge);
            } else {
                state.union_from(&back_edge);
            }
            state.diverged = false;
        }
        if !state.diverged
            && let Some(step) = step
        {
            self.observe_abstract_expr(step, env, state)?;
        }
        Ok(())
    }

    fn consume_abstract_expr(
        &mut self,
        expr: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
        cause: MoveCause,
    ) -> Result<(), String> {
        if state.diverged {
            return Ok(());
        }
        let Some(abstract_place) = expr.place() else {
            if let AbstractExprKind::Array(items) = &expr.kind {
                return self.consume_abstract_items(items.iter(), env, state);
            }
            return self.observe_abstract_expr(expr, env, state);
        };
        self.observe_abstract_place_inputs(expr, env, state)?;
        self.consume_abstract_place(expr, &abstract_place, env, state, cause)
    }

    // Pattern projections share one already-evaluated scrutinee. Re-evaluating
    // its indices for each bound field would duplicate their ownership effects.
    fn consume_abstract_place(
        &mut self,
        expr: &AbstractExpr,
        abstract_place: &AbstractPlace,
        env: &Environment<'_>,
        state: &mut FlowState,
        cause: MoveCause,
    ) -> Result<(), String> {
        let place = ownership_place(abstract_place.binding, &abstract_place.projections);
        let copy = self.abstract_is_copy(&expr.ty, env)?;
        if !copy
            && env
                .borrowed_array_bindings
                .contains(&abstract_place.binding)
        {
            self.report_illegal_move(
                &place,
                expr.span.clone(),
                abstract_type_bucket(&expr.ty),
                MoveViolationKind::BorrowedArrayElementMove,
            );
            return Ok(());
        }
        if !copy && env.borrowed_captures.contains(&abstract_place.binding) {
            let diagnostic_place = source_place(expr).unwrap_or_else(|| place.clone());
            self.report_illegal_move(
                &diagnostic_place,
                expr.span.clone(),
                abstract_type_bucket(&expr.ty),
                MoveViolationKind::MoveOutOfReference,
            );
            return Ok(());
        }
        if !copy && let Some(kind) = self.abstract_illegal_move(expr, env)? {
            let diagnostic_place = source_place(expr).unwrap_or_else(|| place.clone());
            self.report_illegal_move(
                &diagnostic_place,
                expr.span.clone(),
                abstract_type_bucket(&expr.ty),
                kind,
            );
            return Ok(());
        }
        self.observe_abstract_place(expr, &place, env, state);
        let empty_residual =
            matches!(&expr.ty, AbstractType::Residual { fields, .. } if fields.is_empty());
        let nominal_remainder = if empty_residual && place.projections().is_empty() {
            env.types
                .get(&abstract_place.binding)
                .map_or(Ok(false), |root| {
                    self.abstract_is_copy(root, env).map(|copy| !copy)
                })?
        } else {
            false
        };
        if !copy || nominal_remainder {
            if env.reusable_captures.contains(&abstract_place.binding) {
                let diagnostic_place = source_place(expr).unwrap_or_else(|| place.clone());
                self.report_illegal_move(
                    &diagnostic_place,
                    expr.span.clone(),
                    abstract_type_bucket(&expr.ty),
                    MoveViolationKind::ConsumedCaptureWithoutOnce,
                );
            }
            let reason = if copy {
                None
            } else {
                self.explain_not_copy(&expr.ty, env)
            };
            state.record_move_because(
                place,
                expr.span.clone(),
                cause,
                abstract_type_bucket(&expr.ty),
                reason,
            );
        }
        Ok(())
    }

    /// Why `ty` is not `Copy`, in the words of the four causes of RFC-0224 section 2: no declaration, an
    /// argument of the flow with no `Copy` bound, an argument that is itself not `Copy`, or a bare
    /// parameter. `None` when the cause is a checker limitation (undecided) or not one of those, so the
    /// message never suggests a bound that would not help (metel-core#1959).
    fn explain_not_copy(&self, ty: &AbstractType, env: &Environment<'_>) -> Option<String> {
        match ty {
            AbstractType::Parameter(id) => self.explain_parameter_not_copy(*id, env),
            AbstractType::Named {
                arguments,
                identity,
                ..
            } => match self
                .registry
                .nominal_copy_blame(identity, arguments, env.facts)?
            {
                crate::pipeline::type_checking::type_engine::CopyBlame::NoDeclaration => Some(
                    format!("`{}` does not derive or implement `Copy`", env.render(ty)),
                ),
                crate::pipeline::type_checking::type_engine::CopyBlame::Limitation(reason) => {
                    Some(limitation_message(&env.render(ty), reason))
                }
                crate::pipeline::type_checking::type_engine::CopyBlame::Argument(position) => {
                    let argument = arguments.get(position)?;
                    let shown = env.render(argument);
                    let head = format!("`{}` is `Copy` only when `{shown}` is", env.render(ty));
                    match argument {
                        AbstractType::Parameter(id) => Some(format!(
                            "{head}, and {}",
                            self.explain_parameter_not_copy(*id, env)?
                        )),
                        AbstractType::Closure { .. } => Some(format!(
                            "{head}, and this closure owns a capture that is not `Copy`"
                        )),
                        _ => Some(format!("{head}, and `{shown}` is not `Copy`")),
                    }
                }
            },
            _ => None,
        }
    }

    fn explain_parameter_not_copy(
        &self,
        id: AbstractParameterId,
        env: &Environment<'_>,
    ) -> Option<String> {
        let facts = env.equal_parameter_facts(id).ok()?;
        let name = env.render(&AbstractType::Parameter(id));
        if facts
            .iter()
            .any(|facts| facts.row_kind || facts.open_row_parameter || facts.record_kind)
        {
            return Some(limitation_message(
                &format!("`{name}`"),
                "a row- or record-kinded parameter is `Copy` by its fields, not by a bound",
            ));
        }
        let copy = self.registry.copy_aspect_id()?;
        let forbidden = facts.iter().any(|facts| {
            facts.negative.iter().any(
                |bound| matches!(bound, AbstractBound::Aspect(aspect) if aspect.identity == copy),
            )
        });
        Some(if forbidden {
            format!("`{name}` is bounded `!Copy`")
        } else {
            format!("`{name}` has no `Copy` bound; add `{name}: Copy`")
        })
    }

    fn check_abstract_record_pattern(
        &mut self,
        pattern: &AbstractRecordPattern,
        value: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        self.abstract_record_destructor_absence(&value.ty, env)?;
        if let Some(place) = value.place() {
            self.observe_abstract_place_inputs(value, env, state)?;
            let ownership = ownership_place(place.binding, &place.projections);
            if !self.record_descendant_use_if_moved(&ownership, &value.span, state) {
                self.consume_abstract_record_pattern(pattern, value, &place, env, state)?;
            }
        } else {
            self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
        }
        for binding in pattern
            .bindings
            .iter()
            .filter_map(|field| field.binding.as_ref())
            .chain(pattern.remainder.iter())
        {
            env.bind(binding, state);
        }
        // RFC-0151 (metel-core#2042): beside a remainder the whole place is already consumed, so a sub-pattern only
        // binds; it must not consume a field of a place that has just been moved.
        if pattern.remainder.is_some() {
            for (_, sub_pattern) in &pattern.nested {
                Self::bind_pattern_bindings(sub_pattern, env, state);
            }
            return Ok(());
        }
        // RFC-0151: each sub-pattern consumes and binds from the place of its own field.
        for (field, sub_pattern) in &pattern.nested {
            let field = AbstractExpr {
                ty: field.ty.clone(),
                kind: AbstractExprKind::FieldAccess {
                    object: Box::new(value.clone()),
                    selection: field.selection.clone(),
                    auto_dereferences: 0,
                },
                span: value.span.clone(),
            };
            self.apply_abstract_match_pattern(sub_pattern, &field, env, state)?;
        }
        Ok(())
    }

    fn consume_abstract_record_pattern(
        &mut self,
        pattern: &AbstractRecordPattern,
        value: &AbstractExpr,
        place: &AbstractPlace,
        env: &Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if pattern.remainder.is_some() {
            return self.consume_abstract_place(value, place, env, state, MoveCause::Other);
        }
        for field in pattern.bindings.iter().chain(&pattern.discarded) {
            let field = AbstractExpr {
                ty: field.ty.clone(),
                kind: AbstractExprKind::FieldAccess {
                    object: Box::new(value.clone()),
                    selection: field.selection.clone(),
                    auto_dereferences: 0,
                },
                span: value.span.clone(),
            };
            let place = field
                .place()
                .ok_or("record pattern field has no retained place")?;
            self.consume_abstract_place(&field, &place, env, state, MoveCause::Other)?;
        }
        Ok(())
    }

    fn abstract_record_destructor_absence(
        &self,
        ty: &AbstractType,
        env: &Environment<'_>,
    ) -> Result<(), String> {
        let AbstractType::Parameter(parameter) = ty else {
            return Ok(());
        };
        let facts = env.equal_parameter_facts(*parameter)?;
        if facts
            .iter()
            .any(|fact| fact.record_kind || fact.row_kind || fact.open_row_parameter)
        {
            return Ok(());
        }
        let drop = self
            .registry
            .resolve_type_id(&["std".to_string(), "core".to_string()], "Deinit");
        if self.abstract_is_copy(ty, env)? || facts.iter().any(|fact| fact.negative.iter().any(|bound| matches!(bound, AbstractBound::Aspect(aspect) if Some(aspect.identity) == drop))) {
            return Ok(());
        }
        Err("record destructuring requires retained destructor-absence evidence".to_string())
    }

    fn observe_abstract_place(
        &mut self,
        expr: &AbstractExpr,
        place: &Place,
        _env: &Environment<'_>,
        state: &FlowState,
    ) {
        let narrowed_intact = place.projections().is_empty()
            && Environment::present_fields(&expr.ty).is_some_and(|fields| {
                state.moved_record_for_descendant_use(place).is_none()
                    && fields.iter().all(|(label, _)| {
                        state
                            .moved_record_for_whole_use(
                                &place
                                    .clone()
                                    .with_projection(Projection::field(label.clone())),
                            )
                            .is_none()
                    })
            });
        if !narrowed_intact {
            self.record_whole_use_if_moved(place, &expr.span, state, None);
        }
    }

    fn observe_abstract_expr(
        &mut self,
        expr: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if let Some(place) = expr.place() {
            self.observe_abstract_place_inputs(expr, env, state)?;
            let place = ownership_place(place.binding, &place.projections);
            self.observe_abstract_place(expr, &place, env, state);
            return Ok(());
        }
        match &expr.kind {
            AbstractExprKind::ArrayView(value) => self.borrow_abstract_receiver(value, env, state),
            AbstractExprKind::SharedReferenceView(value)
            | AbstractExprKind::CallableView(value)
            | AbstractExprKind::RowView(value)
            | AbstractExprKind::RepeatArray { value, .. } => {
                self.consume_abstract_expr(value, env, state, MoveCause::Other)
            }
            AbstractExprKind::Literal(_)
            | AbstractExprKind::StaticMember { .. }
            | AbstractExprKind::UnitVariant(_) => Ok(()),
            AbstractExprKind::ArrayLength(receiver) => {
                self.borrow_abstract_receiver(receiver, env, state)
            }
            AbstractExprKind::Binary { left, right, .. } => {
                self.observe_abstract_expr(left, env, state)?;
                self.observe_abstract_expr(right, env, state)
            }
            AbstractExprKind::Unary { operand, .. } | AbstractExprKind::NumericCast(operand) => {
                self.observe_abstract_expr(operand, env, state)
            }
            AbstractExprKind::Array(items) => {
                for item in items {
                    self.observe_abstract_expr(item, env, state)?;
                }
                Ok(())
            }
            AbstractExprKind::StructLiteral { fields } => {
                self.consume_abstract_items(fields.iter().map(|(_, value)| value), env, state)
            }
            AbstractExprKind::RecordLiteral { fields, spread } => {
                self.consume_abstract_record(fields, spread.as_ref(), env, state)
            }
            AbstractExprKind::Borrow {
                value,
                temporary,
                mutable,
            } => {
                if *mutable && !*temporary {
                    self.check_abstract_capture_write(value, env, true);
                }
                if *temporary {
                    self.consume_abstract_expr(value, env, state, MoveCause::Other)
                } else {
                    self.observe_abstract_expr(value, env, state)
                }
            }
            AbstractExprKind::Assign { .. } => self.observe_abstract_assignment(expr, env, state),
            AbstractExprKind::Call(call) => {
                let AbstractType::Function {
                    call: multiplicity,
                    mutation,
                    ..
                } = &call.signature
                else {
                    return Err("abstract call has no callable contract".to_string());
                };
                // Calling a `var` function writes the callable, which a `[&f]` capture cannot authorize; a
                // by-value capture's permission is its closure's (legality-30).
                if *mutation == crate::data::types::CallMutation::Mutating {
                    self.check_abstract_capture_write(&call.callee, env, false);
                }
                if call.order.input_first() {
                    self.consume_abstract_argument(&call.arguments[0], env, state)?;
                    if state.diverged {
                        return Ok(());
                    }
                }
                if *multiplicity == CallMultiplicity::Once {
                    self.consume_abstract_receiver(&call.callee, env, state, MoveCause::Other)?;
                } else {
                    self.observe_abstract_expr(&call.callee, env, state)?;
                }
                self.consume_remaining_abstract_arguments(&call.arguments, &call.order, env, state)
            }
            AbstractExprKind::MethodCall(call) => {
                self.observe_abstract_method_call(call, env, state)
            }
            _ => self.observe_abstract_control_flow(expr, env, state),
        }
    }

    fn observe_abstract_assignment(
        &mut self,
        expr: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        let AbstractExprKind::Assign {
            operator,
            target,
            projections,
            inputs,
            value,
            ..
        } = &expr.kind
        else {
            return Err("abstract assignment lost its retained operation".to_string());
        };
        {
            let written = ownership_place(*target, projections);
            let kind = if env.shared_captures.contains(target) {
                Some(MoveViolationKind::WriteThroughSharedCapture)
            } else if env.reading_captures.contains(target)
                && crate::ownership::flow_state::writes_capture_memory(&written)
            {
                Some(MoveViolationKind::WriteToCaptureWithoutVar)
            } else {
                None
            };
            if let Some(kind) = kind {
                self.report_illegal_move(
                    &written,
                    expr.span.clone(),
                    abstract_type_bucket(&value.ty),
                    kind,
                );
            }
        }
        self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
        if state.diverged {
            return Ok(());
        }
        let base_moved = if let Some((_, base)) = projections.split_last() {
            let base = ownership_place(*target, base);
            self.record_descendant_use_if_moved(&base, &expr.span, state)
        } else {
            false
        };
        for input in inputs {
            self.observe_abstract_expr(input, env, state)?;
            if state.diverged {
                return Ok(());
            }
        }
        let place = ownership_place(*target, projections);
        if !base_moved && !matches!(operator, crate::data::ast::AssignOp::Assign) {
            self.record_whole_use_if_moved(&place, &expr.span, state, None);
        }
        state.reinitialize(&place);
        Ok(())
    }

    /// A write through `expr`: a `[&x]` capture refuses it, and so does a by-value capture of a closure that is
    /// neither `var` nor `once` where `by_value_too` (legality-25).
    fn check_abstract_capture_write(
        &mut self,
        expr: &AbstractExpr,
        env: &Environment<'_>,
        by_value_too: bool,
    ) {
        let Some(place) = expr.place() else {
            return;
        };
        let kind = if env.shared_captures.contains(&place.binding) {
            MoveViolationKind::WriteThroughSharedCapture
        } else if by_value_too
            && env.reading_captures.contains(&place.binding)
            && crate::ownership::flow_state::writes_capture_memory(&ownership_place(
                place.binding,
                &place.projections,
            ))
        {
            MoveViolationKind::WriteToCaptureWithoutVar
        } else {
            return;
        };
        let written = ownership_place(place.binding, &place.projections);
        self.report_illegal_move(
            &written,
            expr.span.clone(),
            abstract_type_bucket(&expr.ty),
            kind,
        );
    }

    fn borrow_abstract_receiver(
        &mut self,
        receiver: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if receiver.place().is_some() {
            self.observe_abstract_expr(receiver, env, state)
        } else {
            self.consume_abstract_expr(receiver, env, state, MoveCause::Other)
        }
    }

    fn observe_abstract_method_call(
        &mut self,
        call: &crate::data::abstract_body::AbstractMethodCall,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if call.order.input_first() {
            self.consume_abstract_argument(&call.arguments[0], env, state)?;
            if state.diverged {
                return Ok(());
            }
        }
        if call.receiver_mode == AbstractReceiverMode::MutableReference {
            self.check_abstract_capture_write(&call.receiver, env, true);
        }
        if call.receiver_mode == AbstractReceiverMode::Value {
            self.consume_abstract_receiver(&call.receiver, env, state, MoveCause::ByValueReceiver)?;
        } else {
            self.borrow_abstract_receiver(&call.receiver, env, state)?;
        }
        if let crate::data::abstract_body::AbstractMethodOrigin::Aspect(aspect) = call.origin
            && crate::identity::symbols::is_callable_aspect(aspect)
            && let [argument] = call.arguments.as_slice()
            && let AbstractExprKind::RecordLiteral {
                fields,
                spread: None,
            } = &argument.value.kind
        {
            // RFC-0161 (metel-core#2136): the row of a callable aspect's method stands for the
            // arguments of the call `e(args)`; an `&var` one is reborrowed, as for a parameter.
            for (_, value) in fields {
                if matches!(value.ty, AbstractType::MutReference(_)) {
                    self.observe_abstract_expr(value, env, state)?;
                } else {
                    self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
                }
            }
            return Ok(());
        }
        self.consume_remaining_abstract_arguments(&call.arguments, &call.order, env, state)
    }

    fn observe_abstract_place_inputs(
        &mut self,
        expr: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        match &expr.kind {
            AbstractExprKind::Index { object, index, .. } => {
                self.observe_abstract_place_inputs(object, env, state)?;
                self.observe_abstract_expr(index, env, state)
            }
            AbstractExprKind::Dereference(object)
            | AbstractExprKind::FieldAccess { object, .. } => {
                self.observe_abstract_place_inputs(object, env, state)
            }
            _ => Ok(()),
        }
    }

    fn consume_abstract_items<'a>(
        &mut self,
        items: impl Iterator<Item = &'a AbstractExpr>,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        for item in items {
            self.consume_abstract_expr(item, env, state, MoveCause::Other)?;
        }
        Ok(())
    }

    fn consume_abstract_record(
        &mut self,
        fields: &[(String, AbstractExpr)],
        spread: Option<&(Box<AbstractExpr>, usize)>,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        // RFC-0191: a replaced field is overwritten, so the literal may still read it after the
        // spread (`{ ..r, .n = r.n + 1 }`). The row's other fields are unknown here, so the spread
        // is consumed after the written operands when they read the spread's binding only through
        // the written labels; any other shape keeps the spread-first order.
        let deferred = spread.filter(|(value, _)| reads_only_written_labels(fields, value));
        for index in 0..=fields.len() {
            if let Some((value, position)) = spread
                && *position == index
                && deferred.is_none()
            {
                self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
            }
            if let Some((_, value)) = fields.get(index) {
                self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
            }
        }
        if let Some((value, _)) = deferred {
            self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
        }
        Ok(())
    }

    fn consume_remaining_abstract_arguments(
        &mut self,
        arguments: &[crate::data::abstract_body::AbstractArgument],
        order: &crate::data::typed_ast::CallOrder,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        for index in order.remaining_indices(arguments.len()) {
            if order.input_first() && state.diverged {
                break;
            }
            self.consume_abstract_argument(&arguments[index], env, state)?;
        }
        Ok(())
    }

    fn consume_abstract_argument(
        &mut self,
        argument: &crate::data::abstract_body::AbstractArgument,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        if argument.mode == AbstractPassingMode::MutableReference {
            self.check_abstract_capture_write(&argument.value, env, true);
            self.observe_abstract_expr(&argument.value, env, state)
        } else {
            self.consume_abstract_expr(&argument.value, env, state, MoveCause::Other)
        }
    }

    fn consume_abstract_receiver(
        &mut self,
        receiver: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
        cause: MoveCause,
    ) -> Result<(), String> {
        let mut receiver = receiver.clone();
        while let Some(ty) = dereferenced_type(&receiver.ty) {
            receiver = AbstractExpr {
                span: receiver.span.clone(),
                ty,
                kind: AbstractExprKind::Dereference(Box::new(receiver)),
            };
        }
        self.consume_abstract_expr(&receiver, env, state, cause)
    }

    fn check_abstract_closure(
        &mut self,
        closure: &AbstractClosure,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        let mut inner = env.clone();
        inner.reusable_captures.clear();
        inner.reading_captures.clear();
        inner.shared_captures.clear();
        let mut closure_state = FlowState::default();
        closure_state.push_scope();
        for capture in &closure.captures {
            if capture.mode == AbstractCaptureMode::ImplicitCopy
                && !self.abstract_is_copy(&capture.ty, env)?
            {
                self.report_illegal_move(
                    &Place::new(capture.name.clone()),
                    capture.span.clone(),
                    abstract_type_bucket(&capture.ty),
                    MoveViolationKind::ImplicitCaptureNotCopy,
                );
            }
            let owned = matches!(
                capture.mode,
                AbstractCaptureMode::Owned
                    | AbstractCaptureMode::Clone
                    | AbstractCaptureMode::ImplicitCopy
            );
            let value = AbstractExpr {
                ty: capture.ty.clone(),
                kind: AbstractExprKind::Binding(capture.binding),
                span: capture.span.clone(),
            };
            env.names
                .insert(binding_key(capture.binding), capture.name.clone());
            if let Some(init) = &capture.init {
                // RFC-0273: the initializer is ordinary enclosing code, taken at its own position in the list.
                self.consume_abstract_expr(init, env, state, MoveCause::Other)?;
            } else if capture.mode == AbstractCaptureMode::Owned {
                self.consume_abstract_expr(&value, env, state, MoveCause::Other)?;
            } else {
                self.observe_abstract_expr(&value, env, state)?;
            }
            inner.bind(
                &AbstractBinding {
                    identity: capture.binding,
                    name: capture.name.clone(),
                    ty: capture.ty.clone(),
                },
                &mut closure_state,
            );
            let by_value = matches!(
                capture.mode,
                AbstractCaptureMode::Owned | AbstractCaptureMode::Clone
            );
            if by_value && closure.call != CallMultiplicity::Once && !closure.used_once {
                inner.reusable_captures.insert(capture.binding);
            }
            if matches!(
                capture.mode,
                AbstractCaptureMode::Owned
                    | AbstractCaptureMode::Clone
                    | AbstractCaptureMode::ImplicitCopy
            ) && closure.call != CallMultiplicity::Once
                && !closure.used_once
                && closure.mutation != crate::data::types::CallMutation::Mutating
            {
                inner.reading_captures.insert(capture.binding);
            }
            if capture.mode == AbstractCaptureMode::SharedReference {
                inner.shared_captures.insert(capture.binding);
            }
            if owned {
                inner.borrowed_captures.remove(&capture.binding);
                inner.borrowed_array_bindings.remove(&capture.binding);
            } else {
                inner.borrowed_captures.insert(capture.binding);
            }
        }
        for parameter in &closure.parameters {
            inner.bind(parameter, &mut closure_state);
        }
        let enclosing_loops = std::mem::take(&mut self.loop_frames);
        let result = self.check_abstract_block(&closure.body, &mut inner, &mut closure_state);
        self.loop_frames = enclosing_loops;
        env.names.extend(inner.names);
        result
    }

    fn observe_abstract_control_flow(
        &mut self,
        expr: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        match &expr.kind {
            AbstractExprKind::Return(value) | AbstractExprKind::Break(value) => {
                if let Some(value) = value {
                    self.consume_abstract_expr(value, env, state, MoveCause::Other)?;
                }
                if state.diverged {
                    return Ok(());
                }
                if matches!(expr.kind, AbstractExprKind::Break(_)) {
                    self.reach_loop_exit(state);
                }
                state.diverged = true;
                Ok(())
            }
            AbstractExprKind::Continue => {
                self.reach_back_edge(state);
                Ok(())
            }
            AbstractExprKind::Match { scrutinee, arms } => {
                if scrutinee.place().is_some() {
                    self.observe_abstract_expr(scrutinee, env, state)?;
                } else {
                    self.consume_abstract_expr(scrutinee, env, state, MoveCause::Other)?;
                }
                if state.diverged {
                    return Ok(());
                }
                let mut joined = state.clone();
                joined.clear_moved();
                let mut every_arm_diverged = true;
                for (pattern, body) in arms {
                    let mut arm_state = state.clone();
                    arm_state.push_scope();
                    self.apply_abstract_match_pattern(pattern, scrutinee, env, &mut arm_state)?;
                    self.check_abstract_block(body, env, &mut arm_state)?;
                    arm_state.pop_scope();
                    if !arm_state.diverged {
                        joined.union_from(&arm_state);
                        every_arm_diverged = false;
                    }
                }
                joined.diverged = every_arm_diverged;
                *state = joined;
                Ok(())
            }
            AbstractExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.observe_abstract_expr(condition, env, state)?;
                let mut then_state = state.clone();
                self.check_abstract_block(then_branch, env, &mut then_state)?;
                let mut joined = state.clone();
                joined.clear_moved();
                if !then_state.diverged {
                    joined.union_from(&then_state);
                }
                let mut else_state = state.clone();
                if let Some(else_branch) = else_branch {
                    self.check_abstract_block(else_branch, env, &mut else_state)?;
                }
                if !else_state.diverged {
                    joined.union_from(&else_state);
                }
                joined.diverged = then_state.diverged && else_state.diverged;
                *state = joined;
                Ok(())
            }
            AbstractExprKind::Loop(body) => self.check_abstract_loop(None, body, env, state),
            AbstractExprKind::Closure(closure) => self.check_abstract_closure(closure, env, state),
            AbstractExprKind::RecordProjection { .. } => {
                Err("abstract projection consumer is not yet complete".to_string())
            }
            AbstractExprKind::Index { object, index, .. } => {
                if !self.abstract_is_copy(&expr.ty, env)? {
                    return Err(
                        "temporary index ownership contract is not yet retained".to_string()
                    );
                }
                self.consume_abstract_expr(object, env, state, MoveCause::Other)?;
                if state.diverged {
                    return Ok(());
                }
                self.observe_abstract_expr(index, env, state)
            }
            // `*f(x)`: the operand is a temporary reference with no retained place (a place
            // rooted at a binding was handled above). The operand is evaluated once, so a
            // call consumes its arguments; reading through the temporary is a copy, because
            // moving out of a reference is not allowed (RFC-0185).
            AbstractExprKind::Dereference(operand) => {
                if !self.abstract_is_copy(&expr.ty, env)? {
                    return Err("dereference of a temporary reference is not a copy".to_string());
                }
                self.observe_abstract_expr(operand, env, state)
            }
            AbstractExprKind::FieldAccess { .. } => {
                self.observe_temporary_projection(expr, env, state)
            }
            AbstractExprKind::Binding(_) => {
                Err("abstract projection base is not a retained place".to_string())
            }
            _ => Err("abstract operation has no ownership consumer".to_string()),
        }
    }

    /// `f(x).field`, `(a, b).0`, `make().inner.n`: the base is a temporary with no retained place,
    /// evaluated once and consumed whole; reading a copy of the selected field out of it leaves
    /// nothing to move. A chain of projections reads through the one temporary at its root.
    /// Selecting a non-`Copy` field would move it out of a temporary whose remaining fields are
    /// dropped, which this does not model yet.
    fn observe_temporary_projection(
        &mut self,
        expr: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        // A non-`Copy` field moves out of an owned temporary, whose other fields end with it (metel-core#1771). Moving
        // through a reference or out of a `Deinit` value is illegal; a temporary has no place to name in that
        // diagnostic yet, so such a body stays unanalysed rather than accepted.
        if !self.abstract_is_copy(&expr.ty, env)?
            && self.abstract_illegal_move(expr, env)?.is_some()
        {
            return Err("temporary projection ownership contract is not yet retained".to_string());
        }
        let mut root = expr;
        while let AbstractExprKind::FieldAccess { object, .. } = &root.kind {
            root = object;
        }
        self.consume_abstract_expr(root, env, state, MoveCause::Other)
    }

    fn check_abstract_for_in(
        &mut self,
        binding: &AbstractBinding,
        iterable: &AbstractExpr,
        mode: crate::data::abstract_body::AbstractIterationMode,
        body: &AbstractBlock,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        self.observe_abstract_expr(iterable, env, state)?;
        let mut result = Ok(());
        self.check_loop_body(env.module, state, true, |checker, _, state| {
            if result.is_err() {
                return;
            }
            state.push_scope();
            env.bind(binding, state);
            if mode == crate::data::abstract_body::AbstractIterationMode::BorrowedArrayElement {
                env.borrowed_array_bindings.insert(binding.identity);
            }
            result = checker.check_abstract_block(body, env, state);
            state.pop_scope();
        });
        result
    }

    fn check_abstract_loop(
        &mut self,
        condition: Option<&AbstractExpr>,
        body: &AbstractBlock,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        let mut result = Ok(());
        self.check_loop_body(
            env.module,
            state,
            condition.is_some(),
            |checker, _, state| {
                if result.is_err() {
                    return;
                }
                result = condition
                    .map_or(Ok(()), |condition| {
                        checker.observe_abstract_expr(condition, env, state)
                    })
                    .and_then(|()| checker.check_abstract_block(body, env, state));
            },
        );
        result
    }

    fn abstract_illegal_move(
        &self,
        expr: &AbstractExpr,
        env: &Environment<'_>,
    ) -> Result<Option<MoveViolationKind>, String> {
        if expr.place().is_some_and(|place| {
            place
                .projections
                .iter()
                .any(|projection| matches!(projection, Projection::OpaqueIndex))
        }) {
            return Ok(Some(MoveViolationKind::ArrayElementMove));
        }
        let (AbstractExprKind::Dereference(object) | AbstractExprKind::FieldAccess { object, .. }) =
            &expr.kind
        else {
            return Ok(None);
        };
        if dereferenced_type(&object.ty).is_some() {
            return Ok(Some(MoveViolationKind::MoveOutOfReference));
        }
        // RFC-0254 (row-bounds legality-11): a bound describes what the body sees, not what it
        // owns; nothing is moved out of a declared, row-bounded type parameter.
        if let AbstractType::Parameter(id) = &object.ty
            && env.equal_parameter_facts(*id)?.iter().any(|facts| {
                facts.record_kind
                    && !facts.row_kind
                    && !facts.open_row_parameter
                    && facts
                        .positive
                        .iter()
                        .any(|bound| matches!(bound, AbstractBound::Row { .. }))
            })
        {
            return Ok(Some(MoveViolationKind::MoveOutOfBoundedParameter));
        }
        if self.abstract_has_aspect(&object.ty, env, "Deinit")? {
            return Ok(Some(MoveViolationKind::PartialMoveOfDropType));
        }
        self.abstract_illegal_move(object, env)
    }

    fn abstract_is_copy(&self, ty: &AbstractType, env: &Environment<'_>) -> Result<bool, String> {
        self.abstract_is_copy_in(ty, env, &mut HashSet::new())
    }

    fn apply_abstract_match_pattern(
        &mut self,
        pattern: &AbstractMatchPattern,
        scrutinee: &AbstractExpr,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) -> Result<(), String> {
        let bindings = match pattern {
            AbstractMatchPattern::Wildcard | AbstractMatchPattern::Literal(_) => return Ok(()),
            AbstractMatchPattern::Binding(binding) => vec![binding],
            AbstractMatchPattern::Array {
                elements,
                remainder,
            } => {
                if let Some(place) = scrutinee.place() {
                    self.consume_abstract_place(scrutinee, &place, env, state, MoveCause::Other)?;
                }
                Self::bind_abstract_pattern_values(elements, env, state);
                if let Some(binding) = remainder {
                    env.bind(binding, state);
                }
                return Ok(());
            }
            AbstractMatchPattern::Record(record) => {
                // The match already consumed a scrutinee with no place (a tuple built in place, a call's
                // result): the arm binds from that value and must not evaluate it again (metel-core#2090).
                if scrutinee.place().is_none() {
                    self.abstract_record_destructor_absence(&scrutinee.ty, env)?;
                    Self::bind_pattern_bindings(pattern, env, state);
                    return Ok(());
                }
                return self.check_abstract_record_pattern(record, scrutinee, env, state);
            }
            AbstractMatchPattern::Variant { bindings, .. } => {
                bindings.iter().map(|(_, binding)| binding).collect()
            }
        };
        if bindings.is_empty() {
            return Ok(());
        }
        if matches!(
            scrutinee.ty,
            AbstractType::Reference(_) | AbstractType::MutReference(_)
        ) {
            return Err("borrowed match binding move contracts are not yet retained".to_string());
        }
        // The match already evaluated the scrutinee and its indices. Pattern
        // extraction consumes the saved place, not the expression a second time.
        if let Some(place) = scrutinee.place() {
            self.consume_abstract_place(scrutinee, &place, env, state, MoveCause::Other)?;
        }
        for binding in bindings {
            env.bind(binding, state);
        }
        Ok(())
    }

    /// Bind every name a pattern introduces, consuming nothing.
    fn bind_pattern_bindings(
        pattern: &AbstractMatchPattern,
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) {
        match pattern {
            AbstractMatchPattern::Binding(binding) => env.bind(binding, state),
            AbstractMatchPattern::Array {
                elements,
                remainder,
            } => {
                for element in elements {
                    Self::bind_pattern_bindings(element, env, state);
                }
                if let Some(binding) = remainder {
                    env.bind(binding, state);
                }
            }
            AbstractMatchPattern::Record(record) => {
                for binding in record
                    .bindings
                    .iter()
                    .filter_map(|field| field.binding.as_ref())
                    .chain(record.remainder.iter())
                {
                    env.bind(binding, state);
                }
                for (_, sub_pattern) in &record.nested {
                    Self::bind_pattern_bindings(sub_pattern, env, state);
                }
            }
            AbstractMatchPattern::Variant { bindings, .. } => {
                for (_, binding) in bindings {
                    env.bind(binding, state);
                }
            }
            AbstractMatchPattern::Wildcard | AbstractMatchPattern::Literal(_) => {}
        }
    }

    fn bind_abstract_pattern_values(
        patterns: &[AbstractMatchPattern],
        env: &mut Environment<'_>,
        state: &mut FlowState,
    ) {
        for pattern in patterns {
            match pattern {
                AbstractMatchPattern::Binding(binding) => env.bind(binding, state),
                AbstractMatchPattern::Array {
                    elements,
                    remainder,
                } => {
                    Self::bind_abstract_pattern_values(elements, env, state);
                    if let Some(binding) = remainder {
                        env.bind(binding, state);
                    }
                }
                AbstractMatchPattern::Wildcard
                | AbstractMatchPattern::Literal(_)
                | AbstractMatchPattern::Record(_)
                | AbstractMatchPattern::Variant { .. } => {}
            }
        }
    }

    // arch-implements: ["arch.move-check.requirement-8"]
    fn abstract_is_copy_in(
        &self,
        ty: &AbstractType,
        env: &Environment<'_>,
        active: &mut HashSet<AbstractParameterId>,
    ) -> Result<bool, String> {
        match ty {
            AbstractType::Closure { owned_captures, .. } => {
                self.abstract_items_copy(owned_captures.iter(), env, active)
            }
            AbstractType::Reference(_) | AbstractType::Array(_) => Ok(true),
            AbstractType::MutReference(_) => Ok(false),
            AbstractType::Function { usage, .. } => Ok(*usage == UseMultiplicity::Copy),
            AbstractType::Record(fields) | AbstractType::Residual { fields, .. } => {
                self.abstract_items_copy(fields.iter().map(|(_, ty)| ty), env, active)
            }
            AbstractType::OpenRecord { fields, tail } => {
                Ok(
                    self.abstract_items_copy(fields.iter().map(|(_, ty)| ty), env, active)?
                        && self.abstract_is_copy_in(tail, env, active)?,
                )
            }
            AbstractType::SizedArray(item, _) => self.abstract_is_copy_in(item, env, active),
            AbstractType::Parameter(id) => {
                if !active.insert(*id) {
                    return Err(
                        "recursive abstract Copy entailment is not yet supported".to_string()
                    );
                }
                let result = self.abstract_parameter_copy(*id, env, active);
                active.remove(id);
                result
            }
            _ => match self.abstract_has_aspect(ty, env, self.registry.implicit_aspect_name()) {
                Ok(copy) => Ok(copy),
                Err(reason) => Err(reason),
            },
        }
    }

    fn abstract_items_copy<'a>(
        &self,
        items: impl Iterator<Item = &'a AbstractType>,
        env: &Environment<'_>,
        active: &mut HashSet<AbstractParameterId>,
    ) -> Result<bool, String> {
        for item in items {
            if !self.abstract_is_copy_in(item, env, active)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn abstract_parameter_copy(
        &self,
        id: AbstractParameterId,
        env: &Environment<'_>,
        active: &mut HashSet<AbstractParameterId>,
    ) -> Result<bool, String> {
        let equal_facts = env.equal_parameter_facts(id)?;
        let identity = self.registry.copy_aspect_id();
        let structural = equal_facts
            .iter()
            .any(|facts| facts.row_kind || facts.open_row_parameter);
        let granted = equal_facts.iter().any(|facts| {
            facts.positive.iter().any(|bound| match bound {
                AbstractBound::Aspect(aspect) => Some(aspect.identity) == identity,
                AbstractBound::AllFields { aspects, except } => {
                    structural
                        && except.is_empty()
                        && aspects
                            .iter()
                            .any(|aspect| Some(aspect.identity) == identity)
                }
                AbstractBound::Row { .. } => false,
            })
        });
        if granted {
            return Ok(true);
        }
        if structural {
            let composed = self.abstract_composed_row_copy(&equal_facts, env, active);
            let remainder = self.abstract_remainder_copy(id, env, active);
            if matches!(composed, Ok(Some(true))) || matches!(remainder, Ok(Some(true))) {
                return Ok(true);
            }
            let composed = composed?;
            let remainder = remainder?;
            if composed == Some(false) || remainder == Some(false) {
                return Ok(false);
            }
        }
        // A known non-Copy head disproves field-wise Copy independently of
        // whether the open tail's ownership facts are complete.
        if structural
            && equal_facts
                .iter()
                .flat_map(|facts| &facts.positive)
                .any(|bound| {
                    let AbstractBound::Row { fields, .. } = bound else {
                        return false;
                    };
                    fields
                        .iter()
                        .filter_map(|(_, ty)| ty.as_ref())
                        .any(|ty| matches!(self.abstract_is_copy_in(ty, env, active), Ok(false)))
                })
        {
            return Ok(false);
        }
        let conditional_fieldwise = equal_facts.iter().any(|facts| facts.positive.iter().any(|bound| {
            matches!(bound, AbstractBound::AllFields { aspects, except }
                if !except.is_empty() && aspects.iter().any(|aspect| Some(aspect.identity) == identity))
        }));
        // All retained subtraction/composition rules have been searched above.
        // An otherwise unbounded remainder grants no Copy permission, just as
        // an ordinary unbounded row does. That is not an analysis fallback.
        if conditional_fieldwise {
            return Err(undecided(UNDECIDED_DERIVED_ROW, "a field-wise row"));
        }
        Ok(false)
    }

    fn abstract_composed_row_copy(
        &self,
        sources: &[&AbstractParameterFacts],
        env: &Environment<'_>,
        active: &mut HashSet<AbstractParameterId>,
    ) -> Result<Option<bool>, String> {
        let mut unproven = None;
        let mut incomplete = None;
        for tail in env.facts {
            for equation in &tail.remainders {
                if equation.removed.is_empty()
                    || !sources
                        .iter()
                        .any(|source| source.parameter == equation.source)
                {
                    continue;
                }
                let fields = equation
                    .removed
                    .iter()
                    .map(|label| {
                        sources
                            .iter()
                            .flat_map(|source| &source.positive)
                            .find_map(|bound| {
                                let AbstractBound::Row { fields, .. } = bound else {
                                    return None;
                                };
                                fields
                                    .iter()
                                    .find(|(name, _)| name == label)
                                    .and_then(|(_, ty)| ty.as_ref())
                            })
                    })
                    .collect::<Option<Vec<_>>>();
                let Some(fields) = fields else { continue };
                match self.abstract_items_copy(fields.into_iter(), env, active) {
                    Ok(true) => {}
                    Ok(false) => {
                        unproven = Some(false);
                        continue;
                    }
                    Err(reason) => {
                        incomplete = Some(reason);
                        continue;
                    }
                }
                match self.abstract_is_copy_in(
                    &AbstractType::Parameter(tail.parameter),
                    env,
                    active,
                ) {
                    Ok(true) => return Ok(Some(true)),
                    Ok(false) => unproven = Some(false),
                    Err(reason) => incomplete = Some(reason),
                }
            }
        }
        incomplete.map_or(Ok(unproven), Err)
    }

    /// Follow only retained subtraction equations, from a remainder to its
    /// source. Copy of the remainder never proves Copy of the removed fields.
    fn abstract_remainder_copy(
        &self,
        id: AbstractParameterId,
        env: &Environment<'_>,
        active: &mut HashSet<AbstractParameterId>,
    ) -> Result<Option<bool>, String> {
        let identity = self.registry.copy_aspect_id();
        let mut pending = vec![(id, Vec::<String>::new())];
        let mut visited = HashSet::new();
        let mut unproven = None;
        let mut incomplete = None;
        while let Some((parameter, removed)) = pending.pop() {
            if !visited.insert((parameter, removed.clone())) {
                continue;
            }
            let equal_facts = env.equal_parameter_facts(parameter)?;
            if equal_facts.iter().any(|facts| {
                facts.positive.iter().any(|bound| {
                    matches!(bound, AbstractBound::AllFields { aspects, except }
                        if except.iter().all(|label| removed.contains(label))
                            && aspects.iter().any(|aspect| Some(aspect.identity) == identity))
                        || matches!(bound, AbstractBound::Aspect(aspect)
                            if Some(aspect.identity) == identity
                                && (facts.row_kind || facts.open_row_parameter))
                })
            }) {
                return Ok(Some(true));
            }
            for facts in equal_facts {
                if let Some(fields) = facts.positive.iter().find_map(|bound| match bound {
                    AbstractBound::Row {
                        fields,
                        open: false,
                    } => Some(fields),
                    _ => None,
                }) {
                    let remaining: Vec<_> = fields
                        .iter()
                        .filter(|(label, _)| !removed.contains(label))
                        .cloned()
                        .collect();
                    match self.abstract_closed_row_copy(&remaining, env, active) {
                        Ok(true) => return Ok(Some(true)),
                        Ok(false) => unproven = Some(false),
                        Err(reason) => incomplete = Some(reason),
                    }
                }
                for remainder in &facts.remainders {
                    if remainder.removed.is_empty() {
                        continue;
                    }
                    let mut combined = removed.clone();
                    combined.extend(remainder.removed.iter().cloned());
                    combined.sort();
                    combined.dedup();
                    pending.push((remainder.source, combined));
                }
            }
        }
        incomplete.map_or(Ok(unproven), Err)
    }

    fn abstract_closed_row_copy(
        &self,
        fields: &[(String, Option<AbstractType>)],
        env: &Environment<'_>,
        active: &mut HashSet<AbstractParameterId>,
    ) -> Result<bool, String> {
        for (_, field) in fields {
            let field = field
                .as_ref()
                .ok_or("closed abstract row field has no type evidence")?;
            if !self.abstract_is_copy_in(field, env, active)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn abstract_has_aspect(
        &self,
        ty: &AbstractType,
        env: &Environment<'_>,
        name: &str,
    ) -> Result<bool, String> {
        match ty {
            AbstractType::Concrete(ty) => {
                Ok(self.registry.type_satisfies_aspect(env.module, ty, name))
            }
            AbstractType::Parameter(id) => {
                let equal_facts = env.equal_parameter_facts(*id)?;
                let identity = self
                    .registry
                    .resolve_type_id(&["std".to_string(), "core".to_string()], name);
                Ok(equal_facts.iter().any(|facts| facts.positive.iter().any(|bound| {
                    matches!(bound, AbstractBound::Aspect(aspect) if Some(aspect.identity) == identity)
                })))
            }
            AbstractType::Named { .. } => env
                .nominal_ownership
                .iter()
                .find(|fact| &fact.ty == ty)
                .and_then(|fact| match name {
                    n if n == self.registry.implicit_aspect_name() => match fact.copy {
                        crate::data::abstract_body::AbstractNominalAspect::Proven(value) => {
                            Some(value)
                        }
                        crate::data::abstract_body::AbstractNominalAspect::Conditional => None,
                    },
                    "Deinit" => match fact.drop {
                        crate::data::abstract_body::AbstractNominalAspect::Proven(value) => {
                            Some(value)
                        }
                        crate::data::abstract_body::AbstractNominalAspect::Conditional => None,
                    },
                    _ => None,
                })
                .ok_or_else(|| undecided(UNDECIDED_NOMINAL, &describe(ty))),
            // A residual exists only after a partial move, and partially moving a `Deinit`
            // type is itself rejected, so a residual never carries `Deinit`. Drop dispatch
            // against a narrowed residual is specified as not implemented.
            AbstractType::Residual { .. } if name == "Deinit" => Ok(false),
            // An aspect object is never `Copy` (RFC-0008); a callable object over a written row reaches this
            // check as its function type. Other bounds are answered as for the erased interface (metel-core#2370).
            AbstractType::Dyn { .. } if name == self.registry.implicit_aspect_name() => Ok(false),
            AbstractType::Dyn {
                aspect, aspect_id, ..
            } => Ok(self
                .registry
                .erased_aspect_supports_bound(env.module, aspect, *aspect_id, name)),
            AbstractType::Residual { .. } => Err(undecided(UNDECIDED_RESIDUAL, &describe(ty))),
            _ => Ok(false),
        }
    }
}

// The shared flow lattice uses textual roots. Its adapter keys are an injective
// encoding of resolved identities; source names enter only diagnostic rendering.
fn binding_key(binding: BindingId) -> String {
    match binding {
        BindingId::Global(id) => format!("global:{id:?}"),
        BindingId::Local(id) => format!("local:{}", id.0),
    }
}

fn ownership_place(binding: BindingId, projections: &[Projection]) -> Place {
    projections
        .iter()
        .fold(Place::new(binding_key(binding)), |place, projection| {
            place.with_projection(projection.clone())
        })
}

// Auto-dereferences are ownership projections, not source spelling. Explicit
// dereferences remain visible so diagnostics distinguish the two operations.
fn source_place(expr: &AbstractExpr) -> Option<Place> {
    match &expr.kind {
        AbstractExprKind::Binding(binding) => Some(ownership_place(*binding, &[])),
        AbstractExprKind::Dereference(object) => {
            Some(source_place(object)?.with_projection(Projection::Deref))
        }
        AbstractExprKind::FieldAccess {
            object, selection, ..
        } => {
            let label = match selection {
                AbstractFieldSelection::Nominal { label, .. }
                | AbstractFieldSelection::Structural { label }
                | AbstractFieldSelection::Granted { label, .. } => label,
            };
            Some(source_place(object)?.with_projection(Projection::field(label.clone())))
        }
        AbstractExprKind::Index { object, .. } => {
            Some(source_place(object)?.with_projection(Projection::OpaqueIndex))
        }
        _ => None,
    }
}

fn display_place(place: &Place, name: &str) -> Place {
    place
        .projections()
        .iter()
        .fold(Place::new(name.to_string()), |place, projection| {
            place.with_projection(projection.clone())
        })
}

/// The tail of a message when the checker, not the program, is why a value moves: it says so, so a
/// reader and a later debugger do not take it for a statement that the type is not `Copy`.
fn limitation_message(subject: &str, reason: &str) -> String {
    format!(
        "this is a checker limitation, not a finding that {subject} is not `Copy`: {reason} (metel-core#1813)"
    )
}

fn abstract_type_bucket(ty: &AbstractType) -> String {
    match ty {
        AbstractType::Concrete(ty) => super::type_bucket(ty),
        AbstractType::Parameter(_) => "abstract parameter".to_string(),
        AbstractType::Reference(_) => "&T".to_string(),
        AbstractType::MutReference(_) => "&var T".to_string(),
        AbstractType::Array(_) => "[T]".to_string(),
        AbstractType::SizedArray(_, _) => "[T; N]".to_string(),
        AbstractType::Record(_) | AbstractType::OpenRecord { .. } => "record".to_string(),
        AbstractType::Function { .. } | AbstractType::Closure { .. } => "fun".to_string(),
        AbstractType::Named { name, .. } => format!("named:{name}"),
        AbstractType::Residual { brand, .. } => format!("named:{brand}"),
        AbstractType::Never => super::type_bucket(&Type::Never),
        AbstractType::Dyn { aspect, .. } => format!("dyn {aspect}"),
    }
}

fn dereferenced_type(ty: &AbstractType) -> Option<AbstractType> {
    match ty {
        AbstractType::Reference(inner) | AbstractType::MutReference(inner) => {
            Some((**inner).clone())
        }
        AbstractType::Concrete(Type::Reference(inner) | Type::MutReference(inner)) => {
            Some(AbstractType::Concrete((**inner).clone()))
        }
        _ => None,
    }
}

/// Whether the spread is a binding that some written label reads, and every written operand reads
/// that binding only as `binding.label` for a written label. `false` for any operand shape this
/// does not look through, so the caller keeps the conservative spread-first order.
fn reads_only_written_labels(fields: &[(String, AbstractExpr)], spread: &AbstractExpr) -> bool {
    let AbstractExprKind::Binding(root) = &spread.kind else {
        return false;
    };
    let labels: Vec<&str> = fields.iter().map(|(label, _)| label.as_str()).collect();
    let mut reads = false;
    fields
        .iter()
        .all(|(_, operand)| operand_reads_only(operand, *root, &labels, &mut reads))
        && reads
}

fn operand_reads_only(
    expr: &AbstractExpr,
    root: BindingId,
    labels: &[&str],
    reads: &mut bool,
) -> bool {
    match &expr.kind {
        AbstractExprKind::Binding(id) => *id != root,
        AbstractExprKind::Literal(_) => true,
        AbstractExprKind::FieldAccess {
            object, selection, ..
        } => {
            if matches!(&object.kind, AbstractExprKind::Binding(id) if *id == root) {
                *reads = true;
                match selection {
                    AbstractFieldSelection::Nominal { label, .. }
                    | AbstractFieldSelection::Structural { label }
                    | AbstractFieldSelection::Granted { label, .. } => {
                        labels.contains(&label.as_str())
                    }
                }
            } else {
                operand_reads_only(object, root, labels, reads)
            }
        }
        AbstractExprKind::Binary { left, right, .. } => {
            operand_reads_only(left, root, labels, reads)
                && operand_reads_only(right, root, labels, reads)
        }
        AbstractExprKind::Unary { operand, .. } | AbstractExprKind::NumericCast(operand) => {
            operand_reads_only(operand, root, labels, reads)
        }
        AbstractExprKind::Array(items) => items
            .iter()
            .all(|item| operand_reads_only(item, root, labels, reads)),
        AbstractExprKind::Call(call) => {
            operand_reads_only(&call.callee, root, labels, reads)
                && call
                    .arguments
                    .iter()
                    .all(|argument| operand_reads_only(&argument.value, root, labels, reads))
        }
        AbstractExprKind::MethodCall(call) => {
            operand_reads_only(&call.receiver, root, labels, reads)
                && call
                    .arguments
                    .iter()
                    .all(|argument| operand_reads_only(&argument.value, root, labels, reads))
        }
        _ => false,
    }
}

/// The reasons an ownership question stays undecided in a generic body (RFC-0206 section 2, rule 3).
/// Each is followed by `: ` and the type the question was about; `undecided_type` recovers it.
pub(super) const UNDECIDED_NOMINAL: &str =
    "abstract conditional nominal aspect entailment is not yet retained";
pub(super) const UNDECIDED_RESIDUAL: &str =
    "abstract nominal aspect entailment is not yet retained";
pub(super) const UNDECIDED_DERIVED_ROW: &str =
    "derived abstract Copy entailment is not yet retained";

fn undecided(reason: &str, ty: &str) -> String {
    format!("{reason}: {ty}")
}

/// The type an undecided-ownership `reason` is about, or `None` for any other fallback reason.
pub(super) fn undecided_type(reason: &str) -> Option<&str> {
    [UNDECIDED_NOMINAL, UNDECIDED_RESIDUAL, UNDECIDED_DERIVED_ROW]
        .iter()
        .find_map(|prefix| reason.strip_prefix(prefix)?.strip_prefix(": "))
}

/// A short rendering of an abstract type for a diagnostic; a type parameter is `_` (its name is
/// presentation metadata the retained body does not carry).
fn describe(ty: &AbstractType) -> String {
    let list = |items: &[AbstractType]| items.iter().map(describe).collect::<Vec<_>>().join(", ");
    match ty {
        AbstractType::Concrete(ty) => ty.to_string(),
        AbstractType::Parameter(_) => "_".to_string(),
        AbstractType::Named {
            name, arguments, ..
        } if arguments.is_empty() => name.clone(),
        AbstractType::Named {
            name, arguments, ..
        } => format!("{name}<{}>", list(arguments)),
        AbstractType::Array(inner) => format!("[{}]", describe(inner)),
        AbstractType::SizedArray(inner, n) => format!("[{}; {n}]", describe(inner)),
        AbstractType::Reference(inner) => format!("&{}", describe(inner)),
        AbstractType::MutReference(inner) => format!("&var {}", describe(inner)),
        AbstractType::Residual { brand, .. } => format!("a residual of {brand}"),
        AbstractType::Dyn { aspect, .. } => format!("dyn {aspect}"),
        _ => "a generic value".to_string(),
    }
}
