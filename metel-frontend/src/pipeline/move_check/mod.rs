use crate::data::ast::{CaptureSpec, ReceiverKind, Span};
use crate::data::error::{InternalErrorCode, MetelError, TypeErrorCode};
use crate::data::typed_ast::{
    CallOrder, FunBody, MethodDispatch, TypedBlock, TypedDecl, TypedExpr, TypedForInit,
    TypedModule, TypedModuleGraph, TypedPattern, TypedPlace, TypedStmt,
};
use crate::data::types::Type;
use crate::pipeline::type_checking::type_engine::{
    Substitution, TypeDefinitionRegistry, type_to_infer,
};

mod abstract_bodies;

use crate::ownership::place::{Place, Projection, from_expr as place_from_expr, from_typed_place};

#[derive(Debug, Clone)]
pub struct MoveViolation {
    pub binding: String,
    pub use_place: Place,
    pub moved_place: Place,
    pub kind: MoveViolationKind,
    pub moved_by_value_receiver: bool,
    /// Coarse shape of the value that moved, for triage: which of these
    /// violations would disappear if a given type became `Copy`. Notably
    /// `T[]`, whose ownership is RFC-0124's open question.
    pub moved_type: String,
    /// Why the moved value is not `Copy`, when the analysis can say (RFC-0224, metel-core#1959).
    pub reason: Option<String>,
    /// Whether the move happened on an earlier iteration of an enclosing loop.
    /// When it did, `use_span` and `moved_span` are often the same site, and the
    /// message has to say so or it reads as pointing at itself.
    pub moved_in_previous_iteration: bool,
    pub use_span: Span,
    /// Where the value was moved. `None` for the illegal-move kinds (moving out of a
    /// reference, out of a borrowed `[T]` view, ...), which have no earlier move site:
    /// the value is rejected where it is used, never having been moved.
    pub moved_span: Option<Span>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MoveViolationKind {
    UseAfterMove,
    PartialMoveUsedAsWhole,
    PartialMoveOfDropType,
    ArrayElementMove,
    BorrowedArrayElementMove,
    MovedMutReferenceWithoutReborrow,
    MoveOutOfReference,
    /// RFC-0254: a non-`Copy` field moved out of a declared, row-bounded type parameter.
    MoveOutOfBoundedParameter,
    /// Closures legality-8: a value moved out of a capture of a closure that is not `once`.
    ConsumedCaptureWithoutOnce,
    /// Closures legality-25: a write, or an exclusive reborrow, through a capture held by `[&x]`.
    WriteThroughSharedCapture,
    /// Closures legality-25: a write to a by-value capture of a closure that is neither `var` nor `once`.
    WriteToCaptureWithoutVar,
    /// Closures legality-2: a closure without a capture list captures a value the analysis decided is not
    /// `Copy`. Construction reports it for a non-generic body; this is the same error for a generic one.
    ImplicitCaptureNotCopy,
}

/// Whether a whole-value use of `root`, at a *narrowed* type `ty` (a
/// `Type::Residual` or a narrower `Type::Record`), touches no moved field — in
/// which case it is legal despite `root` being partially moved. Narrowing
/// (RFC-0137 / RFC-0117) removes exactly the moved labels, so this holds by
/// construction; the check is a guard against a stale or wrong type stamp.
///
/// `Named` (the full struct) and every non-row type return `false` here — those
/// are not narrowed, so the ordinary partial-move rule applies.
#[must_use]
fn whole_use_of_narrowed_value_is_intact(state: &FlowState, root: &str, ty: &Type) -> bool {
    // An empty row satisfies the field test vacuously, but cannot resurrect a
    // binding subsequently moved as a whole.
    if state
        .moved_record_for_descendant_use(&Place::new(root.to_string()))
        .is_some()
    {
        return false;
    }
    let present: Vec<&str> = match ty {
        Type::Residual { fields, .. } | Type::Record(fields) => {
            fields.iter().map(|(name, _)| name.as_str()).collect()
        }
        _ => return false,
    };
    let moved: Vec<Projection> = state.moved_shallow_projections(root);
    // Every field the narrowed type still names must be un-moved.
    present.iter().all(|label| {
        !moved
            .iter()
            .any(|p| matches!(p, Projection::Field { name, .. } if name == label))
    })
}

/// A coarse bucket for `ty`, enough to separate the sequence types from
/// everything else without exploding into one label per user struct.
#[must_use]
pub(crate) fn type_bucket(ty: &Type) -> String {
    match ty {
        Type::Array(_) => "[T]".to_string(),
        Type::SizedArray(_, _) => "[T; N]".to_string(),
        Type::Record(_) => "record".to_string(),
        Type::Str => "String".to_string(),
        Type::Reference(_) => "&T".to_string(),
        Type::MutReference(_) => "&var T".to_string(),
        Type::Fun(..) => "fun".to_string(),
        Type::Named(name, ..) => format!("named:{}", name.rsplit("::").next().unwrap_or(name)),
        other => format!("other:{other}"),
    }
}

#[derive(Debug, Clone, Default)]
pub struct MoveCheckReport {
    pub violations: Vec<MoveViolation>,
    /// Definitions analyzed from retained abstract operations without reconstruction.
    pub checked_abstract_generic_bodies: Vec<Span>,
    /// Generic definitions whose retained abstract body could not be analysed to the end.
    /// Each is also recorded in `unchecked_generic_bodies`, which is what fails the run.
    pub abstract_body_fallbacks: Vec<AbstractBodyFallback>,
    pub skipped_generic_bodies_user: usize,
    pub skipped_generic_bodies_embedded_std: usize,
    pub unchecked_generic_bodies: Vec<UncheckedGenericBody>,
}

#[derive(Clone, Copy)]
struct CaptureEntries<'a> {
    specs: &'a [CaptureSpec],
    types: &'a [Option<Type>],
    /// RFC-0273: the typed initializer of each `name = expression` item, parallel to `specs` (empty when none).
    inits: &'a [Option<TypedExpr>],
    span: &'a Span,
}

#[derive(Clone, Copy)]
struct GenericClosureMove<'a> {
    captures: CaptureEntries<'a>,
    definition: Option<&'a crate::data::typed_ast::TypedFunDecl>,
    is_function_alias: bool,
}

#[derive(Clone, Copy)]
struct PlaceConsumption<'a> {
    place: &'a Place,
    root_ty: &'a Type,
    narrowed_whole_ty: Option<&'a Type>,
    use_span: &'a Span,
    current_module: &'a [String],
    cause: MoveCause,
}

#[derive(Debug, Clone)]
pub struct UncheckedGenericBody {
    pub span: Span,
    pub reason: String,
    /// The type whose copy-or-move status the analysis could not decide, when that is why the body is
    /// unchecked (metel-core#1814); `None` for any other reason.
    pub undecided: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbstractBodyFallbackStage {
    Preparation,
    Ownership,
}

#[derive(Debug, Clone)]
pub struct AbstractBodyFallback {
    pub span: Span,
    pub stage: AbstractBodyFallbackStage,
    pub reason: String,
}

/// Everything a report accumulates, captured so a speculative pass can be undone.
#[derive(Debug, Clone, Copy)]
struct ReportMark {
    violations: usize,
    abstract_bodies: usize,
    abstract_fallbacks: usize,
    skipped_user: usize,
    skipped_embedded_std: usize,
    unchecked: usize,
}

impl MoveCheckReport {
    #[must_use]
    pub fn violation_count(&self) -> usize {
        self.violations.len()
    }

    fn mark(&self) -> ReportMark {
        ReportMark {
            violations: self.violations.len(),
            abstract_bodies: self.checked_abstract_generic_bodies.len(),
            abstract_fallbacks: self.abstract_body_fallbacks.len(),
            skipped_user: self.skipped_generic_bodies_user,
            skipped_embedded_std: self.skipped_generic_bodies_embedded_std,
            unchecked: self.unchecked_generic_bodies.len(),
        }
    }

    /// Drop everything recorded since `mark`. Used for the probe passes a loop
    /// makes while widening its entry state: those walk the same code the final
    /// pass will walk, and must not report it twice.
    fn rewind_to(&mut self, mark: ReportMark) {
        self.violations.truncate(mark.violations);
        self.checked_abstract_generic_bodies
            .truncate(mark.abstract_bodies);
        self.abstract_body_fallbacks
            .truncate(mark.abstract_fallbacks);
        self.skipped_generic_bodies_user = mark.skipped_user;
        self.skipped_generic_bodies_embedded_std = mark.skipped_embedded_std;
        self.unchecked_generic_bodies.truncate(mark.unchecked);
    }

    #[must_use]
    pub fn skipped_generic_bodies_total(&self) -> usize {
        self.skipped_generic_bodies_user + self.skipped_generic_bodies_embedded_std
    }
}

#[must_use]
pub fn collect_graph_violations(graph: &TypedModuleGraph) -> MoveCheckReport {
    let mut checker = Checker::new(&graph.type_registry);
    for module in &graph.modules {
        for decl in &module.decls {
            if let TypedDecl::Fun(fun) = decl {
                checker.note_function_item(fun);
            }
        }
    }
    for module in &graph.modules {
        checker.check_module(module);
    }
    checker.report
}

/// The type an undecided-ownership fallback `reason` is about, or `None` for any other reason
/// (metel-core#1814).
#[must_use]
pub fn undecided_ownership_type(reason: &str) -> Option<&str> {
    abstract_bodies::undecided_type(reason)
}

/// Whether an unchecked body's `reason` is a function value flowing to a type that asks for less of the
/// capability chain than it needs, which `check_graph` reports as a type error (closures legality-18).
#[must_use]
pub fn is_capability_mismatch(reason: &str) -> bool {
    reason.contains(crate::data::abstract_body::CAPABILITY_MISMATCH)
}

/// Run the move checker and convert the first violation into a user-facing type error.
///
/// Success means every generic body was analysed and none violates the move rules.
/// A body that could not be analysed is never reported as a move violation, but it
/// also never passes: an incomplete report cannot authorize execution (ADR-0063).
///
/// # Errors
/// Returns `T0019` when the graph contains a move-checking violation, `T0047` when a generic
/// body's ownership is undecided, and `I0011` when any other body could not be analysed.
// arch-implements: ["arch.move-check.requirement-1"]
pub fn check_graph(graph: &TypedModuleGraph) -> Result<(), MetelError> {
    let report = collect_graph_violations(graph);
    if let Some(violation) = report.violations.into_iter().next() {
        let span = violation.use_span.clone();
        let code = match violation.kind {
            MoveViolationKind::ConsumedCaptureWithoutOnce => TypeErrorCode::T0027,
            MoveViolationKind::ImplicitCaptureNotCopy => TypeErrorCode::T0026,
            MoveViolationKind::WriteThroughSharedCapture
            | MoveViolationKind::WriteToCaptureWithoutVar => TypeErrorCode::T0028,
            _ => TypeErrorCode::T0019,
        };
        return Err(MetelError::type_error(
            code,
            violation_message(&violation),
            &span,
        ));
    }
    // A function value that needs more of the capability chain than the type it flows to gives (closures
    // legality-18) is a type mismatch, found while the generic body was being retained.
    if let Some((body, location, message)) =
        report.unchecked_generic_bodies.iter().find_map(|body| {
            let rest = body
                .reason
                .split_once(crate::data::abstract_body::CAPABILITY_MISMATCH)?
                .1;
            let (line, rest) = rest.split_once(':')?;
            let (column, message) = rest.split_once(':')?;
            Some((body, (line.parse().ok()?, column.parse().ok()?), message))
        })
    {
        let mut span = body.span.clone();
        (span.line, span.col) = location;
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            message.to_string(),
            &span,
        ));
    }
    // An ownership question the analysis cannot decide is a documented limitation of generic bodies and
    // a user-facing diagnostic, not an internal error (RFC-0206 section 2, rule 3; metel-core#1814).
    if let Some((body, ty)) = report
        .unchecked_generic_bodies
        .iter()
        .find_map(|body| body.undecided.as_deref().map(|ty| (body, ty)))
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0047,
            format!(
                "cannot decide whether `{ty}` is copied or moved in this generic body; add a bound that decides it, or take a reference and call `.clone()` (the solver that decides it is metel-core#1813)"
            ),
            &body.span,
        ));
    }
    let Some(first) = report.unchecked_generic_bodies.first() else {
        return Ok(());
    };
    let count = report.unchecked_generic_bodies.len();
    Err(MetelError::internal_with_code(
        InternalErrorCode::I0011,
        format!(
            "move checking could not analyze {count} generic bod{}; the first is at {}:{}:{}: {}",
            if count == 1 { "y" } else { "ies" },
            first.span.filename,
            first.span.line,
            first.span.col,
            first.reason
        ),
    ))
}

use crate::ownership::flow_state::{FlowState, MoveCause, MoveRecord};

struct Checker<'a> {
    registry: &'a TypeDefinitionRegistry,
    report: MoveCheckReport,
    /// The identities of every named function: top-level ones from every module up front, nested ones as
    /// their declaration is walked. Reading one makes a new function value and moves nothing, whatever
    /// slot the value flows to (RFC-0232 rule 4, metel-core#2365).
    function_items: std::collections::HashSet<crate::identity::BindingId>,
    /// One frame per enclosing loop body currently being walked, innermost last.
    loop_frames: Vec<LoopFrame>,
}

/// The two ways out of one loop body, plus what a jump out of it has to unwind.
#[derive(Debug, Clone, Default)]
struct LoopFrame {
    // A reachable continue can carry no moves; an empty back-edge map alone
    // cannot tell a C-style loop whether its step still needs to run.
    continue_reached: bool,
    /// How deep the scope stack was when this body's pass began. A `break` or
    /// `continue` jumps out of every scope opened since, and the state it
    /// contributes has to be unwound to here first — otherwise a binding that
    /// *shadows* one from outside the loop is still in effect in the recorded
    /// state, hiding the outer binding it displaced (#343).
    scope_depth: usize,
    /// States that reach the loop's back edge through a `continue`, so they
    /// enter the next iteration without falling out of the bottom of the body.
    back_edge: FlowState,
    /// Whether any `break` was reached. Not the same as `exit` being non-empty:
    /// a `break` that moved nothing still means the loop can be left, which is
    /// what decides whether a `loop` hands control back at all.
    exit_reached: bool,
    /// States that leave through a `break` — invisible to the next iteration,
    /// visible after the loop.
    exit: FlowState,
}

/// How many times a loop body may be re-walked while its entry state grows.
///
/// Widening is monotone, so a body converges in one extra pass unless moves
/// cascade through several bindings. Stopping at the cap can only lose a
/// violation the next pass would have found, never invent one.
const MAX_LOOP_PASSES: usize = 8;

impl<'a> Checker<'a> {
    fn new(registry: &'a TypeDefinitionRegistry) -> Self {
        Self {
            registry,
            report: MoveCheckReport::default(),
            function_items: std::collections::HashSet::new(),
            loop_frames: Vec::new(),
        }
    }

    fn note_function_item(&mut self, fun: &crate::data::typed_ast::TypedFunDecl) {
        if let Some(id) = fun.def_id {
            self.function_items
                .insert(crate::identity::BindingId::Global(id));
        }
        if let Some(id) = fun.local_id {
            self.function_items
                .insert(crate::identity::BindingId::Local(id));
        }
    }

    fn check_module(&mut self, module: &TypedModule) {
        let mut state = FlowState::default();
        state.push_scope();
        for decl in &module.decls {
            self.check_decl(decl, &module.module_path, &mut state);
        }
        state.pop_scope();
    }

    fn check_decl(&mut self, decl: &TypedDecl, current_module: &[String], state: &mut FlowState) {
        match decl {
            TypedDecl::Let(let_decl) => {
                self.consume_expr(&let_decl.value, current_module, state);
                state.bind_typed(&let_decl.name, let_decl.value.ty());
            }
            TypedDecl::LetPattern { pattern, value, .. } => {
                // Place consumption belongs to the pattern; consuming it here
                // first makes a rest binding report its own move as reuse.
                // Temporaries still consume their inputs during evaluation.
                if matches!(pattern, TypedPattern::Record { .. })
                    && place_from_expr(value).is_some()
                {
                    self.observe_expr(value, current_module, state);
                } else {
                    self.consume_expr(value, current_module, state);
                }
                self.apply_pattern_moves(pattern, value, current_module, state);
            }
            TypedDecl::Mut(mut_decl) => {
                self.consume_expr(&mut_decl.value, current_module, state);
                state.bind_typed(&mut_decl.name, mut_decl.value.ty());
            }
            TypedDecl::Fun(fun) => {
                self.note_function_item(fun);
                state.bind(&fun.name);
                match &fun.body {
                    FunBody::Typed(body) => {
                        let mut fn_state = FlowState::default();
                        fn_state.push_scope();
                        for param in &fun.params {
                            fn_state.bind(&param.name);
                        }
                        self.check_block(body, current_module, &mut fn_state);
                        fn_state.pop_scope();
                    }
                    FunBody::Generic(_) => self.analyze_generic_definition(fun, current_module),
                    FunBody::Native(_) => {}
                }
            }
            TypedDecl::Stmt(stmt) => self.check_stmt(stmt, current_module, state),
            TypedDecl::Impl(ib) => {
                // The typechecker itself binds `self` to the bare target type in
                // *every* receiver form — `self`, `&self`, and `&var self` all get
                // the identical unwrapped type internally; `&self`/`&var self` are
                // distinguished only by a separate mutability flag, never by an
                // actual reference type (confirmed by reading both
                // `typechecker/inference.rs` and `typechecker/construction.rs`'s
                // `self`-binding code — a real gap, filed as metel-core#650, far
                // larger than this checker and not fixed here). Move-checking needs
                // to know `self`'s *real* reference-ness to catch #648 (moving a
                // value out of `self` inside a `&self`/`&var self` method), so it
                // tracks a corrected type for `self` in its own `FlowState` — a
                // local, checker-only view, not a change to what the rest of the
                // typechecker believes.
                let self_ty = match &ib.target_type {
                    crate::data::ast::TypeExpr::Named(name, _, _) => {
                        Some(primitive_type_from_name(name).unwrap_or_else(|| {
                            Type::Named(name.clone(), vec![], crate::data::types::NominalId::NONE)
                        }))
                    }
                    _ => None,
                };
                for method in &ib.methods {
                    match &method.body {
                        FunBody::Typed(body) => {
                            let mut fn_state = FlowState::default();
                            fn_state.push_scope();
                            for param in &method.params {
                                let corrected_self_ty = (param.name == "self")
                                    .then_some(())
                                    .and(self_ty.as_ref())
                                    .map(|base| match param.receiver {
                                        Some(ReceiverKind::Ref) => {
                                            Type::Reference(Box::new(base.clone()))
                                        }
                                        Some(ReceiverKind::RefMut) => {
                                            Type::MutReference(Box::new(base.clone()))
                                        }
                                        Some(ReceiverKind::Value) | None => base.clone(),
                                    });
                                match corrected_self_ty {
                                    Some(ty) => fn_state.bind_typed(&param.name, &ty),
                                    None => fn_state.bind(&param.name),
                                }
                            }
                            self.check_block(body, current_module, &mut fn_state);
                            fn_state.pop_scope();
                        }
                        FunBody::Generic(_) => {
                            self.analyze_generic_definition(method, current_module);
                        }
                        FunBody::Native(_) => {}
                    }
                }
            }
            TypedDecl::Struct(_) | TypedDecl::Enum(_) | TypedDecl::Aspect(_) => {}
        }
    }

    /// Walk a loop body until the state *entering* it stops growing, then walk it
    /// once more with reporting enabled.
    ///
    /// A single pass cannot see a move that only becomes a violation on the
    /// second iteration: the body's exit state was unioned outwards but never fed
    /// back in, so `loop { let n = eat(s); }` looked clean (#291). Each pass here
    /// therefore collects the state that reaches the loop's *back edge* — the
    /// bottom of the body when control falls through it, plus every `continue`
    /// site — and folds that into the entry state for the next pass.
    ///
    /// Paths that leave through `break` or `return` are excluded from the back
    /// edge, so `loop { let n = eat(s); break; }` stays accepted: the move
    /// happens, but no second iteration observes it. Widening with the body's
    /// whole exit state instead would reject that program — see adr-0045.
    ///
    /// Only the final pass reports. The intermediate ones walk the same code and
    /// would otherwise duplicate every diagnostic inside the body.
    fn check_loop_body(
        &mut self,
        current_module: &[String],
        state: &mut FlowState,
        exits_without_break: bool,
        mut pass: impl FnMut(&mut Self, &[String], &mut FlowState),
    ) {
        let mut entry = state.clone();
        for iteration in 0..MAX_LOOP_PASSES {
            let mark = self.report.mark();
            let mut body_state = entry.clone();
            body_state.diverged = false;
            let scope_depth = body_state.scope_depth();
            self.loop_frames.push(LoopFrame {
                scope_depth,
                ..LoopFrame::default()
            });
            pass(self, current_module, &mut body_state);
            let frame = self.loop_frames.pop().unwrap_or_default();
            let mut back_edge = frame.back_edge;
            let exit = frame.exit;
            // Falling out of the bottom of the body reaches the back edge too.
            // Its scopes are already balanced by the pass, so unwinding is a
            // no-op here — done anyway so the two routes agree by construction.
            if !body_state.diverged {
                back_edge.union_from(&body_state.unwound_to(scope_depth));
            }

            let mut widened = entry.clone();
            widened.union_from(&back_edge);
            if widened.moved_fingerprint() == entry.moved_fingerprint()
                || iteration + 1 == MAX_LOOP_PASSES
            {
                // Settled: this pass saw everything a further one would, so its
                // diagnostics are the ones to keep.
                //
                // After the loop, both ways out are possible: falling out of the
                // bottom (unless every path diverged) and every `break`.
                if !body_state.diverged {
                    state.union_from(&body_state);
                }
                state.union_from(&exit);
                // A `loop` with no reachable `break` never hands control back,
                // so the code around it inherits that. Without this, an outer
                // loop treats its own back edge as live even though an inner
                // `loop { return; }` guarantees it is never taken.
                if !exits_without_break && !frame.exit_reached {
                    state.diverged = true;
                }
                return;
            }
            self.report.rewind_to(mark);
            widened.mark_moves_as_carried_from(&entry);
            entry = widened;
        }
    }

    /// Route the current state to the innermost loop's back edge, as `continue`
    /// does: it reaches the next iteration without falling out of the bottom of
    /// the body, and then this path goes no further.
    fn reach_back_edge(&mut self, state: &mut FlowState) {
        if let Some(depth) = self.loop_frames.last().map(|frame| frame.scope_depth) {
            let unwound = state.unwound_to(depth);
            if let Some(frame) = self.loop_frames.last_mut() {
                frame.continue_reached = true;
                frame.back_edge.union_from(&unwound);
            }
        }
        state.diverged = true;
    }

    /// Record a `break`: this path leaves the innermost loop, so what it moved
    /// is visible after the loop but not to the next iteration.
    fn reach_loop_exit(&mut self, state: &FlowState) {
        let Some(depth) = self.loop_frames.last().map(|frame| frame.scope_depth) else {
            return;
        };
        let unwound = state.unwound_to(depth);
        if let Some(frame) = self.loop_frames.last_mut() {
            frame.exit_reached = true;
            frame.exit.union_from(&unwound);
        }
    }

    fn check_stmt(&mut self, stmt: &TypedStmt, current_module: &[String], state: &mut FlowState) {
        match stmt {
            TypedStmt::Expr(expr) => self.observe_expr(expr, current_module, state),
            // The condition is walked inside the pass because the back edge
            // returns to it: `while (peek(s)) { eat(s); }` reads `s` after the
            // first iteration moved it.
            TypedStmt::While(while_stmt) => {
                self.check_loop_body(
                    current_module,
                    state,
                    true,
                    |checker, module, body_state| {
                        checker.observe_expr(&while_stmt.condition, module, body_state);
                        checker.check_block(&while_stmt.body, module, body_state);
                    },
                );
            }
            TypedStmt::For(for_stmt) => {
                state.push_scope();
                if let Some(init) = &for_stmt.init {
                    match init {
                        TypedForInit::Let(let_decl) => {
                            self.consume_expr(&let_decl.value, current_module, state);
                            state.bind_typed(&let_decl.name, let_decl.value.ty());
                        }
                        TypedForInit::Mut(mut_decl) => {
                            self.consume_expr(&mut_decl.value, current_module, state);
                            state.bind_typed(&mut_decl.name, mut_decl.value.ty());
                        }
                        TypedForInit::Expr(expr) => self.observe_expr(expr, current_module, state),
                    }
                }
                // `init` ran once above; condition, body and step all repeat.
                self.check_loop_body(
                    current_module,
                    state,
                    true,
                    |checker, module, body_state| {
                        if let Some(condition) = &for_stmt.condition {
                            checker.observe_expr(condition, module, body_state);
                        }
                        checker.check_block(&for_stmt.body, module, body_state);
                        if let Some(step) = &for_stmt.step {
                            checker.observe_expr(step, module, body_state);
                        }
                    },
                );
                state.pop_scope();
            }
            TypedStmt::ForIn(for_in) => {
                // The iterable is evaluated once, before any iteration.
                self.observe_expr(&for_in.iterable, current_module, state);
                let iterable_ty = peel_type_references(for_in.iterable.ty());
                self.check_loop_body(
                    current_module,
                    state,
                    true,
                    |checker, module, body_state| {
                        body_state.push_scope();
                        match iterable_ty {
                            Type::Array(element_ty) => {
                                body_state.bind_borrowed_array_element(&for_in.binding, element_ty);
                            }
                            Type::SizedArray(element_ty, _) => {
                                body_state.bind_typed(&for_in.binding, element_ty);
                            }
                            // A `List<T>` loop binding is an element of a borrowed view, as for `[T]`
                            // (metel-core#2439).
                            Type::Named(_, arguments, identity)
                                if identity.get()
                                    == Some(crate::identity::symbols::SYM_TYPE_LIST)
                                    && arguments.len() == 1 =>
                            {
                                body_state
                                    .bind_borrowed_array_element(&for_in.binding, &arguments[0]);
                            }
                            _ => body_state.bind(&for_in.binding),
                        }
                        checker.check_block(&for_in.body, module, body_state);
                        body_state.pop_scope();
                    },
                );
            }
        }
    }

    fn check_block(
        &mut self,
        block: &TypedBlock,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        state.push_scope();
        for decl in &block.stmts {
            self.check_decl(decl, current_module, state);
        }
        if let Some(tail) = &block.tail {
            self.consume_expr(tail, current_module, state);
        }
        state.pop_scope();
    }

    // One exhaustive match over every `TypedExpr` variant; splitting it does not
    // shrink the logic, only hides the exhaustiveness check that matters here.
    // Same precedent as `evaluator/display.rs`, `coherence.rs`, `typechecker/
    // conversions.rs`, `path_normalizer.rs`, `evaluator/lvalue.rs`.
    #[allow(clippy::too_many_lines)]
    fn observe_expr(&mut self, expr: &TypedExpr, current_module: &[String], state: &mut FlowState) {
        if let Some(place) = place_from_expr(expr) {
            let narrowed = place.projections().is_empty().then(|| expr.ty());
            self.record_whole_use_if_moved(&place, expr.span(), state, narrowed);
        }
        match expr {
            TypedExpr::Literal(..) | TypedExpr::Ident(..) | TypedExpr::Path { .. } => {}
            TypedExpr::Continue(_) => self.reach_back_edge(state),
            TypedExpr::Array(items, ..) => {
                for item in items {
                    self.observe_expr(item, current_module, state);
                }
            }
            TypedExpr::RecordLiteral { fields, spread, .. } => {
                self.consume_record_literal(fields, spread.as_ref(), current_module, state);
            }
            TypedExpr::StructLiteral { fields, .. } => {
                for (_, value) in fields {
                    self.consume_expr_with_cause(value, current_module, state, MoveCause::Other);
                }
            }
            TypedExpr::RepeatArray(value, ..) => self.consume_expr(value, current_module, state),
            TypedExpr::BinOp(left, _, right, ..) => {
                self.observe_expr(left, current_module, state);
                self.observe_expr(right, current_module, state);
            }
            TypedExpr::UnaryOp(op, inner, ..) => {
                if matches!(op, crate::data::ast::UnaryOp::RefMut) {
                    self.check_write_through_shared_capture(inner, state);
                }
                self.observe_expr(inner, current_module, state);
            }
            // `init`'s value is moved into the fresh cell the temporary reference
            // wraps, the same as RepeatArray's element or a struct field's value —
            // it is not itself a place being read, so it's consumed, not observed.
            TypedExpr::RefTemp { init, .. } => self.consume_expr(init, current_module, state),
            TypedExpr::Assign {
                target,
                value,
                span,
                ..
            } => {
                self.check_write_to_assignment_target(target, (span, value.ty()), state);
                // The right-hand side runs first, and the target's own sub-expressions (an index,
                // the object of a projection) only if it completes, as the interpreter does
                // (metel-core#1431).
                self.consume_expr(value, current_module, state);
                if !state.diverged {
                    self.observe_assignment_target(target, current_module, state);
                    if let Some(place) = from_typed_place(target) {
                        state.reinitialize(&place);
                    }
                }
            }
            TypedExpr::Call {
                callee,
                args,
                order,
                ..
            } => {
                self.observe_call_expr(callee, args, order, current_module, state);
            }
            TypedExpr::MethodCall {
                receiver,
                method,
                args,
                dispatch,
                order,
                ..
            } => {
                self.observe_method_call_expr(
                    receiver,
                    method,
                    (args, order),
                    dispatch,
                    current_module,
                    state,
                );
            }
            TypedExpr::FieldAccess { object, .. } => {
                self.observe_projection_base_expr(object, current_module, state);
            }
            TypedExpr::Index { object, index, .. } => {
                self.observe_projection_base_expr(object, current_module, state);
                self.observe_expr(index, current_module, state);
            }
            TypedExpr::Cast { expr, .. }
            | TypedExpr::SingletonCoerce { inner: expr, .. }
            | TypedExpr::RowCoerce { inner: expr, .. }
            | TypedExpr::DynCoerce { inner: expr, .. } => {
                self.observe_expr(expr, current_module, state);
            }
            TypedExpr::Match(m) => self.observe_match_expr(m, current_module, state),
            TypedExpr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => self.observe_if_expr(
                condition,
                then_branch,
                else_branch.as_ref(),
                current_module,
                state,
            ),
            TypedExpr::Loop { body, .. } => self.observe_loop_expr(body, current_module, state),
            TypedExpr::Closure {
                captures,
                capture_entry_types,
                capture_inits,
                call_multiplicity,
                call_mutation,
                params,
                body,
                span,
                ..
            } => self.observe_closure_expr(
                (*call_multiplicity, *call_mutation),
                (params, body),
                CaptureEntries {
                    specs: captures,
                    types: capture_entry_types,
                    inits: capture_inits,
                    span,
                },
                current_module,
                state,
            ),
            TypedExpr::GenericClosure {
                captures,
                capture_entry_types,
                capture_inits,
                span,
                definition,
                is_function_alias,
                ..
            } => self.observe_generic_closure_expr(
                GenericClosureMove {
                    captures: CaptureEntries {
                        specs: captures,
                        types: capture_entry_types,
                        inits: capture_inits,
                        span,
                    },
                    definition: definition.as_deref(),
                    is_function_alias: *is_function_alias,
                },
                current_module,
                state,
            ),
            // `return` and `break` both leave the loop iteration, so whatever
            // they moved never reaches a following iteration.
            TypedExpr::Return(ret) => {
                if let Some(value) = &ret.value {
                    self.consume_expr_with_cause(value, current_module, state, MoveCause::Other);
                }
                state.diverged = true;
            }
            TypedExpr::Break(brk) => {
                if let Some(value) = &brk.value {
                    self.consume_expr(value, current_module, state);
                }
                self.reach_loop_exit(state);
                state.diverged = true;
            }
        }
    }

    /// A spread moves every field of its record except the labels the literal replaces (RFC-0191): a
    /// replaced field is overwritten, so its old value is dropped in place and stays readable until
    /// then. When some label is replaced and the spread is a place, the other fields are consumed one by
    /// one; otherwise the whole value is consumed.
    fn consume_spread(
        &mut self,
        value: &TypedExpr,
        written: &[(String, TypedExpr)],
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let record_fields = match peel_type_references(value.ty()) {
            Type::Record(fields) | Type::Residual { fields, .. } => Some(fields),
            _ => None,
        };
        let is_place = matches!(value, TypedExpr::Ident(..) | TypedExpr::FieldAccess { .. });
        let replaces = record_fields.is_some_and(|fields| {
            written
                .iter()
                .any(|(label, _)| fields.iter().any(|(name, _)| name == label))
        });
        if let (Some(fields), true, true) = (record_fields, is_place, replaces) {
            for (name, ty) in fields {
                if written.iter().any(|(label, _)| label == name) {
                    continue;
                }
                let field = TypedExpr::FieldAccess {
                    object: Box::new(value.clone()),
                    field: name.clone(),
                    field_id: None,
                    ty: ty.clone(),
                    span: value.span().clone(),
                };
                self.consume_expr_with_cause(&field, current_module, state, MoveCause::Other);
            }
        } else {
            self.consume_expr_with_cause(value, current_module, state, MoveCause::Other);
        }
    }

    fn consume_record_literal(
        &mut self,
        fields: &[(String, TypedExpr)],
        spread: Option<&(Box<TypedExpr>, usize)>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let spread_index = spread.as_ref().map_or(usize::MAX, |(_, index)| *index);
        for index in 0..=fields.len() {
            if index == spread_index
                && let Some((value, _)) = spread
            {
                self.consume_spread(value, fields, current_module, state);
            }
            if let Some((_, value)) = fields.get(index) {
                self.consume_expr_with_cause(value, current_module, state, MoveCause::Other);
            }
        }
    }

    fn observe_call_expr(
        &mut self,
        callee: &TypedExpr,
        args: &[TypedExpr],
        order: &CallOrder,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let parameters = function_param_types(callee.ty());
        if order.input_first() {
            self.observe_call_arg(
                &args[0],
                parameters.and_then(|types| types.first()),
                current_module,
                state,
            );
            if state.diverged {
                return;
            }
        }
        if matches!(
            callee.ty(),
            Type::Fun(_, _, crate::data::types::CallMultiplicity::Once, ..)
        ) {
            // RFC-0134: calling a once closure consumes its callee place even
            // when the body returns early.
            self.consume_expr(callee, current_module, state);
        } else {
            // Calling a `var` function writes the callable, which a `[&f]` capture cannot authorize. Through
            // a by-value capture it is `var` evidence, and the closure's own capability is judged where the
            // literal is built (legality-30).
            if matches!(
                callee.ty(),
                Type::Fun(_, _, _, _, crate::data::types::CallMutation::Mutating)
            ) {
                self.check_write_through_shared_capture_only(callee, state);
            }
            self.observe_expr(callee, current_module, state);
        }
        self.observe_remaining_call_args(args, order, parameters, current_module, state);
    }

    fn observe_method_call_expr(
        &mut self,
        receiver: &TypedExpr,
        method: &str,
        (args, order): (&[TypedExpr], &CallOrder),
        dispatch: &MethodDispatch,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let parameters = self.method_param_types(receiver.ty(), method, current_module, dispatch);
        let parameters = parameters.as_deref();
        if order.input_first() {
            self.observe_call_arg(
                &args[0],
                parameters.and_then(|types| types.first()),
                current_module,
                state,
            );
            if state.diverged {
                return;
            }
        }
        self.consume_method_receiver(receiver, method, dispatch, current_module, state);
        if self.is_callable_aspect_method(receiver.ty(), method, dispatch, current_module)
            && let [
                TypedExpr::RecordLiteral {
                    fields,
                    spread: None,
                    ty: Type::Record(row),
                    ..
                },
            ] = args
        {
            // RFC-0161 (metel-core#2136): the row of a callable aspect's method stands for the
            // arguments of the call `e(args)`, so each is checked against its position in the row as
            // an argument is against its parameter: an `&var` one is reborrowed, not moved.
            for (label, value) in fields {
                let position = row.iter().find(|(name, _)| name == label).map(|(_, ty)| ty);
                self.observe_call_arg(value, position, current_module, state);
            }
            return;
        }
        self.observe_remaining_call_args(args, order, parameters, current_module, state);
    }

    /// Whether `method` on a receiver of `receiver_ty` is the method of a callable aspect
    /// (RFC-0161): dispatched through one, or named after one the receiver's type implements.
    fn is_callable_aspect_method(
        &self,
        receiver_ty: &Type,
        method: &str,
        dispatch: &MethodDispatch,
        current_module: &[String],
    ) -> bool {
        if let MethodDispatch::Aspect { aspect_id } = dispatch {
            return crate::identity::symbols::is_callable_aspect(*aspect_id);
        }
        let aspect = match method {
            "call" => "Call",
            "call_mut" => "CallMut",
            "call_once" => "CallOnce",
            _ => return false,
        };
        self.registry
            .resolve_type_id(current_module, aspect)
            .is_some_and(crate::identity::symbols::is_callable_aspect)
            && self.registry.type_satisfies_aspect(
                current_module,
                peel_type_references(receiver_ty),
                aspect,
            )
    }

    fn observe_remaining_call_args(
        &mut self,
        args: &[TypedExpr],
        order: &CallOrder,
        param_types: Option<&[Type]>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        for index in order.remaining_indices(args.len()) {
            if order.input_first() && state.diverged {
                break;
            }
            self.observe_call_arg(
                &args[index],
                param_types.and_then(|params| params.get(index)),
                current_module,
                state,
            );
        }
    }

    /// An exclusive use of a place whose root is a `[&x]` capture: the capture cannot authorize it
    /// at any capability, because writing needs `[&var x]` (closures legality-25).
    fn check_write_through_shared_capture(&mut self, expr: &TypedExpr, state: &FlowState) {
        let Some(place) = place_from_expr(expr) else {
            return;
        };
        if state.is_shared_ref_capture(&place) {
            self.report_illegal_move(
                &place,
                expr.span().clone(),
                type_bucket(expr.ty()),
                MoveViolationKind::WriteThroughSharedCapture,
            );
        } else if state.is_reading_capture(&place) {
            self.report_illegal_move(
                &place,
                expr.span().clone(),
                type_bucket(expr.ty()),
                MoveViolationKind::WriteToCaptureWithoutVar,
            );
        }
    }

    /// A write that only a `[&x]` capture refuses: a by-value capture's permission is its closure's.
    fn check_write_through_shared_capture_only(&mut self, expr: &TypedExpr, state: &FlowState) {
        let Some(place) = place_from_expr(expr) else {
            return;
        };
        if state.is_shared_ref_capture(&place) {
            self.report_illegal_move(
                &place,
                expr.span().clone(),
                type_bucket(expr.ty()),
                MoveViolationKind::WriteThroughSharedCapture,
            );
        }
    }

    fn observe_call_arg(
        &mut self,
        arg: &TypedExpr,
        parameter: Option<&Type>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        if parameter.is_some_and(|ty| is_reborrow(arg, ty)) {
            self.check_write_through_shared_capture(arg, state);
            self.observe_expr(arg, current_module, state);
        } else if parameter.is_some_and(|ty| is_shared_reborrow(arg, ty)) {
            // An `&var` value passed where `&` is asked for is read through, not given away.
            self.observe_expr(arg, current_module, state);
        } else {
            self.consume_expr(arg, current_module, state);
        }
    }

    fn observe_match_expr(
        &mut self,
        m: &crate::data::typed_ast::TypedMatchExpr,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        self.observe_expr(&m.scrutinee, current_module, state);
        let mut joined = state.clone();
        joined.clear_moved();
        // Control reaches the code after a `match` only if some arm falls out of
        // it. An empty match has no arm to fall out of, but it also cannot be
        // entered, so treat it as not diverging rather than as diverging.
        let mut every_arm_diverged = !m.arms.is_empty();
        for arm in &m.arms {
            let mut arm_state = state.clone();
            arm_state.push_scope();
            self.apply_pattern_moves(&arm.pattern, &m.scrutinee, current_module, &mut arm_state);
            if let Some(guard) = &arm.guard {
                self.observe_expr(guard, current_module, &mut arm_state);
            }
            self.check_block(&arm.body, current_module, &mut arm_state);
            arm_state.pop_scope();
            if !arm_state.diverged {
                joined.union_from(&arm_state);
            }
            every_arm_diverged = every_arm_diverged && arm_state.diverged;
        }
        state.union_from(&joined);
        state.diverged = state.diverged || every_arm_diverged;
    }

    fn observe_if_expr(
        &mut self,
        condition: &TypedExpr,
        then_branch: &TypedBlock,
        else_branch: Option<&TypedBlock>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        self.observe_expr(condition, current_module, state);
        let mut then_state = state.clone();
        self.check_block(then_branch, current_module, &mut then_state);
        let mut joined = state.clone();
        // A branch that ends in `break`, `continue` or `return` never reaches
        // the code after the `if`, so what it moved must not be joined into it
        // (adr-0045). Its moves were already routed to the loop's exit or back
        // edge, so dropping them here loses nothing.
        if !then_state.diverged {
            joined.union_from(&then_state);
        }
        // Without an `else`, the false path always falls through, so the `if` as
        // a whole cannot divert control.
        let mut both_branches_diverged = false;
        if let Some(else_branch) = else_branch {
            let mut else_state = state.clone();
            self.check_block(else_branch, current_module, &mut else_state);
            if !else_state.diverged {
                joined.union_from(&else_state);
            }
            both_branches_diverged = then_state.diverged && else_state.diverged;
        }
        state.union_from(&joined);
        state.diverged = state.diverged || both_branches_diverged;
    }

    fn observe_loop_expr(
        &mut self,
        body: &TypedBlock,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        self.check_loop_body(
            current_module,
            state,
            false,
            |checker, module, body_state| {
                checker.check_block(body, module, body_state);
            },
        );
    }

    fn observe_closure_expr(
        &mut self,
        (call_multiplicity, call_mutation): (
            crate::data::types::CallMultiplicity,
            crate::data::types::CallMutation,
        ),
        (params, body): (&[crate::data::ast::Param], &TypedBlock),
        captures: CaptureEntries<'_>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let mut closure_state = FlowState::default();
        closure_state.push_scope();
        for capture in captures.specs {
            let name = match capture {
                CaptureSpec::Owned { name, .. }
                | CaptureSpec::Init { name, .. }
                | CaptureSpec::Clone { name, .. }
                | CaptureSpec::SharedRef { name, .. }
                | CaptureSpec::MutRef { name, .. } => name,
            };
            // An introduced name is no binding of the enclosing scope, so there is no moved state to inherit.
            if !matches!(capture, CaptureSpec::Init { .. }) {
                closure_state.inherit_capture_moves(state, name);
            }
            let by_value = matches!(
                capture,
                CaptureSpec::Owned { .. } | CaptureSpec::Init { .. } | CaptureSpec::Clone { .. }
            );
            if by_value && call_multiplicity != crate::data::types::CallMultiplicity::Once {
                closure_state.mark_reusable_capture(name);
                if call_mutation != crate::data::types::CallMutation::Mutating {
                    closure_state.mark_reading_capture(name);
                }
            }
            if !by_value {
                closure_state
                    .mark_borrowed_capture(name, matches!(capture, CaptureSpec::MutRef { .. }));
            }
        }
        for param in params {
            closure_state.bind(&param.name);
        }
        self.observe_capture_entries(captures, current_module, state);
        self.check_block(body, current_module, &mut closure_state);
        closure_state.pop_scope();
    }

    fn observe_generic_closure_expr(
        &mut self,
        closure: GenericClosureMove<'_>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let GenericClosureMove {
            captures,
            definition,
            is_function_alias,
        } = closure;
        self.observe_capture_entries(captures, current_module, state);
        // `let alias = generic_fn;` introduces no body: the function's own is analysed
        // where it is declared.
        if is_function_alias {
            return;
        }
        match definition {
            Some(definition) => self.analyze_generic_definition(definition, current_module),
            None => self.record_skipped_generic_body(
                captures.span,
                "let-polymorphic closure has no retained abstract definition",
            ),
        }
    }

    fn consume_expr(&mut self, expr: &TypedExpr, current_module: &[String], state: &mut FlowState) {
        self.consume_expr_with_cause(expr, current_module, state, MoveCause::Other);
    }

    fn consume_expr_with_cause(
        &mut self,
        expr: &TypedExpr,
        current_module: &[String],
        state: &mut FlowState,
        cause: MoveCause,
    ) {
        if let TypedExpr::Ident(_, Some(binding), _, _) = expr
            && self.function_items.contains(binding)
        {
            return;
        }
        if let Some(place) = place_from_expr(expr) {
            let root_ty = state
                .binding_type(place.root())
                .cloned()
                .or_else(|| root_place_ty_from_expr(expr).cloned())
                .unwrap_or_else(|| expr.ty().clone());
            match expr {
                TypedExpr::Index { index, .. } => {
                    self.consume_place(&place, &root_ty, expr.span(), current_module, state, cause);
                    self.observe_expr(index, current_module, state);
                }
                TypedExpr::FieldAccess { object, .. } => {
                    self.consume_place(&place, &root_ty, expr.span(), current_module, state, cause);
                    self.observe_projection_base_expr(object, current_module, state);
                }
                _ => {
                    // A bare whole-value use: prefer `expr.ty()`, the (possibly
                    // narrowed) type construction stamped on the use site, over
                    // the binding-time type in `state` — so `consume_place` sees
                    // a `Residual` / narrower `Record` and does not flag a legal
                    // use of a narrowed binding (metel-core#950).
                    let narrowed_whole_ty = place.projections().is_empty().then_some(expr.ty());
                    self.consume_place_with_narrowed_type(
                        PlaceConsumption {
                            place: &place,
                            root_ty: &root_ty,
                            narrowed_whole_ty,
                            use_span: expr.span(),
                            current_module,
                            cause,
                        },
                        state,
                    );
                }
            }
            return;
        }
        // A tuple or array literal takes ownership of its elements, so building
        // one *consumes* them. `observe_expr`'s arm only reads them, which let a
        // banned move slip past every guard `consume_place` applies —
        // `(h.name, 1)` out of a `Deinit` type, `(xs[0], 1)` out of an array —
        // and also lost the move itself, so the element stayed usable
        // afterwards. Record and struct literals already consumed their fields;
        // these two were the outliers.
        if let TypedExpr::Array(items, ..) = expr {
            for item in items {
                self.consume_expr_with_cause(item, current_module, state, cause);
            }
            return;
        }
        // Same reasoning as the Tuple/Array case just above: coercing to `dyn
        // Aspect` (RFC-0008 §6) takes ownership of the concrete value into the
        // fat pointer's storage, so it must consume `inner`, not just observe
        // it — `place_from_expr` doesn't see through `DynCoerce` (it isn't
        // itself a place), so without this a non-`Copy` source would stay
        // usable after being erased into a `dyn Aspect`.
        if let TypedExpr::DynCoerce { inner, .. } = expr {
            self.consume_expr_with_cause(inner, current_module, state, cause);
            return;
        }
        self.observe_expr(expr, current_module, state);
    }

    /// Check what an assignment *reads*, which is everything under the final
    /// step but not the target itself.
    ///
    /// Writing to a place does not read it — that is how a moved binding is
    /// made valid again (`let moved = s; s = "again";`), and RFC-0071 allows it.
    /// This previously reported the target as a use, so a moved binding could
    /// never be reassigned; the pattern is idiomatic in a loop body, where the
    /// fixed point now makes it the first thing anyone hits.
    ///
    /// What must still hold is that the write can be *reached*: `p.f = v`
    /// requires a valid `p`, and `*p = v` a valid `p`, both handled by the
    /// per-variant recursion below.
    /// An assignment through a by-value capture of a closure that may not write it (legality-25).
    fn check_write_to_assignment_target(
        &mut self,
        target: &TypedPlace,
        (span, ty): (&Span, &Type),
        state: &FlowState,
    ) {
        let Some(place) = from_typed_place(target) else {
            return;
        };
        if state.is_shared_ref_capture(&place) {
            self.report_illegal_move(
                &place,
                span.clone(),
                type_bucket(ty),
                MoveViolationKind::WriteThroughSharedCapture,
            );
        } else if state.is_reading_capture(&place) {
            self.report_illegal_move(
                &place,
                span.clone(),
                type_bucket(ty),
                MoveViolationKind::WriteToCaptureWithoutVar,
            );
        }
    }

    fn observe_assignment_target(
        &mut self,
        typed_place: &TypedPlace,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        match typed_place {
            TypedPlace::Ident(_, _, _) => {}
            TypedPlace::Deref { object, .. } => self.observe_expr(object, current_module, state),
            TypedPlace::Field { object, .. } => {
                self.observe_projection_base_typed_place(object, current_module, state);
            }
            TypedPlace::Index { object, index, .. } => {
                self.observe_projection_base_typed_place(object, current_module, state);
                self.observe_expr(index, current_module, state);
            }
        }
    }

    fn observe_projection_base_expr(
        &mut self,
        expr: &TypedExpr,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        if let Some(place) = place_from_expr(expr) {
            if self.record_descendant_use_if_moved(&place, expr.span(), state) {
                return;
            }
            match expr {
                TypedExpr::FieldAccess { object, .. } => {
                    self.observe_projection_base_expr(object, current_module, state);
                }
                TypedExpr::Index { object, index, .. } => {
                    self.observe_projection_base_expr(object, current_module, state);
                    self.observe_expr(index, current_module, state);
                }
                _ => {}
            }
            return;
        }
        self.observe_expr(expr, current_module, state);
    }

    fn observe_projection_base_typed_place(
        &mut self,
        typed_place: &TypedPlace,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        if let Some(place) = from_typed_place(typed_place)
            && self.record_descendant_use_if_moved(&place, typed_place_span(typed_place), state)
        {
            return;
        }
        match typed_place {
            TypedPlace::Ident(_, _, _) => {}
            TypedPlace::Deref { object, .. } => self.observe_expr(object, current_module, state),
            TypedPlace::Field { object, .. } => {
                self.observe_projection_base_typed_place(object, current_module, state);
            }
            TypedPlace::Index { object, index, .. } => {
                self.observe_projection_base_typed_place(object, current_module, state);
                self.observe_expr(index, current_module, state);
            }
        }
    }

    fn consume_method_receiver(
        &mut self,
        receiver: &TypedExpr,
        method: &str,
        dispatch: &MethodDispatch,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let receiver_kind =
            self.method_receiver_kind(receiver.ty(), method, current_module, dispatch);
        match receiver_kind {
            Some(ReceiverKind::Value) => {
                // Mirrors `illegal_move_kind`'s own `is_copy` gate (the other
                // unconditional-ban mechanism `report_move_out_of_reference`
                // reuses): a reference to a `Copy` pointee can be read back by
                // value freely (RFC-0067a SS3a), so the gate is checked on the
                // *pointee* type (`peel_type_references`), not the reference's
                // own type, which is always `Copy` regardless of what it
                // points to and would otherwise defeat this check entirely.
                if Self::receiver_place_is_behind_a_reference(receiver)
                    && !self.is_copy(current_module, peel_type_references(receiver.ty()))
                {
                    self.report_move_out_of_reference(receiver, current_module, state);
                    return;
                }
                self.consume_expr_with_cause(
                    receiver,
                    current_module,
                    state,
                    MoveCause::ByValueReceiver,
                );
            }
            Some(ReceiverKind::Ref) | None => {
                self.observe_expr(receiver, current_module, state);
            }
            Some(ReceiverKind::RefMut) => {
                self.check_write_through_shared_capture(receiver, state);
                self.observe_expr(receiver, current_module, state);
            }
        }
    }

    /// Whether a by-value `self` method's receiver names a place reached
    /// through *any* reference — shared or mutable, and regardless of whether
    /// the deref is implicit (`r.eat()`, where `r: &B`) or written out
    /// (`(*r).eat()`). Both are the same operation: dispatch always resolves
    /// to the same by-value method, and either spelling would move `B` out of
    /// memory this scope does not own.
    ///
    /// Two independent signals, because a reference can appear at either end
    /// of the receiver expression: the receiver's own *type* is still a
    /// reference when the deref has not happened yet (`r`, `pair.0`), or the
    /// receiver's *place* already carries a `Deref` projection when it has
    /// (`*r`, `(*pair.0)`). Checking only one leaves the other spelling as an
    /// unguarded sibling — the exact shape #347's review found in the `&var`
    /// case, so both are checked together here rather than added on demand.
    fn receiver_place_is_behind_a_reference(receiver: &TypedExpr) -> bool {
        if matches!(receiver.ty(), Type::Reference(_) | Type::MutReference(_)) {
            return true;
        }
        place_from_expr(receiver).is_some_and(|place| {
            place
                .projections()
                .iter()
                .any(|projection| matches!(projection, Projection::Deref))
        })
    }

    /// A by-value `self` method cannot be called through a reference: there is
    /// no way to give up a value that lives in memory this scope only
    /// borrows. Rejected outright rather than recorded as a move — this is not
    /// about *prior* move history, so under `--move-check` the value is never
    /// legally observed even once, the same as `illegal_move_kind`'s other
    /// unconditional bans (an array element, a partial move of a `Deinit`
    /// type).
    ///
    /// The receiver is still observed first, so a non-identifier receiver
    /// (`pair.0.eat()`) still checks its base object (`pair`) for a prior
    /// move — the same side effect `consume_expr_with_cause`'s own
    /// `FieldAccess`/`TupleAccess` arm produces for an ordinary consumption,
    /// reused here via `observe_expr` rather than re-implemented.
    fn report_move_out_of_reference(
        &mut self,
        receiver: &TypedExpr,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        self.observe_expr(receiver, current_module, state);
        // Name the value actually being moved, not the reference. `r.eat()`
        // reports `(*r)`; `place_from_expr` already added the `Deref` itself
        // for an explicit `(*r).eat()`, so only the remaining *implicit*
        // layers need appending here — `deref_layers` counts them from the
        // receiver's own (already-partially-dereffed) type, so an auto-deref
        // chain more than one layer deep (`rr: &&B`) is still named in full
        // rather than left one layer short.
        //
        // A receiver with **no** nameable place at all — the result of a
        // call, an `if`, a `match`, or a cast, none of which is a place — is
        // still exactly as much a reference as a named one: the borrow is a
        // property of the *type*, not of whether anything binds it. An
        // earlier version of this function returned here without reporting
        // anything, silently accepting `get_ref(&b).eat()` — found by
        // adversarial review of this same commit.
        let moved_place = match place_from_expr(receiver) {
            Some(place) => {
                let layers = deref_layers(receiver.ty());
                (0..layers).fold(place, |p, _| p.with_projection(Projection::Deref))
            }
            None => Place::new("<temporary>".to_string()),
        };
        self.report_illegal_move(
            &moved_place,
            receiver.span().clone(),
            type_bucket(receiver.ty()),
            MoveViolationKind::MoveOutOfReference,
        );
    }

    fn apply_pattern_moves(
        &mut self,
        pattern: &TypedPattern,
        scrutinee: &TypedExpr,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        if let Some(place) = place_from_expr(scrutinee) {
            // The *root's* type, not the scrutinee's. `illegal_move_kind` walks
            // the projection chain from the root looking for a `Deinit` ancestor,
            // so handing it `h.name`'s type for the place `h.name` starts the
            // walk one level too deep and never sees `Handle`. The array-element
            // rule is purely syntactic on projections and so survived that,
            // which is why only the `Deinit` half was reachable through a pattern.
            let root_ty = root_place_ty_from_expr(scrutinee).unwrap_or_else(|| scrutinee.ty());
            self.apply_pattern_place_move(
                pattern,
                &place,
                root_ty,
                scrutinee.span(),
                current_module,
                state,
            );
        } else {
            Self::observe_pattern_bindings(pattern, state);
        }
    }

    fn apply_pattern_place_move(
        &mut self,
        pattern: &TypedPattern,
        place: &Place,
        root_ty: &Type,
        use_span: &Span,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        match pattern {
            TypedPattern::Wildcard(_) | TypedPattern::Literal(_, _) => {}
            TypedPattern::Binding(name, _, _) => {
                self.consume_place(
                    place,
                    root_ty,
                    use_span,
                    current_module,
                    state,
                    MoveCause::Other,
                );
                state.bind(name);
            }
            TypedPattern::Record {
                rest_binding: Some(_),
                ..
            } => {
                self.apply_record_rest_binding_move(
                    pattern,
                    place,
                    root_ty,
                    use_span,
                    current_module,
                    state,
                );
            }
            TypedPattern::Record {
                fields,
                ignored_fields,
                nested,
                ..
            } => self.apply_record_pattern_moves(
                (fields, ignored_fields, nested),
                place,
                root_ty,
                use_span,
                current_module,
                state,
            ),
            TypedPattern::Struct { fields, .. } => {
                for (field, id, _local) in fields {
                    let child = place
                        .clone()
                        .with_projection(Projection::field_with_id(field.clone(), *id));
                    self.consume_place(
                        &child,
                        root_ty,
                        use_span,
                        current_module,
                        state,
                        MoveCause::Other,
                    );
                    state.bind(field);
                }
            }
            TypedPattern::EnumVariant { fields, .. } => {
                if !fields.is_empty() {
                    self.consume_place(
                        place,
                        root_ty,
                        use_span,
                        current_module,
                        state,
                        MoveCause::Other,
                    );
                    for (field, _id, _local) in fields {
                        state.bind(field);
                    }
                }
            }
            TypedPattern::Array { elems, rest, .. } => {
                for item in elems {
                    let child = place.clone().with_projection(Projection::OpaqueIndex);
                    self.apply_pattern_place_move(
                        item,
                        &child,
                        root_ty,
                        use_span,
                        current_module,
                        state,
                    );
                }
                if let Some((rest, _)) = rest {
                    state.bind(rest);
                }
            }
        }
    }

    fn apply_record_rest_binding_move(
        &mut self,
        pattern: &TypedPattern,
        place: &Place,
        root_ty: &Type,
        use_span: &Span,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let TypedPattern::Record {
            fields,
            rest_binding: Some((rest, _)),
            ..
        } = pattern
        else {
            unreachable!("rest binding helper only receives record rest patterns")
        };
        self.consume_place(
            place,
            root_ty,
            use_span,
            current_module,
            state,
            MoveCause::Other,
        );
        for (field, _) in fields {
            state.bind(field);
        }
        state.bind(rest);
    }

    /// The moves of a record pattern without a remainder binding: each bound or discarded field is consumed, and
    /// a sub-pattern (RFC-0151) moves the parts of its field it binds.
    fn apply_record_pattern_moves(
        &mut self,
        entries: RecordPatternEntries<'_>,
        place: &Place,
        root_ty: &Type,
        use_span: &Span,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let (fields, ignored_fields, nested) = entries;
        self.apply_record_field_moves(
            (fields, ignored_fields),
            place,
            root_ty,
            use_span,
            current_module,
            state,
        );
        for (label, sub_pattern) in nested {
            let child = place
                .clone()
                .with_projection(Projection::field(label.clone()));
            self.apply_pattern_place_move(
                sub_pattern,
                &child,
                root_ty,
                use_span,
                current_module,
                state,
            );
        }
    }

    fn apply_record_field_moves(
        &mut self,
        record_fields: (&[(String, Option<crate::identity::LocalId>)], &[String]),
        place: &Place,
        root_ty: &Type,
        use_span: &Span,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        let (fields, ignored_fields) = record_fields;
        for (field, _) in fields {
            let child = place
                .clone()
                .with_projection(Projection::field(field.clone()));
            self.consume_place(
                &child,
                root_ty,
                use_span,
                current_module,
                state,
                MoveCause::Other,
            );
            state.bind(field);
        }
        for field in ignored_fields {
            let child = place
                .clone()
                .with_projection(Projection::field(field.clone()));
            self.consume_place(
                &child,
                root_ty,
                use_span,
                current_module,
                state,
                MoveCause::Other,
            );
        }
    }

    fn observe_pattern_bindings(pattern: &TypedPattern, state: &mut FlowState) {
        match pattern {
            TypedPattern::Binding(name, _, _) => state.bind(name),
            TypedPattern::Record {
                fields,
                nested,
                rest_binding,
                ..
            } => {
                for (field, _local) in fields {
                    state.bind(field);
                }
                for (_, sub_pattern) in nested {
                    Self::observe_pattern_bindings(sub_pattern, state);
                }
                if let Some((rest, _)) = rest_binding {
                    state.bind(rest);
                }
            }
            TypedPattern::EnumVariant { fields, .. } | TypedPattern::Struct { fields, .. } => {
                for (field, _id, _local) in fields {
                    state.bind(field);
                }
            }
            TypedPattern::Array { elems, rest, .. } => {
                for item in elems {
                    Self::observe_pattern_bindings(item, state);
                }
                if let Some((rest, _)) = rest {
                    state.bind(rest);
                }
            }
            TypedPattern::Wildcard(_) | TypedPattern::Literal(_, _) => {}
        }
    }

    fn observe_capture_entries(
        &mut self,
        captures: CaptureEntries<'_>,
        current_module: &[String],
        state: &mut FlowState,
    ) {
        for (index, (capture, ty)) in captures.specs.iter().zip(captures.types).enumerate() {
            // RFC-0273: the initializer is ordinary enclosing code, observed at its own position in the list.
            if matches!(capture, CaptureSpec::Init { .. }) {
                if let Some(Some(init)) = captures.inits.get(index) {
                    self.consume_expr(init, current_module, state);
                }
                continue;
            }
            let Some(ty) = ty else { continue };
            let (name, owned) = match capture {
                CaptureSpec::Init { .. } => continue,
                CaptureSpec::Owned { name, .. } => (name, true),
                CaptureSpec::Clone { name, .. }
                | CaptureSpec::SharedRef { name, .. }
                | CaptureSpec::MutRef { name, .. } => (name, false),
            };
            let place = Place::new(name.clone());
            if owned {
                let root_ty = state
                    .binding_type(name)
                    .cloned()
                    .unwrap_or_else(|| ty.clone());
                self.consume_place_with_narrowed_type(
                    PlaceConsumption {
                        place: &place,
                        root_ty: &root_ty,
                        narrowed_whole_ty: Some(ty),
                        use_span: captures.span,
                        current_module,
                        cause: MoveCause::Other,
                    },
                    state,
                );
            } else {
                self.check_place_use_before_move(&place, captures.span, state, Some(ty));
            }
        }
    }

    fn consume_place(
        &mut self,
        place: &Place,
        root_ty: &Type,
        use_span: &Span,
        current_module: &[String],
        state: &mut FlowState,
        cause: MoveCause,
    ) {
        self.consume_place_with_narrowed_type(
            PlaceConsumption {
                place,
                root_ty,
                narrowed_whole_ty: None,
                use_span,
                current_module,
                cause,
            },
            state,
        );
    }

    fn consume_place_with_narrowed_type(
        &mut self,
        usage: PlaceConsumption<'_>,
        state: &mut FlowState,
    ) {
        let PlaceConsumption {
            place,
            root_ty,
            narrowed_whole_ty,
            use_span,
            current_module,
            cause,
        } = usage;
        let place_ty = self
            .type_of_place(root_ty, place, current_module)
            .unwrap_or_else(|| root_ty.clone());
        let place_ty = narrowed_whole_ty.unwrap_or(&place_ty);
        if state.is_borrowed_array_element(place) && !self.is_copy(current_module, place_ty) {
            self.report_illegal_move(
                place,
                use_span.clone(),
                type_bucket(place_ty),
                MoveViolationKind::BorrowedArrayElementMove,
            );
            return;
        }
        if state.is_borrowed_capture(place)
            && !matches!(place_ty, Type::Reference(_) | Type::MutReference(_))
            && !self.is_copy(current_module, place_ty)
        {
            self.report_illegal_move(
                place,
                use_span.clone(),
                type_bucket(place_ty),
                MoveViolationKind::MoveOutOfReference,
            );
            return;
        }
        if let Some(kind) = self.illegal_move_kind(place, root_ty, place_ty, current_module) {
            self.report_illegal_move(place, use_span.clone(), type_bucket(place_ty), kind);
            return;
        }
        // For a bare whole-value use, `place_ty` here is the type construction
        // stamped on the use expression — a `Type::Residual` / narrower `Record`
        // when the binding narrowed. Pass it so a legal use of a narrowed value
        // is not flagged as a partial-move violation (metel-core#950).
        self.check_place_use_before_move(place, use_span, state, narrowed_whole_ty);

        let empty_remainder = place.projections().is_empty()
            && matches!(place_ty, Type::Residual { fields, .. } if fields.is_empty())
            && !self.is_copy(current_module, root_ty);
        if state.is_reusable_capture(place)
            && (empty_remainder || !self.is_copy(current_module, place_ty))
        {
            self.report_illegal_move(
                place,
                use_span.clone(),
                type_bucket(place_ty),
                MoveViolationKind::ConsumedCaptureWithoutOnce,
            );
        }

        // A branded residual with no remaining fields still represents the
        // consumed remainder of a non-Copy nominal value. Its empty field set
        // must not erase the move from the binding's flow state.
        if empty_remainder {
            state.record_move(place.clone(), use_span.clone(), cause, type_bucket(root_ty));
            return;
        }
        self.record_move_if_needed(place, place_ty, use_span, current_module, state, cause);
    }

    fn check_place_use_before_move(
        &mut self,
        place: &Place,
        use_span: &Span,
        state: &FlowState,
        narrowed_whole_ty: Option<&Type>,
    ) {
        self.record_whole_use_if_moved(place, use_span, state, narrowed_whole_ty);
    }

    fn record_move_if_needed(
        &self,
        place: &Place,
        ty: &Type,
        use_span: &Span,
        current_module: &[String],
        state: &mut FlowState,
        cause: MoveCause,
    ) {
        if self.is_copy(current_module, ty) {
            return;
        }
        state.record_move_because(
            place.clone(),
            use_span.clone(),
            cause,
            type_bucket(ty),
            self.explain_concrete_not_copy(ty),
        );
    }

    /// Why a concrete nominal type is not `Copy` (RFC-0224 section 2, metel-core#1959): it does not
    /// derive `Copy`, or it is `Copy` only when the arguments of its flow are and one is not.
    fn explain_concrete_not_copy(&self, ty: &Type) -> Option<String> {
        use crate::data::abstract_body::AbstractType;
        use crate::pipeline::type_checking::type_engine::CopyBlame;
        let Type::Named(name, arguments, identity) = ty else {
            return None;
        };
        let abstract_arguments: Vec<AbstractType> = arguments
            .iter()
            .cloned()
            .map(AbstractType::Concrete)
            .collect();
        let shown = ty.to_string();
        match self
            .registry
            .nominal_copy_blame(identity, &abstract_arguments, &[])?
        {
            CopyBlame::NoDeclaration => Some(format!(
                "`{}` does not derive or implement `Copy`",
                name.rsplit("::").next().unwrap_or(name)
            )),
            CopyBlame::Limitation(reason) => Some(format!(
                "this is a checker limitation, not a finding that `{shown}` is not `Copy`: {reason} (metel-core#1813)"
            )),
            CopyBlame::Argument(position) => {
                let argument = arguments.get(position)?;
                Some(format!(
                    "`{shown}` is `Copy` only when `{argument}` is, and `{argument}` is not `Copy`"
                ))
            }
        }
    }

    fn record_descendant_use_if_moved(
        &mut self,
        place: &Place,
        use_span: &Span,
        state: &FlowState,
    ) -> bool {
        if let Some(record) = state.moved_record_for_descendant_use(place) {
            self.report.violations.push(MoveViolation {
                binding: place.root().to_string(),
                use_place: place.clone(),
                moved_place: record.place.clone(),
                kind: Self::violation_kind(place, record),
                moved_by_value_receiver: record.cause == MoveCause::ByValueReceiver,
                moved_type: record.moved_type.clone(),
                reason: record.reason.clone(),
                moved_in_previous_iteration: record.from_previous_iteration,
                use_span: use_span.clone(),
                moved_span: Some(record.moved_span.clone()),
            });
            return true;
        }
        false
    }

    fn record_whole_use_if_moved(
        &mut self,
        place: &Place,
        use_span: &Span,
        state: &FlowState,
        narrowed_whole_ty: Option<&Type>,
    ) {
        // RFC-0137 / RFC-0117 (metel-core#950): a whole-value use of a binding
        // whose *type* has narrowed to a residual / narrower record is legal —
        // narrowing removed exactly the moved fields, so no still-live use
        // touches a moved one. Construction stamps that narrowed type on the use
        // expression; trust it when every field it still names is un-moved.
        if let Some(ty) = narrowed_whole_ty
            && whole_use_of_narrowed_value_is_intact(state, place.root(), ty)
        {
            return;
        }
        if let Some(record) = state.moved_record_for_whole_use(place) {
            self.report.violations.push(MoveViolation {
                binding: place.root().to_string(),
                use_place: place.clone(),
                moved_place: record.place.clone(),
                kind: Self::violation_kind(place, record),
                moved_by_value_receiver: record.cause == MoveCause::ByValueReceiver,
                moved_type: record.moved_type.clone(),
                reason: record.reason.clone(),
                moved_in_previous_iteration: record.from_previous_iteration,
                use_span: use_span.clone(),
                moved_span: Some(record.moved_span.clone()),
            });
        }
    }

    fn record_skipped_generic_body(&mut self, span: &Span, reason: impl Into<String>) {
        let reason = reason.into();
        let undecided = abstract_bodies::undecided_type(&reason).map(str::to_owned);
        // A body of the embedded std is held to the same rule as a user's (metel-core#2345): one that cannot
        // be analysed fails the run. The two counts only split the totals for reporting.
        if is_embedded_std_span(span) {
            self.report.skipped_generic_bodies_embedded_std += 1;
        } else {
            self.report.skipped_generic_bodies_user += 1;
        }
        self.report
            .unchecked_generic_bodies
            .push(UncheckedGenericBody {
                span: span.clone(),
                reason,
                undecided,
            });
    }

    fn is_copy(&self, current_module: &[String], ty: &Type) -> bool {
        self.registry.type_is_copy(current_module, ty)
    }

    fn is_drop(&self, current_module: &[String], ty: &Type) -> bool {
        self.type_satisfies_aspect(current_module, ty, "Deinit")
    }

    fn type_satisfies_aspect(
        &self,
        current_module: &[String],
        ty: &Type,
        aspect_name: &str,
    ) -> bool {
        self.registry
            .type_satisfies_aspect(current_module, ty, aspect_name)
    }

    fn illegal_move_kind(
        &self,
        place: &Place,
        root_ty: &Type,
        place_ty: &Type,
        current_module: &[String],
    ) -> Option<MoveViolationKind> {
        if self.is_copy(current_module, place_ty) {
            return None;
        }
        if place
            .projections()
            .iter()
            .any(|projection| matches!(projection, Projection::OpaqueIndex))
        {
            return Some(MoveViolationKind::ArrayElementMove);
        }

        // #648: a reference only ever grants access to what it points at, never
        // ownership (RFC-0071 SS7.1) — banned the moment a projection step reads
        // *through* one, regardless of whether the crossing is explicit (`*r`,
        // a `Deref` projection) or implicit (auto-deref through a reference-typed
        // field or tuple element, which carries no `Deref` projection at all).
        // `prefix_ty` is checked *before* projecting through it, mirroring the
        // `is_drop` check below exactly, so this fires at the first step that
        // actually crosses a reference rather than at the place's root or its
        // final leaf type. The leaf is already known non-`Copy` by the early
        // return above, so no further `Copy` check is needed here — reading a
        // `Copy` value back out through a reference is exactly what `Copy`
        // permits (RFC-0067a SS3a).
        let mut prefix_ty = root_ty.clone();
        for projection in place.projections() {
            if matches!(prefix_ty, Type::Reference(_) | Type::MutReference(_)) {
                return Some(MoveViolationKind::MoveOutOfReference);
            }
            if self.is_drop(current_module, &prefix_ty) {
                return Some(MoveViolationKind::PartialMoveOfDropType);
            }
            prefix_ty = self.project_type(&prefix_ty, projection, current_module)?;
        }
        None
    }

    fn type_of_place(
        &self,
        root_ty: &Type,
        place: &Place,
        current_module: &[String],
    ) -> Option<Type> {
        let mut ty = root_ty.clone();
        for projection in place.projections() {
            ty = self.project_type(&ty, projection, current_module)?;
        }
        Some(ty)
    }

    fn project_type(
        &self,
        base_ty: &Type,
        projection: &Projection,
        current_module: &[String],
    ) -> Option<Type> {
        let peeled = peel_type_references(base_ty);
        match projection {
            Projection::OpaqueIndex => match peeled {
                Type::Array(item) | Type::SizedArray(item, _) => Some((**item).clone()),
                _ => None,
            },
            // `peel_type_references` has already stripped the reference, so the
            // peeled type *is* the pointee.
            Projection::Deref => Some(peeled.clone()),
            Projection::Field { name: field, id } => match peeled {
                Type::Record(fields)
                | Type::OpenRecord { fields, .. }
                | Type::Residual { fields, .. } => fields
                    .iter()
                    .find(|(name, _)| name == field)
                    .map(|(_, ty)| ty.clone()),
                Type::Named(name, args, ..) => {
                    let (type_id, _resolved_name, fields) = self
                        .registry
                        .projection_struct_fields(current_module, name)?;
                    // Prefer the interned `FieldId` (ADR-0054 / #1068); the
                    // declared name is the documented fallback for a place with
                    // no resolved id (an assignment target, an RFC-0137
                    // narrowing-synthesised projection) or an unstamped registry
                    // (move-check run with no identity context).
                    let field_entry = id
                        .as_ref()
                        .and_then(|fid| fields.iter().find(|entry| entry.id.as_ref() == Some(fid)))
                        .or_else(|| fields.iter().find(|entry| entry.name == *field))?;
                    let raw_ty = field_entry.ty.clone();
                    let infer_ty = if let Some(type_params) =
                        self.registry.struct_type_params_by_id(type_id)
                    {
                        let mut remap = Substitution::new();
                        for (&param, arg) in type_params.iter().zip(args.iter()) {
                            remap.bind(param, type_to_infer(arg));
                        }
                        remap.apply(&raw_ty)
                    } else {
                        raw_ty
                    };
                    infer_to_type(&infer_ty)
                }
                _ => None,
            },
        }
    }

    fn report_illegal_move(
        &mut self,
        place: &Place,
        use_span: Span,
        moved_type: String,
        kind: MoveViolationKind,
    ) {
        self.report.violations.push(MoveViolation {
            binding: place.root().to_string(),
            use_place: place.clone(),
            moved_place: place.clone(),
            kind,
            moved_by_value_receiver: false,
            moved_type,
            reason: None,
            moved_in_previous_iteration: false,
            use_span,
            moved_span: None,
        });
    }

    fn violation_kind(place: &Place, record: &MoveRecord) -> MoveViolationKind {
        if record.moved_type == "&var T" && record.cause != MoveCause::ByValueReceiver {
            return MoveViolationKind::MovedMutReferenceWithoutReborrow;
        }
        if place.projections().is_empty() && !record.place.projections().is_empty() {
            return MoveViolationKind::PartialMoveUsedAsWhole;
        }
        MoveViolationKind::UseAfterMove
    }

    fn method_receiver_kind(
        &self,
        receiver_ty: &Type,
        method: &str,
        current_module: &[String],
        _dispatch: &MethodDispatch,
    ) -> Option<ReceiverKind> {
        match peel_type_references(receiver_ty) {
            Type::Array(_) => self.registry.array_method_receiver_kind(method).cloned(),
            Type::Named(name, ..) => self
                .registry
                .method_receiver_kind(current_module, name, method)
                .cloned(),
            Type::Dyn {
                aspect, aspect_id, ..
            } => self
                .registry
                .dyn_method_receiver_kind(current_module, aspect, *aspect_id, method),
            other => primitive_type_name(other).and_then(|name| {
                self.registry
                    .method_receiver_kind(current_module, &name, method)
                    .cloned()
            }),
        }
    }

    fn method_param_types(
        &self,
        receiver_ty: &Type,
        method: &str,
        current_module: &[String],
        _dispatch: &MethodDispatch,
    ) -> Option<Vec<Type>> {
        match peel_type_references(receiver_ty) {
            Type::Array(_) => self
                .registry
                .array_method_type(method)
                .and_then(infer_method_arg_types),
            Type::Named(name, ..) => self
                .registry
                .method_type(current_module, name, method)
                .and_then(infer_method_arg_types),
            other => primitive_type_name(other).and_then(|name| {
                self.registry
                    .method_type(current_module, &name, method)
                    .and_then(infer_method_arg_types)
            }),
        }
    }
}

fn function_param_types(ty: &Type) -> Option<&[Type]> {
    match ty {
        Type::Fun(params, ..) => Some(params),
        _ => None,
    }
}

fn is_embedded_std_span(span: &Span) -> bool {
    span.filename.starts_with("<embedded std::")
}

/// The declared parameter types of a method, excluding the receiver.
///
/// Returns `None` if any parameter cannot be resolved, rather than omitting it (#337).
/// The result is consumed positionally by `observe_call_args` (`params.get(index)` against
/// `args.iter().enumerate()`), so dropping one parameter would judge every later argument
/// against the wrong type — and that judgement is borrow-vs-move. A short list is worse
/// than no list: with `None`, `observe_call_args` recognises no reborrows and consumes
/// every argument, which can only over-report moves, never miss one. A shifted list can do
/// either.
fn infer_method_arg_types(
    fun_ty: &crate::pipeline::type_checking::type_engine::InferType,
) -> Option<Vec<Type>> {
    match fun_ty {
        crate::pipeline::type_checking::type_engine::InferType::Fun(params, ..) => params
            .iter()
            .skip(1)
            .map(infer_to_type)
            .collect::<Option<Vec<_>>>(),
        _ => None,
    }
}

/// Convert an `InferType` to a `Type`, or `None` if any part of it is still an unresolved
/// inference variable.
///
/// **All-or-nothing by construction (#337).** Every compound arm collects into
/// `Option<Vec<_>>` rather than filtering, so a failure anywhere inside propagates out as
/// `None`. Filtering would silently change arity — a tuple `(T, i64)` with an unresolved
/// `T` would become the 1-tuple `(i64)`, a record would lose a field, and a `fun`'s
/// parameter list would shift. That last one is not cosmetic: `observe_call_args` pairs a
/// parameter list with arguments *positionally*, and the only thing it decides from a
/// parameter type is borrow-vs-move, so a shifted list silently converts a reborrow into a
/// move or vice versa.
///
/// The two callers handle `None` differently, and neither is harmed by it:
///
/// - `generic_sample_args` propagates it, and the generic-body path records a skip with a
///   reason — this module's convention for "could not analyse".
/// - `infer_method_arg_types` propagates it to `observe_call_args`, which records *no*
///   diagnostic and simply proceeds without reborrow information, consuming each argument.
///   That is more conservative than a shifted list, not less.
fn infer_to_type(ty: &crate::pipeline::type_checking::type_engine::InferType) -> Option<Type> {
    use crate::pipeline::type_checking::type_engine::InferType;
    match ty {
        InferType::Concrete(inner) => Some(inner.clone()),
        InferType::Never => Some(Type::Never),
        InferType::Record(fields) => Some(Type::Record(
            fields
                .iter()
                .map(|(name, ty)| infer_to_type(ty).map(|ty| (name.clone(), ty)))
                .collect::<Option<Vec<_>>>()?,
        )),
        InferType::RowExtend { fields, tail } => {
            let (mut tail_fields, open_tail) = match infer_to_type(tail)? {
                Type::Record(fields) => (fields, None),
                Type::OpenRecord { fields, tail } => (fields, Some(tail)),
                tail @ Type::SymbolicRow { .. } => (Vec::new(), Some(Box::new(tail))),
                _ => return None,
            };
            let mut fields = fields
                .iter()
                .map(|(name, ty)| infer_to_type(ty).map(|ty| (name.clone(), ty)))
                .collect::<Option<Vec<_>>>()?;
            fields.append(&mut tail_fields);
            fields.sort_by(|(left, _), (right, _)| crate::data::types::label_cmp(left, right));
            Some(Type::with_row_tail(fields, open_tail))
        }
        InferType::Array(inner) => infer_to_type(inner).map(|inner| Type::Array(Box::new(inner))),
        InferType::SizedArray(inner, len) => {
            infer_to_type(inner).map(|inner| Type::SizedArray(Box::new(inner), *len))
        }
        InferType::Reference(inner) => {
            infer_to_type(inner).map(|inner| Type::Reference(Box::new(inner)))
        }
        InferType::MutReference(inner) => {
            infer_to_type(inner).map(|inner| Type::MutReference(Box::new(inner)))
        }
        InferType::Fun(params, ret, call_mult, use_mult, call_mutation) => Some(Type::Fun(
            params
                .iter()
                .map(infer_to_type)
                .collect::<Option<Vec<_>>>()?,
            Box::new(infer_to_type(ret)?),
            *call_mult,
            *use_mult,
            *call_mutation,
        )),
        InferType::Named(name, args, ..) => Some(Type::Named(
            name.clone(),
            args.iter().map(infer_to_type).collect::<Option<Vec<_>>>()?,
            crate::data::types::NominalId::NONE,
        )),
        InferType::Residual {
            brand,
            args,
            fields,
        } => Some(Type::Residual {
            brand: brand.clone(),
            args: args.iter().map(infer_to_type).collect::<Option<Vec<_>>>()?,
            fields: fields
                .iter()
                .map(|(name, ty)| infer_to_type(ty).map(|ty| (name.clone(), ty)))
                .collect::<Option<Vec<_>>>()?,
        }),
        InferType::Dyn {
            aspect,
            type_args,
            aspect_id,
        } => Some(Type::Dyn {
            aspect_id: *aspect_id,
            aspect: aspect.clone(),
            type_args: type_args
                .iter()
                .map(infer_to_type)
                .collect::<Option<Vec<_>>>()?,
        }),
        InferType::RowView(_) | InferType::Var(_) => None,
    }
}

fn is_reborrow(expr: &TypedExpr, param_ty: &Type) -> bool {
    matches!(expr.ty(), Type::MutReference(_)) && matches!(param_ty, Type::MutReference(_))
}

fn is_shared_reborrow(expr: &TypedExpr, param_ty: &Type) -> bool {
    matches!(expr.ty(), Type::MutReference(_)) && matches!(param_ty, Type::Reference(_))
}

fn peel_type_references(ty: &Type) -> &Type {
    match ty {
        Type::Reference(inner) | Type::MutReference(inner) => peel_type_references(inner),
        _ => ty,
    }
}

/// Mirrors `type_checking::inference::primitive_type_from_name` (`pub(super)`, not
/// reachable from this module) — a `self` receiver's target name needs the same
/// primitive-name resolution an ordinary parameter's type annotation would get, so
/// `extend i64 { fun ...(&self) ... }`'s `self` is correctly typed `&i64`
/// (`Type::I64`) rather than the wrong `Type::Named("i64", [], ..)`, which would dodge
/// `is_copy`'s primitive recognition and produce a false positive.
fn primitive_type_from_name(name: &str) -> Option<Type> {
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

/// How many layers of `&`/`&var` wrap `ty` — the number of implicit derefs an
/// auto-deref chain still has left to do to reach the non-reference type
/// underneath. Companion to `peel_type_references`, which strips them but
/// throws the count away; `report_move_out_of_reference` needs the count to
/// name the full chain (`(*(*rr))` for `rr: &&B`), not just its first layer.
fn deref_layers(ty: &Type) -> usize {
    match ty {
        Type::Reference(inner) | Type::MutReference(inner) => 1 + deref_layers(inner),
        _ => 0,
    }
}

fn primitive_type_name(ty: &Type) -> Option<String> {
    match ty {
        Type::I8 => Some("i8".to_string()),
        Type::I16 => Some("i16".to_string()),
        Type::I32 => Some("i32".to_string()),
        Type::I64 => Some("i64".to_string()),
        Type::U8 => Some("u8".to_string()),
        Type::U16 => Some("u16".to_string()),
        Type::U32 => Some("u32".to_string()),
        Type::U64 => Some("u64".to_string()),
        Type::F32 => Some("f32".to_string()),
        Type::F64 => Some("f64".to_string()),
        Type::Boolean => Some("boolean".to_string()),
        Type::Char => Some("Char".to_string()),
        Type::Str => Some("String".to_string()),
        _ => None,
    }
}

fn violation_message(violation: &MoveViolation) -> String {
    match violation.kind {
        MoveViolationKind::UseAfterMove => format!(
            "use of moved value `{}`: `{}` was {}{}",
            violation.binding,
            format_place(&violation.moved_place),
            moved_at_clause(violation),
            violation
                .reason
                .as_ref()
                .map_or_else(String::new, |reason| format!("; {reason}"))
        ),
        MoveViolationKind::PartialMoveUsedAsWhole => format!(
            "use of partially moved value `{}`: field or element `{}` was {}",
            violation.binding,
            format_place(&violation.moved_place),
            moved_at_clause(violation)
        ),
        // No trailing location for the outright-banned rules: the offending
        // expression *is* the diagnostic's own span, so citing it again only
        // repeats the location the reader is already looking at.
        MoveViolationKind::PartialMoveOfDropType => format!(
            "cannot partially move value `{}`: `{}` belongs to a `Deinit` type",
            violation.binding,
            format_place(&violation.use_place),
        ),
        MoveViolationKind::ArrayElementMove => format!(
            "cannot move from `{}`: array element moves are not allowed",
            format_place(&violation.use_place),
        ),
        MoveViolationKind::BorrowedArrayElementMove => format!(
            "cannot move `{}`: it is borrowed from a `[T]` or `List<T>` view",
            format_place(&violation.use_place),
        ),
        MoveViolationKind::MovedMutReferenceWithoutReborrow => format!(
            "use of moved `&var` binding `{}`: `{}` was moved by a non-reborrow use at {}",
            violation.binding,
            violation.binding,
            violation
                .moved_span
                .as_ref()
                .map_or_else(|| "an earlier use".to_string(), format_span)
        ),
        MoveViolationKind::MoveOutOfReference => format!(
            "cannot move `{}` out of a reference: a reference only grants access to the \
             value it points at, never ownership of it",
            format_place(&violation.use_place),
        ),
        MoveViolationKind::WriteThroughSharedCapture => format!(
            "`{}` is captured by shared reference; use `&var {}`",
            violation.binding, violation.binding
        ),
        MoveViolationKind::WriteToCaptureWithoutVar => format!(
            "closure writes captured `{0}`; write `var` (the closure then mutates its own copy), stop \
             mutating it, or share it with `[&var {0}]`",
            violation.binding
        ),
        MoveViolationKind::ConsumedCaptureWithoutOnce => format!(
            "closure consumes captured `{}`; write `once`",
            violation.binding
        ),
        MoveViolationKind::ImplicitCaptureNotCopy => format!(
            "closure captures non-`Copy` `{}`; add a capture list",
            violation.binding
        ),
        MoveViolationKind::MoveOutOfBoundedParameter => format!(
            "cannot move `{}` out of a value of a bounded type parameter: its bounds grant \
             reading, copying and shared borrows only; clone the field, or take an anonymous \
             record through a row binder (`<..R>`) to own its fields",
            format_place(&violation.use_place),
        ),
    }
}

/// Where the move happened, phrased from where the reader is standing.
///
/// A loop-carried move is usually its own use — the same expression, one
/// iteration earlier — so naming the location without naming the iteration
/// would point the reader back at the line they are already looking at.
fn moved_at_clause(violation: &MoveViolation) -> String {
    let Some(moved_span) = &violation.moved_span else {
        return "never moved: this use is itself the illegal move".to_string();
    };
    let same_site = &violation.use_span == moved_span;
    match (violation.moved_in_previous_iteration, same_site) {
        (true, true) => "moved here on an earlier iteration".to_string(),
        (true, false) => format!(
            "moved at {} on an earlier iteration",
            format_span(moved_span)
        ),
        (false, _) => format!("moved at {}", format_span(moved_span)),
    }
}

fn format_place(place: &Place) -> String {
    place.to_string()
}

fn format_span(span: &Span) -> String {
    format!("{}:{}:{}", span.filename, span.line, span.col)
}

type RecordPatternEntries<'a> = (
    &'a [(String, Option<crate::identity::LocalId>)],
    &'a [String],
    &'a [(String, TypedPattern)],
);

fn root_place_ty_from_expr(expr: &TypedExpr) -> Option<&Type> {
    match expr {
        TypedExpr::Ident(_, _, ty, _) => Some(ty),
        TypedExpr::FieldAccess { object, .. } | TypedExpr::Index { object, .. } => {
            root_place_ty_from_expr(object)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;

fn typed_place_span(place: &TypedPlace) -> &Span {
    match place {
        TypedPlace::Ident(_, _, span)
        | TypedPlace::Deref { span, .. }
        | TypedPlace::Field { span, .. }
        | TypedPlace::Index { span, .. } => span,
    }
}
