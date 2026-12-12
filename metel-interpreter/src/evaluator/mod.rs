// PoC evaluator — this implementation will almost certainly be rewritten.
// Implement the simplest correct thing; do not over-engineer.

pub(crate) mod builtins;
mod call;
mod display;
mod lvalue;
mod pattern;
mod record_clone;
mod record_display;
mod type_of;

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::ops::ControlFlow;
use std::rc::Rc;
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::data::ast::{BinOp, CaptureSpec, Literal, Param, Span, TypeExpr, UnaryOp};
use crate::data::error::{
    FrameInfo, InternalErrorCode, MetelError, RuntimeErrorCode, TypeErrorCode,
};
use crate::pipeline::type_checking::type_engine::{TypeCtx, TypeScheme};

thread_local! {
    static CALL_STACK: RefCell<Vec<FrameInfo>> = const { RefCell::new(Vec::new()) };
    static PROFILER: RefCell<Option<ProfilerState>> = const { RefCell::new(None) };
}
// arch-implements: ["arch.evaluation.requirement-6"]
pub(super) fn push_frame(fn_name: String, call_site: Span) {
    profiler_enter(&fn_name);
    CALL_STACK.with(|s| s.borrow_mut().push(FrameInfo { fn_name, call_site }));
}

pub(super) fn pop_frame() {
    profiler_exit();
    CALL_STACK.with(|s| {
        s.borrow_mut().pop();
    });
}

fn snapshot_stack() -> Vec<FrameInfo> {
    CALL_STACK.with(|s| s.borrow().clone())
}

pub(super) fn attach_stack(err: MetelError) -> MetelError {
    err.with_stack(snapshot_stack())
}
use crate::data::ast::Block;
use crate::data::typed_ast::{
    CallOrder, FunBody, MethodDispatch, RowGuard, TypedBlock, TypedDecl, TypedExpr, TypedForInit,
    TypedProgram, TypedStmt,
};
use crate::identity::symbols::SymbolId;
use crate::identity::{BindingId, LocalId, VariantId};
use crate::pipeline::elaboration::ElaboratedModuleGraph;

// ── Runtime values ────────────────────────────────────────────────────────────

/// One step in a `MutFieldReference` path.
#[derive(Debug, Clone)]
pub enum PathSegment {
    Field(String),
    ArrayIndex(usize),
}

#[derive(Debug, Clone)]
pub enum Value {
    // ── Primitive types ───────────────────────────────────────────────────────
    I64(i64),
    /// Sized signed integers.
    I8(i8),
    I16(i16),
    I32(i32),
    /// Sized unsigned integers.
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    F64(f64),
    /// 32-bit float.
    F32(f32),
    Char(char),
    Boolean(bool),
    Str(String),
    // ── Compound types ────────────────────────────────────────────────────────
    Array(Rc<RefCell<Vec<Value>>>),
    Record {
        fields: HashMap<String, Value>,
        /// Nominal identity retained when a record-kind value is narrowed to a
        /// structural remainder. Anonymous records carry no identity.
        type_id: Option<SymbolId>,
    },
    Struct {
        name: String,
        /// Stable identity of the struct's declaration (METEL-185 / ADR-0041). Lets
        /// method dispatch resolve the receiver to a type `SymbolId` instead of its
        /// surface name, so two modules' same-named structs never collide. `None`
        /// for values built without resolver context (the single-program path) and
        /// for builtins not yet threaded; dispatch falls back to the name then.
        type_id: Option<SymbolId>,
        fields: HashMap<String, Value>,
    },
    // Option<T> and Result<T,E> use Value::Enum like all other enums. See ADR-0028.
    Enum {
        name: String,
        /// Stable identity of the enum's declaration. See `Struct::type_id`.
        type_id: Option<SymbolId>,
        variant: String,
        /// Stable identity of the selected variant declaration (`(enum
        /// SymbolId, variant name)`, metel-core#1128), copied onto the runtime
        /// `Value` from the constructing `TypedExpr::StructLiteral`/`Path`
        /// node so pattern matching can dispatch by identity instead of
        /// comparing `name`/`variant` as bare, source-spelled strings --
        /// two unrelated modules can each declare a same-named enum with a
        /// same-named variant. `None` for values built without resolver
        /// context (mirrors `type_id`); match falls back to the name then.
        variant_id: Option<VariantId>,
        fields: HashMap<String, Value>,
    },
    Callable(RuntimeCallable),
    /// Read-only pointer to a named binding cell.
    Reference(Rc<RefCell<Value>>),
    /// Writable pointer to a named binding cell.
    MutReference(Rc<RefCell<Value>>),
    /// Read-only fat pointer for sub-element lvalue paths.
    /// `root` is the binding cell; `path` navigates to the leaf.
    FieldReference {
        root: Rc<RefCell<Value>>,
        path: Vec<PathSegment>,
    },
    /// Fat mutable pointer for sub-element lvalue paths (RFC-0045).
    /// `root` is the binding cell; `path` navigates to the leaf.
    MutFieldReference {
        root: Rc<RefCell<Value>>,
        path: Vec<PathSegment>,
    },
    /// An erased payload and the method evidence chosen at coercion.
    /// The public type survives reconstruction without exposing the payload type.
    DynAspect {
        data: Rc<RefCell<Value>>,
        methods: Rc<HashMap<(SymbolId, String), RuntimeMethod>>,
        type_id: Option<SymbolId>,
        aspect_id: SymbolId,
        aspect_name: String,
        type_args: Vec<crate::data::types::Type>,
    },
}

/// The reserved name of [`Value::absent`].
const ABSENT: &str = "<absent>";

impl Value {
    /// RFC-0248: the value a call passes for a parameter it leaves to its default. The callee's
    /// prologue replaces it before the body runs, so no other code observes it. Its names cannot be
    /// written in source, so it never equals a user enum.
    pub(crate) fn absent() -> Value {
        Value::Enum {
            name: ABSENT.to_string(),
            type_id: None,
            variant: ABSENT.to_string(),
            variant_id: None,
            fields: HashMap::new(),
        }
    }

    /// Whether this is [`Value::absent`].
    pub(crate) fn is_absent(&self) -> bool {
        matches!(self, Value::Enum { name, type_id: None, variant, .. } if name == ABSENT && variant == ABSENT)
    }

    /// The unit value `()`: the empty anonymous record (RFC-0231).
    #[must_use]
    pub fn unit() -> Value {
        Value::Record {
            fields: HashMap::new(),
            type_id: None,
        }
    }

    /// Whether this is the unit value: an empty record that carries no nominal identity. An empty
    /// *branded* residual keeps its `type_id` and is not the unit value.
    #[must_use]
    pub fn is_unit(&self) -> bool {
        matches!(self, Value::Record { fields, type_id: None } if fields.is_empty())
    }
}

/// The body of a closure — either a fully type-checked block (monomorphic) or the
/// original untyped block (generic / let-polymorphic). The evaluator dispatches on
/// this to choose between `eval_block` and `eval_untyped_block`.
#[derive(Debug, Clone)]
pub enum ClosureBody {
    Typed(TypedBlock),
    Untyped(Block),
}

/// Signature of every native (host-implemented) `std::core` function.
pub(super) type NativeFn = fn(&[Value], &Span) -> Result<Value, MetelError>;

#[derive(Debug, Clone)]
pub enum RuntimeCallable {
    Closure(Rc<ClosureValue>),
    Intrinsic { label: String, fun: NativeFn },
}

#[derive(Debug, Clone, Copy, Default, Serialize)]
pub struct EvaluationOptions {
    pub collect_profile: bool,
}

/// Program-wide frozen identity (ADR-0054 / metel-core#1052), built once by
/// the pipeline from the same `Allocation` used for the ahead-of-time
/// construction pass. `Rc`-shared into every module's `TypeCtx`, so
/// `construct_generic_body`'s runtime reconstruction of a generic body — the
/// evaluator's one identity-free construction path — gets real member/local
/// identity at every binding site too.
#[derive(Debug, Clone)]
pub struct RuntimeIdentity {
    pub members: Rc<crate::identity::MemberTable>,
    pub binding_spans: Rc<crate::identity::BindingSpans>,
    /// The name resolver's canonical `(module path, name) -> SymbolId` table
    /// (metel-core#1125). `construct_generic_body`'s `ConstructCtx` used to
    /// be built with `symbols: None`, so `ctx.type_symbol_id` returned `None`
    /// unconditionally inside a reconstructed generic body -- the *type*-
    /// level identity gap `members`/`binding_spans` above never covered
    /// (those are for `FieldId`/`VariantId`/`LocalId`, not `SymbolId`).
    pub symbols: Rc<crate::identity::symbols::SymbolMap>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct EvaluationReport {
    pub profile: Option<EvaluatorProfile>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct EvaluatorProfile {
    pub functions: Vec<FunctionProfile>,
    pub edges: Vec<CallEdgeProfile>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FunctionProfile {
    pub function: String,
    pub calls: u64,
    pub inclusive_ns: u64,
    pub self_ns: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct CallEdgeProfile {
    pub caller: Option<String>,
    pub callee: String,
    pub calls: u64,
    pub inclusive_ns: u64,
}

#[derive(Debug, Default)]
struct ProfilerState {
    functions: HashMap<String, FunctionAccumulator>,
    edges: HashMap<(Option<String>, String), EdgeAccumulator>,
    active_frames: Vec<ActiveProfilerFrame>,
}

#[derive(Debug, Default)]
struct FunctionAccumulator {
    calls: u64,
    inclusive_ns: u64,
    self_ns: u64,
}

#[derive(Debug, Default)]
struct EdgeAccumulator {
    calls: u64,
    inclusive_ns: u64,
}

#[derive(Debug)]
struct ActiveProfilerFrame {
    function: String,
    started_at: Instant,
    child_time: Duration,
}

impl ProfilerState {
    fn into_profile(self) -> EvaluatorProfile {
        let functions = self
            .functions
            .into_iter()
            .map(|(function, acc)| FunctionProfile {
                function,
                calls: acc.calls,
                inclusive_ns: acc.inclusive_ns,
                self_ns: acc.self_ns,
            })
            .collect::<Vec<_>>();
        let edges = self
            .edges
            .into_iter()
            .map(|((caller, callee), acc)| CallEdgeProfile {
                caller,
                callee,
                calls: acc.calls,
                inclusive_ns: acc.inclusive_ns,
            })
            .collect::<Vec<_>>();

        let mut function_map: BTreeMap<String, FunctionProfile> = BTreeMap::new();
        for function in functions {
            function_map.insert(function.function.clone(), function);
        }
        let mut edges = edges;
        edges.sort_by(|lhs, rhs| {
            lhs.caller
                .cmp(&rhs.caller)
                .then(lhs.callee.cmp(&rhs.callee))
        });

        EvaluatorProfile {
            functions: function_map.into_values().collect(),
            edges,
        }
    }
}

fn reset_runtime_state(collect_profile: bool) {
    CALL_STACK.with(|s| s.borrow_mut().clear());
    PROFILER.with(|profiler| {
        *profiler.borrow_mut() = collect_profile.then(ProfilerState::default);
    });
}

fn finish_profile() -> Option<EvaluatorProfile> {
    PROFILER.with(|profiler| {
        profiler
            .borrow_mut()
            .take()
            .map(ProfilerState::into_profile)
    })
}

pub(super) fn profiler_enter(function: &str) {
    PROFILER.with(|profiler| {
        let mut profiler = profiler.borrow_mut();
        let Some(state) = profiler.as_mut() else {
            return;
        };

        let caller = state
            .active_frames
            .last()
            .map(|frame| frame.function.clone());
        state
            .functions
            .entry(function.to_string())
            .or_default()
            .calls += 1;
        state
            .edges
            .entry((caller, function.to_string()))
            .or_default()
            .calls += 1;
        state.active_frames.push(ActiveProfilerFrame {
            function: function.to_string(),
            started_at: Instant::now(),
            child_time: Duration::ZERO,
        });
    });
}

pub(super) fn profiler_exit() {
    PROFILER.with(|profiler| {
        let mut profiler = profiler.borrow_mut();
        let Some(state) = profiler.as_mut() else {
            return;
        };
        let Some(frame) = state.active_frames.pop() else {
            return;
        };

        let elapsed = frame.started_at.elapsed();
        let inclusive_ns = duration_ns(elapsed);
        let self_ns = duration_ns(elapsed.saturating_sub(frame.child_time));

        if let Some(acc) = state.functions.get_mut(&frame.function) {
            acc.inclusive_ns += inclusive_ns;
            acc.self_ns += self_ns;
        }

        let caller = state
            .active_frames
            .last()
            .map(|active| active.function.clone());
        if let Some(acc) = state.edges.get_mut(&(caller, frame.function.clone())) {
            acc.inclusive_ns += inclusive_ns;
        }
        if let Some(parent) = state.active_frames.last_mut() {
            parent.child_time += elapsed;
        }
    });
}

fn duration_ns(duration: Duration) -> u64 {
    duration.as_nanos().min(u128::from(u64::MAX)) as u64
}

#[derive(Debug, Clone, Default)]
pub struct RuntimeModuleEntry {
    values: HashMap<String, Value>,
}

#[derive(Debug, Clone, Default)]
pub struct RuntimeTypeEntry {
    /// The order a derived `Clone` visits fields (metel-core#1817); `None` for a type with no derivation.
    clone_order: Option<crate::data::typed_ast::DerivedCloneOrder>,
    associated_values: HashMap<String, RuntimeMethod>,
    inherent_impls: Vec<RuntimeInherentImpl>,
    aspect_impls: Vec<RuntimeAspectImpl>,
}

#[derive(Debug, Clone, Default)]
pub struct RuntimeInherentImpl {
    /// metel-core#1228: see `RuntimeAspectImpl::target_type_args` -- same
    /// per-instantiation disambiguation, for a receiver-taking inherent
    /// `extend` block instead of an aspect one (`extend W<i64> { ... }` vs
    /// `extend W<String> { ... }`).
    target_type_args: Option<Vec<String>>,
    /// RFC-0121 item 5: the row conditions of a row-conditional impl. Only a blanket
    /// impl (`target_type_args: None`) carries any; it is selected for a receiver
    /// only when every guard holds for the receiver's own type arguments.
    row_guards: Vec<RowGuard>,
    methods: HashMap<String, RuntimeMethod>,
}

#[derive(Debug, Clone, Default)]
pub struct RuntimeAspectImpl {
    aspect_name: String,
    /// Stable identity of the aspect; `None` when aspect was registered via the old
    /// string-only path (builtins / single-module pipeline without name resolver).
    aspect_id: Option<SymbolId>,
    type_args: Vec<String>,
    /// metel-core#1228: the impl *target*'s own type arguments, e.g. `[i64]` for
    /// `extend W<i64>: Tag { ... }` -- distinct from `type_args` above, which is
    /// the *aspect*'s own type arguments (`Iterable<i64>`'s `[i64]`). `None`
    /// means this impl covers every instantiation of the target (an ordinary
    /// non-generic target, or a target generic over the impl's own `<T>`, e.g.
    /// `extend<T> Wrapper<T>: Iterable<T> { ... }`) -- there is exactly one
    /// impl to run regardless of the receiver's concrete type arguments.
    /// `Some(args)` means this impl is for one specific instantiation of a
    /// generic target and must only be selected for a receiver whose own type
    /// arguments match exactly; two `extend`s for different instantiations of
    /// the same generic type (`W<i64>` vs `W<String>`) previously shared this
    /// same target `type_id`/aspect, so whichever was registered last silently
    /// answered every receiver's method calls.
    target_type_args: Option<Vec<String>>,
    /// RFC-0121 item 5: see `RuntimeInherentImpl::row_guards`.
    row_guards: Vec<RowGuard>,
    methods: HashMap<String, RuntimeMethod>,
}

/// A receiver's own concrete type arguments, as dispatch sees them: their rendered
/// names (matched exactly against a per-instantiation impl, metel-core#1228) and
/// their static types (evaluated against a row-conditional impl's guards).
#[derive(Debug, Clone, Default)]
pub struct ReceiverTypeArgs {
    pub names: Vec<String>,
    pub tys: Vec<crate::data::types::Type>,
    /// The declaration span of the impl method the type checker chose for this call, when
    /// it had a choice (`TypedExpr::MethodCall::impl_site`, metel-core#1322).
    pub prefer: Option<Span>,
}

/// Do all of an impl's row guards hold for the receiver's type arguments? An argument
/// that is not a record type cannot be evaluated here, so it does not rule the impl
/// out -- dispatch then falls back to the last-registered blanket impl, as before.
fn row_guards_hold(guards: &[RowGuard], receiver: &ReceiverTypeArgs) -> bool {
    guards.iter().all(|guard| {
        let Some(
            crate::data::types::Type::Record(fields)
            | crate::data::types::Type::Residual { fields, .. },
        ) = receiver.tys.get(guard.position)
        else {
            return true;
        };
        let has = |(label, ty): &(String, Option<TypeExpr>)| {
            fields.iter().any(|(actual_label, actual_ty)| {
                actual_label == label
                    && ty
                        .as_ref()
                        .is_none_or(|expected| runtime_type_key(expected) == actual_ty.to_string())
            })
        };
        guard.present.iter().all(has)
            && !guard.absent.iter().any(has)
            && (!guard.exact || fields.len() == guard.present.len())
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RuntimeTypeRef {
    Named(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RuntimeTypePattern {
    Str,
    Array,
    Primitive(String),
}

#[derive(Debug, Clone, Default)]
pub struct RuntimeSignature {
    #[allow(dead_code)] // stored for future diagnostics/reflection and System F transition work
    pub params: Vec<RuntimeTypeRef>,
    #[allow(dead_code)] // stored for future diagnostics/reflection and System F transition work
    pub ret: Option<RuntimeTypeRef>,
}

#[derive(Debug, Clone)]
pub struct RuntimeMethod {
    #[allow(dead_code)] // stored for diagnostics/debugging; not used for structural lookup
    pub label: String,
    pub receiver: Option<crate::data::ast::ReceiverKind>,
    #[allow(dead_code)] // stored for future diagnostics/reflection and System F transition work
    pub signature: RuntimeSignature,
    pub body: RuntimeCallable,
    /// Where the method was declared, when it comes from a source `extend` block
    /// (metel-core#1322): lets dispatch honour which impl's method the type checker chose
    /// when several can provide one name. `None` for native and builtin methods.
    pub decl_span: Option<Span>,
}

// limit: ["LIMIT-EVALUATION-003"]
#[derive(Debug, Clone, Default)]
pub struct RuntimeRegistry {
    modules: HashMap<Vec<String>, RuntimeModuleEntry>,
    /// Struct/enum type entries keyed by the type's stable `SymbolId` (METEL-185 /
    /// ADR-0041). Instance method dispatch resolves the receiver `Value` to this id
    /// directly, so two modules' same-named types never collide.
    types: HashMap<SymbolId, RuntimeTypeEntry>,
    /// Surface type name → `SymbolId`, the single name→id resolution step (ADR-0041)
    /// for sites that only have a name: static-member access (`List::new`), `From`
    /// targets, and host-built values whose `type_id` was not threaded. Not a method
    /// lookup — it only maps a name to an id, which then keys `types`.
    type_ids: HashMap<String, SymbolId>,
    erased_impl_methods: HashMap<Span, HashMap<String, RuntimeMethod>>,
    pattern_methods: HashMap<RuntimeTypePattern, HashMap<String, RuntimeMethod>>,
    /// Aspect-tagged methods for structural (pattern-dispatched) targets, e.g.
    /// `impl<T: Display> Display for T[]` -- mirrors `RuntimeTypeEntry::aspect_impls`,
    /// which only covers `Struct`/`Enum` receivers (those carry a `type_id`;
    /// arrays/tuples/etc. don't and dispatch via `RuntimeTypePattern` instead).
    /// Needed so that when two different aspects register the same method name
    /// for the same pattern (issue #272), `MethodDispatch::Aspect { aspect_id }`
    /// -- stamped by construction once it's already picked the right one via
    /// bound satisfaction -- can look up that *specific* aspect's method
    /// instead of falling back to `pattern_methods`' plain last-registration-
    /// wins entry.
    pattern_aspect_methods: HashMap<RuntimeTypePattern, Vec<RuntimeAspectImpl>>,
    /// Aspect impls whose target is a record type (`extend { x: f64 }: A`,
    /// `extend<R: { x, .. }> { ..R }: A`; RFC-0121 §3). One entry per `extend`
    /// block, each carrying the row guard its receiver must satisfy -- unlike
    /// `pattern_aspect_methods`, two impls of one aspect with disjoint rows must stay
    /// separate candidates, picked by the receiver's own row.
    record_aspect_impls: Vec<RuntimeAspectImpl>,
    /// Callables dispatched by stable `SymbolId` rather than by name: top-level functions
    /// (METEL-187), whose surface name cannot always identify a single definition.
    symbol_values: HashMap<SymbolId, Value>,
    /// Every top-level (module-level) `let`/`mut`'s `def_id` (ADR-0042), populated
    /// once before Pass 1 from the whole program's declarations. Unlike a top-level
    /// `fn`'s `def_id` (always registered in `symbol_values` by Pass 1b, before any
    /// user code runs), a `let`/`mut`'s value is only registered when its Pass 2
    /// initializer actually executes — so a `Call::callee_id` miss on one of these ids
    /// can be a legitimate "used before it was defined" runtime error, not a bug. This
    /// set is exactly what distinguishes that case from an unconditional internal
    /// error (see the `TypedExpr::Call` handling in `eval_expr`).
    let_mut_def_ids: std::collections::HashSet<SymbolId>,
    /// Live, cell-backed storage for every top-level `let` / `var`, keyed by its
    /// `def_id` (metel-core#1052b). The cell is shared with the module
    /// environment's name entry, so a reassignment through either key is seen by
    /// both. This is what lets a function body resolve a module-level binding by
    /// its frozen `SymbolId` — a non-`main` function captures a pre-Pass-2
    /// snapshot of the module env and so never had the name in scope.
    global_value_slots: HashMap<SymbolId, Rc<RefCell<Value>>>,
}

type FieldWriteback = (Rc<RefCell<Value>>, Vec<String>, Rc<RefCell<Value>>);

impl RuntimeRegistry {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_symbol_value(&mut self, id: SymbolId, value: Value) {
        self.symbol_values.insert(id, value);
    }

    #[must_use]
    pub fn get_symbol_value(&self, id: SymbolId) -> Option<&Value> {
        self.symbol_values.get(&id)
    }

    /// Record that `id` belongs to a top-level `let`/`mut` (ADR-0042) — see the field
    /// doc on `let_mut_def_ids`.
    pub fn mark_let_mut_def_id(&mut self, id: SymbolId) {
        self.let_mut_def_ids.insert(id);
    }

    /// Whether `id` is a top-level `let`/`mut`'s identity, i.e. a `symbol_values` miss
    /// on it can be a legitimate "used before it was defined" runtime error rather
    /// than an internal bug.
    #[must_use]
    pub fn is_let_mut_def_id(&self, id: SymbolId) -> bool {
        self.let_mut_def_ids.contains(&id)
    }

    /// Publish the live cell of a top-level `let` / `var` under its `def_id`
    /// (metel-core#1052b). Called from Pass 2 right after the initializer runs,
    /// with the same `Rc` the module environment holds by name.
    pub fn register_global_slot(&mut self, id: SymbolId, cell: Rc<RefCell<Value>>) {
        self.global_value_slots.insert(id, cell);
    }

    /// The live cell of the top-level `let` / `var` whose identity is `id`, if
    /// its initializer has run.
    #[must_use]
    pub fn global_slot(&self, id: SymbolId) -> Option<&Rc<RefCell<Value>>> {
        self.global_value_slots.get(&id)
    }

    pub fn register_module_value(
        &mut self,
        module_path: impl Into<Vec<String>>,
        name: impl Into<String>,
        value: Value,
    ) {
        self.modules
            .entry(module_path.into())
            .or_default()
            .values
            .insert(name.into(), value);
    }

    pub fn register_std_core_value(&mut self, name: impl Into<String>, value: Value) {
        self.register_module_value(vec!["std".to_string(), "core".to_string()], name, value);
    }

    /// Get (or create) the type entry for `type_id`, recording the `type_name → id`
    /// resolution so name-only sites can resolve to this id later.
    fn type_entry_mut(&mut self, type_id: SymbolId, type_name: &str) -> &mut RuntimeTypeEntry {
        self.type_ids.insert(type_name.to_string(), type_id);
        self.types.entry(type_id).or_default()
    }

    /// Resolve a surface type name to its registered `SymbolId` (single resolution
    /// step; see [`RuntimeRegistry::type_ids`]).
    fn type_id_for_name(&self, type_name: &str) -> Option<SymbolId> {
        self.type_ids.get(type_name).copied()
    }

    /// Record the declaration order a derived `Clone` follows for `type_id`.
    pub fn register_clone_order(
        &mut self,
        type_id: SymbolId,
        type_name: &str,
        order: crate::data::typed_ast::DerivedCloneOrder,
    ) {
        self.type_entry_mut(type_id, type_name).clone_order = Some(order);
    }

    /// The labels of `type_id`'s fields (or of `variant`'s payload) in the order its derived `Clone`
    /// visits them, if the type derives `Clone`.
    pub(crate) fn clone_order_of(
        &self,
        type_id: SymbolId,
        variant: Option<&str>,
    ) -> Option<&[String]> {
        let order = self.types.get(&type_id)?.clone_order.as_ref()?;
        match variant {
            None => Some(order.fields.as_slice()),
            Some(name) => order
                .variants
                .iter()
                .find(|(variant_name, _)| variant_name == name)
                .map(|(_, fields)| fields.as_slice()),
        }
    }

    pub fn register_type_value(
        &mut self,
        type_id: SymbolId,
        type_name: &str,
        name: impl Into<String>,
        value: RuntimeMethod,
    ) {
        self.type_entry_mut(type_id, type_name)
            .associated_values
            .insert(name.into(), value);
    }

    pub fn register_inherent_method(
        &mut self,
        type_id: SymbolId,
        type_name: &str,
        target_type_args: Option<Vec<String>>,
        row_guards: &[RowGuard],
        method_name: impl Into<String>,
        value: RuntimeMethod,
    ) {
        let entry = self.type_entry_mut(type_id, type_name);
        let method_name = method_name.into();
        let guards_key = format!("{row_guards:?}");
        // An impl already defining this method is not merged into: two blocks with the
        // same key that both define it can only be disjoint (overlapping ones are T0034),
        // so replacing the earlier definition would drop a method dispatch may still
        // need (metel-core#1322).
        if let Some(inherent_impl) = entry.inherent_impls.iter_mut().find(|inherent_impl| {
            inherent_impl.target_type_args == target_type_args
                && format!("{:?}", inherent_impl.row_guards) == guards_key
                && !inherent_impl.methods.contains_key(&method_name)
        }) {
            inherent_impl.methods.insert(method_name, value);
            return;
        }
        let mut methods = HashMap::new();
        methods.insert(method_name, value);
        entry.inherent_impls.push(RuntimeInherentImpl {
            target_type_args,
            row_guards: row_guards.to_vec(),
            methods,
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub fn register_aspect_method(
        &mut self,
        type_id: SymbolId,
        type_name: &str,
        aspect_name: impl Into<String>,
        aspect_id: Option<SymbolId>,
        type_args: Vec<String>,
        target_type_args: Option<Vec<String>>,
        row_guards: &[RowGuard],
        method_name: impl Into<String>,
        value: RuntimeMethod,
    ) {
        let entry = self.type_entry_mut(type_id, type_name);
        let aspect_name = aspect_name.into();
        let method_name = method_name.into();
        let guards_key = format!("{row_guards:?}");
        if let Some(aspect_impl) = entry.aspect_impls.iter_mut().find(|aspect_impl| {
            aspect_impl.aspect_name == aspect_name
                && aspect_impl.type_args == type_args
                && aspect_impl.target_type_args == target_type_args
                && format!("{:?}", aspect_impl.row_guards) == guards_key
                && !aspect_impl.methods.contains_key(&method_name)
        }) {
            // Update aspect_id if we now have one (a later registration may have the id).
            if aspect_impl.aspect_id.is_none() {
                aspect_impl.aspect_id = aspect_id;
            }
            aspect_impl.methods.insert(method_name, value);
            return;
        }

        let mut methods = HashMap::new();
        methods.insert(method_name, value);
        entry.aspect_impls.push(RuntimeAspectImpl {
            aspect_name,
            aspect_id,
            type_args,
            target_type_args,
            row_guards: row_guards.to_vec(),
            methods,
        });
    }

    /// Look up a method belonging to a specific aspect impl, by the aspect's stable
    /// `SymbolId`. Selection is id-based for the aspect (builtin aspect impls are
    /// seeded with their `SYM_ASPECT_*` ids and user impls carry the
    /// elaboration-stamped id, so no surface-name fallback is needed -- METEL-185
    /// / ADR-0041) and, additionally, by the receiver's own concrete type
    /// arguments where the target is generic (metel-core#1228): an exact
    /// per-instantiation impl (`extend W<i64>: Tag`) is preferred over a
    /// blanket one covering every instantiation (`target_type_args: None`,
    /// either an ordinary non-generic target or one generic over the impl's
    /// own `<T>`), so `W<i64>` and `W<String>` each reliably run their own
    /// `extend`'s method instead of whichever was declared last.
    #[must_use]
    pub fn get_aspect_method_by_id(
        &self,
        type_id: SymbolId,
        aspect_id: SymbolId,
        method_name: &str,
        receiver: &ReceiverTypeArgs,
    ) -> Option<RuntimeMethod> {
        let aspect_impls = &self.types.get(&type_id)?.aspect_impls;
        // The method has to come from an impl that actually defines it: several blanket
        // impls can match one receiver (row-conditional impls each carry different
        // methods), so selecting an impl first and looking the method up second would
        // miss one a sibling impl defines.
        let method_of = |ai: &RuntimeAspectImpl| {
            ai.methods
                .get(method_name)
                .cloned()
                .filter(|m| m.receiver.is_some())
        };
        let exact = |ai: &&RuntimeAspectImpl| {
            ai.aspect_id == Some(aspect_id)
                && ai.target_type_args.as_deref() == Some(receiver.names.as_slice())
        };
        let blanket = |ai: &&RuntimeAspectImpl| {
            ai.aspect_id == Some(aspect_id)
                && ai.target_type_args.is_none()
                && row_guards_hold(&ai.row_guards, receiver)
        };
        // RFC-0228 section 3 (metel-core#2488): the impl the type checker chose through a bound's
        // aspect arguments wins over a more specific impl of another identity (`extend<T> W<T>:
        // Conv<i64>` beside `extend W<i64>: Conv<String>`), as long as it applies to the receiver.
        if let Some(prefer) = receiver.prefer.as_ref()
            && let Some(chosen) = aspect_impls
                .iter()
                .filter(|ai| exact(ai) || blanket(ai))
                .filter_map(method_of)
                .find(|m| m.decl_span.as_ref() == Some(prefer))
        {
            return Some(chosen);
        }
        // See `get_inherent_method`: the preference only breaks ties within a matching tier.
        let pick = |tier: Vec<&RuntimeAspectImpl>| {
            receiver
                .prefer
                .as_ref()
                .and_then(|prefer| {
                    tier.iter()
                        .filter_map(|ai| method_of(ai))
                        .find(|m| m.decl_span.as_ref() == Some(prefer))
                })
                .or_else(|| tier.iter().rev().find_map(|ai| method_of(ai)))
        };
        pick(aspect_impls.iter().filter(exact).collect())
            .or_else(|| pick(aspect_impls.iter().filter(blanket).collect()))
    }

    pub fn register_pattern_method(
        &mut self,
        pattern: RuntimeTypePattern,
        method_name: impl Into<String>,
        value: RuntimeMethod,
    ) {
        self.pattern_methods
            .entry(pattern)
            .or_default()
            .insert(method_name.into(), value);
    }

    /// Register an aspect-tagged method for a structural (pattern-dispatched)
    /// target -- see `pattern_aspect_methods`'s doc. Mirrors
    /// `register_aspect_method`'s per-aspect grouping, just keyed by pattern
    /// instead of type id.
    pub fn register_pattern_aspect_method(
        &mut self,
        pattern: RuntimeTypePattern,
        aspect_name: impl Into<String>,
        aspect_id: Option<SymbolId>,
        method_name: impl Into<String>,
        value: RuntimeMethod,
    ) {
        let entries = self.pattern_aspect_methods.entry(pattern).or_default();
        let aspect_name = aspect_name.into();
        let method_name = method_name.into();
        if let Some(existing) = entries.iter_mut().find(|ai| ai.aspect_name == aspect_name) {
            if existing.aspect_id.is_none() {
                existing.aspect_id = aspect_id;
            }
            existing.methods.insert(method_name, value);
            return;
        }
        let mut methods = HashMap::new();
        methods.insert(method_name, value);
        entries.push(RuntimeAspectImpl {
            aspect_name,
            aspect_id,
            type_args: Vec::new(),
            target_type_args: None,
            row_guards: Vec::new(),
            methods,
        });
    }

    /// Register one `extend` on a record target (see `record_aspect_impls`).
    pub fn register_record_aspect_impl(
        &mut self,
        aspect_name: impl Into<String>,
        aspect_id: Option<SymbolId>,
        row_guards: &[RowGuard],
        methods: HashMap<String, RuntimeMethod>,
    ) {
        self.record_aspect_impls.push(RuntimeAspectImpl {
            aspect_name: aspect_name.into(),
            aspect_id,
            type_args: Vec::new(),
            target_type_args: None,
            row_guards: row_guards.to_vec(),
            methods,
        });
    }

    /// The method `method_name` of the record-target impl whose row guard the receiver
    /// satisfies. `aspect_id` narrows to one aspect when the type checker already chose
    /// it; the receiver's `prefer` (the declaration the checker picked) breaks a tie
    /// between several matching impls, else the last registered wins.
    #[must_use]
    pub fn get_record_aspect_method(
        &self,
        aspect_id: Option<SymbolId>,
        method_name: &str,
        receiver: &ReceiverTypeArgs,
    ) -> Option<RuntimeMethod> {
        let matching: Vec<RuntimeMethod> = self
            .record_aspect_impls
            .iter()
            .filter(|ai| aspect_id.is_none() || ai.aspect_id == aspect_id)
            .filter(|ai| row_guards_hold(&ai.row_guards, receiver))
            .filter_map(|ai| {
                ai.methods
                    .get(method_name)
                    .cloned()
                    .filter(|m| m.receiver.is_some())
            })
            .collect();
        receiver
            .prefer
            .as_ref()
            .and_then(|prefer| {
                matching
                    .iter()
                    .find(|m| m.decl_span.as_ref() == Some(prefer))
                    .cloned()
            })
            .or_else(|| matching.last().cloned())
    }

    /// Look up a pattern-dispatched method belonging to a specific aspect impl,
    /// by the aspect's stable `SymbolId` -- the structural-target counterpart
    /// to `get_aspect_method_by_id`.
    #[must_use]
    pub fn get_pattern_aspect_method_by_id(
        &self,
        pattern: &RuntimeTypePattern,
        aspect_id: SymbolId,
        method_name: &str,
    ) -> Option<RuntimeMethod> {
        self.pattern_aspect_methods
            .get(pattern)?
            .iter()
            .rev()
            .find_map(|ai| {
                if ai.aspect_id == Some(aspect_id) {
                    ai.methods
                        .get(method_name)
                        .cloned()
                        .filter(|m| m.receiver.is_some())
                } else {
                    None
                }
            })
    }

    #[must_use]
    pub fn get_module_value(&self, module_path: &[String], name: &str) -> Option<Value> {
        self.modules.get(module_path)?.values.get(name).cloned()
    }

    #[must_use]
    pub fn get_type_value(&self, type_name: &str, name: &str) -> Option<Value> {
        self.get_type_value_by_id(self.type_id_for_name(type_name)?, name)
    }

    /// RFC-0282: the function without a receiver named `name` that the type's implementation of
    /// `aspect_id` supplies, for `T::f` and a default body's `Self::f`; an inherent function of the
    /// same name is not a candidate.
    #[must_use]
    pub fn get_aspect_value_by_id(
        &self,
        type_id: SymbolId,
        aspect: &crate::data::typed_ast::AspectSelection,
        name: &str,
    ) -> Option<Value> {
        let supplying: Vec<(&RuntimeAspectImpl, &RuntimeMethod)> = self
            .types
            .get(&type_id)?
            .aspect_impls
            .iter()
            .filter(|aspect_impl| aspect_impl.aspect_id == Some(aspect.aspect_id))
            .filter_map(|aspect_impl| {
                let method = aspect_impl.methods.get(name)?;
                method.receiver.is_none().then_some((aspect_impl, method))
            })
            .collect();
        // The implementation for these aspect arguments; with none known, the only one there is.
        let chosen = supplying
            .iter()
            .rev()
            .find(|(aspect_impl, _)| aspect_impl.type_args == aspect.arguments)
            .or_else(|| {
                (aspect.arguments.is_empty() && supplying.len() == 1).then(|| &supplying[0])
            })?;
        Some(Value::Callable(chosen.1.body.clone()))
    }

    /// Identity-first counterpart of `get_type_value` (metel-core#1093): the
    /// caller already has the owning type's `SymbolId` (from a `TypedExpr::
    /// Path`'s `type_id`), so this skips the name→`SymbolId` lookup
    /// `type_id_for_name` does. The member itself stays name-keyed within the
    /// type entry — methods carry no top-level identity of their own (same as
    /// #1101's array-impl methods).
    #[must_use]
    // arch-implements: ["arch.evaluation.requirement-2"]
    pub fn get_type_value_by_id(&self, type_id: SymbolId, name: &str) -> Option<Value> {
        let type_entry = self.types.get(&type_id)?;
        type_entry
            .associated_values
            .get(name)
            .map(|method| Value::Callable(method.body.clone()))
            .or_else(|| {
                type_entry
                    .aspect_impls
                    .iter()
                    .rev()
                    .find_map(|aspect_impl| {
                        aspect_impl
                            .methods
                            .get(name)
                            .filter(|method| method.receiver.is_none())
                            .map(|method| Value::Callable(method.body.clone()))
                    })
            })
    }

    /// `receiver_target_type_args` disambiguates a generic target's
    /// per-instantiation `extend` blocks (metel-core#1228, see
    /// `RuntimeInherentImpl::target_type_args`): an exact match wins, and a
    /// blanket impl (`target_type_args: None`) is the fallback.
    #[must_use]
    pub fn get_inherent_method(
        &self,
        type_id: SymbolId,
        method_name: &str,
        receiver: &ReceiverTypeArgs,
    ) -> Option<RuntimeMethod> {
        let inherent_impls = &self.types.get(&type_id)?.inherent_impls;
        // See `get_aspect_method_by_id`: the method must come from an impl that defines it.
        let method_of = |ii: &RuntimeInherentImpl| {
            ii.methods
                .get(method_name)
                .cloned()
                .filter(|method| method.receiver.is_some())
        };
        // Within a tier of impls that already match the receiver, prefer the method the
        // type checker chose (metel-core#1322); otherwise the last registered. The
        // preference never crosses tiers: the checker does not tell `extend W<i64>` from
        // `extend W<String>` apart, so it must not override exact-instantiation matching.
        let pick = |tier: Vec<&RuntimeInherentImpl>| {
            receiver
                .prefer
                .as_ref()
                .and_then(|prefer| {
                    tier.iter()
                        .filter_map(|ii| method_of(ii))
                        .find(|m| m.decl_span.as_ref() == Some(prefer))
                })
                .or_else(|| tier.iter().rev().find_map(|ii| method_of(ii)))
        };
        pick(
            inherent_impls
                .iter()
                .filter(|ii| ii.target_type_args.as_deref() == Some(receiver.names.as_slice()))
                .collect(),
        )
        .or_else(|| {
            pick(
                inherent_impls
                    .iter()
                    .filter(|ii| {
                        ii.target_type_args.is_none() && row_guards_hold(&ii.row_guards, receiver)
                    })
                    .collect(),
            )
        })
    }

    #[must_use]
    pub fn get_regular_method(
        &self,
        type_id: SymbolId,
        method_name: &str,
        receiver: &ReceiverTypeArgs,
    ) -> Option<RuntimeMethod> {
        self.get_inherent_method(type_id, method_name, receiver)
            .or_else(|| {
                self.types
                    .get(&type_id)?
                    .aspect_impls
                    .iter()
                    .rev()
                    .find_map(|aspect_impl| {
                        aspect_impl
                            .methods
                            .get(method_name)
                            .cloned()
                            .filter(|method| method.receiver.is_some())
                    })
            })
    }

    #[must_use]
    pub fn get_method_for_value(
        &self,
        value: &Value,
        method_name: &str,
        receiver: &ReceiverTypeArgs,
    ) -> Option<RuntimeMethod> {
        self.resolve_value_type_id(value)
            .and_then(|type_id| self.get_regular_method(type_id, method_name, receiver))
            .or_else(|| {
                runtime_type_pattern(value).and_then(|pattern| {
                    self.pattern_methods
                        .get(&pattern)?
                        .get(method_name)
                        .cloned()
                        .filter(|method| method.receiver.is_some())
                })
            })
            .or_else(|| {
                matches!(value, Value::Record { .. })
                    .then(|| self.get_record_aspect_method(None, method_name, receiver))
                    .flatten()
            })
    }

    /// Resolve a receiver `Value` to its type's `SymbolId` for method dispatch:
    /// the value's carried `type_id` when present (cross-module correct), else the
    /// name→id index (host-built values, primitives). `None` for values with no
    /// type entry (Array/Tuple/etc., which dispatch via `pattern_methods`).
    fn resolve_value_type_id(&self, value: &Value) -> Option<SymbolId> {
        match value {
            Value::Struct { type_id, name, .. } | Value::Enum { type_id, name, .. } => {
                type_id.or_else(|| self.type_id_for_name(name))
            }
            Value::Record {
                type_id: Some(type_id),
                ..
            } => Some(*type_id),
            // A `dyn Aspect` fat pointer dispatches as its *wrapped* concrete type,
            // not as some synthetic "DynAspect" type — `type_id` was resolved once,
            // at coercion time, from the concrete value it wraps (RFC-0008 §2/§6).
            Value::DynAspect { type_id, .. } => *type_id,
            _ => runtime_type_name(value).and_then(|name| self.type_id_for_name(name)),
        }
    }

    #[must_use]
    pub fn get_from_method(&self, target: &str, source: &str) -> Option<RuntimeMethod> {
        let target_id = self.type_id_for_name(target)?;
        self.get_from_method_by_id(target_id, source)
    }

    /// Like [`get_from_method`](Self::get_from_method), but takes the target's
    /// own already-resolved `SymbolId` directly instead of re-deriving it from
    /// a bare name (metel-core#1054) -- two modules can each declare a
    /// same-named type with its own `From` impl, and `type_id_for_name`'s flat,
    /// whole-program name index has no module context to disambiguate them.
    #[must_use]
    pub fn get_from_method_by_id(
        &self,
        target_id: SymbolId,
        source: &str,
    ) -> Option<RuntimeMethod> {
        self.types
            .get(&target_id)?
            .aspect_impls
            .iter()
            .rev()
            .find_map(|aspect_impl| {
                (aspect_impl.aspect_name == "From"
                    && aspect_impl.type_args.len() == 1
                    && aspect_impl.type_args[0] == source)
                    .then(|| aspect_impl.methods.get("from").cloned())
                    .flatten()
            })
            .or_else(|| {
                self.types
                    .get(&target_id)?
                    .associated_values
                    .get("from")
                    .cloned()
                    .or_else(|| self.inherent_method_without_receiver(target_id, "from"))
            })
    }

    fn inherent_method_without_receiver(
        &self,
        type_id: SymbolId,
        method_name: &str,
    ) -> Option<RuntimeMethod> {
        // No receiver value to derive an instantiation's type arguments from,
        // so only a blanket impl (`target_type_args: None`) can answer here.
        self.types
            .get(&type_id)?
            .inherent_impls
            .iter()
            .find(|ii| ii.target_type_args.is_none())?
            .methods
            .get(method_name)
            .cloned()
            .filter(|method| method.receiver.is_none())
    }

    #[must_use]
    pub fn resolve_module_export(&self, module_path: &[String], local_name: &str) -> Option<Value> {
        self.get_module_value(module_path, local_name).or_else(|| {
            let mut segments = local_name.split("::");
            let type_name = segments.next()?;
            let member_name = segments.next()?;
            if segments.next().is_some() {
                return None;
            }
            self.get_type_value(type_name, member_name)
        })
    }

    #[must_use]
    pub fn resolve_path_value(&self, segments: &[String]) -> Option<Value> {
        if segments.len() >= 3 {
            let module_path = segments[..2].to_vec();
            let local_name = segments[2..].join("::");
            if let Some(value) = self.resolve_module_export(&module_path, &local_name) {
                return Some(value);
            }
        }

        if segments.len() == 2 {
            return self.get_type_value(&segments[0], &segments[1]);
        }

        None
    }
}

#[derive(Debug, Clone)]
pub struct ClosureValue {
    pub name: Option<String>,
    pub captures: Vec<CaptureSpec>,
    /// Structural [`LocalId`] of each capture's *enclosing* binding, positionally
    /// aligned with `captures` (metel-core#1052b). A closure body's reference to
    /// a captured variable resolves to that enclosing id, so the capture cell is
    /// installed in the id-indexed frame under this key. `None` where identity
    /// allocation had nothing to stamp.
    pub capture_ids: Vec<Option<LocalId>>,
    /// Capture entry state retained for reconstruction of the generic body.
    pub capture_types: Vec<crate::data::typed_ast::CaptureType>,
    pub params: Vec<Param>,
    /// Structural [`LocalId`] of each parameter binding, positionally aligned
    /// with `params` (metel-core#1052b). `None` where identity allocation had
    /// nothing to stamp (e.g. a body built by construction-at-call-time). The
    /// call path binds each argument into the id-indexed frame by this id.
    pub param_ids: Vec<Option<LocalId>>,
    pub body: ClosureBody,
    pub captured: Environment,
    pub call_mutation: crate::data::types::CallMutation,
    pub in_call: Cell<bool>,
    /// Present only when `body` is `ClosureBody::Untyped` (generic function). Provides
    /// the type context for construction-at-call-time so the untyped path is not needed.
    pub type_ctx: Option<std::rc::Rc<TypeCtx>>,
    /// The exact declaration scheme for a generic method. Runtime dispatch has already
    /// selected the implementation, so construction must not try to rediscover it by
    /// receiver name (which does not exist for primitive targets).
    pub generic_method_scheme: Option<TypeScheme>,
    /// The declaration this generic closure's scheme is filed under in the defining module's
    /// `TypeCtx::scheme_ids`: how its body is reconstructed per call. `None` for a method, whose
    /// scheme the registry holds.
    pub scheme_id: Option<BindingId>,
    /// The concrete function type of this closure, if known. Used by `value_to_type` to
    /// recover the closure's parameter/return types when it is passed as a generic argument.
    pub fun_type: Option<crate::data::types::Type>,
    /// For a value without a `fun_type`, such as a named function: the signature of the expression
    /// that last read it. Only run-time typing uses it; how the value is copied does not depend on it.
    pub read_signature: Option<crate::data::types::Type>,
}

/// Deep-clone a value so that arrays get independent copies.
/// Tuples, structs, and enums are recursed into so that nested arrays are also copied.
/// All other value kinds contain no shared mutable state and can be cloned shallowly.
fn deep_clone_value(v: Value) -> Value {
    match v {
        Value::Callable(RuntimeCallable::Closure(closure))
            if matches!(
                closure.fun_type,
                Some(crate::data::types::Type::Fun(
                    _,
                    _,
                    _,
                    crate::data::types::UseMultiplicity::Copy,
                    _
                ))
            ) =>
        {
            Value::Callable(RuntimeCallable::Closure(Rc::new(ClosureValue {
                name: closure.name.clone(),
                captures: closure.captures.clone(),
                capture_ids: closure.capture_ids.clone(),
                capture_types: closure.capture_types.clone(),
                params: closure.params.clone(),
                param_ids: closure.param_ids.clone(),
                body: closure.body.clone(),
                // A Copy closure is copied as a value, not Rc-aliased. Its owned
                // environment cells therefore begin as equal but independent state.
                captured: closure
                    .captured
                    .capture_closure_copy(&closure.captures, &closure.capture_ids),
                call_mutation: closure.call_mutation,
                in_call: Cell::new(false),
                type_ctx: closure.type_ctx.clone(),
                generic_method_scheme: closure.generic_method_scheme.clone(),
                scheme_id: None,
                fun_type: closure.fun_type.clone(),
                read_signature: closure.read_signature.clone(),
            })))
        }
        Value::Array(rc) => {
            let cloned: Vec<Value> = rc.borrow().iter().cloned().map(deep_clone_value).collect();
            Value::Array(Rc::new(RefCell::new(cloned)))
        }
        // An owned aspect object is copied with its hidden value, so a `copy var fun` that holds a
        // user callable gets independent state (RFC-0232 rule 9). A borrowed one sits behind a
        // reference and is not reached here: it keeps referring to its owner's value.
        Value::DynAspect {
            data,
            methods,
            type_id,
            aspect_id,
            aspect_name,
            type_args,
        } => Value::DynAspect {
            data: Rc::new(RefCell::new(deep_clone_value(data.borrow().clone()))),
            methods,
            type_id,
            aspect_id,
            aspect_name,
            type_args,
        },
        Value::Record { fields, type_id } => Value::Record {
            fields: fields
                .into_iter()
                .map(|(k, v)| (k, deep_clone_value(v)))
                .collect(),
            type_id,
        },
        Value::Struct {
            name,
            type_id,
            fields,
        } => Value::Struct {
            name,
            type_id,
            fields: fields
                .into_iter()
                .map(|(k, v)| (k, deep_clone_value(v)))
                .collect(),
        },
        Value::Enum {
            name,
            type_id,
            variant,
            variant_id,
            fields,
        } => Value::Enum {
            name,
            type_id,
            variant,
            variant_id,
            fields: fields
                .into_iter()
                .map(|(k, v)| (k, deep_clone_value(v)))
                .collect(),
        },
        other => other,
    }
}

/// Walk a `PathSegment` path into `root`, returning a clone of the leaf value.
fn read_path(root: &Value, path: &[PathSegment], span: &Span) -> Result<Value, MetelError> {
    let mut cur = root.clone();
    for seg in path {
        cur = deref_value(&cur, span)?.unwrap_or(cur);
        cur = match (seg, cur) {
            (
                PathSegment::Field(f),
                Value::Record { fields, .. }
                | Value::Struct { fields, .. }
                | Value::Enum { fields, .. },
            ) => fields.get(f.as_str()).cloned().ok_or_else(|| {
                MetelError::internal_with_code(
                    InternalErrorCode::I0005,
                    format!("fat pointer: no field `{f}`"),
                )
            })?,
            (PathSegment::ArrayIndex(i), Value::Array(rc)) => {
                rc.borrow().get(*i).cloned().ok_or_else(|| {
                    MetelError::panic(
                        RuntimeErrorCode::R0004,
                        format!("fat pointer: array index {i} out of bounds"),
                        span,
                    )
                })?
            }
            _ => {
                return Err(MetelError::internal(
                    "fat pointer path: segment type mismatch",
                ));
            }
        };
    }
    Ok(cur)
}

/// Walk a `PathSegment` path into `root` and write `new_val` at the leaf.
fn write_path(
    root: &mut Value,
    path: &[PathSegment],
    new_val: Value,
    span: &Span,
) -> Result<(), MetelError> {
    if path.is_empty() {
        *root = new_val;
        return Ok(());
    }
    match root {
        Value::Reference(_) | Value::FieldReference { .. } => {
            return Err(MetelError::internal_with_code(
                InternalErrorCode::I0003,
                "cannot write through a shared reference",
            ));
        }
        Value::MutReference(rc) => {
            let mut referent = rc.borrow_mut();
            return write_path(&mut referent, path, new_val, span);
        }
        Value::MutFieldReference {
            root,
            path: ref_path,
        } => {
            let mut full_path = ref_path.clone();
            full_path.extend_from_slice(path);
            let mut referent = root.borrow_mut();
            return write_path(&mut referent, &full_path, new_val, span);
        }
        _ => {}
    }
    match (&path[0], root) {
        (
            PathSegment::Field(f),
            Value::Record { fields, .. }
            | Value::Struct { fields, .. }
            | Value::Enum { fields, .. },
        ) => {
            let child = fields.get_mut(f.as_str()).ok_or_else(|| {
                MetelError::internal_with_code(
                    InternalErrorCode::I0005,
                    format!("fat pointer: no field `{f}`"),
                )
            })?;
            write_path(child, &path[1..], new_val, span)
        }
        (PathSegment::ArrayIndex(i), Value::Array(rc)) => {
            let mut borrow = rc.borrow_mut();
            let child = borrow.get_mut(*i).ok_or_else(|| {
                MetelError::panic(
                    RuntimeErrorCode::R0004,
                    format!("fat pointer: array index {i} out of bounds"),
                    span,
                )
            })?;
            write_path(child, &path[1..], new_val, span)
        }
        _ => Err(MetelError::internal(
            "fat pointer path: segment type mismatch during write",
        )),
    }
}

/// Like `Reference`/`MutReference` deref but also handles `MutFieldReference` with a
/// proper span. Peels every layer of a reference chain (RFC-0067a §3's auto-deref
/// chain guarantee — `&&T` derefs through both levels) down to the first non-reference
/// value: both call sites (field access, method-dispatch value lookup) want the fully
/// dereferenced value, never an intermediate reference-to-a-reference.
fn deref_value(value: &Value, span: &Span) -> Result<Option<Value>, MetelError> {
    let mut current = match value {
        Value::Reference(rc) | Value::MutReference(rc) => rc.borrow().clone(),
        Value::FieldReference { root, path } | Value::MutFieldReference { root, path } => {
            read_path(&root.borrow(), path, span)?
        }
        // A `dyn Aspect` fat pointer "is" the concrete value it erases, the same
        // way a `Reference` "is" its referent (RFC-0008 §1) -- every caller of
        // `deref_value` wants the concrete value to inspect/dispatch on, never
        // the wrapper itself. `display.rs`/`type_of.rs` handle `Value::DynAspect`
        // separately, without going through `deref_value`, because they need to
        // choose deliberately whether to preserve the erasure (`type_of.rs`) or
        // see through it (`display.rs`) -- this function's callers all want the
        // latter.
        Value::DynAspect { data, .. } => data.borrow().clone(),
        _ => return Ok(None),
    };
    loop {
        current = match &current {
            Value::Reference(rc) | Value::MutReference(rc) => rc.borrow().clone(),
            Value::FieldReference { root, path } | Value::MutFieldReference { root, path } => {
                read_path(&root.borrow(), path, span)?
            }
            Value::DynAspect { data, .. } => data.borrow().clone(),
            _ => break,
        };
    }
    Ok(Some(current))
}

fn pack_erased_value(
    value: Value,
    source_type: &crate::data::types::Type,
    ty: &crate::data::types::Type,
    aspect_id: SymbolId,
    methods: &[crate::data::typed_ast::ErasedMethod],
    span: &Span,
    runtime: &RuntimeRegistry,
) -> Result<Value, MetelError> {
    use crate::data::types::Type;
    let concrete = deref_value(&value, span)?.unwrap_or_else(|| value.clone());
    let type_id = runtime.resolve_value_type_id(&concrete);
    let borrowed = matches!(ty, Type::Reference(_) | Type::MutReference(_));
    let concrete_type = if borrowed {
        peel_static_type_references(source_type)
    } else {
        source_type
    };
    // RFC-0232 rule 1: a slot of a written function type holds the object of its callable aspect.
    let function_object = crate::pipeline::type_checking::type_engine::function_object(
        peel_static_type_references(ty),
    );
    let Type::Dyn {
        aspect, type_args, ..
    } = function_object
        .as_ref()
        .unwrap_or_else(|| peel_static_type_references(ty))
    else {
        unreachable!("DynCoerce targets an aspect object")
    };
    let receiver = receiver_type_arguments(concrete_type, None);
    let mut entries = HashMap::new();
    for method in methods {
        let owner = method.aspect_id;
        let name = &method.name;
        let entry = if let Some(site) = &method.impl_site {
            runtime
                .erased_impl_methods
                .get(site)
                .and_then(|methods| methods.get(name))
                .cloned()
        } else {
            type_id
                .and_then(|id| runtime.get_aspect_method_by_id(id, owner, name, &receiver))
                .or_else(|| {
                    if matches!(concrete_type, Type::Record(_) | Type::Residual { .. }) {
                        runtime.get_record_aspect_method(Some(owner), name, &receiver)
                    } else {
                        runtime_type_pattern(&concrete).and_then(|pattern| {
                            runtime.get_pattern_aspect_method_by_id(&pattern, owner, name)
                        })
                    }
                })
        }
        .ok_or_else(|| {
            MetelError::internal_with_code(
                InternalErrorCode::I0006,
                format!(
                    "missing implementation of `{aspect}::{name}` while erasing `{concrete_type}`"
                ),
            )
        })?;
        entries.insert((owner, name.clone()), entry);
    }
    let data = match value {
        Value::Reference(cell) | Value::MutReference(cell) if borrowed => cell,
        other => Rc::new(RefCell::new(other)),
    };
    let package = Value::DynAspect {
        data,
        methods: Rc::new(entries),
        type_id,
        aspect_id,
        aspect_name: aspect.clone(),
        type_args: type_args.clone(),
    };
    let value = match ty {
        Type::Reference(_) => Value::Reference(Rc::new(RefCell::new(package))),
        Type::MutReference(_) => Value::MutReference(Rc::new(RefCell::new(package))),
        _ => package,
    };
    Ok(value)
}

fn erased_receiver(value: &Value, span: &Span) -> Result<Option<Value>, MetelError> {
    let mut value = value.clone();
    loop {
        value = match value {
            Value::DynAspect { .. } => return Ok(Some(value)),
            Value::Reference(cell) | Value::MutReference(cell) => cell.borrow().clone(),
            Value::FieldReference { root, path } | Value::MutFieldReference { root, path } => {
                read_path(&root.borrow(), &path, span)?
            }
            _ => return Ok(None),
        };
    }
}

fn receiver_type_arguments(
    ty: &crate::data::types::Type,
    prefer: Option<&Span>,
) -> ReceiverTypeArgs {
    use crate::data::types::Type;
    let (names, tys) = match peel_static_type_references(ty) {
        Type::Named(_, args, ..) => (args.iter().map(ToString::to_string).collect(), args.clone()),
        record @ (Type::Record(_) | Type::Residual { .. }) => (vec![], vec![record.clone()]),
        _ => (vec![], vec![]),
    };
    ReceiverTypeArgs {
        names,
        tys,
        prefer: prefer.cloned(),
    }
}

fn receiver_payload_cell(mut cell: Rc<RefCell<Value>>) -> Rc<RefCell<Value>> {
    loop {
        let next = match &*cell.borrow() {
            Value::Reference(inner) | Value::MutReference(inner) => Some(Rc::clone(inner)),
            Value::DynAspect { data, .. } => Some(Rc::clone(data)),
            _ => None,
        };
        match next {
            Some(next) => cell = next,
            None => return cell,
        }
    }
}

fn receiver_cell_from_value(value: &Value) -> Option<Rc<RefCell<Value>>> {
    match value {
        Value::Reference(cell) | Value::MutReference(cell) => {
            Some(receiver_payload_cell(Rc::clone(cell)))
        }
        Value::DynAspect { data, .. } => Some(Rc::clone(data)),
        _ => None,
    }
}

fn runtime_type_name(value: &Value) -> Option<&str> {
    match value {
        Value::Struct { name, .. } | Value::Enum { name, .. } => Some(name.as_str()),
        Value::I64(_) => Some("i64"),
        Value::I8(_) => Some("i8"),
        Value::I16(_) => Some("i16"),
        Value::I32(_) => Some("i32"),
        Value::U8(_) => Some("u8"),
        Value::U16(_) => Some("u16"),
        Value::U32(_) => Some("u32"),
        Value::U64(_) => Some("u64"),
        Value::F64(_) => Some("f64"),
        Value::F32(_) => Some("f32"),
        Value::Char(_) => Some("Char"),
        Value::Boolean(_) => Some("boolean"),
        Value::Str(_) => Some("String"),
        _ => None,
    }
}

fn runtime_type_pattern(value: &Value) -> Option<RuntimeTypePattern> {
    match value {
        Value::Str(_) => Some(RuntimeTypePattern::Str),
        Value::Array(_) => Some(RuntimeTypePattern::Array),
        Value::I64(_) => Some(RuntimeTypePattern::Primitive("i64".to_string())),
        Value::I8(_) => Some(RuntimeTypePattern::Primitive("i8".to_string())),
        Value::I16(_) => Some(RuntimeTypePattern::Primitive("i16".to_string())),
        Value::I32(_) => Some(RuntimeTypePattern::Primitive("i32".to_string())),
        Value::U8(_) => Some(RuntimeTypePattern::Primitive("u8".to_string())),
        Value::U16(_) => Some(RuntimeTypePattern::Primitive("u16".to_string())),
        Value::U32(_) => Some(RuntimeTypePattern::Primitive("u32".to_string())),
        Value::U64(_) => Some(RuntimeTypePattern::Primitive("u64".to_string())),
        Value::F64(_) => Some(RuntimeTypePattern::Primitive("f64".to_string())),
        Value::F32(_) => Some(RuntimeTypePattern::Primitive("f32".to_string())),
        Value::Char(_) => Some(RuntimeTypePattern::Primitive("Char".to_string())),
        Value::Boolean(_) => Some(RuntimeTypePattern::Primitive("boolean".to_string())),
        _ => None,
    }
}

fn runtime_type_key(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named(name, args, _) if args.is_empty() => name.clone(),
        TypeExpr::Named(name, args, _) => format!(
            "{name}<{}>",
            args.iter()
                .map(runtime_type_key)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        TypeExpr::Record(fields) if fields.is_empty() => "()".to_string(),
        // Must read as `Type`'s Display does (`.{ .x: i64 }`): `row_guards_hold` compares the two.
        TypeExpr::Record(fields) => format!(
            ".{{ {} }}",
            fields
                .iter()
                .map(|(name, ty)| format!(".{name}: {}", runtime_type_key(ty)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        TypeExpr::Array(inner) => format!("{}[]", runtime_type_key(inner)),
        TypeExpr::SizedArray(inner, size) => format!("[{}; {}]", runtime_type_key(inner), size),
        TypeExpr::Reference(inner) => format!("&{}", runtime_type_key(inner)),
        TypeExpr::MutReference(inner) => format!("&var {}", runtime_type_key(inner)),
        TypeExpr::Fun {
            params,
            return_type: ret,
            call_multiplicity,
            call_mutation,
            use_multiplicity,
        } => {
            let params = params
                .iter()
                .map(runtime_type_key)
                .collect::<Vec<_>>()
                .join(", ");
            let mut prefix = String::new();
            if *use_multiplicity == crate::data::types::UseMultiplicity::Copy {
                prefix.push_str("copy ");
            }
            if *call_multiplicity == crate::data::types::CallMultiplicity::Once {
                prefix.push_str("once ");
            }
            if *call_mutation == crate::data::types::CallMutation::Mutating {
                prefix.push_str("var ");
            }
            match ret {
                Some(ret) => format!("{prefix}({params}) -> {}", runtime_type_key(ret)),
                None => format!("{prefix}({params})"),
            }
        }
        TypeExpr::ImplAspect { bound, .. } => format!("impl {}", runtime_type_key(bound)),
        TypeExpr::Projection {
            base, assoc_name, ..
        } => {
            format!("{}::{assoc_name}", runtime_type_key(base))
        }
        TypeExpr::RecordProjection { path, fields, .. } => {
            format!("{} .{{ {} }}", path.join("::"), fields.join(", "))
        }
        TypeExpr::DynAspect { bound, .. } => format!("dyn {}", runtime_type_key(bound)),
        // RFC-0180: a literal row argument keys as the `..` plus the record it spells.
        TypeExpr::RowArgLiteral(inner) => format!("..{}", runtime_type_key(inner)),
        // RFC-0121 item 6: an instance method may carry a record-tail
        // parameter (`{ x: f64, ..R }`); this function keys a *method's*
        // runtime dispatch signature, so spell the tail back out.
        TypeExpr::OpenRecord(fields, tail) => {
            let mut parts: Vec<String> = fields
                .iter()
                .map(|(name, ty)| format!("{name}: {}", runtime_type_key(ty)))
                .collect();
            parts.push(format!("..{}", tail.var.as_deref().unwrap_or("")));
            format!("{{ {} }}", parts.join(", "))
        }
        // RFC-0121 installment 2: same restriction as `OpenRecord` above.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!("parse_fun_decl rejects OpenRecordProjection on a method's parameter")
        }
        // RFC-0121 item 2 (metel-core#1310): `Session<..R>` is legal in any
        // type-argument position now that a row-kinded parameter takes a real
        // record argument -- including a method's own parameter or return type
        // and an `extend` target. Spell the splice back out for the dispatch key.
        TypeExpr::RowArg(tail) => format!("..{}", tail.var.as_deref().unwrap_or("")),
    }
}

fn runtime_type_ref(ty: &TypeExpr) -> RuntimeTypeRef {
    RuntimeTypeRef::Named(runtime_type_key(ty))
}

fn runtime_signature(
    params: impl IntoIterator<Item = TypeExpr>,
    ret: Option<TypeExpr>,
) -> RuntimeSignature {
    RuntimeSignature {
        params: params.into_iter().map(|ty| runtime_type_ref(&ty)).collect(),
        ret: ret.map(|ty| runtime_type_ref(&ty)),
    }
}

fn generic_method_scheme(
    method: &crate::data::typed_ast::TypedFunDecl,
    env: &Environment,
) -> Option<TypeScheme> {
    matches!(method.body, FunBody::Generic(_))
        .then(|| {
            env.type_ctx
                .as_ref()?
                .registry
                .generic_method_scheme_for_decl(&method.span)
                .cloned()
        })
        .flatten()
}

/// The callable for a method of an impl on a structural target: a native binds to its
/// host implementation, a typed body runs as written, and a deferred (`Generic`) body is
/// checked per call against the concrete receiver, so it carries the type context.
fn structural_method_callable(
    method: &crate::data::typed_ast::TypedFunDecl,
    env: &Environment,
) -> RuntimeCallable {
    let (body, type_ctx) = match &method.body {
        FunBody::Native(key) => return crate::evaluator::builtins::native_host_impl(*key),
        FunBody::Typed(b) => (ClosureBody::Typed(b.clone()), None),
        FunBody::Generic(b) => (ClosureBody::Untyped(b.clone()), env.type_ctx.clone()),
    };
    RuntimeCallable::Closure(Rc::new(ClosureValue {
        name: Some(method.name.clone()),
        captures: vec![],
        capture_ids: vec![],
        capture_types: vec![],
        params: method.params.clone(),
        param_ids: method.param_ids.clone(),
        body,
        captured: env.clone(),
        call_mutation: crate::data::types::CallMutation::Reading,
        in_call: Cell::new(false),
        type_ctx,
        generic_method_scheme: generic_method_scheme(method, env),
        scheme_id: None,
        fun_type: None,
        read_signature: None,
    }))
}

fn runtime_method_from_decl(
    label: String,
    method: &crate::data::typed_ast::TypedFunDecl,
    body: RuntimeCallable,
) -> RuntimeMethod {
    let receiver = method
        .params
        .first()
        .and_then(|param| param.receiver.clone());
    let params = method
        .params
        .iter()
        .filter_map(|param| {
            if param.receiver.is_some() {
                None
            } else {
                Some(param.type_ann.clone().unwrap_or_else(|| {
                    TypeExpr::Named("_".to_string(), vec![], param.span.clone().into())
                }))
            }
        })
        .collect::<Vec<_>>();
    let signature = runtime_signature(params, method.return_type.clone());

    RuntimeMethod {
        label,
        receiver,
        signature,
        body,
        decl_span: Some(method.span.clone()),
    }
}

fn std_core_lookup(name: &str, runtime: &RuntimeRegistry) -> Option<Value> {
    runtime.get_module_value(&["std".to_string(), "core".to_string()], name)
}

/// Resolve a bare identifier's storage cell for `&` / `&var` reference-taking
/// on it: the id-indexed frame for a local, the live global slot for a
/// global (metel-core#1052b). `None` without identity (metel-core#1054
/// deleted the name-map fallback that used to catch that case).
fn ident_rc(
    binding: Option<crate::identity::BindingId>,
    env: &Environment,
    runtime: &RuntimeRegistry,
) -> Option<Rc<RefCell<Value>>> {
    match binding {
        Some(crate::identity::BindingId::Local(id)) => env.get_local_rc(id),
        Some(crate::identity::BindingId::Global(sym)) => runtime.global_slot(sym).cloned(),
        None => None,
    }
}

// For a FieldAccess receiver like `a.b.c`, returns:
//   (struct_cell, ["a","b","c"], leaf_cell)
// where struct_cell is the Rc for the root variable (pointer-followed if needed),
// the path encodes every field segment, and leaf_cell is a fresh Rc wrapping a clone
// of the leaf value.  After a &mut self call the caller writes leaf_cell's value back.
fn lvalue_field_cell(
    receiver: &crate::data::typed_ast::TypedExpr,
    env: &Environment,
    runtime: &RuntimeRegistry,
) -> Option<FieldWriteback> {
    use crate::data::typed_ast::TypedExpr;
    // metel-core#1113/#1054: the root's own `BindingId` is what `ident_rc`
    // below resolves the writeback target from -- purely by identity, no
    // name-map fallback left (this one had been missed: reads through a
    // nested `&var self` receiver worked via `eval_to_value`, but the
    // *writeback* cell was still found purely by name, until #1113).
    // `Result<Option<BindingId>, ()>`, not `Option<Option<BindingId>>`
    // (clippy::option_option): the outer state is "is this an lvalue path at
    // all", the inner is "does its root carry identity" -- two different
    // questions, not one Option's worth.
    fn walk_path(
        expr: &TypedExpr,
        path: &mut Vec<String>,
    ) -> Result<Option<crate::identity::BindingId>, ()> {
        match expr {
            TypedExpr::Ident(_, binding, _, _) => Ok(*binding),
            TypedExpr::FieldAccess { object, field, .. } => {
                let root = walk_path(object, path)?;
                path.push(field.clone());
                Ok(root)
            }
            _ => Err(()),
        }
    }
    let mut path = Vec::new();
    let root_binding = walk_path(receiver, &mut path).ok()?;

    let root_cell = ident_rc(root_binding, env, runtime)?;
    let struct_cell = {
        let inner = match &*root_cell.borrow() {
            Value::Reference(c) | Value::MutReference(c) => Some(Rc::clone(c)),
            _ => None,
        };
        inner.unwrap_or(root_cell)
    };
    let leaf_val = {
        let borrowed = struct_cell.borrow();
        let mut cur: &Value = &borrowed;
        for seg in &path {
            match cur {
                Value::Struct { fields, .. } | Value::Enum { fields, .. } => {
                    cur = fields.get(seg.as_str())?;
                }
                _ => return None,
            }
        }
        cur.clone()
    };
    let leaf_cell = Rc::new(RefCell::new(leaf_val));
    Some((struct_cell, path, leaf_cell))
}

use crate::data::typed_ast::is_lvalue_path as is_lvalue_path_typed;

/// A lvalue path's root binding (name + identity, metel-core#1052b) and its
/// segment list (root-to-leaf order).
type MutPathRoot = (String, Option<crate::identity::BindingId>, Vec<PathSegment>);

/// Recursively walk a typed lvalue path, collecting `PathSegment`s.
fn build_mut_path(
    expr: &TypedExpr,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
    span: &Span,
) -> Result<ControlFlow<Signal, MutPathRoot>, MetelError> {
    match expr {
        TypedExpr::Ident(name, binding, _, _) => {
            Ok(ControlFlow::Continue((name.clone(), *binding, vec![])))
        }
        TypedExpr::FieldAccess { object, field, .. } => {
            let (root, binding, mut path) = match build_mut_path(object, env, runtime, span)? {
                ControlFlow::Continue(path) => path,
                ControlFlow::Break(signal) => return Ok(ControlFlow::Break(signal)),
            };
            path.push(PathSegment::Field(field.clone()));
            Ok(ControlFlow::Continue((root, binding, path)))
        }
        TypedExpr::Index { object, index, .. } => {
            let (root, binding, mut path) = match build_mut_path(object, env, runtime, span)? {
                ControlFlow::Continue(path) => path,
                ControlFlow::Break(signal) => return Ok(ControlFlow::Break(signal)),
            };
            let idx_val = match eval_to_value(index, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(ControlFlow::Break(signal)),
            };
            let i = match idx_val {
                Value::I64(n) if n >= 0 => n as usize,
                Value::U64(n) => n as usize,
                _ => {
                    return Err(MetelError::panic(
                        RuntimeErrorCode::R0004,
                        "&var: array index must be a non-negative integer",
                        span,
                    ));
                }
            };
            path.push(PathSegment::ArrayIndex(i));
            Ok(ControlFlow::Continue((root, binding, path)))
        }
        TypedExpr::UnaryOp(crate::data::ast::UnaryOp::Deref, object, _, _) => {
            build_mut_path(object, env, runtime, span)
        }
        _ => Err(MetelError::internal("build_mut_path: not a lvalue path")),
    }
}

// ── Control flow signals ──────────────────────────────────────────────────────

/// Returned by evaluation functions to handle non-local control flow.
/// Regular expression evaluation returns `Signal::Value`.
#[derive(Debug)]
pub enum Signal {
    Value(Value),
    Return(Value),
    Break(Value), // carries value for `loop { break expr; }`
    Continue,
}

impl Signal {
    /// Extract the inner `Value`, consuming the signal.
    ///
    /// # Panics
    /// Panics for non-`Value` signals (`Return`/`Break`/`Continue`) — callers that
    /// need the full signal must match directly instead.
    #[must_use]
    pub fn into_value(self) -> Value {
        match self {
            Signal::Value(v) => v,
            other => panic!("Signal::into_value called on non-Value signal: {other:?}"),
        }
    }

    pub fn into_value_or_signal(self) -> ControlFlow<Signal, Value> {
        match self {
            Signal::Value(v) => ControlFlow::Continue(v),
            other => ControlFlow::Break(other),
        }
    }
}

/// RFC-0273: builds the environment of a closure that has capture initializers. Each item takes effect in the order
/// written: a bare capture takes its value at its own position, and an initializer is evaluated in the enclosing
/// environment, once, before the closure exists.
fn capture_closure_in_order(
    env: &mut Environment,
    captures: &[CaptureSpec],
    capture_ids: &[Option<LocalId>],
    inits: &[Option<TypedExpr>],
    runtime: &RuntimeRegistry,
) -> Result<ControlFlow<Signal, Environment>, MetelError> {
    let mut closure_environment = Environment::new();
    closure_environment
        .pending_funs
        .clone_from(&env.pending_funs);
    closure_environment.type_ctx.clone_from(&env.type_ctx);
    for (i, capture) in captures.iter().enumerate() {
        let id = capture_ids.get(i).copied().flatten();
        match capture {
            CaptureSpec::Init { .. } => {
                let Some(Some(init)) = inits.get(i) else {
                    return Err(MetelError::internal("capture initializer was not retained"));
                };
                match eval_to_value(init, env, runtime)? {
                    ControlFlow::Continue(value) => closure_environment.define_binding(id, value),
                    ControlFlow::Break(signal) => return Ok(ControlFlow::Break(signal)),
                }
            }
            CaptureSpec::Owned { name, .. } | CaptureSpec::Clone { name, .. } => {
                let value = id.and_then(|id| env.get_local(id)).ok_or_else(|| {
                    MetelError::internal_with_code(
                        InternalErrorCode::I0003,
                        format!("undefined variable `{name}`"),
                    )
                })?;
                closure_environment.define_binding(id, value);
            }
            CaptureSpec::SharedRef { name, .. } | CaptureSpec::MutRef { name, .. } => {
                let cell = id.and_then(|id| env.get_local_rc(id)).ok_or_else(|| {
                    MetelError::internal_with_code(
                        InternalErrorCode::I0003,
                        format!("undefined variable `{name}`"),
                    )
                })?;
                closure_environment.define_binding_rc(id, cell);
            }
        }
    }
    closure_environment.install_local_funs_from(env);
    Ok(ControlFlow::Continue(closure_environment))
}

fn eval_to_value(
    expr: &TypedExpr,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<ControlFlow<Signal, Value>, MetelError> {
    Ok(eval_expr(expr, env, runtime)?.into_value_or_signal())
}

fn record_value_for_spread(value: Value, span: &Span) -> Result<Value, MetelError> {
    match value {
        record @ (Value::Record { .. } | Value::Struct { .. }) => Ok(record),
        Value::Reference(cell) | Value::MutReference(cell) => Ok(cell.borrow().clone()),
        Value::FieldReference { root, path } | Value::MutFieldReference { root, path } => {
            read_path(&root.borrow(), &path, span)
        }
        _ => Err(MetelError::internal("record spread was not a record")),
    }
}

// ── Environment ───────────────────────────────────────────────────────────────

/// Activation environment — an id-indexed binding frame.
/// Runtime storage stays cell-backed; closure capture chooses whether to
/// clone cells by value (`capture_clone`) or share them explicitly
/// (`define_binding_rc`, pointers, reference receivers).
///
/// Until metel-core#1054, this also carried a lexically-scoped name map
/// (`scopes: Vec<HashMap<String, Rc<RefCell<Value>>>>`) as a parallel,
/// name-keyed store — a legacy of the pre-#1052 evaluator, kept in step as a
/// fallback while identity carriage was still being extended to every
/// construction. #1054's disable-scopes diagnostic (stub every name-map read
/// to `None` and run the full fixture suite) found nothing left depending on
/// it, so it was deleted outright rather than kept as permanent dead-code
/// insurance.
#[derive(Debug, Clone)]
pub struct Environment {
    /// Activation-flat, id-indexed binding slots (metel-core#1052b). A
    /// `LocalId` hashes the binding's full lexical path, so shadowing and
    /// block nesting need no runtime nesting here — the map is flat and
    /// lives for a single call activation (each call clones a fresh
    /// environment from the closure's captured one). The sole binding store
    /// since #1054.
    frame: HashMap<LocalId, Rc<RefCell<Value>>>,
    /// Nested `fun`s `hoist_nested_funs` placeholdered but didn't build yet
    /// (metel-core#712). `eval_call_expr` builds one on demand if it's called before
    /// its declaration line runs. Keyed by the nested function's structural
    /// [`LocalId`] (metel-core#1052b).
    pending_funs: Vec<HashMap<LocalId, Rc<crate::data::typed_ast::TypedFunDecl>>>,
    /// The hoisted local `fun`s of the enclosing blocks, by the cell each lives in. A local function
    /// is an item, not a captured value (RFC-0195), so a closure with a capture list still sees
    /// them: its environment is otherwise only the listed captures.
    local_funs: HashMap<LocalId, Rc<RefCell<Value>>>,
    /// Type context for construction-at-call-time of generic closures. Set once per module
    /// in `run_passes`; shared via `Rc` so cloning the environment is cheap.
    pub type_ctx: Option<std::rc::Rc<TypeCtx>>,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new()
    }
}

impl Environment {
    #[must_use]
    pub fn new() -> Self {
        Self {
            frame: HashMap::new(),
            pending_funs: vec![HashMap::new()],
            local_funs: HashMap::new(),
            type_ctx: None,
        }
    }

    pub fn push_scope(&mut self) {
        self.pending_funs.push(HashMap::new());
    }

    pub fn pop_scope(&mut self) {
        self.pending_funs.pop();
    }

    /// Record that the nested `fun` with structural identity `id` has a
    /// placeholder but no closure yet (metel-core#712) — see the `pending_funs`
    /// field doc.
    ///
    /// # Panics
    /// Panics if called with no scope pushed — cannot happen through normal
    /// use, since `Environment::new` always starts with one scope and callers
    /// never pop past it.
    pub fn register_pending_fun(
        &mut self,
        id: LocalId,
        f: Rc<crate::data::typed_ast::TypedFunDecl>,
    ) {
        self.pending_funs.last_mut().unwrap().insert(id, f);
    }

    /// Remove and return a pending `fun` by its [`LocalId`] (innermost scope
    /// first), so it is built at most once.
    pub fn take_pending_fun(
        &mut self,
        id: LocalId,
    ) -> Option<Rc<crate::data::typed_ast::TypedFunDecl>> {
        for scope in self.pending_funs.iter_mut().rev() {
            if let Some(f) = scope.remove(&id) {
                return Some(f);
            }
        }
        None
    }

    /// Define a new binding by its structural [`LocalId`] in the id-indexed
    /// frame (metel-core#1052b). `id: None` means identity allocation had
    /// nothing to stamp for this binding site — the binding is then simply
    /// not stored, rather than falling back to a name-keyed slot the way the
    /// deleted `scopes` name map used to (#1054's disable-scopes diagnostic
    /// found no currently-reachable binding site without an id). Arrays are
    /// deep-cloned so each binding has an independent copy.
    // arch-implements: ["arch.evaluation.requirement-5"]
    pub fn define_binding(&mut self, id: Option<LocalId>, value: Value) {
        if let Some(id) = id {
            self.frame
                .insert(id, Rc::new(RefCell::new(deep_clone_value(value))));
        }
    }

    /// [`define_binding`](Self::define_binding) for an already-shared cell
    /// (e.g. a `&`/`&var` receiver binding, or a re-pointed capture) rather
    /// than a fresh value to wrap.
    pub fn define_binding_rc(&mut self, id: Option<LocalId>, cell: Rc<RefCell<Value>>) {
        if let Some(id) = id {
            self.frame.insert(id, cell);
        }
    }

    /// [`define_binding`](Self::define_binding), additionally returning the
    /// freshly created cell. For a caller that also needs to register the
    /// binding elsewhere by identity (e.g. a module-level `let`/`var`'s
    /// `SymbolId` slot in the runtime registry), this lets it hand the cell
    /// straight to that registration instead of reading the value back out
    /// of the frame right after defining it (metel-core#1052b-3f).
    #[must_use]
    pub fn define_binding_get_cell(
        &mut self,
        id: Option<LocalId>,
        value: Value,
    ) -> Rc<RefCell<Value>> {
        let cell = Rc::new(RefCell::new(deep_clone_value(value)));
        if let Some(id) = id {
            self.frame.insert(id, Rc::clone(&cell));
        }
        cell
    }

    /// Look up a binding by its structural [`LocalId`] in the id-indexed
    /// frame (metel-core#1052b). `None` means no id-keyed slot — the binding
    /// site had no identity to stamp (metel-core#1054 deleted the name-map
    /// fallback that used to catch that case).
    #[must_use]
    // arch-implements: ["arch.evaluation.requirement-1"]
    pub fn get_local(&self, id: LocalId) -> Option<Value> {
        self.frame.get(&id).map(|cell| cell.borrow().clone())
    }

    /// Assign to an existing local binding's frame cell in place, by its
    /// [`LocalId`] (metel-core#1052b). Mutating the cell in place (rather than
    /// replacing the map entry) is what keeps a capture that shares this cell
    /// seeing the write. Returns whether the id had a frame entry — the
    /// caller reports an error on `false` (metel-core#1054 deleted the
    /// name-map fallback that used to catch that case).
    #[must_use]
    pub fn set_local(&self, id: LocalId, value: Value) -> bool {
        match self.frame.get(&id) {
            Some(cell) => {
                *cell.borrow_mut() = deep_clone_value(value);
                true
            }
            None => false,
        }
    }

    /// The shared cell of a lexical local by its [`LocalId`], for `&`/`&var`
    /// reference-taking on an identifier that resolved to a local
    /// (metel-core#1052b).
    #[must_use]
    pub fn get_local_rc(&self, id: LocalId) -> Option<Rc<RefCell<Value>>> {
        self.frame.get(&id).map(Rc::clone)
    }

    #[must_use]
    pub fn capture_clone(&self) -> Self {
        Self {
            // A capture snapshot's frame starts empty (metel-core#1054): with
            // no name map left to fall back to, a body reference to a
            // captured binding resolves only through a frame slot
            // `capture_closure`/`capture_closure_copy` installed by id —
            // #1052b-2 threads `capture_ids` through for exactly that.
            frame: HashMap::new(),
            // AST reference data, immutable once produced — sharing the `Rc`s
            // across this snapshot is fine.
            pending_funs: self.pending_funs.clone(),
            local_funs: self.local_funs.clone(),
            type_ctx: self.type_ctx.clone(),
        }
    }

    /// Record that the binding `id` (already defined) holds a hoisted local `fun`.
    pub fn register_local_fun(&mut self, id: LocalId) {
        if let Some(cell) = self.get_local_rc(id) {
            self.local_funs.insert(id, cell);
        }
    }

    /// Make the local functions of the enclosing blocks visible in this environment.
    fn install_local_funs_from(&mut self, outer: &Self) {
        for (id, cell) in &outer.local_funs {
            self.frame.entry(*id).or_insert_with(|| Rc::clone(cell));
            self.local_funs.insert(*id, Rc::clone(cell));
        }
    }

    /// Copy a closure environment. By-value capture cells are independent in the
    /// copy; explicit `&` / `&var` captures retain the referent cell they borrowed.
    ///
    /// `capture_ids` is positionally aligned with `captures`; each capture's cell
    /// (the re-pointed one for a by-ref capture) is mirrored into the id-indexed
    /// frame under its enclosing [`LocalId`] so a body reference resolves there
    /// (metel-core#1052b).
    #[must_use]
    pub fn capture_closure_copy(
        &self,
        captures: &[CaptureSpec],
        capture_ids: &[Option<LocalId>],
    ) -> Self {
        let mut copied = self.capture_clone();
        for (i, capture) in captures.iter().enumerate() {
            // Every capture installs by id only (metel-core#1054: no name-map
            // fallback left) — `id` is this capture's own LocalId in `self`,
            // the same one `define_binding`/`define_binding_rc` filed the
            // enclosing binding under.
            let Some(id) = capture_ids.get(i).copied().flatten() else {
                continue;
            };
            match capture {
                CaptureSpec::SharedRef { .. } | CaptureSpec::MutRef { .. } => {
                    if let Some(cell) = self.get_local_rc(id) {
                        copied.frame.insert(id, cell);
                    }
                }
                // A value capture (metel-core#1096): re-derive the deep-cloned
                // cell straight from this capture's own LocalId in `self` --
                // a capture materialized for an implicit (no `[...]` list)
                // closure has no other source to read back.
                CaptureSpec::Owned { .. }
                | CaptureSpec::Init { .. }
                | CaptureSpec::Clone { .. } => {
                    if let Some(value) = self.get_local(id) {
                        copied
                            .frame
                            .insert(id, Rc::new(RefCell::new(deep_clone_value(value))));
                    }
                }
            }
        }
        copied.install_local_funs_from(self);
        copied
    }

    /// Captures the bindings named by a closure capture list.
    ///
    /// # Errors
    ///
    /// Returns a runtime error when a capture is not available in this environment.
    ///
    /// `capture_ids` is positionally aligned with `captures`; each capture is
    /// installed in the id-indexed frame under its enclosing [`LocalId`], so a
    /// closure-body reference resolves through the frame (metel-core#1052b).
    pub fn capture_closure(
        &self,
        captures: &[CaptureSpec],
        capture_ids: &[Option<LocalId>],
        _span: &Span,
    ) -> Result<Self, MetelError> {
        if captures.is_empty() {
            return Ok(self.capture_clone());
        }
        let mut closure_environment = Environment::new();
        closure_environment
            .pending_funs
            .clone_from(&self.pending_funs);
        closure_environment.type_ctx.clone_from(&self.type_ctx);
        for (i, capture) in captures.iter().enumerate() {
            // `id`, when known, is this capture's *own* LocalId in `self` — the
            // same id `define_binding`/`define_binding_rc` would have filed it
            // under when the enclosing binding was created (metel-core#1052b).
            // No name-map fallback remains (metel-core#1054): a `None` id, or
            // an id with no frame entry, is the undefined-variable error.
            let id = capture_ids.get(i).copied().flatten();
            match capture {
                CaptureSpec::Owned { name, .. }
                | CaptureSpec::Init { name, .. }
                | CaptureSpec::Clone { name, .. } => {
                    let value = id.and_then(|id| self.get_local(id)).ok_or_else(|| {
                        MetelError::internal_with_code(
                            InternalErrorCode::I0003,
                            format!("undefined variable `{name}`"),
                        )
                    })?;
                    closure_environment.define_binding(id, value);
                }
                CaptureSpec::SharedRef { name, .. } | CaptureSpec::MutRef { name, .. } => {
                    let cell = id.and_then(|id| self.get_local_rc(id)).ok_or_else(|| {
                        MetelError::internal_with_code(
                            InternalErrorCode::I0003,
                            format!("undefined variable `{name}`"),
                        )
                    })?;
                    closure_environment.define_binding_rc(id, cell);
                }
            }
        }
        closure_environment.install_local_funs_from(self);
        Ok(closure_environment)
    }
}

// ── Entry point ───────────────────────────────────────────────────────────────

/// # Errors
/// Returns an error if evaluating any module raises an unhandled runtime error.
pub fn evaluate_graph_with_options(
    elaborated: ElaboratedModuleGraph,
    options: EvaluationOptions,
    identity: &RuntimeIdentity,
) -> Result<EvaluationReport, MetelError> {
    let graph = elaborated.0;
    reset_runtime_state(options.collect_profile);
    let mut runtime = builtins::runtime_registry();

    // module_envs: path → fully initialised Environment.
    // Built incrementally; later modules can look up values from earlier ones.
    let mut module_envs: HashMap<Vec<String>, Environment> = HashMap::new();

    let root_path = graph
        .modules
        .last()
        .map(|m| m.module_path.clone())
        .unwrap_or_default();

    // RFC-0167 §2 / spec.functions.program-entry-point.legality-1: the root
    // module must declare exactly one function named `main`, non-generic,
    // callable with zero arguments, with a body the type checker can type.
    // Checked once here, before any module's declarations run — a purely
    // static, declarative fact answerable from the declaration table alone —
    // so a bad program is rejected before any evaluation side effect occurs,
    // not lazily once `main` was about to be invoked. `main`'s stable identity
    // (metel-core#1052b) comes back with it; `run_main` then resolves it by id
    // first, the same as every other top-level lookup.
    let root_decls = &graph
        .modules
        .iter()
        .find(|m| m.module_path == root_path)
        .ok_or_else(|| MetelError::internal("root module not found"))?
        .decls;
    let main_def_id = check_program_entry_point(root_decls)?;

    for module in graph.modules {
        let mut env = Environment::new();

        // An imported name's own reference sites already carry the exporting
        // module's `SymbolId` (explicit imports directly; glob imports via
        // metel-core#1052a-9) and resolve through the shared `runtime`'s
        // `SymbolId`-keyed registries — the same ones the exporting module's
        // own Pass 1b/Pass 2 populates before this (importing) module runs.
        // No per-module import map is needed for that to work (metel-core#1052b-3f;
        // verified by disabling the (now-deleted) cross-link block and running
        // the full fixture suite before removing it, both before and after
        // #1052a-9). `TypedModule` carried a name-keyed `imported_names` /
        // `import_aliases` pair for this purpose once; both were genuinely dead
        // by this point and removed outright (metel-core#1054).

        // Build type context for construction-at-call-time of generic function bodies.
        let type_ctx = std::rc::Rc::new(TypeCtx {
            scheme_ids: module.scheme_ids.clone(),
            registry: graph.type_registry.clone(),
            members: Rc::clone(&identity.members),
            binding_spans: Rc::clone(&identity.binding_spans),
            current_module: module.module_path.clone(),
        });

        // Run the standard 3-pass evaluation on this module's decls.
        run_passes(&module.decls, &mut env, &mut runtime, Some(type_ctx))?;

        module_envs.insert(module.module_path, env);
    }

    // Run main() from the root module's environment.
    let env = module_envs
        .get_mut(&root_path)
        .ok_or_else(|| MetelError::internal("root module not found"))?;
    let result = run_main(env, &runtime, main_def_id);
    let profile = finish_profile();
    result?;
    Ok(EvaluationReport { profile })
}

/// RFC-0167 §2 / spec.functions.program-entry-point.legality-1: the root
/// module must declare exactly one function named `main`, non-generic,
/// callable with zero arguments, with a body the type checker can type.
/// Returns `main`'s stable identity (metel-core#1052b) on success.
fn check_program_entry_point(root_decls: &[TypedDecl]) -> Result<SymbolId, MetelError> {
    fn decl_span(decl: &TypedDecl) -> Option<Span> {
        match decl {
            TypedDecl::Let(d) => Some(d.span.clone()),
            TypedDecl::LetPattern { span, .. } => Some(span.clone()),
            TypedDecl::Mut(d) => Some(d.span.clone()),
            TypedDecl::Fun(d) => Some(d.span.clone()),
            TypedDecl::Struct(d) => Some(d.span.clone()),
            TypedDecl::Enum(d) => Some(d.span.clone()),
            TypedDecl::Impl(d) => Some(d.span.clone()),
            TypedDecl::Aspect(d) => Some(d.span.clone()),
            TypedDecl::Stmt(_) => None,
        }
    }
    let fallback_span = root_decls.iter().find_map(decl_span).unwrap_or(Span {
        start: 0,
        end: 0,
        filename: "<program>".to_string(),
        line: 0,
        col: 0,
    });

    // metel-core#1112: `main` can also be a top-level `let`/`mut` (the
    // "`main` is not a function" case) — its identity lives on `def_id` the
    // same as `Fun`'s, just via a different `TypedDecl` arm.
    let found = root_decls.iter().find(|d| {
        matches!(d, TypedDecl::Fun(f) if f.name == "main")
            || matches!(d, TypedDecl::Let(l) if l.name == "main")
            || matches!(d, TypedDecl::Mut(m) if m.name == "main")
    });

    match found {
        Some(TypedDecl::Fun(f)) => {
            // `f.generics` is `main`'s source-level generic parameter list,
            // untouched by whether its body ends up eagerly typed or deferred
            // as `FunBody::Generic` — an unannotated, all-diverging `main` is
            // stored as a generic body too (a free return variable that `!`
            // satisfies without binding it during inference), despite having
            // no source-level generic parameters. `generics.is_empty()` is
            // therefore the right static signal here, independent of that
            // internal representation quirk.
            if !f.generics.is_empty() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0031,
                    "main() is generic — the program entry point must be non-generic",
                    &f.span,
                ));
            }
            if !f.params.is_empty() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0031,
                    "main() must be callable with zero arguments",
                    &f.span,
                ));
            }
            f.def_id
                .ok_or_else(|| MetelError::internal("main: top-level function has no def_id"))
        }
        Some(TypedDecl::Let(l)) => Err(MetelError::type_error(
            TypeErrorCode::T0031,
            "`main` is not a function",
            &l.span,
        )),
        Some(TypedDecl::Mut(m)) => Err(MetelError::type_error(
            TypeErrorCode::T0031,
            "`main` is not a function",
            &m.span,
        )),
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0031,
            "no main() function defined",
            &fallback_span,
        )),
    }
}

/// Registers the methods of one impl block with the runtime: aspect, inherent and static methods, derived
/// clone orders, and the record and array target forms. Called for a module-level impl by [`run_passes`] and for
/// a lifted block-level impl (metel-core#1973).
// clippy-allow: one dispatch over every impl target form (named, record, array); the arms share `env` and `runtime`.
#[allow(clippy::too_many_lines)]
pub(crate) fn register_impl_block(
    impl_block: &crate::data::typed_ast::TypedImplBlock,
    env: &Environment,
    runtime: &mut RuntimeRegistry,
) {
    match &impl_block.target_type {
        crate::data::ast::TypeExpr::Named(type_name, _, _) => {
            let Some(target_id) = impl_block
                .target_type_id
                .or_else(|| builtins::builtin_type_id(type_name))
            else {
                return;
            };
            if let Some(order) = &impl_block.derived_clone_order {
                runtime.register_clone_order(target_id, type_name, order.clone());
            }
            // metel-core#1228: `None` (matches every instantiation) unless
            // construction determined this impl names one specific
            // instantiation (`extend W<i64>: Tag`) -- see
            // `TypedImplBlock::target_instantiation_args`'s own doc for why
            // that decision needs registry access construction has and the
            // evaluator doesn't.
            let target_type_args = impl_block
                .target_instantiation_args
                .as_ref()
                .map(|args| args.iter().map(runtime_type_key).collect::<Vec<_>>());
            for method in &impl_block.methods {
                let body_callable = match &method.body {
                    FunBody::Native(key) => crate::evaluator::builtins::native_host_impl(*key),
                    FunBody::Typed(b) => RuntimeCallable::Closure(Rc::new(ClosureValue {
                        name: Some(method.name.clone()),
                        captures: vec![],
                        capture_ids: vec![],
                        capture_types: vec![],
                        params: method.params.clone(),
                        param_ids: method.param_ids.clone(),
                        body: ClosureBody::Typed(b.clone()),
                        captured: env.clone(),
                        call_mutation: crate::data::types::CallMutation::Reading,
                        in_call: Cell::new(false),
                        type_ctx: None,
                        generic_method_scheme: None,
                        scheme_id: None,
                        fun_type: None,
                        read_signature: None,
                    })),
                    FunBody::Generic(b) => RuntimeCallable::Closure(Rc::new(ClosureValue {
                        name: Some(method.name.clone()),
                        captures: vec![],
                        capture_ids: vec![],
                        capture_types: vec![],
                        params: method.params.clone(),
                        param_ids: method.param_ids.clone(),
                        body: ClosureBody::Untyped(b.clone()),
                        captured: env.clone(),
                        call_mutation: crate::data::types::CallMutation::Reading,
                        in_call: Cell::new(false),
                        type_ctx: env.type_ctx.clone(),
                        generic_method_scheme: generic_method_scheme(method, env),
                        scheme_id: None,
                        fun_type: None,
                        read_signature: None,
                    })),
                };
                let runtime_method = runtime_method_from_decl(
                    format!("{type_name}::{}", method.name),
                    method,
                    body_callable,
                );
                if let Some(aspect_name) = &impl_block.aspect_name {
                    runtime
                        .erased_impl_methods
                        .entry(impl_block.span.clone())
                        .or_default()
                        .insert(method.name.clone(), runtime_method.clone());
                    let aspect_type_args = impl_block
                        .aspect_type_args
                        .iter()
                        .map(runtime_type_key)
                        .collect();
                    runtime.register_aspect_method(
                        target_id,
                        type_name,
                        aspect_name,
                        impl_block.aspect_id,
                        aspect_type_args,
                        target_type_args.clone(),
                        &impl_block.row_guards,
                        &method.name,
                        runtime_method,
                    );
                } else if runtime_method.receiver.is_none() {
                    runtime.register_type_value(target_id, type_name, &method.name, runtime_method);
                } else {
                    runtime.register_inherent_method(
                        target_id,
                        type_name,
                        target_type_args.clone(),
                        &impl_block.row_guards,
                        &method.name,
                        runtime_method,
                    );
                }
            }
        }
        crate::data::ast::TypeExpr::Record(_) | crate::data::ast::TypeExpr::OpenRecord(..) => {
            // RFC-0121 §3: an impl on a record target. Bodies are deferred
            // (`FunBody::Generic`) and checked per call against the receiver.
            let (Some(aspect_name), crate::data::ast::Polarity::Positive) =
                (&impl_block.aspect_name, impl_block.polarity)
            else {
                return;
            };
            let mut methods = HashMap::new();
            for method in &impl_block.methods {
                let body_callable = structural_method_callable(method, env);
                let runtime_method = runtime_method_from_decl(
                    format!("{{record}}::{}", method.name),
                    method,
                    body_callable,
                );
                methods.insert(method.name.clone(), runtime_method);
            }
            runtime
                .erased_impl_methods
                .insert(impl_block.span.clone(), methods.clone());
            runtime.register_record_aspect_impl(
                aspect_name,
                impl_block.aspect_id,
                &impl_block.row_guards,
                methods,
            );
        }
        crate::data::ast::TypeExpr::Array(_) => {
            for method in &impl_block.methods {
                let body_callable = match &method.body {
                    FunBody::Native(key) => crate::evaluator::builtins::native_host_impl(*key),
                    FunBody::Typed(b) => RuntimeCallable::Closure(Rc::new(ClosureValue {
                        name: Some(method.name.clone()),
                        captures: vec![],
                        capture_ids: vec![],
                        capture_types: vec![],
                        params: method.params.clone(),
                        param_ids: method.param_ids.clone(),
                        body: ClosureBody::Typed(b.clone()),
                        captured: env.clone(),
                        call_mutation: crate::data::types::CallMutation::Reading,
                        in_call: Cell::new(false),
                        type_ctx: None,
                        generic_method_scheme: None,
                        scheme_id: None,
                        fun_type: None,
                        read_signature: None,
                    })),
                    FunBody::Generic(b) => RuntimeCallable::Closure(Rc::new(ClosureValue {
                        name: Some(method.name.clone()),
                        captures: vec![],
                        capture_ids: vec![],
                        capture_types: vec![],
                        params: method.params.clone(),
                        param_ids: method.param_ids.clone(),
                        body: ClosureBody::Untyped(b.clone()),
                        captured: env.clone(),
                        call_mutation: crate::data::types::CallMutation::Reading,
                        in_call: Cell::new(false),
                        type_ctx: env.type_ctx.clone(),
                        generic_method_scheme: generic_method_scheme(method, env),
                        scheme_id: None,
                        fun_type: None,
                        read_signature: None,
                    })),
                };
                let runtime_method = runtime_method_from_decl(
                    format!("Array::{}", method.name),
                    method,
                    body_callable,
                );
                if impl_block.aspect_id.is_some() {
                    runtime
                        .erased_impl_methods
                        .entry(impl_block.span.clone())
                        .or_default()
                        .insert(method.name.clone(), runtime_method.clone());
                }
                if runtime_method.receiver.is_some() {
                    // Also register aspect-tagged (issue #272), mirroring the
                    // `TypeExpr::Named` arm above: `register_pattern_method`
                    // alone can't distinguish two different aspects providing
                    // the same method name for `T[]`, silently keeping only
                    // the last one registered. Construction now stamps
                    // `MethodDispatch::Aspect { aspect_id }` once it has
                    // already picked the right one via bound satisfaction, so
                    // the aspect-tagged entry is what that dispatch mode
                    // actually looks up; `register_pattern_method` stays for
                    // the plain-name (`Inherent`/`Dynamic`) fallback path.
                    if let Some(aspect_name) = &impl_block.aspect_name {
                        runtime.register_pattern_aspect_method(
                            RuntimeTypePattern::Array,
                            aspect_name,
                            impl_block.aspect_id,
                            &method.name,
                            runtime_method.clone(),
                        );
                    }
                    runtime.register_pattern_method(
                        RuntimeTypePattern::Array,
                        &method.name,
                        runtime_method,
                    );
                }
            }
        }
        _ => {}
    }
}

/// Run the standard evaluation passes on `decls` into `env`.
///
/// Pass 0: record top-level `let`/`mut` identities so a later `Call::
/// callee_id` miss on one of them is recognized as "not registered yet"
/// (ADR-0042). Pass 1b: register every module-level `fn`'s closure value by
/// identity (`symbol_id`/`def_id`); mutual recursion needs no placeholder
/// pass ahead of this one (metel-core#1054) -- `runtime`'s registries are
/// shared across the whole evaluation, not per-`Environment`, so a lookup by
/// id at *call* time always sees the final value regardless of when any
/// closure's own environment snapshot was taken. Pass 2: evaluate top-level
/// `let`/`mut`/stmt declarations in order.
///
/// `type_ctx` must be set on `env` before calling so that generic function bodies
/// capture it for construction-at-call-time.
// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn run_passes(
    decls: &TypedProgram,
    env: &mut Environment,
    runtime: &mut RuntimeRegistry,
    type_ctx: Option<std::rc::Rc<TypeCtx>>,
) -> Result<(), MetelError> {
    env.type_ctx = type_ctx;
    // Pass 0 (ADR-0042): record this module's top-level let/mut identities before
    // anything else runs, so a later `Call::callee_id` miss on one of them can be
    // recognized as "not registered yet" rather than an internal-error bug.
    for decl in decls {
        match decl {
            TypedDecl::Let(d) => {
                if let Some(id) = d.def_id {
                    runtime.mark_let_mut_def_id(id);
                }
            }
            TypedDecl::Mut(d) => {
                if let Some(id) = d.def_id {
                    runtime.mark_let_mut_def_id(id);
                }
            }
            _ => {}
        }
    }
    // Pass 1b. Every module-level `fn` is registered by identity (`def_id`,
    // `None` only for a method, a nested/local function, or the single-program
    // path with no resolver). Before metel-core#1054 this also bound the function by name
    // into `env`'s scopes (a placeholder pass ahead of this one, then
    // overwritten in place here) so a sibling function's `captured: env.
    // clone()` snapshot, taken before this function's own value existed,
    // would still see it once the placeholder cell was mutated in place --
    // moot once every function has an id: `runtime`'s registries are shared
    // across the whole evaluation, not per-`Environment`, so a lookup by id
    // at *call* time already sees the final value regardless of when any
    // closure's own environment snapshot was taken. The disable-scopes
    // diagnostic that preceded this deletion confirmed nothing still needed
    // the name-map version.
    for decl in decls {
        match decl {
            TypedDecl::Fun(f) => {
                // Native functions bind directly to their host implementation.
                if let FunBody::Native(key) = &f.body {
                    let value = Value::Callable(crate::evaluator::builtins::native_host_impl(*key));
                    if let Some(id) = f.def_id {
                        runtime.register_symbol_value(id, value);
                    }
                    continue;
                }
                let (body, ctx) = match &f.body {
                    FunBody::Typed(b) => (ClosureBody::Typed(b.clone()), None),
                    FunBody::Generic(b) => (ClosureBody::Untyped(b.clone()), env.type_ctx.clone()),
                    FunBody::Native(_) => unreachable!("native handled above"),
                };
                let captured = env.clone();
                let value = Value::Callable(RuntimeCallable::Closure(Rc::new(ClosureValue {
                    name: Some(f.name.clone()),
                    captures: vec![],
                    capture_ids: vec![],
                    capture_types: vec![],
                    params: f.params.clone(),
                    param_ids: f.param_ids.clone(),
                    body,
                    captured,
                    call_mutation: crate::data::types::CallMutation::Reading,
                    in_call: Cell::new(false),
                    type_ctx: ctx,
                    generic_method_scheme: None,
                    scheme_id: f
                        .def_id
                        .map(BindingId::Global)
                        .or(f.local_id.map(BindingId::Local)),
                    fun_type: None,
                    read_signature: None,
                })));
                if let Some(id) = f.def_id {
                    runtime.register_symbol_value(id, value);
                }
            }
            TypedDecl::Impl(impl_block) => register_impl_block(impl_block, env, runtime),
            _ => {}
        }
    }

    // A `use x as y;` alias's own reference sites already carry `x`'s
    // SymbolId (identical construction to an ordinary import — see the
    // module-init comment above) and resolve through the shared `runtime`,
    // needing no local-name rebinding here (metel-core#1052b-3f).

    // Pass 2
    for decl in decls {
        match decl {
            TypedDecl::Fun(_) | TypedDecl::Impl(_) => {}
            // A top-level `let`/`var`'s initializer result is defined and
            // registered by identity directly off the value `eval_to_value`
            // just produced — no read-back through the name map afterwards
            // (metel-core#1052b-3f; previously `eval_decl` defined the
            // binding by name and this loop then re-fetched it via
            // `env.get`/`env.get_rc` to seed the id-keyed registries).
            TypedDecl::Let(d) => {
                if let ControlFlow::Continue(val) = eval_to_value(&d.value, env, runtime)? {
                    let cell = env.define_binding_get_cell(d.local_id, val.clone());
                    if let Some(id) = d.def_id {
                        // ADR-0042: register a top-level `let`'s value by
                        // SymbolId too, at the same moment it's bound by
                        // name/id. This is what lets `Call::callee_id`
                        // dispatch work for a module-level first-class
                        // function value the same way it already does for
                        // `fn` declarations, without changing when the
                        // binding becomes available (a call before this line
                        // executes still misses, exactly as it does today).
                        runtime.register_symbol_value(id, val);
                        // metel-core#1052b: publish the live cell under its
                        // `def_id` too, so a function body can resolve the
                        // binding by its frozen identity. The cell is shared
                        // with the module env's name entry, so a read
                        // through either key sees the same value.
                        runtime.register_global_slot(id, cell);
                    }
                }
            }
            TypedDecl::Mut(d) => {
                if let ControlFlow::Continue(val) = eval_to_value(&d.value, env, runtime)? {
                    let cell = env.define_binding_get_cell(d.local_id, val);
                    if let Some(id) = d.def_id {
                        // Deliberately no `register_symbol_value` here: a
                        // top-level `mut` can be reassigned later
                        // (`TypedPlace::Ident` assignment updates the global
                        // slot cell, never `symbol_values` — reworking that
                        // is a bigger change than this fix warrants), so
                        // caching its value once would go stale and silently
                        // resurrect an old value through `Call::callee_id`
                        // dispatch after a reassignment, exactly the kind of
                        // silent-wrong-behavior bug ADR-0042 exists to close,
                        // not reintroduce. Its id is still marked in
                        // `let_mut_def_ids` (Pass 0) so a miss on it is
                        // correctly treated as legitimate rather than an
                        // internal-error bug.
                        runtime.register_global_slot(id, cell);
                    }
                }
            }
            _ => {
                eval_decl(decl, env, runtime)?;
            }
        }
    }

    Ok(())
}

/// Locate and execute `main()` in `env`. Called after all passes complete.
///
/// By this point [`check_program_entry_point`] has already statically proven
/// `main_def_id` names a non-generic, zero-argument, well-typed function
/// (RFC-0167 §2/T0031) -- every fallback below is therefore a "this shouldn't
/// happen" internal-invariant guard, not a user-facing diagnostic.
fn run_main(
    env: &mut Environment,
    runtime: &RuntimeRegistry,
    main_def_id: SymbolId,
) -> Result<(), MetelError> {
    let dummy = Span {
        start: 0,
        end: 0,
        filename: "<program>".to_string(),
        line: 0,
        col: 0,
    };
    // `main`'s `def_id` (metel-core#1052b) resolves it the same way any other
    // top-level call would -- same order as `TypedExpr::Ident`'s own
    // `BindingId::Global` arm. No name-map fallback remains (metel-core#1054).
    let main_value = runtime
        .global_slot(main_def_id)
        .map(|cell| cell.borrow().clone())
        .or_else(|| runtime.get_symbol_value(main_def_id).cloned());
    let (main_body, main_params, main_type_ctx) = match main_value {
        Some(Value::Callable(RuntimeCallable::Closure(rc))) => {
            (rc.body.clone(), rc.params.clone(), rc.type_ctx.clone())
        }
        _ => {
            return Err(MetelError::internal(
                "main: expected a callable closure after program-entry-point validation (T0031)",
            ));
        }
    };
    profiler_enter("main");
    let main_sig = match &main_body {
        ClosureBody::Typed(b) => eval_block(b, env, runtime),
        // An unannotated, all-diverging `main` has a free return variable: `!`
        // satisfies it without binding it during inference, so it is stored as a
        // generic body despite having no source-level generic parameters. Construct
        // that zero-argument body here just as ordinary generic calls do.
        ClosureBody::Untyped(b) => match main_type_ctx {
            Some(type_ctx) => match type_ctx.scheme_ids.get(&BindingId::Global(main_def_id)) {
                Some(scheme) => crate::pipeline::type_checking::construct_generic_body(
                    scheme,
                    &main_params,
                    &[],
                    b,
                    &dummy,
                    &type_ctx,
                    crate::pipeline::type_checking::GenericBodyOptions::default(),
                )
                .map_err(|error| call::generic_definition_disagrees("main", error))
                .and_then(|typed| eval_block(&typed, env, runtime)),
                None => Err(MetelError::internal(
                    "main: generic body has no scheme after program-entry-point validation (T0031)",
                )),
            },
            None => Err(MetelError::internal(
                "main: generic body has no type context after program-entry-point validation (T0031)",
            )),
        },
    };
    profiler_exit();
    match main_sig? {
        Signal::Value(_) | Signal::Return(_) => Ok(()),
        other => Err(MetelError::internal(format!(
            "unexpected signal from main(): {other:?}"
        ))),
    }
}

// ── Block and declaration evaluation ─────────────────────────────────────────

/// Build `f`'s closure, capturing `env` exactly as it stands right now, and
/// install it over its own binding (already `define`d as a placeholder by
/// `hoist_nested_funs`, or by a previous call to this same function).
fn build_and_set_nested_fun(
    f: &crate::data::typed_ast::TypedFunDecl,
    env: &mut Environment,
) -> Result<(), MetelError> {
    let (body, ctx) = match &f.body {
        FunBody::Typed(b) => (ClosureBody::Typed(b.clone()), None),
        FunBody::Generic(b) => (ClosureBody::Untyped(b.clone()), env.type_ctx.clone()),
        // `native` functions are stdlib-only and top-level; they cannot
        // appear as a nested declaration.
        FunBody::Native(_) => {
            return Err(MetelError::internal(
                "native function in nested declaration position",
            ));
        }
    };
    let captured = env.clone();
    let closure = Value::Callable(RuntimeCallable::Closure(Rc::new(ClosureValue {
        name: Some(f.name.clone()),
        captures: vec![],
        capture_ids: vec![],
        capture_types: vec![],
        params: f.params.clone(),
        param_ids: f.param_ids.clone(),
        body,
        captured,
        call_mutation: crate::data::types::CallMutation::Reading,
        in_call: Cell::new(false),
        type_ctx: ctx,
        generic_method_scheme: None,
        scheme_id: f
            .def_id
            .map(BindingId::Global)
            .or(f.local_id.map(BindingId::Local)),
        fun_type: None,
        read_signature: None,
    })));
    // `f.local_id` is the same id `hoist_nested_funs` filed the placeholder
    // under (metel-core#1052b). No name-map fallback remains for a `None`
    // id (metel-core#1054) — a nested `fun` always carries a `LocalId`
    // (metel-core#1052a), so this is unreachable in practice, not a
    // silently-dropped write.
    if let Some(id) = f.local_id {
        let _ = env.set_local(id, closure);
    }
    Ok(())
}

/// Give every `fun` declared directly in `decls` a placeholder binding, so a
/// forward reference resolves to *something* rather than "undefined
/// variable" -- a nested `fun`'s own forward-reference problem (a call
/// reached before its declaration line runs, within the same activation)
/// isn't the module-level "mutual recursion across independently-timed
/// environment snapshots" problem `run_passes`'s Pass 1b registers by
/// identity for (metel-core#1054); this placeholder is genuinely still
/// needed. Then, only when
/// it's safe to, build each one's real closure immediately, before any other
/// statement in the block runs, so siblings get full mutual visibility
/// regardless of textual order, including being callable from a statement
/// that precedes their own declaration — exactly like the spec's own
/// hoisting example (metel-core#656). The type checker's own hoisting pass
/// (`hoist_fun_decls`) already accepts such programs; this closes the
/// runtime gap where a nested block only built a `fun`'s closure once the
/// ordinary sequential loop below reached its declaration statement.
///
/// "Safe to" means: `decls` contains no `let`/`var` at all. Building eagerly
/// captures the block's environment as it stands *before anything in the
/// block has run* — if a `let`/`var` sits between an early call and the
/// callee's own declaration line, that eager closure would miss it even
/// though it had, by the time of the call, already executed. That's not a
/// merely-confusing error, it's a wrong answer: the same variable, already
/// initialized, is invisible depending on an unrelated detail (whether the
/// loop has reached the *fun's* declaration yet, not the *let's*). Rather
/// than a free-variable analysis to scope eager-building to exactly the
/// funs that don't touch such a `let` (finer-grained, but real new analysis
/// code with its own room for under-approximation bugs), this all-or-nothing
/// check per block trades a little precision for zero risk of a stale
/// snapshot: a block mixing `fun`s with `let`/`var` falls back to the
/// pre-#656-fix behavior for every fun in it (not callable before its own
/// declaration line — same "undefined `<the fun>`" as always), while a
/// block of `fun`s with no `let`/`var` among them — `is_even`/`is_odd`-style
/// mutual helpers, the case #656 itself reports — gets full hoisting with no
/// caveat.
///
/// **A deferred block's placeholder isn't dead-on-arrival any more (metel-core#712).**
/// Each deferred `fun` also goes into `env`'s `pending_funs` table; `eval_call_expr`
/// builds it on demand if something calls it before its own declaration line runs.
fn hoist_nested_funs(decls: &[TypedDecl], env: &mut Environment) -> Result<(), MetelError> {
    for decl in decls {
        if let TypedDecl::Fun(f) = decl {
            env.define_binding(f.local_id, Value::unit());
            if let Some(id) = f.local_id {
                env.register_local_fun(id);
            }
        }
    }
    let safe_to_build_eagerly = !decls
        .iter()
        .any(|d| matches!(d, TypedDecl::Let(_) | TypedDecl::Mut(_)));
    if safe_to_build_eagerly {
        for decl in decls {
            if let TypedDecl::Fun(f) = decl {
                build_and_set_nested_fun(f, env)?;
            }
        }
    } else {
        for decl in decls {
            if let TypedDecl::Fun(f) = decl {
                // A nested `fun` always carries a `LocalId` (metel-core#1052a);
                // without one it simply cannot be deferred-built, only reached
                // through its own declaration line.
                if let Some(id) = f.local_id {
                    env.register_pending_fun(id, Rc::new(f.clone()));
                }
            }
        }
    }
    Ok(())
}

/// Evaluate a block: push scope, run stmts, return tail (or Unit).
/// Non-Value signals (Return, Break, Continue) short-circuit and propagate out.
///
/// # Errors
/// Returns an error if evaluating any statement or the tail expression raises
/// an unhandled runtime error.
pub fn eval_block(
    block: &TypedBlock,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    env.push_scope();
    hoist_nested_funs(&block.stmts, env)?;
    for decl in &block.stmts {
        let sig = eval_decl(decl, env, runtime)?;
        match sig {
            Signal::Value(_) => {}
            other => {
                env.pop_scope();
                return Ok(other);
            }
        }
    }
    let result = match &block.tail {
        Some(tail) => eval_expr(tail, env, runtime),
        None => Ok(Signal::Value(Value::unit())),
    };
    env.pop_scope();
    result
}

/// Evaluate a single declaration inside a block or at the top level.
fn eval_decl(
    decl: &TypedDecl,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    match decl {
        TypedDecl::Let(d) => match eval_expr(&d.value, env, runtime)? {
            Signal::Value(val) => {
                env.define_binding(d.local_id, val);
                Ok(Signal::Value(Value::unit()))
            }
            other => Ok(other),
        },
        TypedDecl::LetPattern {
            pattern,
            value,
            span,
            ..
        } => match eval_expr(value, env, runtime)? {
            Signal::Value(val) => {
                let mut bindings = Vec::new();
                if !pattern::match_pattern(pattern, &val, &mut bindings) {
                    return Err(MetelError::internal(format!(
                        "type-checked record let pattern failed at runtime at {}:{}",
                        span.filename, span.line
                    )));
                }
                for (_, local_id, binding) in bindings {
                    env.define_binding(local_id, binding);
                }
                Ok(Signal::Value(Value::unit()))
            }
            other => Ok(other),
        },
        TypedDecl::Mut(d) => match eval_expr(&d.value, env, runtime)? {
            Signal::Value(val) => {
                env.define_binding(d.local_id, val);
                Ok(Signal::Value(Value::unit()))
            }
            other => Ok(other),
        },
        TypedDecl::Fun(f) => {
            // `hoist_nested_funs` already gave `f` a placeholder and a
            // provisional closure before this block's statements started
            // running (metel-core#656). Rebuild it now that every `let`/`var`
            // preceding it in this block is actually in scope, so a call from
            // here on captures the fully lexically-correct environment.
            build_and_set_nested_fun(f, env)?;
            Ok(Signal::Value(Value::unit()))
        }
        TypedDecl::Stmt(s) => eval_stmt(s, env, runtime),
        // Type-level declarations have no runtime representation.
        TypedDecl::Struct(_) | TypedDecl::Enum(_) | TypedDecl::Impl(_) | TypedDecl::Aspect(_) => {
            Ok(Signal::Value(Value::unit()))
        }
    }
}

// ── Statement evaluation ──────────────────────────────────────────────────────

/// # Errors
/// Returns an error if evaluating the statement's inner expression(s) raises an
/// unhandled runtime error.
pub fn eval_stmt(
    stmt: &TypedStmt,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    match stmt {
        TypedStmt::Expr(e) => {
            // Must propagate non-Value signals (Break/Continue/Return) that arise from
            // control-flow expressions used in statement position, e.g. `if (x) { break; }`.
            match eval_expr(e, env, runtime)? {
                Signal::Value(_) => Ok(Signal::Value(Value::unit())),
                other => Ok(other),
            }
        }
        TypedStmt::While(w) => {
            loop {
                match eval_expr(&w.condition, env, runtime)? {
                    Signal::Value(Value::Boolean(false)) => break,
                    Signal::Value(Value::Boolean(true)) => {}
                    Signal::Value(_) => {
                        return Err(MetelError::internal(
                            "while: expected boolean condition (typechecker should have caught this)",
                        ));
                    }
                    other => return Ok(other), // propagate Return from condition
                }
                match eval_block(&w.body, env, runtime)? {
                    Signal::Value(_) | Signal::Continue => {}
                    Signal::Break(_) => break,
                    Signal::Return(v) => return Ok(Signal::Return(v)),
                }
            }
            Ok(Signal::Value(Value::unit()))
        }

        TypedStmt::For(f) => {
            // The init binding lives in its own scope so it doesn't leak out.
            // PoC note: if eval_block errors inside the loop, this scope is not
            // popped (errors are fatal so it doesn't matter in practice).
            env.push_scope();
            if let Some(init) = &f.init {
                match init {
                    TypedForInit::Let(d) => {
                        let val = match eval_to_value(&d.value, env, runtime)? {
                            ControlFlow::Continue(value) => value,
                            ControlFlow::Break(signal) => return Ok(signal),
                        };
                        env.define_binding(d.local_id, val);
                    }
                    TypedForInit::Mut(d) => {
                        let val = match eval_to_value(&d.value, env, runtime)? {
                            ControlFlow::Continue(value) => value,
                            ControlFlow::Break(signal) => return Ok(signal),
                        };
                        env.define_binding(d.local_id, val);
                    }
                    TypedForInit::Expr(e) => {
                        eval_expr(e, env, runtime)?;
                    }
                }
            }
            let result = loop {
                if let Some(cond) = &f.condition {
                    match eval_expr(cond, env, runtime)? {
                        Signal::Value(Value::Boolean(false)) => {
                            break Ok(Signal::Value(Value::unit()));
                        }
                        Signal::Value(Value::Boolean(true)) => {}
                        Signal::Value(_) => {
                            break Err(MetelError::internal(
                                "for: expected boolean condition (typechecker should have caught this)",
                            ));
                        }
                        other => break Ok(other),
                    }
                }
                match eval_block(&f.body, env, runtime)? {
                    Signal::Value(_) | Signal::Continue => {}
                    Signal::Break(_) => break Ok(Signal::Value(Value::unit())),
                    Signal::Return(v) => break Ok(Signal::Return(v)),
                }
                if let Some(step) = &f.step {
                    eval_expr(step, env, runtime)?;
                }
            };
            env.pop_scope();
            result
        }

        TypedStmt::ForIn(fi) => {
            let iterable = match eval_to_value(&fi.iterable, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            eval_for_in(fi, iterable, env, runtime)
        }
    }
}

fn eval_for_in(
    fi: &crate::data::typed_ast::TypedForInStmt,
    iterable: Value,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    let binding_id = fi.binding_id;
    let body = &fi.body;
    let span = &fi.span;
    let iterable = deref_value(&iterable, span)?.unwrap_or(iterable);
    // Fast path for built-in sequence types.
    let fast_items: Option<Vec<Value>> = match &iterable {
        Value::Array(rc) => Some(rc.borrow().clone()),
        Value::Struct { name, fields, .. } if name == "Range" => {
            let s = range_field(fields, "start", span)?;
            let e = range_field(fields, "end", span)?;
            Some((s..e).map(Value::I64).collect())
        }
        Value::Struct { name, fields, .. } if name == "RangeInclusive" => {
            let s = range_field(fields, "start", span)?;
            let e = range_field(fields, "end", span)?;
            Some((s..=e).map(Value::I64).collect())
        }
        _ => None,
    };

    if let Some(items) = fast_items {
        for item in items {
            match run_for_in_iteration(binding_id, item, body, env, runtime)? {
                ControlFlow::Continue(()) => {}
                ControlFlow::Break(sig) => return Ok(sig),
            }
        }
        return Ok(Signal::Value(Value::unit()));
    }

    // User-defined Iterable: dispatch through the receiver type's `next` (by id).
    let type_name = match &iterable {
        Value::Struct { name, .. } => name.clone(),
        _ => {
            return Err(MetelError::internal_with_code(
                InternalErrorCode::I0008,
                "for-in: expected Array, Range, or Iterable value",
            ));
        }
    };
    let next_fn = runtime
        .resolve_value_type_id(&iterable)
        .and_then(|id| runtime.get_regular_method(id, "next", &ReceiverTypeArgs::default()))
        .ok_or_else(|| {
            MetelError::internal_with_code(
                InternalErrorCode::I0008,
                format!("for-in: `{type_name}` does not implement Iterable (no `next` method)"),
            )
        })?;

    let iter_cell = Rc::new(RefCell::new(deep_clone_value(iterable)));
    loop {
        let result = call::call_method_function(
            next_fn.body.clone(),
            call::ReceiverBinding::Shared(Rc::clone(&iter_cell)),
            vec![],
            None,
            None,
            None,
            &[],
            span,
            runtime,
        )?
        .into_value();
        let maybe_item: Option<Value> = match result {
            Value::Enum {
                name,
                variant,
                mut fields,
                ..
            } if name == "Option" => {
                if variant == "None" {
                    None
                } else {
                    Some(fields.remove("value").unwrap_or(Value::unit()))
                }
            }
            _ => {
                return Err(MetelError::internal(
                    "Iterable::next: expected Option value",
                ));
            }
        };
        match maybe_item {
            None => break,
            Some(item) => match run_for_in_iteration(binding_id, item, body, env, runtime)? {
                ControlFlow::Continue(()) => {}
                ControlFlow::Break(sig) => return Ok(sig),
            },
        }
    }
    Ok(Signal::Value(Value::unit()))
}

/// Run one iteration of a `for`-`in` loop: bind the loop variable — by its
/// [`LocalId`] in the id-indexed frame when known (metel-core#1052b) — then
/// evaluate the body in a fresh scope. `Break` carries the loop's result value
/// (`Unit` for a plain `break`, the returned value for a `return`).
fn run_for_in_iteration(
    binding_id: Option<LocalId>,
    item: Value,
    body: &TypedBlock,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<ControlFlow<Signal, ()>, MetelError> {
    env.push_scope();
    env.define_binding(binding_id, item);
    let sig = eval_block(body, env, runtime)?;
    env.pop_scope();
    Ok(match sig {
        Signal::Value(_) | Signal::Continue => ControlFlow::Continue(()),
        Signal::Break(_) => ControlFlow::Break(Signal::Value(Value::unit())),
        Signal::Return(v) => ControlFlow::Break(Signal::Return(v)),
    })
}

fn range_field(
    fields: &HashMap<String, Value>,
    name: &str,
    _span: &Span,
) -> Result<i64, MetelError> {
    match fields.get(name) {
        Some(Value::I64(n)) => Ok(*n),
        _ => Err(MetelError::internal(format!(
            "range: missing or non-Int field `{name}`"
        ))),
    }
}

// ── Expression evaluation ─────────────────────────────────────────────────────

#[inline(never)]
#[allow(clippy::too_many_lines)]
fn eval_assign_expr(
    target: &crate::data::typed_ast::TypedPlace,
    op: &crate::data::ast::AssignOp,
    value: &TypedExpr,
    span: &Span,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    use crate::data::typed_ast::TypedPlace;

    let rhs = match eval_to_value(value, env, runtime)? {
        ControlFlow::Continue(value) => value,
        ControlFlow::Break(signal) => return Ok(signal),
    };
    match target {
        TypedPlace::Ident(name, binding, _ident_span) => {
            // A top-level `let` / `var`'s live global slot cell, or a
            // local's frame cell, by identity (metel-core#1052b). No
            // name-map fallback remains (metel-core#1054).
            let global_cell = match binding {
                Some(crate::identity::BindingId::Global(sym)) => runtime.global_slot(*sym).cloned(),
                _ => None,
            };
            let local_id = match binding {
                Some(crate::identity::BindingId::Local(id)) => Some(*id),
                _ => None,
            };
            let new_val = if matches!(op, crate::data::ast::AssignOp::Assign) {
                rhs
            } else {
                let cur = global_cell
                    .as_ref()
                    .map(|c| c.borrow().clone())
                    .or_else(|| local_id.and_then(|id| env.get_local(id)))
                    .ok_or_else(|| {
                        MetelError::internal_with_code(
                            InternalErrorCode::I0003,
                            format!("assign: undefined `{name}`"),
                        )
                    })?;
                lvalue::apply_assign_op(op, cur, rhs, span)?
            };
            if let Some(cell) = &global_cell {
                *cell.borrow_mut() = deep_clone_value(new_val);
            } else {
                let written = local_id.is_some_and(|id| env.set_local(id, new_val.clone()));
                if !written {
                    return Err(MetelError::internal_with_code(
                        InternalErrorCode::I0003,
                        format!("assign: undefined `{name}`"),
                    ));
                }
            }
            Ok(Signal::Value(Value::unit()))
        }

        TypedPlace::Deref {
            object,
            span: tspan,
        } => {
            let ptr = match eval_to_value(object, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            match ptr {
                Value::Reference(rc) | Value::MutReference(rc) => {
                    let new_val = if matches!(op, crate::data::ast::AssignOp::Assign) {
                        rhs
                    } else {
                        let cur = rc.borrow().clone();
                        lvalue::apply_assign_op(op, cur, rhs, span)?
                    };
                    *rc.borrow_mut() = new_val;
                }
                Value::MutFieldReference { root, path } => {
                    let new_val = if matches!(op, crate::data::ast::AssignOp::Assign) {
                        rhs
                    } else {
                        let cur = read_path(&root.borrow(), &path, tspan)?;
                        lvalue::apply_assign_op(op, cur, rhs, span)?
                    };
                    write_path(&mut root.borrow_mut(), &path, new_val, tspan)?;
                }
                _ => {
                    return Err(MetelError::internal_with_code(
                        InternalErrorCode::I0003,
                        "assign: dereference target is not a pointer",
                    ));
                }
            }
            Ok(Signal::Value(Value::unit()))
        }

        TypedPlace::Index {
            object,
            index,
            span: tspan,
        } => {
            let raw_arr_val = lvalue::eval_typed_place_value(object, env, runtime)?;
            // RFC-0110 §4.1: reach through a reference at the root, matching the peel
            // Pass 1 now performs. `Value::Array` holds an `Rc<RefCell<Vec<_>>>`, so the
            // peeled value shares the same backing store and writes propagate.
            let arr_val = deref_value(&raw_arr_val, tspan)?.unwrap_or(raw_arr_val);
            let idx_val = match eval_to_value(index, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let i = match idx_val {
                Value::U64(u) => u as usize,
                _ => {
                    return Err(MetelError::internal(
                        "index: expected u64 index (typechecker should have caught this)",
                    ));
                }
            };
            match arr_val {
                Value::Array(rc) => {
                    let len = rc.borrow().len();
                    if i >= len {
                        return Err(MetelError::panic(
                            RuntimeErrorCode::R0004,
                            format!("index {i} out of bounds (len {len})"),
                            span,
                        ));
                    }
                    let new_val = if matches!(op, crate::data::ast::AssignOp::Assign) {
                        rhs
                    } else {
                        let cur = rc.borrow()[i].clone();
                        lvalue::apply_assign_op(op, cur, rhs, span)?
                    };
                    rc.borrow_mut()[i] = new_val;
                    Ok(Signal::Value(Value::unit()))
                }
                _ => Err(MetelError::internal(
                    "index assign: receiver is not an Array (typechecker should have caught this)",
                )),
            }
        }

        TypedPlace::Field {
            object: _,
            field: _,
            span: tspan,
        } => {
            let (rc, path) = lvalue::resolve_place_assign_root(target, env, runtime)?;
            let new_val = if matches!(op, crate::data::ast::AssignOp::Assign) {
                rhs
            } else {
                let cur = read_path(&rc.borrow(), &path, tspan)?;
                lvalue::apply_assign_op(op, cur, rhs, span)?
            };
            write_path(&mut rc.borrow_mut(), &path, new_val, tspan)?;
            Ok(Signal::Value(Value::unit()))
        }
    }
}

#[inline(never)]
fn eval_struct_literal_expr(
    path: &[String],
    fields: &[(String, TypedExpr)],
    type_id: Option<SymbolId>,
    variant_id: Option<VariantId>,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    let mut field_vals: HashMap<String, Value> = HashMap::new();
    for (name, expr) in fields {
        let value = match eval_to_value(expr, env, runtime)? {
            ControlFlow::Continue(value) => value,
            ControlFlow::Break(signal) => return Ok(signal),
        };
        field_vals.insert(name.clone(), value);
    }
    if path.len() == 2 {
        Ok(Signal::Value(Value::Enum {
            name: path[0].clone(),
            type_id,
            variant: path[1].clone(),
            variant_id,
            fields: field_vals,
        }))
    } else {
        let name = path
            .last()
            .ok_or_else(|| MetelError::internal("struct literal: empty path"))?
            .clone();
        Ok(Signal::Value(Value::Struct {
            name,
            type_id,
            fields: field_vals,
        }))
    }
}

/// Peels every reference layer of a chain down to the first non-reference type
/// (mirrors `construction.rs`'s own `peel_type_references`, private per-file
/// same as that copy) -- an explicitly-reference-typed receiver (`r: &W<i64>`)
/// must still expose `W<i64>`'s own type arguments for #1228's dispatch.
fn peel_static_type_references(ty: &crate::data::types::Type) -> &crate::data::types::Type {
    match ty {
        crate::data::types::Type::Reference(inner)
        | crate::data::types::Type::MutReference(inner) => peel_static_type_references(inner),
        other => other,
    }
}

fn eval_pipeline_input(
    order: &CallOrder,
    args: &[TypedExpr],
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<ControlFlow<Signal, Option<Value>>, MetelError> {
    if !order.input_first() {
        return Ok(ControlFlow::Continue(None));
    }
    eval_to_value(&args[0], env, runtime).map(|result| result.map_continue(Some))
}

fn eval_call_arguments(
    order: &CallOrder,
    args: &[TypedExpr],
    input: Option<Value>,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<ControlFlow<Signal, Vec<Value>>, MetelError> {
    let written_order = matches!(order, CallOrder::Pipeline(Some(_)));
    let mut values = Vec::with_capacity(args.len());
    values.extend(input);
    if written_order {
        values.resize_with(args.len(), Value::unit);
    }
    for index in order.remaining_indices(args.len()) {
        let value = match eval_to_value(&args[index], env, runtime)? {
            ControlFlow::Continue(value) => value,
            ControlFlow::Break(signal) => return Ok(ControlFlow::Break(signal)),
        };
        if written_order {
            values[index] = value;
        } else {
            values.push(value);
        }
    }
    Ok(ControlFlow::Continue(values))
}

// Keep this as one dispatch table so receiver-mode handling stays in one place.
#[allow(clippy::too_many_lines)]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn eval_method_call_expr(
    receiver: &TypedExpr,
    method: &str,
    args: &[TypedExpr],
    order: &CallOrder,
    dispatch: &MethodDispatch,
    (impl_site, type_arguments): (Option<&Span>, &[crate::data::types::Type]),
    expected_ret: &crate::data::types::Type,
    span: &Span,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    let input = match eval_pipeline_input(order, args, env, runtime)? {
        ControlFlow::Continue(value) => value,
        ControlFlow::Break(signal) => return Ok(signal),
    };
    let recv_val = match eval_to_value(receiver, env, runtime)? {
        ControlFlow::Continue(value) => value,
        ControlFlow::Break(signal) => return Ok(signal),
    };
    let arg_vals = match eval_call_arguments(order, args, input, env, runtime)? {
        ControlFlow::Continue(values) => values,
        ControlFlow::Break(signal) => return Ok(signal),
    };
    // metel-core#286: exact static argument types from the typed nodes, for a generic
    // body constructed at call time.
    let static_arg_tys: Vec<crate::data::types::Type> =
        args.iter().map(|a| a.ty().clone()).collect();
    let static_receiver_ty = receiver.ty().clone();
    // `clone` on `&&U` clones the `&U` (metel-core#1929): drop exactly one reference layer.
    if method == "clone"
        && args.is_empty()
        && matches!(
            &static_receiver_ty,
            crate::data::types::Type::Reference(inner)
                if matches!(inner.as_ref(), crate::data::types::Type::Reference(_))
        )
        && let Value::Reference(cell) = &recv_val
    {
        return Ok(Signal::Value(cell.borrow().clone()));
    }
    // metel-core#1228: the receiver's own concrete type arguments, so dispatch
    // can prefer an exact per-instantiation `extend` (`extend W<i64>: Tag`)
    // over a blanket one, instead of picking whichever was registered last
    // regardless of which instantiation actually declared it.
    let receiver_target_type_args = receiver_type_arguments(&static_receiver_ty, impl_site);
    let erased = erased_receiver(&recv_val, span)?;
    let recv_type_view = deref_value(&recv_val, span)?.unwrap_or_else(|| recv_val.clone());
    if let MethodDispatch::Aspect { aspect_id } = dispatch
        && crate::identity::symbols::is_callable_aspect(*aspect_id)
        && matches!(recv_type_view, Value::Callable(_))
    {
        return call_function_value(
            recv_type_view,
            &arg_vals,
            &static_arg_tys,
            expected_ret,
            span,
            runtime,
        );
    }
    let method_entry = if let Some(Value::DynAspect { methods, .. }) = &erased {
        match dispatch {
            MethodDispatch::Aspect { aspect_id } => {
                methods.get(&(*aspect_id, method.to_owned())).cloned()
            }
            _ => None,
        }
        .ok_or_else(|| {
            MetelError::internal_with_code(
                InternalErrorCode::I0006,
                format!("method `{method}` is absent from the erased interface"),
            )
        })
    } else {
        match dispatch {
            MethodDispatch::Aspect { aspect_id } => runtime
                .resolve_value_type_id(&recv_type_view)
                .and_then(|tid| {
                    runtime.get_aspect_method_by_id(
                        tid,
                        *aspect_id,
                        method,
                        &receiver_target_type_args,
                    )
                })
                .or_else(|| {
                    // Structural receivers (arrays/tuples/etc.) have no type_id, so
                    // `resolve_value_type_id` above is always `None` for them --
                    // check the pattern-keyed aspect table instead (issue #272).
                    runtime_type_pattern(&recv_type_view).and_then(|pattern| {
                        runtime.get_pattern_aspect_method_by_id(&pattern, *aspect_id, method)
                    })
                })
                .or_else(|| {
                    matches!(recv_type_view, Value::Record { .. })
                        .then(|| {
                            runtime.get_record_aspect_method(
                                Some(*aspect_id),
                                method,
                                &receiver_target_type_args,
                            )
                        })
                        .flatten()
                })
                .or_else(|| {
                    runtime.get_method_for_value(
                        &recv_type_view,
                        method,
                        &receiver_target_type_args,
                    )
                }),
            MethodDispatch::Inherent | MethodDispatch::Dynamic => {
                runtime.get_method_for_value(&recv_type_view, method, &receiver_target_type_args)
            }
        }
        .or_else(|| {
            // A nominal record with no brand-keyed method of this name: a record-target
            // impl applies when its row guard holds for the value's own fields (RFC-0121 §3).
            let Value::Struct { fields, .. } = &recv_type_view else {
                return None;
            };
            // A partially moved nominal record has a static residual row. Its runtime
            // value still physically retains the moved field, so reconstructing the
            // row from `fields` here would incorrectly make a row-conditional impl
            // see that field again. For an ordinary record, the static row is equally
            // precise; only a whole nominal value needs the runtime field view.
            if matches!(
                peel_static_type_references(&static_receiver_ty),
                crate::data::types::Type::Record(_) | crate::data::types::Type::Residual { .. }
            ) {
                let aspect_id = match dispatch {
                    MethodDispatch::Aspect { aspect_id } => Some(*aspect_id),
                    _ => None,
                };
                return runtime.get_record_aspect_method(
                    aspect_id,
                    method,
                    &receiver_target_type_args,
                );
            }
            let registry =
                crate::pipeline::type_checking::type_engine::TypeDefinitionRegistry::new();
            let mut row: Vec<(String, crate::data::types::Type)> = fields
                .iter()
                .map(|(label, value)| {
                    (
                        label.clone(),
                        type_of::value_to_type(value, &registry, span),
                    )
                })
                .collect();
            row.sort_by(|a, b| crate::data::types::label_cmp(&a.0, &b.0));
            let receiver = ReceiverTypeArgs {
                names: vec![],
                tys: vec![crate::data::types::Type::Record(row)],
                prefer: impl_site.cloned(),
            };
            let aspect_id = match dispatch {
                MethodDispatch::Aspect { aspect_id } => Some(*aspect_id),
                _ => None,
            };
            runtime.get_record_aspect_method(aspect_id, method, &receiver)
        })
        .ok_or_else(|| {
            MetelError::internal_with_code(
                InternalErrorCode::I0006,
                format!("method `{method}` not found on this value"),
            )
        })
    };
    // A kind with no impl to write the `Clone` in (a `Copy` closure): the compiler provides it.
    let method_entry = match method_entry {
        Err(_) if method == "clone" && erased.is_none() => {
            if let Some(cloned) = record_clone::provided_clone(&recv_type_view) {
                return Ok(Signal::Value(cloned));
            }
            return Err(MetelError::internal_with_code(
                InternalErrorCode::I0006,
                format!("method `{method}` not found on this value"),
            ));
        }
        other => other?,
    };
    let func = method_entry.body.clone();
    match method_entry.receiver {
        Some(crate::data::ast::ReceiverKind::Ref | crate::data::ast::ReceiverKind::RefMut) => {
            let mut field_writeback: Option<FieldWriteback> = None;

            let receiver_binding = if let Some(Value::DynAspect { data, .. }) = &erased {
                let payload = receiver_payload_cell(Rc::clone(data));
                let reference =
                    match &*payload.borrow() {
                        reference @ (Value::FieldReference { .. }
                        | Value::MutFieldReference { .. }) => Some(reference.clone()),
                        _ => None,
                    };
                match reference {
                    Some(reference) => call::ReceiverBinding::Value(reference),
                    None => call::ReceiverBinding::Shared(payload),
                }
            } else {
                match receiver {
                    TypedExpr::Ident(_, binding, _, _) => {
                        match ident_rc(*binding, env, runtime).map(receiver_payload_cell) {
                            Some(cell) => call::ReceiverBinding::Shared(cell),
                            None => call::ReceiverBinding::Value(recv_type_view.clone()),
                        }
                    }
                    TypedExpr::FieldAccess { .. } => {
                        match lvalue_field_cell(receiver, env, runtime) {
                            Some((struct_cell, path, leaf_cell)) => {
                                let binding = call::ReceiverBinding::Shared(receiver_payload_cell(
                                    Rc::clone(&leaf_cell),
                                ));
                                field_writeback = Some((struct_cell, path, leaf_cell));
                                binding
                            }
                            None => receiver_cell_from_value(&recv_val)
                                .map(call::ReceiverBinding::Shared)
                                .unwrap_or(call::ReceiverBinding::Value(recv_type_view.clone())),
                        }
                    }
                    _ => receiver_cell_from_value(&recv_val)
                        .map(call::ReceiverBinding::Shared)
                        .unwrap_or(call::ReceiverBinding::Value(recv_type_view.clone())),
                }
            };

            let result = call::call_method_function(
                func,
                receiver_binding,
                arg_vals,
                Some(&static_arg_tys),
                Some(&static_receiver_ty),
                Some(expected_ret),
                type_arguments,
                span,
                runtime,
            )?;

            if let Some((struct_cell, path, leaf_cell)) = field_writeback {
                let new_val = leaf_cell.borrow().clone();
                let last = path.last().unwrap();
                let prefix = &path[..path.len() - 1];
                let mut borrow = struct_cell.borrow_mut();
                let mut cur: &mut Value = &mut borrow;
                for seg in prefix {
                    match cur {
                        Value::Struct { fields, .. } | Value::Enum { fields, .. } => {
                            cur = fields.get_mut(seg.as_str()).unwrap();
                        }
                        _ => break,
                    }
                }
                if let Value::Struct { fields, .. } | Value::Enum { fields, .. } = cur {
                    fields.insert(last.clone(), new_val);
                }
            }

            Ok(result)
        }
        Some(crate::data::ast::ReceiverKind::Value) => call::call_method_function(
            func,
            call::ReceiverBinding::Value(recv_type_view),
            arg_vals,
            Some(&static_arg_tys),
            Some(&static_receiver_ty),
            Some(expected_ret),
            type_arguments,
            span,
            runtime,
        ),
        None => Err(MetelError::internal_with_code(
            InternalErrorCode::I0006,
            format!("runtime method `{method}` is not callable with a receiver"),
        )),
    }
}

/// A callable aspect's method on a function value: the one argument is the row of the function's
/// parameters (RFC-0161 section 3), and the call is the ordinary call of that value.
fn call_function_value(
    function: Value,
    arguments: &[Value],
    static_arg_tys: &[crate::data::types::Type],
    expected_ret: &crate::data::types::Type,
    span: &Span,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    let ([Value::Record { fields, .. }], [crate::data::types::Type::Record(row)]) =
        (arguments, static_arg_tys)
    else {
        return Err(MetelError::internal_with_code(
            InternalErrorCode::I0007,
            "call: the argument of a callable aspect method is not a row",
        ));
    };
    let mut parameters = Vec::with_capacity(row.len());
    let mut types = Vec::with_capacity(row.len());
    for (label, ty) in row {
        let value = fields.get(label.as_str()).ok_or_else(|| {
            MetelError::internal_with_code(
                InternalErrorCode::I0007,
                format!("call: the argument row has no position `{label}`"),
            )
        })?;
        parameters.push(value.clone());
        types.push(ty.clone());
    }
    call::call_function(
        function,
        &parameters,
        Some(&types),
        Some(expected_ret),
        &[],
        span,
        runtime,
    )
}

/// Give a function value the signature of the expression that reads it. A named function, or an
/// instantiation of a generic one, carries none of its own, and a generic body rebuilt at run time
/// reads the types of its arguments from their values.
fn with_signature(value: Value, ty: &crate::data::types::Type) -> Value {
    match value {
        Value::Callable(RuntimeCallable::Closure(closure))
            if closure.fun_type.is_none()
                && closure.read_signature.as_ref() != Some(ty)
                && matches!(ty, crate::data::types::Type::Fun(..)) =>
        {
            let mut closure = (*closure).clone();
            closure.read_signature = Some(ty.clone());
            Value::Callable(RuntimeCallable::Closure(Rc::new(closure)))
        }
        other => other,
    }
}

/// Resolve a static-method callee's value directly by identity, without the
/// `eval_to_value`/`eval_expr` round trip through the generic `Path` arm
/// (metel-core#1107). `callee`'s own `Path` node already carries the owning
/// type's `SymbolId` on `type_id` (metel-core#1093); this is a *local* fast
/// path, not a widening of `Call::callee_id` itself, which stays
/// `SymbolId`-only (top-level fns) -- methods carry no top-level
/// identity of their own (same design as #1101's array-impl methods).
/// `None` for anything other than a 2+-segment `Path` with `type_id: Some`,
/// or when the type has no such member (a `Path` built by
/// construction-at-call-time with no identity context, or a genuinely
/// unresolved name): the caller falls back to `eval_to_value` unchanged.
fn static_method_callee_fast_path(callee: &TypedExpr, runtime: &RuntimeRegistry) -> Option<Value> {
    let TypedExpr::Path {
        segments,
        type_id: Some(id),
        aspect,
        ..
    } = callee
    else {
        return None;
    };
    if segments.len() < 2 {
        return None;
    }
    let member = segments.last().map_or("", String::as_str);
    match aspect {
        Some(aspect) => runtime.get_aspect_value_by_id(*id, aspect, member),
        None => runtime.get_type_value_by_id(*id, member),
    }
}

#[inline(never)]
fn eval_call_expr(
    callee: &TypedExpr,
    (args, order): (&[TypedExpr], &CallOrder),
    (callee_id, type_arguments): (Option<SymbolId>, &[crate::data::types::Type]),
    expected_ret: &crate::data::types::Type,
    span: &Span,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    let input = match eval_pipeline_input(order, args, env, runtime)? {
        ControlFlow::Continue(value) => value,
        ControlFlow::Break(signal) => return Ok(signal),
    };
    let func_val = if let Some(id) = callee_id {
        match runtime.get_symbol_value(id).cloned() {
            Some(value) => value,
            None if runtime.is_let_mut_def_id(id) => match eval_to_value(callee, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            },
            None => {
                return Err(MetelError::internal(format!(
                    "no runtime value registered for callable symbol {id:?}"
                )));
            }
        }
    } else if let Some(value) = static_method_callee_fast_path(callee, runtime) {
        value
    } else {
        match eval_to_value(callee, env, runtime)? {
            ControlFlow::Continue(value) => value,
            ControlFlow::Break(signal) => return Ok(signal),
        }
    };
    // metel-core#712: a Unit here can be a deferred nested fun's placeholder, called
    // before its declaration line runs. Build it now instead of failing.
    let func_val = if func_val.is_unit() {
        if let TypedExpr::Ident(_, Some(crate::identity::BindingId::Local(id)), ..) = callee {
            if let Some(f) = env.take_pending_fun(*id) {
                build_and_set_nested_fun(&f, env)?;
                env.get_local(*id).unwrap_or(Value::unit())
            } else {
                func_val
            }
        } else {
            func_val
        }
    } else {
        func_val
    };
    let arg_vals = match eval_call_arguments(order, args, input, env, runtime)? {
        ControlFlow::Continue(values) => values,
        ControlFlow::Break(signal) => return Ok(signal),
    };
    // metel-core#286: the typed argument nodes already carry their exact static types.
    // Hand them down so a generic body constructed at call time does not have to
    // re-derive them from runtime values, which loses precision an empty collection
    // cannot supply.
    let static_arg_tys: Vec<crate::data::types::Type> =
        args.iter().map(|a| a.ty().clone()).collect();
    if let Some(object) = callable_object(&func_val) {
        return call_callable_object(
            &object,
            callee.ty(),
            arg_vals,
            &static_arg_tys,
            expected_ret,
            span,
            runtime,
        );
    }
    call::call_function(
        func_val,
        &arg_vals,
        Some(&static_arg_tys),
        Some(expected_ret),
        type_arguments,
        span,
        runtime,
    )
}

/// The callable object a function value holds, through any references: a value of another type stored in
/// a slot of a written function type (RFC-0232 rule 5). `None` for a closure or a named function.
fn callable_object(value: &Value) -> Option<Value> {
    let mut value = value.clone();
    loop {
        value = match value {
            Value::Reference(cell) | Value::MutReference(cell) => cell.borrow().clone(),
            object @ Value::DynAspect { .. } => return Some(object),
            _ => return None,
        };
    }
}

/// RFC-0232 rules 1 and 2: a call through a function type that holds a callable object calls the method of
/// the aspect the callee's type names (`call`, `call_mut` or `call_once`) with the row of the arguments.
fn call_callable_object(
    object: &Value,
    callee_ty: &crate::data::types::Type,
    arguments: Vec<Value>,
    static_arg_tys: &[crate::data::types::Type],
    expected_ret: &crate::data::types::Type,
    span: &Span,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    let missing = |what: &str| {
        MetelError::internal_with_code(
            InternalErrorCode::I0006,
            format!("call: a callable object has no {what}"),
        )
    };
    let Value::DynAspect { data, methods, .. } = object else {
        unreachable!("callable_object returns an aspect object");
    };
    let Some(crate::data::types::Type::Dyn {
        aspect,
        aspect_id: Some(aspect_id),
        ..
    }) = crate::pipeline::type_checking::type_engine::function_object(peel_static_type_references(
        callee_ty,
    ))
    else {
        return Err(missing("function type to be called through"));
    };
    let method = match aspect.as_str() {
        "CallOnce" => "call_once",
        "CallMut" => "call_mut",
        _ => "call",
    };
    let entry = methods
        .get(&(aspect_id, method.to_owned()))
        .ok_or_else(|| missing(&format!("method `{method}`")))?;
    let labels = (0..arguments.len()).map(|position| position.to_string());
    let row = Value::Record {
        fields: labels.clone().zip(arguments).collect(),
        type_id: None,
    };
    let row_type =
        crate::data::types::Type::Record(labels.zip(static_arg_tys.iter().cloned()).collect());
    let receiver = match entry.receiver {
        Some(crate::data::ast::ReceiverKind::Value) => {
            call::ReceiverBinding::Value(data.borrow().clone())
        }
        _ => call::ReceiverBinding::Shared(receiver_payload_cell(Rc::clone(data))),
    };
    call::call_method_function(
        entry.body.clone(),
        receiver,
        vec![row],
        Some(std::slice::from_ref(&row_type)),
        None,
        Some(expected_ret),
        &[],
        span,
        runtime,
    )
}

#[allow(clippy::too_many_lines)]
/// # Errors
/// Returns an error if evaluating `expr` (or any subexpression) raises an
/// unhandled runtime error.
///
/// # Panics
/// Panics only on internal invariant violations (e.g. a resolved path with no
/// segments), which indicate a bug in an earlier compiler pass rather than a
/// user-reachable condition.
pub fn eval_expr(
    expr: &TypedExpr,
    env: &mut Environment,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    match expr {
        TypedExpr::Literal(lit, ty, _) => {
            use crate::data::ast::{FloatKind, IntKind};
            let val = match lit {
                // Unsuffixed int/float literals are polymorphic; their resolved type
                // is determined by context (defaulting to i64/f64 when unconstrained).
                Literal::Int(n) => match ty {
                    crate::data::types::Type::I8 => Value::I8(*n as i8),
                    crate::data::types::Type::I16 => Value::I16(*n as i16),
                    crate::data::types::Type::I32 => Value::I32(*n as i32),
                    crate::data::types::Type::U8 => Value::U8(*n as u8),
                    crate::data::types::Type::U16 => Value::U16(*n as u16),
                    crate::data::types::Type::U32 => Value::U32(*n as u32),
                    crate::data::types::Type::U64 => Value::U64(*n as u64),
                    _ => Value::I64(*n), // i64 (default) and Int alias
                },
                Literal::Float(f) => match ty {
                    crate::data::types::Type::F32 => Value::F32(*f as f32),
                    _ => Value::F64(*f), // f64 (default) and Float alias
                },
                Literal::SizedInt { value, kind } => match kind {
                    IntKind::I8 => Value::I8(*value as i8),
                    IntKind::I16 => Value::I16(*value as i16),
                    IntKind::I32 => Value::I32(*value as i32),
                    IntKind::I64 => Value::I64(*value as i64),
                    IntKind::U8 => Value::U8(*value as u8),
                    IntKind::U16 => Value::U16(*value as u16),
                    IntKind::U32 => Value::U32(*value as u32),
                    IntKind::U64 => Value::U64(*value as u64),
                },
                Literal::SizedFloat { value, kind } => match kind {
                    FloatKind::F32 => Value::F32(*value as f32),
                    FloatKind::F64 => Value::F64(*value),
                },
                Literal::Char(c) => Value::Char(*c),
                Literal::Boolean(b) => Value::Boolean(*b),
                Literal::Str(s) => Value::Str(s.clone()),
                Literal::Unit => Value::unit(),
            };
            Ok(Signal::Value(val))
        }

        TypedExpr::Ident(name, binding, ty, _span) => {
            // Resolve by frozen identity first (metel-core#1052b): a lexical
            // local through the id-indexed frame, a global through the
            // `SymbolId` value registry. `std_core_lookup` remains the
            // fallback for a builtin name and for a `None` binding
            // (metel-core#1054 deleted the name-map fallback these arms used
            // to also try).
            match binding {
                Some(crate::identity::BindingId::Local(id)) => {
                    if let Some(val) = env.get_local(*id) {
                        return Ok(Signal::Value(with_signature(val, ty)));
                    }
                }
                Some(crate::identity::BindingId::Global(sym)) => {
                    // A top-level `let` / `var` has a live cell in the global
                    // slot table; every other global — `fn`, constructor,
                    // imported name — is a stable registered value.
                    if let Some(cell) = runtime.global_slot(*sym) {
                        return Ok(Signal::Value(cell.borrow().clone()));
                    }
                    if let Some(val) = runtime.get_symbol_value(*sym).cloned() {
                        return Ok(Signal::Value(with_signature(val, ty)));
                    }
                }
                None => {}
            }
            match std_core_lookup(name, runtime) {
                Some(val) => Ok(Signal::Value(val)),
                None => Err(MetelError::internal_with_code(
                    InternalErrorCode::I0003,
                    format!("undefined variable `{name}`"),
                )),
            }
        }

        TypedExpr::Path {
            segments,
            type_id,
            variant_id,
            aspect,
            ..
        } => {
            // Unit enum variant: `Colour::Red` → Value::Enum { name: "Colour", variant: "Red", fields: {} }
            // A single-segment path is treated as an ident lookup.
            if segments.len() == 1 {
                let name = &segments[0];
                match std_core_lookup(name, runtime) {
                    Some(val) => Ok(Signal::Value(val)),
                    None => Err(MetelError::internal_with_code(
                        InternalErrorCode::I0003,
                        format!("undefined variable `{name}`"),
                    )),
                }
            } else {
                // metel-core#1093: identity-first — resolve the owning type by
                // its carried SymbolId, skipping the name string lookup, before
                // falling back to the name-based path unchanged. No name-map
                // fallback remains (metel-core#1054).
                let member = segments.last().map_or("", String::as_str);
                if let (Some(id), Some(aspect)) = (type_id, aspect) {
                    return runtime
                        .get_aspect_value_by_id(*id, aspect, member)
                        .map(Signal::Value)
                        .ok_or_else(|| {
                            MetelError::internal(format!(
                                "no aspect implementation supplies `{}`",
                                segments.join("::")
                            ))
                        });
                }
                if let Some(val) = type_id
                    .and_then(|id| runtime.get_type_value_by_id(id, member))
                    .or_else(|| runtime.resolve_path_value(segments))
                {
                    return Ok(Signal::Value(val));
                }
                let name = segments[segments.len() - 2].clone();
                let variant = segments[segments.len() - 1].clone();
                Ok(Signal::Value(Value::Enum {
                    name,
                    // This path's own `type_id`/`variant_id` (already resolved
                    // above, e.g. for a tuple-variant constructor referenced
                    // bare) carry straight onto the value (metel-core#1128);
                    // `None` only when no resolver context was ever available.
                    type_id: *type_id,
                    variant,
                    variant_id: *variant_id,
                    fields: HashMap::new(),
                }))
            }
        }

        TypedExpr::Array(elems, _, _) => {
            let mut vals = Vec::with_capacity(elems.len());
            for e in elems {
                let value = match eval_to_value(e, env, runtime)? {
                    ControlFlow::Continue(value) => value,
                    ControlFlow::Break(signal) => return Ok(signal),
                };
                vals.push(value);
            }
            Ok(Signal::Value(Value::Array(Rc::new(RefCell::new(vals)))))
        }

        TypedExpr::RecordLiteral {
            fields,
            spread,
            ty,
            span,
            ..
        } => {
            let mut values = HashMap::with_capacity(fields.len());
            let mut spread_value = None;
            let spread_index = spread.as_ref().map_or(usize::MAX, |(_, index)| *index);
            for index in 0..=fields.len() {
                if index == spread_index
                    && let Some((expr, _)) = spread
                {
                    let value = match eval_to_value(expr, env, runtime)? {
                        ControlFlow::Continue(value) => value,
                        ControlFlow::Break(signal) => return Ok(signal),
                    };
                    spread_value = Some(value);
                }
                let Some((name, expr)) = fields.get(index) else {
                    continue;
                };
                let value = match eval_to_value(expr, env, runtime)? {
                    ControlFlow::Continue(value) => value,
                    ControlFlow::Break(signal) => return Ok(signal),
                };
                values.insert(name.clone(), value);
            }
            if let Some(value) = spread_value {
                let value = record_value_for_spread(value, span)?;
                let (Value::Record {
                    fields: spread_fields,
                    ..
                }
                | Value::Struct {
                    fields: spread_fields,
                    ..
                }) = value
                else {
                    return Err(MetelError::internal("record spread was not a record"));
                };
                // RFC-0191: a written label the spread also has replaces the spread's field, whose
                // old value is dropped, so the spread supplies only the labels not written.
                for (label, value) in spread_fields {
                    values.entry(label).or_insert(value);
                }
            }
            let type_id = match ty {
                crate::data::types::Type::Named(_, _, id) => id.get(),
                _ => None,
            };
            Ok(Signal::Value(Value::Record {
                fields: values,
                type_id,
            }))
        }

        TypedExpr::RepeatArray(elem, n, _, _) => {
            let val = match eval_to_value(elem, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let vals = (0..*n).map(|_| val.clone()).collect::<Vec<_>>();
            Ok(Signal::Value(Value::Array(Rc::new(RefCell::new(vals)))))
        }

        TypedExpr::BinOp(lhs, op, rhs, _, span) => {
            // Short-circuit logical ops before evaluating rhs.
            if matches!(op, BinOp::And) {
                let l = match eval_to_value(lhs, env, runtime)? {
                    ControlFlow::Continue(value) => value,
                    ControlFlow::Break(signal) => return Ok(signal),
                };
                return match l {
                    Value::Boolean(false) => Ok(Signal::Value(Value::Boolean(false))),
                    Value::Boolean(true) => eval_expr(rhs, env, runtime),
                    _ => Err(MetelError::internal(
                        "&&: expected boolean (typechecker should have caught this)",
                    )),
                };
            }
            if matches!(op, BinOp::Or) {
                let l = match eval_to_value(lhs, env, runtime)? {
                    ControlFlow::Continue(value) => value,
                    ControlFlow::Break(signal) => return Ok(signal),
                };
                return match l {
                    Value::Boolean(true) => Ok(Signal::Value(Value::Boolean(true))),
                    Value::Boolean(false) => eval_expr(rhs, env, runtime),
                    _ => Err(MetelError::internal(
                        "||: expected boolean (typechecker should have caught this)",
                    )),
                };
            }

            let lv = match eval_to_value(lhs, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let rv = match eval_to_value(rhs, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            lvalue::eval_binop(op, lv, rv, span)
        }

        TypedExpr::RefTemp { init, mutable, .. } => {
            // Temporary lifetime extension: `init` has no addressable place of its
            // own, so materialize it into a fresh, independent cell rather than
            // sharing storage with anything — nothing else can ever reach this cell,
            // by construction (the typechecker only emits this node for a non-lvalue
            // operand).
            //
            // `init` can diverge (`&(return x)`, `&(break x)`) the same as any other
            // subexpression position, so its Signal must be checked before assuming
            // it produced a plain Value — propagate a control-flow signal upward
            // rather than force it through `into_value()`.
            let signal = eval_expr(init, env, runtime)?;
            let v = match signal {
                Signal::Value(v) => v,
                other => return Ok(other),
            };
            let cell = Rc::new(RefCell::new(v));
            Ok(Signal::Value(if *mutable {
                Value::MutReference(cell)
            } else {
                Value::Reference(cell)
            }))
        }

        TypedExpr::UnaryOp(op, operand, _, span) => {
            match op {
                // RFC-0110 §6: `&*p` is a *reborrow* — it must share the referent's
                // storage, not snapshot it into a fresh cell the way an lvalue *path*
                // does. Handled before the general path arm below for that reason.
                UnaryOp::Ref if matches!(&**operand, TypedExpr::UnaryOp(UnaryOp::Deref, ..)) => {
                    let TypedExpr::UnaryOp(_, inner, _, _) = &**operand else {
                        unreachable!()
                    };
                    let inner = match eval_to_value(inner, env, runtime)? {
                        ControlFlow::Continue(value) => value,
                        ControlFlow::Break(signal) => return Ok(signal),
                    };
                    return match inner {
                        Value::Reference(rc) | Value::MutReference(rc) => {
                            Ok(Signal::Value(Value::Reference(rc)))
                        }
                        // A reborrow of a *path* reference must carry the root+path
                        // through, not re-wrap it in a cell — re-wrapping produced a
                        // `Reference(Rc(FieldReference))` whose single-layer deref
                        // yielded the inner reference instead of the referent.
                        // `&var` reborrowed as `&` downgrades to shared.
                        Value::FieldReference { root, path }
                        | Value::MutFieldReference { root, path } => {
                            Ok(Signal::Value(Value::FieldReference { root, path }))
                        }
                        other => Ok(Signal::Value(Value::Reference(Rc::new(RefCell::new(
                            other,
                        ))))),
                    };
                }
                UnaryOp::RefMut if matches!(&**operand, TypedExpr::UnaryOp(UnaryOp::Deref, ..)) => {
                    let TypedExpr::UnaryOp(_, inner, _, _) = &**operand else {
                        unreachable!()
                    };
                    let inner = match eval_to_value(inner, env, runtime)? {
                        ControlFlow::Continue(value) => value,
                        ControlFlow::Break(signal) => return Ok(signal),
                    };
                    return match inner {
                        Value::MutReference(rc) => Ok(Signal::Value(Value::MutReference(rc))),
                        Value::MutFieldReference { root, path } => {
                            Ok(Signal::Value(Value::MutFieldReference { root, path }))
                        }
                        other => Err(MetelError::internal_with_code(
                            InternalErrorCode::I0003,
                            format!("cannot take `&var` through a shared reference: {other:?}"),
                        )),
                    };
                }
                UnaryOp::Ref => {
                    return match &**operand {
                        TypedExpr::Ident(_, binding, _, _) => {
                            if let Some(rc) = ident_rc(*binding, env, runtime) {
                                return Ok(Signal::Value(Value::Reference(rc)));
                            }
                            // A function item has no cell of its own: the reference is to a copy of
                            // its value, which nothing can change.
                            Ok(match eval_to_value(operand, env, runtime)? {
                                ControlFlow::Continue(value) => {
                                    Signal::Value(Value::Reference(Rc::new(RefCell::new(value))))
                                }
                                ControlFlow::Break(signal) => signal,
                            })
                        }
                        other if is_lvalue_path_typed(other) => {
                            let (root_name, root_binding, path) =
                                match build_mut_path(other, env, runtime, span)? {
                                    ControlFlow::Continue(path) => path,
                                    ControlFlow::Break(signal) => return Ok(signal),
                                };
                            let root = ident_rc(root_binding, env, runtime).ok_or_else(|| {
                                MetelError::internal_with_code(
                                    InternalErrorCode::I0003,
                                    format!("undefined variable `{root_name}`"),
                                )
                            })?;
                            Ok(Signal::Value(Value::FieldReference { root, path }))
                        }
                        _ => Err(MetelError::internal(
                            "address-of requires an addressable lvalue (identifier, field access, tuple access, or array index)",
                        )),
                    };
                }
                UnaryOp::RefMut => {
                    return match &**operand {
                        TypedExpr::Ident(name, binding, _, _) => ident_rc(*binding, env, runtime)
                            .map(|rc| Signal::Value(Value::MutReference(rc)))
                            .ok_or_else(|| {
                                MetelError::internal_with_code(
                                    InternalErrorCode::I0003,
                                    format!("undefined variable `{name}`"),
                                )
                            }),
                        other if is_lvalue_path_typed(other) => {
                            let (root_name, root_binding, path) =
                                match build_mut_path(other, env, runtime, span)? {
                                    ControlFlow::Continue(path) => path,
                                    ControlFlow::Break(signal) => return Ok(signal),
                                };
                            let root = ident_rc(root_binding, env, runtime).ok_or_else(|| {
                                MetelError::internal_with_code(
                                    InternalErrorCode::I0003,
                                    format!("undefined variable `{root_name}`"),
                                )
                            })?;
                            Ok(Signal::Value(Value::MutFieldReference { root, path }))
                        }
                        _ => Err(MetelError::internal(
                            "mutable address-of requires an addressable lvalue",
                        )),
                    };
                }
                // RFC-0248: the argument a final `..` leaves to the callee's default.
                UnaryOp::Omitted => return Ok(Signal::Value(Value::absent())),
                _ => {}
            }
            let v = match eval_to_value(operand, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let result = match (op, v) {
                (UnaryOp::Neg, Value::I64(n)) => Value::I64(n.wrapping_neg()),
                (UnaryOp::Neg, Value::I8(n)) => Value::I8(n.wrapping_neg()),
                (UnaryOp::Neg, Value::I16(n)) => Value::I16(n.wrapping_neg()),
                (UnaryOp::Neg, Value::I32(n)) => Value::I32(n.wrapping_neg()),
                (UnaryOp::Neg, Value::F64(f)) => Value::F64(-f),
                (UnaryOp::Neg, Value::F32(f)) => Value::F32(-f),
                (UnaryOp::Not, Value::Boolean(b)) => Value::Boolean(!b),
                // RFC-0248: the prologue's test of a borrowed parameter.
                (UnaryOp::Absent, Value::Reference(rc) | Value::MutReference(rc)) => {
                    Value::Boolean(rc.borrow().is_absent())
                }
                (UnaryOp::Absent, _) => {
                    return Err(MetelError::internal(
                        "a parameter's absence test expects a borrowed parameter",
                    ));
                }
                (UnaryOp::Deref, Value::Reference(rc) | Value::MutReference(rc)) => {
                    rc.borrow().clone()
                }
                (
                    UnaryOp::Deref,
                    Value::FieldReference { root, path } | Value::MutFieldReference { root, path },
                ) => read_path(&root.borrow(), &path, span)?,
                (UnaryOp::Neg, _) => {
                    return Err(MetelError::internal(
                        "unary `-`: expected numeric type (typechecker should have caught this)",
                    ));
                }
                (UnaryOp::Not, _) => {
                    return Err(MetelError::internal(
                        "unary `!`: expected boolean (typechecker should have caught this)",
                    ));
                }
                (UnaryOp::Deref, _) => {
                    return Err(MetelError::internal(
                        "unary `*`: expected pointer (typechecker should have caught this)",
                    ));
                }
                _ => unreachable!("Ref/RefMut handled above"),
            };
            Ok(Signal::Value(result))
        }

        TypedExpr::Cast {
            expr: inner,
            target_type,
            ty,
            span,
        } => {
            let v = match eval_to_value(inner, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            // Dispatch through From impl using the full aspect-signature key
            // "Target::From<Source>::from", then fall back to "Target::from"
            // (used by built-in Int::from / Float::from which have no type arg).
            if let crate::data::ast::TypeExpr::Named(target_name, _, _) = target_type {
                // Prefer the cast's own resolved target identity (metel-core#1054):
                // two modules can each declare a same-named type with its own
                // From impl, and target_type's bare spelling has no module
                // context here to disambiguate them -- ty's own NominalId (set
                // the same way any written type annotation's is, #1129)
                // does. Falls back to the name-based lookup only when no
                // identity rode along (e.g. a block-local type, or a value
                // reconstructed with no resolver context).
                let target_id = match ty {
                    crate::data::types::Type::Named(_, _, id) => id.get(),
                    _ => None,
                };
                let from_fn = runtime_type_name(&v).and_then(|source| {
                    target_id
                        .and_then(|id| runtime.get_from_method_by_id(id, source))
                        .or_else(|| runtime.get_from_method(target_name, source))
                });
                if let Some(f) = from_fn {
                    return call::call_function(
                        Value::Callable(f.body),
                        &[v],
                        None,
                        None,
                        &[],
                        span,
                        runtime,
                    );
                }
            }
            // Identity cast fallback (same type, no from registered).
            Ok(Signal::Value(v))
        }

        TypedExpr::Index {
            object,
            index,
            span,
            ..
        } => {
            let arr = match eval_to_value(object, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let arr = match deref_value(&arr, span)? {
                Some(value) => value,
                None => arr,
            };
            let idx = match eval_to_value(index, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let i: usize = match idx {
                Value::U64(u) => u as usize,
                _ => {
                    return Err(MetelError::internal(
                        "index: expected u64 index (typechecker should have caught this)",
                    ));
                }
            };
            match arr {
                Value::Array(rc) => {
                    let borrowed = rc.borrow();
                    if i >= borrowed.len() {
                        Err(MetelError::panic(
                            RuntimeErrorCode::R0004,
                            format!("index {i} out of bounds (len {})", borrowed.len()),
                            span,
                        ))
                    } else {
                        Ok(Signal::Value(borrowed[i].clone()))
                    }
                }
                _ => Err(MetelError::internal(
                    "index: expected Array (typechecker should have caught this)",
                )),
            }
        }

        TypedExpr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            match eval_expr(condition, env, runtime)? {
                Signal::Value(Value::Boolean(true)) => eval_block(then_branch, env, runtime),
                Signal::Value(Value::Boolean(false)) => match else_branch {
                    Some(branch) => eval_block(branch, env, runtime),
                    None => Ok(Signal::Value(Value::unit())),
                },
                Signal::Value(_) => Err(MetelError::internal(
                    "if: expected boolean condition (typechecker should have caught this)",
                )),
                other => Ok(other), // propagate Return from condition
            }
        }

        TypedExpr::Loop { body, .. } => loop {
            match eval_block(body, env, runtime)? {
                Signal::Value(_) | Signal::Continue => {}
                Signal::Break(val) => return Ok(Signal::Value(val)),
                Signal::Return(v) => return Ok(Signal::Return(v)),
            }
        },

        TypedExpr::Match(m) => {
            // RFC-0108: a reference-typed scrutinee matches against the referent's
            // patterns — unwrap any reference layers before matching, using the same
            // `deref_value` helper method dispatch already uses. `match_pattern` then
            // only ever sees a plain value, exactly as before.
            let scrutinee_raw = match eval_to_value(&m.scrutinee, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            let scrutinee = deref_value(&scrutinee_raw, &m.span)?.unwrap_or(scrutinee_raw);
            for arm in &m.arms {
                let mut bindings: Vec<pattern::PatternBinding> = Vec::new();
                if !pattern::match_pattern(&arm.pattern, &scrutinee, &mut bindings) {
                    continue;
                }
                // Evaluate the guard (if any) in a scope that includes pattern bindings.
                if let Some(guard) = &arm.guard {
                    env.push_scope();
                    for (_name, id, v) in &bindings {
                        env.define_binding(*id, v.clone());
                    }
                    let guard_val = match eval_to_value(guard, env, runtime)? {
                        ControlFlow::Continue(value) => value,
                        ControlFlow::Break(signal) => {
                            env.pop_scope();
                            return Ok(signal);
                        }
                    };
                    env.pop_scope();
                    match guard_val {
                        Value::Boolean(true) => {}
                        Value::Boolean(false) => continue,
                        _ => {
                            return Err(MetelError::internal(
                                "match guard: expected boolean (typechecker should have caught this)",
                            ));
                        }
                    }
                }
                // Execute the arm body in a scope with pattern bindings.
                env.push_scope();
                for (_name, id, v) in bindings {
                    env.define_binding(id, v);
                }
                let result = eval_block(&arm.body, env, runtime);
                env.pop_scope();
                return result;
            }
            Err(MetelError::internal_with_code(
                InternalErrorCode::I0004,
                "match: no arm matched scrutinee",
            ))
        }

        // RFC-0078 §3.3: inhabited-singleton coercion. No runtime tag check is
        // needed — the typecheck-time uninhabited-variant exemption that licenses
        // this node guarantees no other variant could ever have been constructed.
        TypedExpr::RowCoerce { inner, .. } => {
            let value = match eval_to_value(inner, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            match value {
                Value::Struct { fields, .. } | Value::Record { fields, .. } => {
                    Ok(Signal::Value(Value::Record {
                        fields,
                        type_id: None,
                    }))
                }
                _ => Err(MetelError::internal("row coercion on non-record value")),
            }
        }
        TypedExpr::SingletonCoerce { inner, field, .. } => {
            let value = match eval_to_value(inner, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            match value {
                Value::Enum { mut fields, .. } => {
                    fields.remove(field).map(Signal::Value).ok_or_else(|| {
                        MetelError::internal(format!("singleton coercion: missing field `{field}`"))
                    })
                }
                _ => Err(MetelError::internal("singleton coercion on non-enum value")),
            }
        }

        // RFC-0008 §6: implicit coercion to `dyn Aspect`. Everything that could
        // reject this was already checked at construction time (object safety by
        // `ty_at`'s `TypeExpr::DynAspect` arm; `inner`'s type satisfying the
        // aspect by `maybe_dyn_coerce`) — nothing left to check here, just wrap.
        TypedExpr::DynCoerce {
            inner,
            aspect_id,
            methods,
            ty,
            ..
        } => {
            let value = match eval_to_value(inner, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            pack_erased_value(
                value,
                inner.ty(),
                ty,
                *aspect_id,
                methods,
                expr.span(),
                runtime,
            )
            .map(Signal::Value)
        }

        // Issue #229: `return`/`break`/`continue` as expressions. Mechanical
        // port of the former `eval_stmt` bodies -- `eval_block`/`TypedExpr::If`/
        // `TypedExpr::Loop` already thread arbitrary `Signal`s transparently.
        TypedExpr::Return(r) => {
            let val = match &r.value {
                Some(e) => match eval_to_value(e, env, runtime)? {
                    ControlFlow::Continue(value) => value,
                    ControlFlow::Break(signal) => return Ok(signal),
                },
                None => Value::unit(),
            };
            Ok(Signal::Return(val))
        }
        TypedExpr::Break(b) => {
            let val = match &b.value {
                Some(e) => match eval_to_value(e, env, runtime)? {
                    ControlFlow::Continue(value) => value,
                    ControlFlow::Break(signal) => return Ok(signal),
                },
                None => Value::unit(),
            };
            Ok(Signal::Break(val))
        }
        TypedExpr::Continue(_) => Ok(Signal::Continue),

        TypedExpr::Assign {
            target,
            op,
            value,
            span,
            ..
        } => eval_assign_expr(target, op, value, span, env, runtime),

        TypedExpr::StructLiteral {
            path,
            fields,
            type_id,
            variant_id,
            ..
        } => eval_struct_literal_expr(path, fields, *type_id, *variant_id, env, runtime),

        TypedExpr::FieldAccess {
            object,
            field,
            span,
            ..
        } => {
            let mut val = match eval_to_value(object, env, runtime)? {
                ControlFlow::Continue(value) => value,
                ControlFlow::Break(signal) => return Ok(signal),
            };
            if let Some(deref) = deref_value(&val, span)? {
                val = deref;
            }
            let (Value::Record { fields, .. }
            | Value::Struct { fields, .. }
            | Value::Enum { fields, .. }) = &val
            else {
                return Err(MetelError::internal(
                    "field access on non-record/struct/enum (typechecker should have caught this)",
                ));
            };
            fields
                .get(field)
                .cloned()
                .map(Signal::Value)
                .ok_or_else(|| {
                    MetelError::internal_with_code(
                        InternalErrorCode::I0005,
                        format!("no field `{field}` on value"),
                    )
                })
        }

        TypedExpr::MethodCall {
            receiver,
            method,
            args,
            order,
            ty,
            dispatch,
            impl_site,
            type_arguments,
            span,
        } => eval_method_call_expr(
            receiver,
            method,
            args,
            order,
            dispatch,
            (impl_site.as_ref(), type_arguments),
            ty,
            span,
            env,
            runtime,
        ),

        TypedExpr::Call {
            callee,
            args,
            order,
            ty,
            callee_id,
            type_arguments,
            span,
        } => eval_call_expr(
            callee,
            (args, order),
            (*callee_id, type_arguments),
            ty,
            span,
            env,
            runtime,
        ),

        TypedExpr::Closure {
            captures,
            capture_ids,
            capture_inits,
            call_mutation,
            params,
            param_ids,
            body,
            ty,
            span,
            ..
        } => {
            let captured = if capture_inits.iter().any(Option::is_some) {
                // RFC-0273: the items take effect in the written order, and an initializer that leaves the
                // enclosing code (`?`, `return`, `break`) creates no closure.
                match capture_closure_in_order(env, captures, capture_ids, capture_inits, runtime)?
                {
                    ControlFlow::Continue(captured) => captured,
                    ControlFlow::Break(signal) => return Ok(signal),
                }
            } else {
                env.capture_closure(captures, capture_ids, span)?
            };
            Ok(Signal::Value(Value::Callable(RuntimeCallable::Closure(
                Rc::new(ClosureValue {
                    name: None,
                    captures: captures.clone(),
                    capture_ids: capture_ids.clone(),
                    capture_types: vec![],
                    params: params.clone(),
                    param_ids: param_ids.clone(),
                    body: ClosureBody::Typed(body.clone()),
                    captured,
                    call_mutation: *call_mutation,
                    in_call: Cell::new(false),
                    type_ctx: None,
                    generic_method_scheme: None,
                    scheme_id: None,
                    fun_type: Some(ty.clone()),
                    read_signature: None,
                }),
            ))))
        }

        TypedExpr::GenericClosure {
            name,
            scheme_id,
            captures,
            capture_ids,
            capture_types,
            capture_inits,
            call_mutation,
            params,
            param_ids,
            body,
            span,
            ..
        } => {
            let captured = if capture_inits.iter().any(Option::is_some) {
                match capture_closure_in_order(env, captures, capture_ids, capture_inits, runtime)?
                {
                    ControlFlow::Continue(captured) => captured,
                    ControlFlow::Break(signal) => return Ok(signal),
                }
            } else {
                env.capture_closure(captures, capture_ids, span)?
            };
            Ok(Signal::Value(Value::Callable(RuntimeCallable::Closure(
                Rc::new(ClosureValue {
                    name: name.clone(),
                    captures: captures.clone(),
                    capture_ids: capture_ids.clone(),
                    capture_types: capture_types.clone(),
                    params: params.clone(),
                    param_ids: param_ids.clone(),
                    body: ClosureBody::Untyped(body.clone()),
                    captured,
                    call_mutation: *call_mutation,
                    in_call: Cell::new(false),
                    type_ctx: env.type_ctx.clone(),
                    generic_method_scheme: None,
                    scheme_id: *scheme_id,
                    fun_type: None,
                    read_signature: None,
                }),
            ))))
        }
    }
}

#[cfg(test)]
mod frame_tests {
    //! metel-core#1052b/#1054 -- the id-indexed activation frame, the sole
    //! binding store since `Environment.scopes` (the legacy name map) was
    //! deleted.

    use super::{Environment, Value};
    use crate::identity::LocalId;
    use std::rc::Rc;

    fn as_i64(v: Option<Value>) -> Option<i64> {
        match v {
            Some(Value::I64(n)) => Some(n),
            _ => None,
        }
    }

    // arch-verifies: ["arch.evaluation.requirement-1"]
    #[test]
    fn define_binding_is_readable_by_local_id() {
        let mut env = Environment::new();
        let id = LocalId(0x1234);
        env.define_binding(Some(id), Value::I64(7));
        assert_eq!(as_i64(env.get_local(id)), Some(7));
    }

    // arch-verifies: ["arch.evaluation.requirement-1"]
    #[test]
    fn a_binding_with_no_id_is_simply_not_stored() {
        // metel-core#1054: `id: None` means identity allocation had nothing
        // to stamp for this binding site -- with no name-map fallback left,
        // the binding is dropped rather than fabricating a slot for it.
        let mut env = Environment::new();
        env.define_binding(None, Value::I64(1));
        assert!(env.get_local(LocalId(0x9999)).is_none());
    }

    // arch-verifies: ["arch.evaluation.requirement-1"]
    #[test]
    fn distinct_local_ids_do_not_alias() {
        // Two bindings at different lexical paths hash to different
        // `LocalId`s and keep independent frame slots.
        let mut env = Environment::new();
        let outer = LocalId(1);
        let inner = LocalId(2);
        env.define_binding(Some(outer), Value::I64(10));
        env.define_binding(Some(inner), Value::I64(20));
        assert_eq!(as_i64(env.get_local(outer)), Some(10));
        assert_eq!(as_i64(env.get_local(inner)), Some(20));
    }

    #[test]
    fn capture_clone_starts_with_an_empty_frame() {
        // A capture snapshot's frame is intentionally empty -- #1052b-2
        // threads `capture_ids` through `capture_closure`/
        // `capture_closure_copy` so captures land in it directly, rather
        // than this snapshot pre-populating every currently-visible binding.
        let mut env = Environment::new();
        let id = LocalId(42);
        env.define_binding(Some(id), Value::I64(5));
        let snapshot = env.capture_clone();
        assert!(snapshot.get_local(id).is_none());
    }

    #[test]
    fn capture_closure_installs_captures_in_the_frame_by_enclosing_id() {
        // metel-core#1052b-2: a closure body's reference to a captured variable
        // resolves to the *enclosing* binding's `LocalId`, so that id keys the
        // capture cell in the closure environment's frame.
        use crate::data::ast::{CaptureSpec, Span};
        let mut outer = Environment::new();
        let n_id = LocalId(7);
        outer.define_binding(Some(n_id), Value::I64(3));
        let sp = Span::new(0, 0, "t");
        let caps = vec![CaptureSpec::Clone {
            name: "n".to_string(),
            span: sp.clone(),
        }];
        let closure_env = outer.capture_closure(&caps, &[Some(n_id)], &sp).unwrap();
        assert_eq!(as_i64(closure_env.get_local(n_id)), Some(3));
    }

    #[test]
    fn capture_closure_copy_installs_a_clone_capture_by_id() {
        // metel-core#1096: capture_closure_copy's Owned/Clone reinstallation
        // re-derives the cell straight from the capture's own LocalId in
        // `self` -- the only source since #1054 deleted the name map it used
        // to also fall back to.
        use crate::data::ast::{CaptureSpec, Span};
        let mut outer = Environment::new();
        let n_id = LocalId(9);
        outer.define_binding(Some(n_id), Value::I64(3));
        let sp = Span::new(0, 0, "t");
        let caps = vec![CaptureSpec::Clone {
            name: "n".to_string(),
            span: sp,
        }];
        let copied = outer.capture_closure_copy(&caps, &[Some(n_id)]);
        assert_eq!(as_i64(copied.get_local(n_id)), Some(3));
    }

    #[test]
    fn mut_ref_capture_shares_one_cell_with_the_source() {
        // A `&var` capture re-points the closure's frame slot at the exact
        // same `Rc` cell the source binding holds -- not a copy -- so a
        // mutation through either side is visible through the other.
        use crate::data::ast::{CaptureSpec, Span};
        let mut outer = Environment::new();
        let n_id = LocalId(8);
        outer.define_binding(Some(n_id), Value::I64(0));
        let sp = Span::new(0, 0, "t");
        let caps = vec![CaptureSpec::MutRef {
            name: "n".to_string(),
            span: sp.clone(),
        }];
        let closure_env = outer.capture_closure(&caps, &[Some(n_id)], &sp).unwrap();
        assert!(Rc::ptr_eq(
            &outer.get_local_rc(n_id).unwrap(),
            &closure_env.get_local_rc(n_id).unwrap()
        ));
        assert!(closure_env.set_local(n_id, Value::I64(42)));
        assert_eq!(as_i64(outer.get_local(n_id)), Some(42));
    }

    #[test]
    fn ident_rc_resolves_by_identity_only() {
        // `&x` / `&var x` resolves the frame cell for a local binding by its
        // LocalId. No name-map fallback remains (metel-core#1054): a `None`
        // binding, or an id with no frame entry, resolves to `None`.
        use super::{RuntimeRegistry, ident_rc};
        use crate::identity::BindingId;

        let mut env = Environment::new();
        let id = LocalId(99);
        env.define_binding(Some(id), Value::I64(3));
        let runtime = RuntimeRegistry::new();
        let cell = ident_rc(Some(BindingId::Local(id)), &env, &runtime).expect("resolves by id");
        assert_eq!(as_i64(Some(cell.borrow().clone())), Some(3));

        assert!(ident_rc(None, &env, &runtime).is_none());
        assert!(ident_rc(Some(BindingId::Local(LocalId(0xdead))), &env, &runtime).is_none());
    }

    #[test]
    fn lvalue_field_cell_resolves_a_nested_receiver_root_by_id_without_the_name_map() {
        // metel-core#1113: a `&var self` method call through a chained field
        // access (`pair.a.tick()`) resolves its writeback root by LocalId,
        // not by a name-map lookup -- put the struct in the frame only (no
        // `define`/`define_binding` name-map entry for "pair" at all) and
        // confirm the receiver still resolves, and that the returned cell is
        // the *same* cell the frame holds (aliased, so a write through it is
        // observed by later reads), not a disconnected clone.
        use super::{RuntimeRegistry, lvalue_field_cell};
        use crate::data::ast::Span;
        use crate::data::typed_ast::TypedExpr;
        use crate::data::types::Type;
        use crate::identity::BindingId;
        use std::cell::RefCell;
        use std::collections::HashMap;
        use std::rc::Rc;

        let mut env = Environment::new();
        let id = LocalId(7);
        let mut fields = HashMap::new();
        fields.insert("value".to_string(), Value::I64(3));
        let struct_val = Value::Struct {
            name: "Counter".to_string(),
            type_id: None,
            fields,
        };
        env.frame.insert(id, Rc::new(RefCell::new(struct_val)));

        let sp = Span::new(0, 0, "t");
        let receiver = TypedExpr::FieldAccess {
            object: Box::new(TypedExpr::Ident(
                "pair".to_string(),
                Some(BindingId::Local(id)),
                Type::unit(),
                sp.clone(),
            )),
            field: "value".to_string(),
            field_id: None,
            ty: Type::I64,
            span: sp,
        };

        let runtime = RuntimeRegistry::new();
        let (struct_cell, path, leaf_cell) = lvalue_field_cell(&receiver, &env, &runtime)
            .expect("resolves the receiver root by LocalId alone, no name-map entry exists");
        assert_eq!(path, vec!["value".to_string()]);
        assert_eq!(as_i64(Some(leaf_cell.borrow().clone())), Some(3));
        assert!(
            Rc::ptr_eq(&struct_cell, &env.get_local_rc(id).unwrap()),
            "struct_cell must alias the frame's own cell, not a disconnected clone"
        );
    }

    #[test]
    fn set_local_mutates_the_shared_cell_in_place() {
        // The write must land in the same cell any alias of it (e.g. a
        // capture) observes — replacing the map entry instead would silently
        // desync anything still holding the old cell (metel-core#1052b).
        let mut env = Environment::new();
        let id = LocalId(7);
        env.define_binding(Some(id), Value::I64(1));
        let aliased_cell = env.get_local_rc(id).expect("the binding has a frame cell");

        assert!(env.set_local(id, Value::I64(2)));
        assert_eq!(as_i64(env.get_local(id)), Some(2));
        assert_eq!(as_i64(Some(aliased_cell.borrow().clone())), Some(2));

        assert!(!env.set_local(LocalId(8), Value::I64(99)));
    }
}

#[cfg(test)]
mod architecture_evidence_tests {
    //! Targeted evidence for `arch.evaluation.*` claims that integration
    //! fixtures only exercise indirectly.

    use super::{
        Environment, RuntimeCallable, RuntimeMethod, RuntimeRegistry, RuntimeSignature, Value,
        pop_frame, push_frame,
    };
    use crate::data::ast::Span;
    use crate::data::error::MetelError;
    use crate::identity::LocalId;
    use crate::identity::symbols::{SymbolId, SymbolTable};
    use std::cell::RefCell;
    use std::rc::Rc;

    /// `N` distinct ids, interned through the public table as the resolver would.
    fn symbols<const N: usize>() -> [SymbolId; N] {
        let mut table = SymbolTable::new();
        std::array::from_fn(|i| {
            table.intern(
                &[],
                crate::identity::symbols::Namespace::Value,
                &format!("sym{i}"),
            )
        })
    }

    fn array(items: &[i64]) -> Rc<RefCell<Vec<Value>>> {
        Rc::new(RefCell::new(items.iter().map(|n| Value::I64(*n)).collect()))
    }

    fn first_of(value: &Value) -> i64 {
        match value {
            Value::Array(items) => match items.borrow()[0] {
                Value::I64(n) => n,
                _ => panic!("expected an i64 element"),
            },
            _ => panic!("expected an array"),
        }
    }

    // arch-verifies: ["arch.evaluation.requirement-5"]
    #[test]
    fn define_binding_deep_clones_arrays() {
        let source = array(&[1, 2, 3]);
        let mut env = Environment::new();
        let id = LocalId(1);
        env.define_binding(Some(id), Value::Array(Rc::clone(&source)));
        source.borrow_mut()[0] = Value::I64(99);
        assert_eq!(
            first_of(&env.get_local(id).unwrap()),
            1,
            "the binding aliased its source array"
        );
    }

    // arch-verifies: ["arch.evaluation.requirement-5"]
    #[test]
    fn set_local_deep_clones_arrays() {
        let mut env = Environment::new();
        let id = LocalId(2);
        env.define_binding(Some(id), Value::unit());
        let source = array(&[1, 2, 3]);
        assert!(env.set_local(id, Value::Array(Rc::clone(&source))));
        source.borrow_mut()[0] = Value::I64(99);
        assert_eq!(
            first_of(&env.get_local(id).unwrap()),
            1,
            "the assignment aliased its source array"
        );
    }

    fn depth() -> usize {
        super::CALL_STACK.with(|s| s.borrow().len())
    }

    // arch-verifies: ["arch.evaluation.requirement-6"]
    #[test]
    fn call_frames_push_on_entry_and_pop_on_exit() {
        let start = depth();
        push_frame("outer".to_string(), Span::new(0, 0, "t"));
        push_frame("inner".to_string(), Span::new(0, 0, "t"));
        assert_eq!(depth(), start + 2);
        pop_frame();
        assert_eq!(depth(), start + 1);
        pop_frame();
        assert_eq!(depth(), start);
    }

    fn native(label: &str) -> RuntimeMethod {
        fn zero(_: &[Value], _: &Span) -> Result<Value, MetelError> {
            Ok(Value::I64(0))
        }
        RuntimeMethod {
            label: label.to_string(),
            receiver: None,
            signature: RuntimeSignature::default(),
            body: RuntimeCallable::Intrinsic {
                label: label.to_string(),
                fun: zero,
            },
            decl_span: None,
        }
    }

    fn label_of(value: Option<Value>) -> Option<String> {
        match value {
            Some(Value::Callable(RuntimeCallable::Intrinsic { label, .. })) => Some(label),
            _ => None,
        }
    }

    // arch-verifies: ["arch.evaluation.requirement-2"]
    #[test]
    fn same_named_types_dispatch_by_symbol_id_not_name() {
        let [first, second, unregistered] = symbols();
        let mut registry = RuntimeRegistry::new();
        registry.register_type_value(first, "Config", "new", native("alpha"));
        registry.register_type_value(second, "Config", "new", native("beta"));
        assert_eq!(
            label_of(registry.get_type_value_by_id(first, "new")).as_deref(),
            Some("alpha")
        );
        assert_eq!(
            label_of(registry.get_type_value_by_id(second, "new")).as_deref(),
            Some("beta")
        );
        assert!(registry.get_type_value_by_id(unregistered, "new").is_none());
    }

    // arch-verifies: ["arch.evaluation.requirement-3"]
    #[test]
    fn option_and_result_have_no_dedicated_value_variants() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/evaluator/mod.rs");
        let source = std::fs::read_to_string(path).expect("evaluator/mod.rs readable");
        let start = source.find("pub enum Value {").expect("Value enum");
        let end = start + source[start..].find("\n}\n").expect("end of Value enum");
        // Variant names only: the identifier that opens each line at the enum's own indent. A field
        // type deeper in (`Option<Rc<..>>` is Rust's own) is not a variant.
        let variants: Vec<&str> = source[start..end]
            .lines()
            .filter(|line| line.starts_with("    ") && !line.starts_with("     "))
            .map(str::trim_start)
            .filter(|line| !line.starts_with("//") && !line.starts_with('#'))
            .filter_map(|line| {
                line.split(|c: char| !c.is_alphanumeric() && c != '_')
                    .next()
            })
            .collect();
        for forbidden in ["Option", "Result", "Some", "Ok", "Err"] {
            assert!(
                !variants.contains(&forbidden),
                "`Value` has a dedicated `{forbidden}` variant; Option/Result must be ordinary `Value::Enum`s"
            );
        }
    }

    // arch-verifies: ["arch.evaluation.requirement-8"]
    #[test]
    fn dyn_aspect_value_rebuilds_its_dyn_type_without_exposing_the_concrete_value() {
        let [type_id, aspect_id] = symbols();
        let value = Value::DynAspect {
            data: Rc::new(RefCell::new(Value::I64(5))),
            methods: Rc::default(),
            type_id: Some(type_id),
            aspect_id,
            aspect_name: "Counter".to_string(),
            type_args: vec![],
        };
        let registry = crate::pipeline::type_checking::type_engine::TypeDefinitionRegistry::new();
        let ty = super::type_of::value_to_type(&value, &registry, &Span::new(0, 0, "t"));
        assert_eq!(
            ty,
            crate::data::types::Type::Dyn {
                aspect: "Counter".to_string(),
                aspect_id: Some(aspect_id),
                type_args: vec![]
            },
            "a dyn Aspect value's static type must stay `dyn Aspect`, never the wrapped i64"
        );
    }
}
