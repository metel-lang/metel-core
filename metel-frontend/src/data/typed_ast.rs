// ── Typed AST ─────────────────────────────────────────────────────────────────
// Mirrors the untyped AST but every expression node carries resolved type information.
// Generic declarations do not appear here — they are monomorphised by the type checker.

use std::collections::HashMap;
use std::rc::Rc;

use crate::data::ast::{
    AspectMethod, AssignOp, BinOp, Block, CaptureSpec, FieldDef, GenericParam, Literal, Param,
    Polarity, Span, TypeExpr, UnaryOp, VariantDef,
};
use crate::data::types::{CallMultiplicity, CallMutation, Type};
use crate::identity::symbols::SymbolId;
use crate::identity::{BindingId, FieldId, LocalId, VariantId};
use crate::pipeline::name_resolution::name_resolver::ResolvedNames;
use crate::pipeline::type_checking::type_engine::{TypeDefinitionRegistry, TypeScheme};

/// RFC-0282: one aspect implementation of a type, by the aspect's identity and its type arguments,
/// each spelled as the runtime keys an implementation's (`i64`, `Pair<i64, boolean>`). `arguments`
/// is empty for an aspect without type parameters, and when they are not known at the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AspectSelection {
    pub aspect_id: SymbolId,
    pub arguments: Vec<String>,
}

/// How a method call is dispatched, resolved by the elaboration pass.
#[derive(Debug, Clone, PartialEq)]
pub enum MethodDispatch {
    /// Dispatch could not be statically resolved; the evaluator falls back to runtime lookup.
    Dynamic,
    /// Direct method call on the concrete receiver type (not through an aspect).
    Inherent,
    /// Dispatches through a named aspect. `aspect_id` is the stable identity of the aspect.
    Aspect { aspect_id: SymbolId },
}

/// Entry state for a captured binding in a generic closure reconstructed at call time.
#[derive(Debug, Clone)]
pub struct CaptureType {
    pub local_id: Option<LocalId>,
    pub ty: Type,
    pub moved_fields: Vec<crate::ownership::place::Projection>,
}

// ── Program ───────────────────────────────────────────────────────────────────

/// A fully typed program — list of typed declarations.
/// Used by the old single-module pipeline; kept for compatibility.
pub type TypedProgram = Vec<TypedDecl>;

/// A single typed module, produced by `check_graph`.
#[derive(Debug, Clone)]
pub struct TypedModule {
    pub module_path: Vec<String>,
    pub decls: Vec<TypedDecl>,
    /// The module's type schemes keyed by the declaration they belong to. Used at runtime to run
    /// `construct_block` for generic function bodies (`ClosureBody::Untyped`) without a separate
    /// untyped evaluator pipeline.
    pub scheme_ids: HashMap<crate::identity::BindingId, TypeScheme>,
}

/// The output of `check_graph` — one typed module per loaded module, in
/// topological order (dependencies before dependents).
#[derive(Debug)]
pub struct TypedModuleGraph {
    pub modules: Vec<TypedModule>,
    /// Accumulated type-definition registry produced during type-checking, containing
    /// all struct, enum, aspect, and method definitions visible after the full graph is
    /// checked. Available to the evaluator for construction-at-call-time of generic bodies.
    pub type_registry: TypeDefinitionRegistry,
    /// The same `ResolvedNames` the checked `NormalizedModuleGraph` carried, threaded
    /// forward so `elaborator::elaborate` reads it off this graph instead of taking
    /// it as a second, separately-threaded parameter (metel-core#1250).
    pub names: Rc<ResolvedNames>,
}

// ── Typed Declarations ────────────────────────────────────────────────────────

/// Mirrors `ast::Decl` but with typed expressions.
/// Struct/Enum/Aspect variants carry no runtime data — the evaluator ignores them.
/// They exist for structural completeness and future tooling (reflection, docs, LSP).
#[derive(Debug, Clone)]
pub enum TypedDecl {
    Let(TypedLetDecl),
    LetPattern {
        pattern: TypedPattern,
        mutable: bool,
        value: TypedExpr,
        span: Span,
    },
    Mut(TypedMutDecl),
    Fun(TypedFunDecl),
    Struct(#[allow(dead_code)] TypedStructDecl),
    Enum(#[allow(dead_code)] TypedEnumDecl),
    Impl(TypedImplBlock),
    Aspect(#[allow(dead_code)] TypedAspectDecl),
    Stmt(Box<TypedStmt>),
}

#[derive(Debug, Clone)]
pub struct TypedLetDecl {
    pub name: String,
    #[allow(dead_code)] // kept for future tooling (hover types, LSP)
    pub type_ann: Option<TypeExpr>,
    pub value: TypedExpr,
    /// Stable identity of a top-level (module-level) `let` (ADR-0042). The evaluator
    /// registers the binding's value under this id, in addition to its lexical-env
    /// binding, once its Pass 2 initializer has run — so `Call::callee_id` dispatch
    /// works for a top-level first-class function value the same way it already does
    /// for `fn` declarations. `None` for block-local/`for`-init `let`s, which stay
    /// name-keyed only (ADR-0041 design: locals are never given a top-level identity).
    pub def_id: Option<SymbolId>,
    /// Lexical identity of a block-local / `for`-init `let` (ADR-0054 /
    /// metel-core#1052). `None` for a module-level `let` (which is a
    /// `SymbolId`, carried on `def_id`) and without identity context.
    pub local_id: Option<LocalId>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypedMutDecl {
    pub name: String,
    #[allow(dead_code)] // kept for future tooling (hover types, LSP)
    pub type_ann: Option<TypeExpr>,
    pub value: TypedExpr,
    /// See `TypedLetDecl::def_id` — same identity, same rationale, for `mut`.
    pub def_id: Option<SymbolId>,
    /// See `TypedLetDecl::local_id`.
    pub local_id: Option<LocalId>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

/// The body of a typed function declaration.
///
/// Monomorphic functions have a fully typed body; polymorphic functions
/// (those with quantified type variables) keep the original untyped AST body
/// because there is no single concrete instantiation to type-check against.
/// The evaluator uses runtime values, not type annotations, so this is safe.
#[derive(Debug, Clone)]
pub enum FunBody {
    Typed(TypedBlock),
    Generic(Block),
    /// A stdlib `native(@…)` function: no Metel body. The evaluator dispatches
    /// to the host implementation registered for this [`NativeKey`] (METEL-182).
    Native(crate::stdlib::native_keys::NativeKey),
}

#[derive(Debug, Clone)]
pub struct TypedFunDecl {
    pub name: String,
    #[allow(dead_code)] // kept for future reflection / documentation generation
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    /// Lexical identity of each parameter (ADR-0054 / metel-core#1052), parallel
    /// to `params`. Empty without identity context; entries `None` where a param
    /// span was not a recorded binding site.
    pub param_ids: Vec<Option<LocalId>>,
    #[allow(dead_code)] // kept for future reflection / documentation generation
    pub return_type: Option<TypeExpr>,
    pub body: FunBody,
    /// ADR-0063 signature handoff. Body operations and declared facts are not yet
    /// migrated; ownership analysis must not treat this alone as a checked body.
    pub abstract_signature: Option<crate::data::abstract_body::AbstractSignature>,
    pub abstract_body: Option<crate::data::abstract_body::AbstractBodyPreparation>,
    /// The functions declared inside this definition's body, each prepared as a definition of its
    /// own (ADR-0068). Only a definition whose body is not constructed ahead of time (a generic one)
    /// has them: a nested function inside a constructed body is a typed declaration of that body.
    /// Flat: a function nested in a nested function follows it here.
    pub nested_definitions: Vec<TypedFunDecl>,
    /// Lexical identity of a **nested** function's own binding (ADR-0054 /
    /// metel-core#1052). `Some` for a `fun` declared inside another body — the
    /// evaluator keys its deferred-build slot and its references by this id;
    /// `None` for top-level functions (they use `def_id`) and
    /// for methods.
    pub local_id: Option<LocalId>,
    /// Stable identity of a top-level function (METEL-187 /
    /// ADR-0041). The evaluator registers the definition under this id in addition to
    /// its lexical-env binding, and direct call sites dispatch through it via
    /// `Call::callee_id`. `None` for methods, nested/local functions, and the
    /// single-program path (no resolver).
    pub def_id: Option<SymbolId>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

/// Carried in `TypedDecl` for structural completeness; the evaluator produces no
/// runtime representation for struct/enum declarations.
#[derive(Debug, Clone)]
#[allow(dead_code)]
pub struct TypedStructDecl {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}

/// Carried in `TypedDecl` for structural completeness; the evaluator produces no
/// runtime representation for struct/enum declarations.
#[derive(Debug, Clone)]
#[allow(dead_code)]
pub struct TypedEnumDecl {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub variants: Vec<VariantDef>,
    pub span: Span,
}

/// The field order a derived `Clone` follows (RFC-0206 section 4, metel-core#1817): declaration
/// order for a struct, and for each variant of an enum its payload fields in declaration order.
#[derive(Debug, Clone, Default)]
pub struct DerivedCloneOrder {
    pub fields: Vec<String>,
    pub variants: Vec<(String, Vec<String>)>,
}

#[derive(Debug, Clone)]
pub struct TypedImplBlock {
    /// See `ast::ImplBlock::polarity`; coherence checks it on the AST, so this copy is
    /// not read downstream.
    #[allow(dead_code)] // set by construction.rs; not yet read downstream
    pub polarity: Polarity,
    /// See `ast::ImplBlock::generics` (RFC-0036 conditional impls). `where_clause` is
    /// consumed during construction and not carried to the typed side, same as
    /// `TypedFunDecl` already drops it.
    #[allow(dead_code)] // kept for future reflection, same as TypedFunDecl.generics
    pub generics: Vec<GenericParam>,
    pub aspect_name: Option<String>,
    /// Stable identity of the aspect this impl satisfies.  `None` for inherent impls.
    /// Populated by the typechecker construction pass when `names.symbols` is available.
    pub aspect_id: Option<SymbolId>,
    /// Stable identity of the target type, used to register this impl's methods in the
    /// SymbolId-keyed runtime type registry (METEL-185). `None` without resolver context.
    pub target_type_id: Option<SymbolId>,
    pub aspect_type_args: Vec<TypeExpr>,
    /// metel-core#1228: the target's own type arguments, but only when they name
    /// one *specific* instantiation of a generic target (`extend W<i64>: Tag`'s
    /// `[i64]`) -- `None` when the target isn't generic, or when the written
    /// arguments are exactly the target struct's own declared generic
    /// parameter names in order (`extend Option<T> { ... }`, which covers
    /// every instantiation, not just one). Lets the evaluator's runtime
    /// dispatch tell "one impl per instantiation" apart from "one impl for
    /// every instantiation" without needing registry access of its own.
    pub target_instantiation_args: Option<Vec<TypeExpr>>,
    /// RFC-0121 item 5: the row conditions of a row-conditional impl
    /// (`extend<R: !{ token }> Session<..R>`), one entry per target type-argument
    /// position that carries a row bound. Empty for an ordinary impl. Lets the
    /// evaluator's runtime dispatch tell two disjoint conditional impls of the same
    /// target apart -- both are "blanket" (`target_instantiation_args: None`), so
    /// without this the last one registered would answer every receiver.
    pub row_guards: Vec<RowGuard>,
    /// For the impl a `derives Clone` clause stands for: the order its host clone visits fields.
    pub derived_clone_order: Option<DerivedCloneOrder>,
    pub target_type: TypeExpr,
    pub methods: Vec<TypedFunDecl>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

/// A row condition on one type argument of an impl's target (RFC-0121 item 5), in
/// the form runtime dispatch evaluates against the receiver's concrete type
/// argument: `present` labels (with an optional required type), `absent` labels
/// (a forbidden label, optionally only at one type), and `exact` for a closed
/// bound (`{ x }` with no `..`), which also requires no other label.
#[derive(Debug, Clone)]
pub struct RowGuard {
    pub position: usize,
    pub present: Vec<(String, Option<TypeExpr>)>,
    pub absent: Vec<(String, Option<TypeExpr>)>,
    pub exact: bool,
}

/// Carried in `TypedDecl` for structural completeness; the evaluator produces no
/// runtime representation for aspect declarations.
/// A slot in the erased interface and the implementation selected at packing.
#[derive(Debug, Clone)]
pub struct ErasedMethod {
    pub aspect_id: SymbolId,
    pub name: String,
    /// Absent for embedded implementations and structural impls represented by row guards.
    pub impl_site: Option<Span>,
}

#[derive(Debug, Clone)]
#[allow(dead_code)]
pub struct TypedAspectDecl {
    pub name: String,
    pub generics: Vec<String>,
    pub methods: Vec<AspectMethod>,
    pub span: Span,
}

// ── Typed Statements ──────────────────────────────────────────────────────────

/// Mirrors `ast::Stmt` but with typed expressions.
#[derive(Debug, Clone)]
pub enum TypedStmt {
    While(TypedWhileStmt),
    For(Box<TypedForStmt>),
    ForIn(Box<TypedForInStmt>),
    Expr(TypedExpr),
}

#[derive(Debug, Clone)]
pub struct TypedWhileStmt {
    pub condition: TypedExpr,
    pub body: TypedBlock,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypedForStmt {
    pub init: Option<TypedForInit>,
    pub condition: Option<TypedExpr>,
    pub step: Option<TypedExpr>,
    pub body: TypedBlock,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum TypedForInit {
    Let(TypedLetDecl),
    Mut(TypedMutDecl),
    Expr(TypedExpr),
}

#[derive(Debug, Clone)]
pub struct TypedForInStmt {
    pub binding: String,
    /// Lexical identity of the loop binding (ADR-0054 / metel-core#1052). One
    /// `LocalId` per lexical binding, reused across iterations — the frame is
    /// re-slotted, not renumbered.
    pub binding_id: Option<LocalId>,
    pub mutable: bool,
    pub iterable: TypedExpr,
    pub body: TypedBlock,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypedReturnExpr {
    pub value: Option<Box<TypedExpr>>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypedBreakExpr {
    pub value: Option<Box<TypedExpr>>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

// ── Typed Block ───────────────────────────────────────────────────────────────

/// `{ decl* expr? }` — mirrors `ast::Block` with typed contents.
#[derive(Debug, Clone)]
pub struct TypedBlock {
    pub stmts: Vec<TypedDecl>,
    pub tail: Option<Box<TypedExpr>>,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

// ── Typed lvalue places ───────────────────────────────────────────────────────

/// A typed assignment target.  Unlike `ast::AssignTarget`, every sub-expression
/// (including index expressions) is fully typed so the evaluator can use
/// `eval_expr` instead of falling back to the untyped evaluator.
#[derive(Debug, Clone)]
pub enum TypedPlace {
    /// An assignment target that names a binding. The second field is the
    /// frozen identity of that binding (ADR-0054 / metel-core#1052):
    /// `BindingId::Local` for a lexical binding, `BindingId::Global` for a
    /// top-level `var`; `None` without identity context.
    Ident(String, Option<BindingId>, Span),
    Deref {
        object: Box<TypedExpr>,
        span: Span,
    },
    Field {
        object: Box<TypedPlace>,
        field: String,
        span: Span,
    },
    Index {
        object: Box<TypedPlace>,
        index: Box<TypedExpr>,
        span: Span,
    },
}

// ── Typed Expressions ─────────────────────────────────────────────────────────

/// Mirrors `ast::Expr` but every variant includes a `Type` field.
/// This is the central type: after type inference, every expression is annotated with its type.
/// Calls store arguments in parameter order. A pipeline evaluates its first
/// argument before its callee and may evaluate keyword arguments out of slot order.
#[derive(Debug, Clone)]
pub enum CallOrder {
    CalleeFirst,
    /// Optional permutation from written argument order to parameter positions.
    /// Both orders start with the pipeline input at index zero.
    Pipeline(Option<Vec<usize>>),
}

impl CallOrder {
    #[must_use]
    pub fn from_input_first(input_first: bool) -> Self {
        if input_first {
            Self::Pipeline(None)
        } else {
            Self::CalleeFirst
        }
    }

    #[must_use]
    pub fn input_first(&self) -> bool {
        matches!(self, Self::Pipeline(_))
    }

    pub fn remaining_indices(&self, len: usize) -> impl Iterator<Item = usize> + '_ {
        let start = usize::from(self.input_first());
        let order = match self {
            Self::Pipeline(Some(order)) => &order[start..],
            _ => &[],
        };
        let natural = if order.is_empty() {
            start..len
        } else {
            len..len
        };
        order.iter().copied().chain(natural)
    }
}

#[derive(Debug, Clone)]
pub enum TypedExpr {
    Literal(Literal, Type, Span),
    /// A bare value reference. The second field is the resolved identity of the
    /// binding it denotes (ADR-0054 / metel-core#1052) — `BindingId::Local` for
    /// a lexical binding, `BindingId::Global` for a top-level / imported
    /// declaration. `None` when no identity context was available (the
    /// single-program path, or a generic body reconstructed at runtime); the
    /// spelling is retained for diagnostics and the pre-#1052 evaluator.
    Ident(String, Option<BindingId>, Type, Span),
    /// A qualified path denoting a static-method reference (`Type::method`) or
    /// a non-unit enum-variant tuple constructor (`Colour::Custom`) — the one
    /// other "bare reference" node besides `Ident` (metel-core#1093). `type_id`
    /// is the owning type's `SymbolId`, resolved the same way `StructLiteral`'s
    /// is; `variant_id` is additionally set for the tuple-constructor case.
    /// Both are `None` off the clean 2-segment `[type, member]` shape (a
    /// module-qualified path with more segments), or without resolver context —
    /// never a fabricated id. The member itself stays name-keyed within its
    /// owning type's runtime entry (methods carry no top-level identity, same
    /// as #1101's array-impl methods); only the type lookup is identity-first.
    Path {
        segments: Vec<String>,
        type_id: Option<SymbolId>,
        variant_id: Option<VariantId>,
        /// RFC-0282: the aspect implementation for `type_id` that supplies the function this path
        /// names, for `T::f` and a default body's `Self::f`. Such a path never reaches an inherent
        /// function of the same name. `None` for a path written through a type's name.
        aspect: Option<AspectSelection>,
        ty: Type,
        span: Span,
    },
    Array(Vec<TypedExpr>, Type, Span),
    RecordLiteral {
        fields: Vec<(String, TypedExpr)>,
        /// Optional typed spread and its insertion position among `fields`.
        spread: Option<(Box<TypedExpr>, usize)>,
        ty: Type,
        span: Span,
    },
    RepeatArray(Box<TypedExpr>, u64, Type, Span),
    BinOp(Box<TypedExpr>, BinOp, Box<TypedExpr>, Type, Span),
    UnaryOp(UnaryOp, Box<TypedExpr>, Type, Span),
    /// `&<rvalue>` / `&var <rvalue>` — a reference to a value with no addressable
    /// place of its own (temporary lifetime extension, matching Rust/C++:
    /// `foo(&Vec::new())`, `foo(&mut Vec::new())`). `init` is materialized into a
    /// fresh, independent storage cell at evaluation time. Nothing outside this
    /// expression can ever alias that cell, so the "shared XOR exclusive" rule
    /// (RFC-0122, not yet enforced) can never be violated through it either way —
    /// both forms are sound. `mutable` selects `Value::Reference` vs
    /// `Value::MutReference` at evaluation.
    RefTemp {
        init: Box<TypedExpr>,
        mutable: bool,
        ty: Type,
        span: Span,
    },
    Assign {
        target: TypedPlace,
        op: AssignOp,
        value: Box<TypedExpr>,
        ty: Type,
        span: Span,
    },
    Call {
        callee: Box<TypedExpr>,
        order: CallOrder,
        args: Vec<TypedExpr>,
        ty: Type,
        /// The stable identity of the callee when it is a top-level function or `let`: the
        /// evaluator dispatches through its symbol registry instead of evaluating `callee` by
        /// name.
        callee_id: Option<SymbolId>,
        /// The types a generic callee's evidence parameters stand for at this call, in the order of
        /// `TypeScheme::evidence_positions`: type parameters with a function without a receiver in
        /// their bounds that occur in no parameter and not in the result (RFC-0282 decision 1,
        /// metel-core#2482). Handed to the rebuild of the callee's body; empty for most calls.
        type_arguments: Vec<Type>,
        span: Span,
    },
    MethodCall {
        receiver: Box<TypedExpr>,
        order: CallOrder,
        method: String,
        args: Vec<TypedExpr>,
        ty: Type,
        dispatch: MethodDispatch,
        /// The declaration span of the impl method the type checker chose when more than
        /// one registered impl could provide it (metel-core#1322) -- e.g. two inherent
        /// blocks distinguished only by their bounds (`T: Tag` / `T: !Tag`). Runtime
        /// dispatch prefers the method declared there. `None` when there was no choice to
        /// record, in which case dispatch is by name and type arguments as before.
        impl_site: Option<Span>,
        /// The types the call passes for the method's evidence parameters, in the order of
        /// `TypeScheme::evidence_positions`, as for `Call::type_arguments` (RFC-0282 decision 1,
        /// metel-core#2500). Empty for most calls.
        type_arguments: Vec<Type>,
        span: Span,
    },
    FieldAccess {
        object: Box<TypedExpr>,
        field: String,
        /// Stable identity of the selected field declaration (ADR-0054 / #1062).
        /// Resolved from the `MemberTable` at construction, keyed by
        /// `(owning type SymbolId, field name)`. `None` when no identity context
        /// is available or member resolution failed — an explicit
        /// diagnostic-recovery state, never a fabricated id. `field` is retained
        /// for diagnostics and the (pre-#1063) evaluator.
        field_id: Option<FieldId>,
        ty: Type,
        span: Span,
    },
    Index {
        object: Box<TypedExpr>,
        index: Box<TypedExpr>,
        ty: Type,
        span: Span,
    },
    Cast {
        expr: Box<TypedExpr>,
        target_type: TypeExpr,
        ty: Type,
        span: Span,
    },
    Match(TypedMatchExpr),
    If {
        condition: Box<TypedExpr>,
        then_branch: TypedBlock,
        else_branch: Option<TypedBlock>,
        ty: Type,
        span: Span,
    },
    Loop {
        body: TypedBlock,
        ty: Type,
        span: Span,
    },
    Closure {
        captures: Vec<CaptureSpec>,
        /// Lexical identity of the enclosing-scope binding each capture names
        /// (ADR-0054 / metel-core#1052), parallel to `captures`.
        capture_ids: Vec<Option<LocalId>>,
        /// Current types at closure creation, parallel to `captures`.
        capture_entry_types: Vec<Option<Type>>,
        /// RFC-0273: the typed initializer of each `[name = expression]` item, parallel to `captures`, `None` for
        /// every other form. Evaluated in the enclosing scope, in order, when the closure is created.
        capture_inits: Vec<Option<TypedExpr>>,
        call_multiplicity: CallMultiplicity,
        call_mutation: CallMutation,
        params: Vec<Param>,
        /// Lexical identity of each closure parameter, parallel to `params`.
        param_ids: Vec<Option<LocalId>>,
        #[allow(dead_code)] // kept for future type annotation checking
        return_type: Option<TypeExpr>,
        body: TypedBlock,
        ty: Type,
        span: Span,
    },
    /// A let-bound polymorphic closure (let-polymorphism).
    /// The body is kept untyped for runtime re-evaluation at each call site's concrete type.
    GenericClosure {
        /// Binding name from the enclosing `let`/`mut` declaration, for display.
        name: Option<String>,
        /// The binding the closure's `TypeScheme` is filed under in `TypeCtx::scheme_ids`, used at
        /// runtime to look it up for construction-at-call-time.
        scheme_id: Option<BindingId>,
        captures: Vec<CaptureSpec>,
        /// See `Closure::capture_ids`.
        capture_ids: Vec<Option<LocalId>>,
        /// Captured bindings' original types and current partial moves at creation.
        capture_types: Vec<CaptureType>,
        /// See `Closure::capture_entry_types`.
        capture_entry_types: Vec<Option<Type>>,
        /// See `Closure::capture_inits`.
        capture_inits: Vec<Option<TypedExpr>>,
        call_multiplicity: CallMultiplicity,
        call_mutation: CallMutation,
        params: Vec<Param>,
        /// See `Closure::param_ids`.
        param_ids: Vec<Option<LocalId>>,
        #[allow(dead_code)] // kept for future type annotation checking
        return_type: Option<TypeExpr>,
        body: Block,
        /// ADR-0063: the closure as a generic definition, with the abstract signature and
        /// body retained from definition-time checking. `None` for an alias of an existing
        /// generic function, whose body is that function's own and is analysed there.
        definition: Option<Box<TypedFunDecl>>,
        /// `let alias = generic_fn;` shares the referenced function's body instead of
        /// introducing a new one.
        is_function_alias: bool,
        ty: Type,
        span: Span,
    },
    StructLiteral {
        path: Vec<String>,
        fields: Vec<(String, TypedExpr)>,
        ty: Type,
        /// Stable identity of the constructed struct/enum type (METEL-185 / ADR-0041),
        /// copied onto the runtime `Value` so method dispatch keys by `SymbolId`
        /// rather than surface name. `None` when no resolver context is available.
        type_id: Option<SymbolId>,
        /// Stable identity of the selected enum variant (ADR-0054 / #1062), when
        /// this literal constructs an enum variant rather than a plain struct.
        /// Resolved from the `MemberTable`, keyed by `(enum SymbolId, variant
        /// name)`. `None` for a plain struct literal, and for a variant literal
        /// with no identity context or a failed lookup — never a fabricated id.
        variant_id: Option<VariantId>,
        span: Span,
    },
    /// RFC-0078 §3.3: the inhabited-singleton coercion. `inner` is a value of an
    /// enum type with exactly one inhabited variant (`variant`, holding exactly
    /// one field, `field`); this node destructures it directly to that field's
    /// value with no explicit `match` at the use site. Sound unconditionally: the
    /// exhaustiveness check that licenses this coercion already guarantees no
    /// other variant could ever have been constructed, so no runtime tag check is
    /// needed — see `construct_match`'s uninhabited-variant exemption.
    SingletonCoerce {
        inner: Box<TypedExpr>,
        #[allow(dead_code)] // kept for future error messages
        variant: String,
        field: String,
        ty: Type,
        span: Span,
    },
    /// Transfer a nominal record's fields into an anonymous record.
    RowCoerce {
        inner: Box<TypedExpr>,
        ty: Type,
        span: Span,
    },
    /// Package a concrete value or borrow with its erased interface.
    DynCoerce {
        inner: Box<TypedExpr>,
        aspect_id: SymbolId,
        methods: Vec<ErasedMethod>,
        ty: Type,
        span: Span,
    },
    /// Issue #229: `return`/`break`/`continue` as expressions, always of type
    /// `!` (RFC-0078) — reachable anywhere an expression is valid, not just as
    /// a braced statement. `ty()` returns `&Type::Never` directly rather than
    /// storing a redundant `ty` field on every node, since it never varies.
    Return(TypedReturnExpr),
    Break(TypedBreakExpr),
    Continue(Span),
}

impl TypedExpr {
    /// Convenience method to get the type of this expression.
    #[must_use]
    pub fn ty(&self) -> &Type {
        match self {
            TypedExpr::Literal(_, ty, _)
            | TypedExpr::Ident(_, _, ty, _)
            | TypedExpr::Path { ty, .. }
            | TypedExpr::Array(_, ty, _)
            | TypedExpr::RecordLiteral { ty, .. }
            | TypedExpr::RepeatArray(_, _, ty, _)
            | TypedExpr::BinOp(_, _, _, ty, _)
            | TypedExpr::UnaryOp(_, _, ty, _)
            | TypedExpr::RefTemp { ty, .. }
            | TypedExpr::Assign { ty, .. }
            | TypedExpr::Call { ty, .. }
            | TypedExpr::MethodCall { ty, .. }
            | TypedExpr::FieldAccess { ty, .. }
            | TypedExpr::Index { ty, .. }
            | TypedExpr::Cast { ty, .. }
            | TypedExpr::If { ty, .. }
            | TypedExpr::Loop { ty, .. }
            | TypedExpr::Closure { ty, .. }
            | TypedExpr::GenericClosure { ty, .. }
            | TypedExpr::StructLiteral { ty, .. }
            | TypedExpr::SingletonCoerce { ty, .. }
            | TypedExpr::RowCoerce { ty, .. }
            | TypedExpr::DynCoerce { ty, .. } => ty,
            TypedExpr::Match(m) => &m.expr_type,
            TypedExpr::Return(_) | TypedExpr::Break(_) | TypedExpr::Continue(_) => &Type::Never,
        }
    }

    /// Replace this node's stated type. Used only at a declared-type boundary
    /// (RFC-0166: a value flowing into a written function-type slot takes that
    /// slot's move-only type). `Return` / `Break` / `Continue` are always `!` and
    /// cannot name a binding, so they are returned unchanged.
    #[must_use]
    pub fn with_ty(mut self, new_ty: Type) -> Self {
        match &mut self {
            TypedExpr::Literal(_, ty, _)
            | TypedExpr::Ident(_, _, ty, _)
            | TypedExpr::Path { ty, .. }
            | TypedExpr::Array(_, ty, _)
            | TypedExpr::RecordLiteral { ty, .. }
            | TypedExpr::RepeatArray(_, _, ty, _)
            | TypedExpr::BinOp(_, _, _, ty, _)
            | TypedExpr::UnaryOp(_, _, ty, _)
            | TypedExpr::RefTemp { ty, .. }
            | TypedExpr::Assign { ty, .. }
            | TypedExpr::Call { ty, .. }
            | TypedExpr::MethodCall { ty, .. }
            | TypedExpr::FieldAccess { ty, .. }
            | TypedExpr::Index { ty, .. }
            | TypedExpr::Cast { ty, .. }
            | TypedExpr::If { ty, .. }
            | TypedExpr::Loop { ty, .. }
            | TypedExpr::Closure { ty, .. }
            | TypedExpr::GenericClosure { ty, .. }
            | TypedExpr::StructLiteral { ty, .. }
            | TypedExpr::SingletonCoerce { ty, .. }
            | TypedExpr::RowCoerce { ty, .. }
            | TypedExpr::DynCoerce { ty, .. } => *ty = new_ty,
            TypedExpr::Match(m) => m.expr_type = new_ty,
            TypedExpr::Return(_) | TypedExpr::Break(_) | TypedExpr::Continue(_) => {}
        }
        self
    }

    /// Convenience method to get the span of this expression.
    #[must_use]
    pub fn span(&self) -> &Span {
        match self {
            TypedExpr::Literal(_, _, s)
            | TypedExpr::Ident(_, _, _, s)
            | TypedExpr::Path { span: s, .. }
            | TypedExpr::Array(_, _, s)
            | TypedExpr::RecordLiteral { span: s, .. }
            | TypedExpr::RepeatArray(_, _, _, s)
            | TypedExpr::BinOp(_, _, _, _, s)
            | TypedExpr::UnaryOp(_, _, _, s)
            | TypedExpr::RefTemp { span: s, .. }
            | TypedExpr::Assign { span: s, .. }
            | TypedExpr::Call { span: s, .. }
            | TypedExpr::MethodCall { span: s, .. }
            | TypedExpr::FieldAccess { span: s, .. }
            | TypedExpr::Index { span: s, .. }
            | TypedExpr::Cast { span: s, .. }
            | TypedExpr::If { span: s, .. }
            | TypedExpr::Loop { span: s, .. }
            | TypedExpr::Closure { span: s, .. }
            | TypedExpr::GenericClosure { span: s, .. }
            | TypedExpr::StructLiteral { span: s, .. }
            | TypedExpr::SingletonCoerce { span: s, .. }
            | TypedExpr::RowCoerce { span: s, .. }
            | TypedExpr::DynCoerce { span: s, .. }
            | TypedExpr::Continue(s) => s,
            TypedExpr::Match(m) => &m.span,
            TypedExpr::Return(r) => &r.span,
            TypedExpr::Break(b) => &b.span,
        }
    }
}

// ── Typed Match ───────────────────────────────────────────────────────────────

/// Mirrors `ast::Pattern`, but every nominal member site carries its interned
/// identity (ADR-0054 / #1062): a struct/enum-variant pattern records the
/// `FieldId` / `VariantId` the checker resolved, so no later phase re-derives a
/// member from its source spelling. `None` is the sanctioned diagnostic-recovery
/// state (no identity context, or a member the table never interned — e.g. a
/// block-local type); it is never a fabricated id. The spelling is retained
/// alongside the id for diagnostics and the pre-#1052 evaluator, which still
/// keys the runtime `Value`'s fields by name.
#[derive(Debug, Clone)]
pub enum TypedPattern {
    Wildcard(Span),
    Literal(Literal, Span),
    /// A binding pattern (`x` in `match v { x => … }`). The second field is the
    /// lexical identity of the binding it introduces (ADR-0054 /
    /// metel-core#1052); `None` without identity context.
    Binding(String, Option<LocalId>, Span),
    /// A genuine (two-segment) enum-variant pattern. `path` is
    /// `[.., Enum, Variant]`; one-segment bare variants are rewritten to this
    /// form (or to [`TypedPattern::Struct`]) before lowering, exactly as the
    /// untyped pass does.
    EnumVariant {
        path: Vec<String>,
        /// Identity of the matched variant, keyed by `(enum SymbolId, variant
        /// name)`.
        variant_id: Option<VariantId>,
        /// One per bound field-shorthand: the spelling, the id of the variant
        /// field it names (keyed by `(enum SymbolId, "Variant::field")`), and
        /// the `LocalId` of the binding it introduces (ADR-0054 / #1052).
        fields: Vec<(String, Option<FieldId>, Option<LocalId>)>,
        rest: bool,
        span: Span,
    },
    /// A named struct pattern (`Point { x, y }`, `Token { kind, .. }`).
    Struct {
        name: String,
        /// Identity of the matched struct declaration.
        type_id: Option<SymbolId>,
        /// One per bound field-shorthand: the spelling, the struct field id, and
        /// the `LocalId` of the binding it introduces.
        fields: Vec<(String, Option<FieldId>, Option<LocalId>)>,
        rest: bool,
        span: Span,
    },
    /// A bare, unnamed record pattern (`{ x, y }`) — structural, so its labels
    /// carry no nominal `FieldId` (row labels are `LabelId`, ADR-0054). Each
    /// entry pairs the label spelling with the `LocalId` of the binding it
    /// introduces (ADR-0054 / #1052).
    Record {
        fields: Vec<(String, Option<LocalId>)>,
        /// Present labels discarded with `field: _`, with no local identity.
        ignored_fields: Vec<String>,
        /// RFC-0151: `.label: pattern` entries whose pattern is not a plain name or `_`; the field `.label` is
        /// matched against the sub-pattern and is not itself bound.
        nested: Vec<(String, TypedPattern)>,
        /// The name and lexical identity of the owned anonymous remainder binding.
        rest_binding: Option<(String, Option<LocalId>)>,
        rest: bool,
        span: Span,
    },
    Array {
        elems: Vec<TypedPattern>,
        /// The rest-binding's spelling and the `LocalId` it introduces
        /// (metel-core#1097); `None` in the second slot without identity
        /// context, mirroring every other pattern binding site.
        rest: Option<(String, Option<LocalId>)>,
        span: Span,
    },
}

/// Mirrors `ast::MatchExpr` with typed expressions.
#[derive(Debug, Clone)]
pub struct TypedMatchExpr {
    pub scrutinee: Box<TypedExpr>,
    pub arms: Vec<TypedMatchArm>,
    pub expr_type: Type, // The type of the entire match expression
    pub span: Span,
}

/// Mirrors `ast::MatchArm` with typed expressions.
#[derive(Debug, Clone)]
pub struct TypedMatchArm {
    /// Resolved-identity pattern (ADR-0054 / #1062): member sites carry their
    /// interned `FieldId` / `VariantId`.
    pub pattern: TypedPattern,
    pub guard: Option<TypedExpr>,
    pub body: TypedBlock,
    #[allow(dead_code)] // kept for future error messages
    pub span: Span,
}

/// Is this typed expression an addressable *place* — something `&`/`&var` can take the
/// address of, and something `*p = v` can write through?
///
/// Purely syntactic on the typed AST, which is why the check belongs in the typechecker
/// (metel-core#280) rather than the evaluator, where it used to live as a runtime
/// `MetelError::internal`. Both still call this, so the two cannot drift.
///
/// `UnaryOp::Deref` is a place per RFC-0110 §6: `&*p` is a reborrow, not a copy.
#[must_use]
pub fn is_lvalue_path(expr: &TypedExpr) -> bool {
    match expr {
        TypedExpr::Ident(..) => true,
        TypedExpr::FieldAccess { object, .. }
        | TypedExpr::Index { object, .. }
        | TypedExpr::UnaryOp(crate::data::ast::UnaryOp::Deref, object, _, _) => {
            is_lvalue_path(object)
        }
        _ => false,
    }
}
