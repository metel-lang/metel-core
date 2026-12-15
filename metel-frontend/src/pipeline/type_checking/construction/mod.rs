use std::collections::HashMap;
use std::collections::HashSet;

use crate::data::ast::{
    AspectMethod, AssignTarget, BinOp, Block, Decl, Expr, ForInit, FunDecl, ImplBlock, Literal,
    MatchExpr, Param, Pattern, Program, Span, Stmt, TypeExpr, UnaryOp,
};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::data::typed_ast::{
    CaptureType, FunBody, MethodDispatch, TypedAspectDecl, TypedBlock, TypedBreakExpr, TypedDecl,
    TypedEnumDecl, TypedExpr, TypedForInStmt, TypedForInit, TypedForStmt, TypedFunDecl,
    TypedImplBlock, TypedLetDecl, TypedMatchArm, TypedMatchExpr, TypedMutDecl, TypedPattern,
    TypedPlace, TypedProgram, TypedReturnExpr, TypedStmt, TypedStructDecl, TypedWhileStmt,
};
use crate::data::types::Type;
use crate::identity::symbols::SymbolId;
use crate::identity::{BindingId, FieldId, FrozenIdentity, LocalId, VariantId};
use crate::ownership::flow_state::FlowState;
use crate::pipeline::type_checking::type_engine::{
    self, EnumInfo, GenericBound, InferType, RowConstraint, Substitution, TypeDefinitionRegistry,
    TypeScheme, TypeVar, TypeVarGenerator, VariantInfo, unify,
};

use super::SchemeIds;
use super::conversions::{
    AssocResolveCtx, GenericScope, infer_type_to_type, resolved_to_type,
    type_expr_to_infer_by_identity, type_expr_to_infer_in_assoc_ctx, type_to_infer,
};
use super::handoff::ResolvedInferenceFacts;

type ConcreteFields = Vec<(String, Type, Span)>;
/// A struct's concrete fields by the identity of its declaration (ADR-0054 step 6,
/// metel-core#1570); a written name reaches it through `ConstructCtx::written_type_id`.
type ConcreteStructEnv = HashMap<SymbolId, ConcreteFields>;
/// metel-core#736 / RFC-0138: a generic `FunDecl`'s own shape, keyed by name in
/// `ConstructCtx::fn_table`. See that field's doc comment.
type FnDeclShape = (Vec<Param>, Option<TypeExpr>, Block);

/// Build the concrete (fully-resolved `Type`) struct field map from inference results.
/// Generic structs are excluded — they are resolved per-use-site during construction.
// arch-implements: ["arch.type-construction.requirement-11"]
pub(super) fn build_concrete_struct_env(
    registry: &TypeDefinitionRegistry,
    subst: &Substitution,
) -> Result<ConcreteStructEnv, MetelError> {
    registry
        .raw_struct_env()
        .iter()
        .filter(|(id, _)| !registry.raw_struct_type_params().contains_key(id))
        .map(|(id, fields)| {
            let concrete: Result<ConcreteFields, MetelError> = fields
                .iter()
                .map(|field| {
                    Ok((
                        field.name.clone(),
                        infer_type_to_type(&subst.apply(&field.ty), &field.span)?,
                        field.span.clone(),
                    ))
                })
                .collect();
            concrete.map(|c| (*id, c))
        })
        .collect()
}

/// Build the concrete method type map from inference results.
/// Methods that still have free `TypeVars` (generic struct params) are skipped here;
/// they are resolved at the call site via `method_scheme_env`.
pub(super) fn build_concrete_method_env(
    registry: &TypeDefinitionRegistry,
    subst: &Substitution,
) -> Result<HashMap<SymbolId, HashMap<String, Type>>, MetelError> {
    let dummy = Span::new(0, 0, "");
    registry
        .raw_method_env()
        .iter()
        .map(|(owner, methods)| {
            let concrete: HashMap<_, _> = methods
                .iter()
                .filter_map(|(mname, mty)| {
                    let resolved = subst.apply(mty);
                    // Skip methods that still have unresolved TypeVars — they belong in scheme env.
                    if !type_engine::free_vars(&resolved).is_empty() {
                        return None;
                    }
                    infer_type_to_type(&resolved, &dummy)
                        .ok()
                        .map(|t| (mname.clone(), t))
                })
                .collect();
            Ok((*owner, concrete))
        })
        .collect()
}

/// Scope-aware context for Pass 2. Mirrors `InferContext`'s scope management but
/// holds concrete `Type` values; no constraint emission.
/// A bound of the generic function being reconstructed, after substituting its type parameters.
struct AspectWitness {
    receiver: crate::data::types::Type,
    aspect: String,
    arguments: Vec<crate::data::types::Type>,
}

/// What a closure captures, and the first capture of each kind that its body uses by calling it.
#[derive(Debug, Default)]
struct CalledCaptures {
    by_value: HashSet<BindingId>,
    by_shared_reference: HashSet<BindingId>,
    by_exclusive_reference: HashSet<BindingId>,
    /// A `once` function held by value was called.
    consumed: Option<String>,
    /// A `var` function held by value was called.
    mutated: Option<String>,
    /// A `var` function captured by shared reference was called.
    mutated_through_shared: Option<String>,
    /// A `once` function captured by either kind of reference was called.
    consumed_through_reference: Option<String>,
}

struct ConstructCtx<'a> {
    subst: &'a Substitution,
    /// The schemes keyed by the declaration they belong to: what a reference's resolved binding
    /// is looked up in.
    scheme_ids: &'a SchemeIds,
    /// Local value environment, innermost scope last, keyed by the binding's lexical identity
    /// (ADR-0054 step 6, metel-core#1570). Scope 0 is the module level and holds nothing here:
    /// module-level values live in `module_values`.
    env: Vec<HashMap<LocalId, Type>>,
    /// Binding mutability mirrors `env`; capture-list checking needs the declaration-site
    /// fact for `[&var name]`, even though ordinary construction only needs the type.
    mut_env: Vec<HashMap<LocalId, bool>>,
    /// Module-level values (functions, builtins, top-level `let`/`var`) and their mutability, by
    /// the binding they were declared under. Seeded from the monomorphic entries of `scheme_ids`.
    module_values: HashMap<BindingId, (Type, bool)>,
    /// Source of synthetic identities for a binder the identity walk gave none; counts down from
    /// the top of the id space so it cannot meet a hashed `LocalId` in practice.
    next_synthetic_local: u64,
    /// Stack of concrete struct field maps (name → fields with spans), innermost last.
    struct_scopes: Vec<ConcreteStructEnv>,
    /// Declaration identities for block-local structs, parallel to
    /// `struct_scopes`. The registry retains archived candidates, while this
    /// stack selects the candidate belonging to the current lexical block.
    // resolution-freeze-allow: the one place a written block-local type name becomes an id (`written_type_id`, and the annotation converter via `AssocResolveCtx::local_types`); every later use reads the id off the type (metel-core#1568).
    local_struct_ids: Vec<HashMap<String, SymbolId>>,
    /// Impls written in a block body for a type declared there, lifted to the module so the evaluator
    /// registers their methods once, before any code runs (metel-core#1973).
    lifted_local_impls: Vec<TypedDecl>,
    /// Unified registry — source of truth for type definitions across all passes. See ADR-0025.
    registry: &'a TypeDefinitionRegistry,
    /// Concrete method-type map derived from the registry's own `method_env`
    /// (metel-core#1124: keyed by the target's `SymbolId`, resolved from a
    /// spelling via [`concrete_method`](Self::concrete_method)).
    method_env: HashMap<SymbolId, HashMap<String, Type>>,
    /// Shared generator continued from Pass 1; keeps `TypeVar` identities globally unique.
    type_var_gen: TypeVarGenerator,
    /// Return type of the innermost enclosing function (None = unit / unknown).
    current_return_ty: Option<Type>,
    /// Break value type of the innermost enclosing `loop` (None = no loop or bare break).
    current_break_ty: Option<Type>,
    loop_depth: usize,
    /// Generic type param name → fresh `TypeVar`; populated during construction-at-call-time
    /// so type annotations like `T[]` in a generic body resolve to concrete types.
    generic_params: HashMap<crate::identity::TypeParamId, TypeVar>,
    /// The aspects, with their type arguments, that the bounds of the generic function being reconstructed say
    /// its concrete types implement (`X: Conv<i64>` with `X := L`: `L` implements `Conv<i64>`). A method call
    /// on such a type that two impls of one aspect could answer follows them (metel-core#1987).
    aspect_witnesses: Vec<AspectWitness>,
    /// The rebuilt generic body's type parameters by name, for `T::f` (RFC-0282). Empty outside
    /// construction-at-call-time.
    // resolution-freeze-allow: the type parameter names of the one generic body being rebuilt, unique within that function's scheme; a `T` written in its body is a path segment, read once at `T::f` (RFC-0282).
    generic_param_names: HashMap<String, TypeVar>,
    /// The aspect, with its type arguments, of the implementation whose default bodies are being
    /// built: what a default body's `Self::f` selects (RFC-0282).
    impl_aspect: Option<(String, Vec<Type>)>,
    /// Module path being constructed; used to assign `def_id` to
    /// top-level functions and to resolve constructed struct/enum types to their
    /// type `SymbolId` (METEL-185 / ADR-0041).
    current_module: &'a [String],
    /// Concrete semantic decisions frozen at the inference/construction boundary.
    resolved_facts: &'a ResolvedInferenceFacts,
    inherited_method_ordinals: HashMap<(SymbolId, crate::identity::InheritedMethodTarget), u32>,
    /// Whole-graph identity tables (ADR-0054 / #1051, #1052): the member table, from which
    /// construction stamps `TypedExpr::FieldAccess::field_id` and
    /// `TypedExpr::StructLiteral::variant_id` keyed by `(owning type SymbolId, member name)`,
    /// and the span -> `BindingId` bridge every local is resolved through. Required: a member
    /// the table never interned (a block-local struct) still carries `None`, but there is no
    /// run without the tables.
    identity: FrozenIdentity<'a>,
    /// Concrete target-type name `Self` denotes in the innermost enclosing impl-block
    /// method body (None outside one). #774 (revised): a body-internal `let x:
    /// Self.{ field }`/`Self::AssocType` annotation resolves through this the same
    /// way `construct_impl_method`'s own param/return-type resolution already does,
    /// instead of each call site needing `self_ty_name` threaded in by hand.
    current_self_type_name: Option<String>,
    /// metel-core#736 / RFC-0138: scope-stacked table of generic `FunDecl`s visible
    /// at the current construction point (top-level, hoisted in `construct_program`;
    /// nested, hoisted per-block in `construct_block`, mirroring the local-struct
    /// hoist just above it). Lets a bare `Expr::Ident` reference to a generic
    /// function (`let alias = identity;`) recover `identity`'s own `params`/
    /// `return_type`/`body` to build a `GenericClosure` node from, the same shape
    /// `construct_decl`'s closure-literal special case already builds one from.
    fn_table: Vec<HashMap<LocalId, (String, FnDeclShape)>>,
    /// The same shapes for the module's top-level functions, by their `SymbolId`: a top-level
    /// function has no lexical identity, and this table is filled before any declaration is
    /// constructed.
    module_fn_decls: HashMap<BindingId, FnDeclShape>,
    /// By-value capture identities for each enclosing closure body. This is the
    /// temporary RFC-0050 boundary: nested borrowing of one is rejected until
    /// RFC-0122 can model the environment borrow's lifetime.
    closure_owned_captures: Vec<HashSet<BindingId>>,
    /// Locals that hold a reference into the environment of an enclosing closure (closures legality-11, -22 and -35).
    environment_references: HashSet<BindingId>,
    /// For each closure being constructed, the captures its body uses by calling them.
    closure_called_captures: Vec<CalledCaptures>,
    /// RFC-0137 slice 2 (metel-core#858): flow-sensitive moved-field tracking for
    /// the function/method body currently being constructed. A partial move of a
    /// non-`Copy` struct/record field narrows the base binding's *type* to a
    /// `Type::Residual` of the same brand; reassigning the field widens it back.
    /// Reset per body in `construct_fun_decl` / `construct_impl_method`; see
    /// `construction/narrowing.rs`.
    flow: FlowState,
    // Keep the pipeline input typed in its original flow state while selecting the method
    // and binding its arguments from the post-input receiver.
    prepared_pipeline_input: Option<(Span, TypedExpr)>,
}

/// Root string of a local in the shared move/narrowing lattice (`FlowState` keys places by a
/// textual root). An injective encoding of the lexical identity, as `move_check`'s abstract
/// bodies use; a source name never appears in it.
fn local_flow_root(id: LocalId) -> String {
    format!("local:{}", id.0)
}

/// Root string of a module-level value: an injective encoding of the binding it was declared
/// under, so a source name never appears in it.
fn module_flow_root(binding: BindingId) -> String {
    match binding {
        BindingId::Global(symbol) => format!("module:{symbol:?}"),
        BindingId::Local(id) => local_flow_root(id),
    }
}

impl<'a> ConstructCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        subst: &'a Substitution,
        scheme_ids: &'a SchemeIds,
        registry: &'a TypeDefinitionRegistry,
        type_var_gen: TypeVarGenerator,
        current_module: &'a [String],
        resolved_facts: &'a ResolvedInferenceFacts,
        identity: FrozenIdentity<'a>,
    ) -> Result<Self, MetelError> {
        let concrete_struct_env = build_concrete_struct_env(registry, subst)?;
        let method_env = build_concrete_method_env(registry, subst)?;
        let mut ctx = Self {
            subst,
            scheme_ids,
            env: vec![HashMap::new()],
            mut_env: vec![HashMap::new()],
            module_values: HashMap::new(),
            next_synthetic_local: u64::MAX,
            struct_scopes: vec![concrete_struct_env], // global scope pre-pushed
            local_struct_ids: vec![HashMap::new()],
            lifted_local_impls: Vec::new(),
            registry,
            method_env,
            type_var_gen,
            current_return_ty: None,
            current_break_ty: None,
            loop_depth: 0,
            generic_params: HashMap::new(),
            aspect_witnesses: Vec::new(),
            generic_param_names: HashMap::new(),
            impl_aspect: None,
            current_module,
            resolved_facts,
            inherited_method_ordinals: HashMap::new(),
            identity,
            current_self_type_name: None,
            fn_table: vec![HashMap::new()],
            module_fn_decls: HashMap::new(),
            closure_owned_captures: Vec::new(),
            environment_references: HashSet::new(),
            closure_called_captures: Vec::new(),
            flow: FlowState::default(),
            prepared_pipeline_input: None,
        };
        // Derive concrete types for all monomorphic entries in scheme_ids.
        // Both builtins and user functions are populated here — no second registration site.
        let dummy = Span::new(0, 0, "");
        for (binding, scheme) in scheme_ids {
            if scheme.quantified_vars.is_empty() {
                let resolved = subst.apply(&scheme.ty);
                if let Ok(ty) = infer_type_to_type(&resolved, &dummy) {
                    ctx.module_values.insert(*binding, (ty, false));
                }
            }
        }
        Ok(ctx)
    }

    fn push_scope(&mut self) {
        self.env.push(HashMap::new());
        self.mut_env.push(HashMap::new());
        self.fn_table.push(HashMap::new());
    }
    fn pop_scope(&mut self) {
        self.env.pop();
        self.mut_env.pop();
        self.fn_table.pop();
    }

    fn push_struct_scope(&mut self) {
        self.struct_scopes.push(HashMap::new());
        self.local_struct_ids.push(HashMap::new());
    }
    fn pop_struct_scope(&mut self) {
        self.struct_scopes.pop();
        self.local_struct_ids.pop();
    }

    fn register_local_struct(
        &mut self,
        name: String,
        fields: Vec<(String, Type, Span)>,
        decl_span: &Span,
    ) {
        let field_names: HashSet<&str> =
            fields.iter().map(|(field, _, _)| field.as_str()).collect();
        // The declaration is identified by where it was written. Matching on the name and field
        // names alone takes the first of two same-named local types that share their field names
        // (metel-core#1553), and cannot tell two with no fields apart at all, although a `record`
        // with no fields is `Copy` and a `struct` with none is not (metel-core#1555). Fall back to
        // name and field names only when the span does not single out one entry (a declaration
        // registered more than once).
        let owner = self
            .registry
            .archived_local_type_id_declared_at(&name, decl_span)
            .or_else(|| {
                self.registry
                    .archived_local_type_ids(&name)
                    .iter()
                    .copied()
                    .find(|id| {
                        self.registry
                            .struct_fields_by_id(*id)
                            .is_some_and(|declared| {
                                declared.len() == field_names.len()
                                    && declared
                                        .iter()
                                        .all(|field| field_names.contains(field.name.as_str()))
                            })
                    })
            });
        if let Some(owner) = owner {
            self.struct_scopes.last_mut().unwrap().insert(owner, fields);
            self.local_struct_ids
                .last_mut()
                .unwrap()
                .insert(name, owner);
        }
    }

    /// Bind a block-local enum's name to its archived identity for the current block.
    ///
    /// Inference registered the enum under a synthetic id when it hoisted the block; the name is
    /// out of scope in the finished registry by now, so construction keeps its own scope map for
    /// it, found by where the enum was declared (metel-core#1557).
    fn register_local_enum(&mut self, name: String, decl_span: &Span) {
        if let Some(owner) = self
            .registry
            .archived_local_type_id_declared_at(&name, decl_span)
        {
            self.local_struct_ids
                .last_mut()
                .unwrap()
                .insert(name, owner);
        }
    }

    /// The identity of the type a *written* name refers to, resolved where it is written:
    /// a block-local declaration in scope first (it shadows), then the module-level one.
    ///
    /// This is the one place construction turns a spelling into a block-local id. Everything
    /// downstream reads the id off the type (`type_id_of` and the `*_of` accessors); a block-local
    /// name is out of the registry's scope by now and must not be looked up again by spelling
    /// (ADR-0054, metel-core#1568).
    // arch-implements: ["arch.type-construction.requirement-15"]
    fn written_type_id(&self, name: &str) -> Option<SymbolId> {
        self.local_struct_ids
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).copied())
            .or_else(|| self.registry.resolve_type_id(self.current_module, name))
            .or_else(|| self.registry.enum_id(self.current_module, name))
    }

    /// The scheme of the static member `Type::member` written as `segments`: registered under the
    /// type's identity and the member name, not under the joined spelling.
    fn type_member_scheme(
        &self,
        segments: &[String],
        span: &Span,
    ) -> Option<&'a (TypeScheme, Vec<TypeVar>)> {
        let [type_name, member] = segments else {
            return None;
        };
        let owner = self
            .qualified_type_id(span)
            .or_else(|| self.written_type_id(type_name))?;
        self.registry.method_scheme_by_id(owner, member)
    }

    /// The type a `module::Type::member` path written at `span` names through its module prefix,
    /// when the path normalizer rewrote one to `Type::member` (metel-core#1683). Read ahead of the
    /// bare type name, which need not be in scope and may be the current module's own type.
    fn qualified_type_id(&self, span: &Span) -> Option<SymbolId> {
        self.registry
            .qualified_path(self.current_module, span)
            .map(|qualified| qualified.type_id)
    }

    /// The identity of the enum a written `name` refers to.
    fn written_enum_id(&self, name: &str) -> Option<SymbolId> {
        self.written_type_id(name)
            .filter(|id| self.registry.enum_info_by_id(*id).is_some())
    }

    /// The declaration a value's type refers to: the identity the type carries, which annotations
    /// and constructors stamp where the name is written. A type without one is module-level and
    /// resolves through the registry.
    fn type_id_of(&self, ty: &Type) -> Option<SymbolId> {
        let Type::Named(name, _, nominal) = ty else {
            return None;
        };
        nominal.get().or_else(|| self.written_type_id(name))
    }

    /// The fields of the struct or record `ty` is an instance of.
    fn struct_fields_of(
        &self,
        ty: &Type,
    ) -> Option<&Vec<crate::pipeline::type_checking::type_engine::FieldEntry>> {
        self.registry.struct_fields_by_id(self.type_id_of(ty)?)
    }

    /// The type parameters of the struct or record `ty` is an instance of.
    fn struct_type_params_of(&self, ty: &Type) -> Option<&Vec<TypeVar>> {
        self.registry
            .raw_struct_type_params()
            .get(&self.type_id_of(ty)?)
    }

    /// The variants and type parameters of the enum `ty` is an instance of.
    fn enum_info_of(&self, ty: &Type) -> Option<&EnumInfo> {
        let Type::Named(..) = ty else {
            return None;
        };
        self.type_id_of(ty)
            .and_then(|id| self.registry.enum_info_by_id(id))
    }

    /// The concrete fields of the struct a *written* name refers to.
    fn get_struct_fields(&self, name: &str) -> Option<&Vec<(String, Type, Span)>> {
        let id = self.written_type_id(name)?;
        self.struct_scopes.iter().rev().find_map(|s| s.get(&id))
    }

    fn has_struct_named(&self, name: &str) -> bool {
        self.get_struct_fields(name).is_some()
            || self
                .written_type_id(name)
                .is_some_and(|id| self.registry.raw_struct_env().contains_key(&id))
    }

    /// Bind `name` at the binding site `span`. At module level (scope 0) the value goes in
    /// `module_values` under the binding's identity; anywhere deeper it is keyed by its lexical
    /// identity.
    fn bind(&mut self, name: &str, span: &Span, ty: Type) {
        self.bind_with_mutability(name, span, ty, false);
    }

    fn bind_mut(&mut self, name: &str, span: &Span, ty: Type) {
        self.bind_with_mutability(name, span, ty, true);
    }

    fn bind_with_mutability(&mut self, _name: &str, span: &Span, ty: Type, is_mutable: bool) {
        // RFC-0137 slice 2: register the binding for move-triggered narrowing
        // before it lands in `env`, so a shadowing rebind resets its move state.
        if self.env.len() == 1
            && let Some(binding) = self.definition_binder_at(span)
        {
            let ty = self.flow_bind(&module_flow_root(binding), ty);
            self.module_values.insert(binding, (ty, is_mutable));
            return;
        }
        let id = self.local_binding_at(span);
        self.bind_local(id, ty, is_mutable);
    }

    /// Re-bind a captured variable in a reconstructed generic body. The body's references to it
    /// resolve to the enclosing binding's identity, which the closure recorded.
    fn bind_capture(&mut self, capture: &CaptureType, span: &Span) {
        self.bind_local(capture.local_id, capture.ty.clone(), false);
        if let Some(id) = capture.local_id {
            for field in &capture.moved_fields {
                self.flow.record_move(
                    crate::ownership::place::Place::new(local_flow_root(id))
                        .with_projection(field.clone()),
                    span.clone(),
                    crate::ownership::flow_state::MoveCause::Other,
                    capture.ty.to_string(),
                );
            }
        }
    }

    /// Bind a local under its lexical identity. A binder the identity walk gave none (a capture
    /// of a module-level value, a synthesised node) is bound under a fresh synthetic one, which
    /// no reference can name: such a value is reached through `module_values` instead.
    fn bind_local(&mut self, id: Option<LocalId>, ty: Type, is_mutable: bool) {
        let id = id.unwrap_or_else(|| {
            self.next_synthetic_local -= 1;
            LocalId(self.next_synthetic_local)
        });
        let ty = self.flow_bind(&local_flow_root(id), ty);
        self.env.last_mut().unwrap().insert(id, ty);
        self.mut_env.last_mut().unwrap().insert(id, is_mutable);
    }

    /// The local a reference at `span` names, if it names one: its identity says it is a local
    /// and `env` holds it. A module-level reference resolves to no local.
    // arch-implements: ["arch.type-construction.requirement-13"]
    fn resolve_local(&self, span: &Span) -> Option<LocalId> {
        match self.binding_id_at(span) {
            Some(BindingId::Local(id)) if self.env.iter().any(|scope| scope.contains_key(&id)) => {
                Some(id)
            }
            _ => None,
        }
    }

    /// The type of the value a reference at `span` names: a local, else a module-level value.
    fn lookup_at(&self, span: &Span) -> Option<&Type> {
        match self.resolve_local(span) {
            Some(id) => self.env.iter().rev().find_map(|scope| scope.get(&id)),
            None => self
                .module_values
                .get(&self.binding_id_at(span)?)
                .map(|(ty, _)| ty),
        }
    }

    /// The module-level value a normalized path resolved to, by the symbol it carries.
    fn lookup_resolved(&self, symbol: Option<SymbolId>) -> Option<&Type> {
        self.module_values
            .get(&BindingId::Global(symbol?))
            .map(|(ty, _)| ty)
    }

    /// The scheme of the declaration a normalized path resolved to.
    fn resolved_scheme(&self, symbol: Option<SymbolId>) -> Option<&'a TypeScheme> {
        self.scheme_ids.get(&BindingId::Global(symbol?))
    }

    fn has_local_binding(&self, span: &Span) -> bool {
        self.resolve_local(span).is_some()
    }

    fn is_mutable(&self, span: &Span) -> bool {
        match self.resolve_local(span) {
            Some(id) => self
                .mut_env
                .iter()
                .rev()
                .find_map(|scope| scope.get(&id))
                .copied()
                .unwrap_or(false),
            None => self
                .binding_id_at(span)
                .and_then(|binding| self.module_values.get(&binding))
                .is_some_and(|(_, m)| *m),
        }
    }

    /// The move/narrowing-state root of the value a reference at `span` names.
    fn flow_root_at(&self, span: &Span) -> String {
        match self.resolve_local(span) {
            Some(id) => local_flow_root(id),
            None => self.binding_id_at(span).map_or_else(
                || format!("unbound:{}:{}", span.start, span.end),
                module_flow_root,
            ),
        }
    }

    fn enter_closure(&mut self, owned_captures: HashSet<BindingId>, called: CalledCaptures) {
        self.closure_owned_captures.push(owned_captures);
        self.closure_called_captures.push(called);
    }

    fn exit_closure(&mut self) -> CalledCaptures {
        self.closure_owned_captures.pop();
        self.closure_called_captures.pop().unwrap_or_default()
    }

    /// Note that the innermost closure takes something out of `binding`, if it holds it by value.
    fn note_taken_capture(&mut self, binding: BindingId, name: &str) {
        if let Some(captures) = self.closure_called_captures.last_mut()
            && captures.by_value.contains(&binding)
        {
            captures.consumed.get_or_insert_with(|| name.to_string());
        }
    }

    /// How the method `method` of a value of type `receiver` takes it.
    fn method_receiver_kind(
        &self,
        receiver: &Type,
        method: &str,
    ) -> Option<crate::data::ast::ReceiverKind> {
        let kind = match peel_type_references(receiver) {
            Type::Array(_) => self.registry.array_method_receiver_kind(method),
            Type::Named(name, ..) => {
                self.registry
                    .method_receiver_kind(self.current_module, name, method)
            }
            Type::Dyn {
                aspect, aspect_id, ..
            } => {
                return self.registry.dyn_method_receiver_kind(
                    self.current_module,
                    aspect,
                    *aspect_id,
                    method,
                );
            }
            other => super::inference::primitive_type_name(other).and_then(|name| {
                self.registry
                    .method_receiver_kind(self.current_module, &name, method)
            }),
        };
        kind.cloned()
    }

    /// Note that the innermost closure calls the function held in `binding`, if it captures it.
    fn note_called_capture(&mut self, binding: BindingId, name: &str, once: bool, var: bool) {
        let Some(captures) = self.closure_called_captures.last_mut() else {
            return;
        };
        if once && captures.by_value.contains(&binding) {
            captures.consumed.get_or_insert_with(|| name.to_string());
        } else if once
            && (captures.by_shared_reference.contains(&binding)
                || captures.by_exclusive_reference.contains(&binding))
        {
            captures
                .consumed_through_reference
                .get_or_insert_with(|| name.to_string());
        }
        if var {
            if captures.by_value.contains(&binding) {
                captures.mutated.get_or_insert_with(|| name.to_string());
            } else if captures.by_shared_reference.contains(&binding) {
                captures
                    .mutated_through_shared
                    .get_or_insert_with(|| name.to_string());
            }
        }
    }

    /// Whether `expr` is a reference into the environment of an enclosing closure: a borrow of one of its captures,
    /// a local that holds such a reference, or a call that takes one and returns a reference, which may be it.
    #[inline(never)]
    fn refers_into_enclosing_environment(&self, expr: &TypedExpr) -> bool {
        fn root(expr: &TypedExpr) -> Option<BindingId> {
            match expr {
                TypedExpr::Ident(_, binding, _, _) => *binding,
                TypedExpr::FieldAccess { object, .. } | TypedExpr::Index { object, .. } => {
                    root(object)
                }
                TypedExpr::UnaryOp(UnaryOp::Deref, inner, _, _) => root(inner),
                _ => None,
            }
        }
        // A result that holds a reference anywhere (`&T`, `Option<&T>`, `.{ .0: &T }`) can hold one into the
        // environment (metel-core#2404).
        fn holds_reference(ty: &Type) -> bool {
            match ty {
                Type::Reference(_) | Type::MutReference(_) => true,
                Type::Record(fields) => fields.iter().any(|(_, field)| holds_reference(field)),
                Type::Array(inner) | Type::SizedArray(inner, _) => holds_reference(inner),
                Type::Named(_, arguments, _) => arguments.iter().any(holds_reference),
                _ => false,
            }
        }
        let is_reference = holds_reference;
        match expr {
            TypedExpr::UnaryOp(UnaryOp::Ref | UnaryOp::RefMut, place, _, _) => {
                root(place).is_some_and(|binding| {
                    self.closure_owned_captures
                        .iter()
                        .any(|captures| captures.contains(&binding))
                }) || self.refers_into_enclosing_environment(place)
            }
            TypedExpr::Ident(_, Some(binding), _, _) => {
                self.environment_references.contains(binding)
            }
            TypedExpr::Call { args, ty, .. } => {
                is_reference(ty)
                    && args
                        .iter()
                        .any(|arg| self.refers_into_enclosing_environment(arg))
            }
            TypedExpr::MethodCall {
                receiver, args, ty, ..
            } => {
                is_reference(ty)
                    && std::iter::once(receiver.as_ref())
                        .chain(args)
                        .any(|arg| self.refers_into_enclosing_environment(arg))
            }
            // An aggregate holds what its elements hold, and a part of one holds what the whole did
            // (metel-core#2404): `.{ .0 = &x }`, `Pair(a = &x)`, `[&x]`, then `p.0`.
            TypedExpr::Array(elements, _, _) => elements
                .iter()
                .any(|element| self.refers_into_enclosing_environment(element)),
            TypedExpr::RepeatArray(element, _, _, _) => {
                self.refers_into_enclosing_environment(element)
            }
            TypedExpr::RecordLiteral { fields, spread, .. } => {
                fields
                    .iter()
                    .any(|(_, field)| self.refers_into_enclosing_environment(field))
                    || spread
                        .as_ref()
                        .is_some_and(|(spread, _)| self.refers_into_enclosing_environment(spread))
            }
            TypedExpr::StructLiteral { fields, .. } => fields
                .iter()
                .any(|(_, field)| self.refers_into_enclosing_environment(field)),
            TypedExpr::FieldAccess { object, ty, .. } | TypedExpr::Index { object, ty, .. } => {
                is_reference(ty) && self.refers_into_enclosing_environment(object)
            }
            _ => false,
        }
    }

    fn is_enclosing_owned_capture(&self, span: &Span) -> bool {
        self.binding_id_at(span).is_some_and(|binding| {
            self.closure_owned_captures
                .iter()
                .rev()
                .any(|captures| captures.contains(&binding))
        })
    }

    /// metel-core#736 / RFC-0138: register a generic `FunDecl`'s own shape (its
    /// `params`/`return_type`/`body`) in the innermost scope, so a later bare
    /// reference to it (`let alias = name;`) can build a `GenericClosure` from it.
    fn register_fn_decl(
        &mut self,
        name: impl Into<String>,
        span: &Span,
        params: Vec<Param>,
        return_type: Option<TypeExpr>,
        body: Block,
    ) {
        let name = name.into();
        if self.env.len() == 1
            && let Some(binding) = self.definition_binder_at(span)
        {
            self.module_fn_decls
                .insert(binding, (params, return_type, body));
            return;
        }
        let id = self.local_binding_at(span).unwrap_or_else(|| {
            self.next_synthetic_local -= 1;
            LocalId(self.next_synthetic_local)
        });
        self.fn_table
            .last_mut()
            .unwrap()
            .insert(id, (name, (params, return_type, body)));
    }

    /// The shape of the generic function a reference at `span` names: a nested one by its
    /// lexical identity, a top-level one by name. A reference that names a local variable, or
    /// a nested function that is not generic, finds nothing.
    fn lookup_fn_decl(&self, span: &Span) -> Option<&FnDeclShape> {
        let nested = |id: &LocalId| {
            self.fn_table
                .iter()
                .rev()
                .find_map(|scope| scope.get(id))
                .map(|(_, shape)| shape)
        };
        match self.binding_id_at(span) {
            Some(BindingId::Local(id)) => nested(&id),
            Some(binding @ BindingId::Global(_)) => self.module_fn_decls.get(&binding),
            None => None,
        }
    }

    /// Resolve the stable `SymbolId` of a direct-call callee, if it refers to a
    /// statically-resolved top-level declaration (METEL-187). A bare `Ident` is
    /// looked up in the resolver's reference table by span; a normalized
    /// `ResolvedPath` carries its id directly. Locals and dynamic callees return
    /// `None` (dispatched by value at runtime). The evaluator tolerates an id that
    /// has no symbol registration (e.g. a top-level `let`-bound value) by falling
    /// back to name lookup, so this may be stamped liberally.
    fn resolved_callee_id(&self, callee: &Expr) -> Option<SymbolId> {
        match callee {
            Expr::Ident(_, span) => match self.binding_id_at(span)? {
                BindingId::Global(symbol) => Some(symbol),
                BindingId::Local(_) => None,
            },
            Expr::ResolvedPath { symbol_id, .. } => *symbol_id,
            _ => None,
        }
    }

    /// Resolve a struct/enum type name to its declaration `SymbolId` (METEL-185): the identity
    /// of the type the written name refers to, which is where the name stops mattering.
    fn type_symbol_id(&self, type_name: &str) -> Option<SymbolId> {
        self.written_type_id(type_name)
    }

    /// The block-local type named `name` that is in scope at the construction point, if any.
    /// The name resolver identifies only module-level declarations, so an id it carries for a
    /// written name that a local declaration shadows names the shadowed type (metel-core#1615).
    fn scoped_local_type_id(&self, name: &str) -> Option<SymbolId> {
        self.local_struct_ids
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).copied())
    }

    fn can_be_unqualified_variant(&self, name: &str) -> bool {
        self.registry.has_variant_named(name)
    }

    /// Concrete (non-generic) method type registered for a type in `self.method_env` -- the
    /// derived, per-construction-pass copy of the registry's own `method_env` (metel-core#1124:
    /// both are keyed by the target's `SymbolId`).
    ///
    /// Takes the receiver type's own carried identity (metel-core#1129) when the caller has one
    /// -- e.g. from a `Type::Named`'s own third field, or the type a `module::Type::member` path
    /// names (metel-core#1683) -- instead of always re-deriving it from the bare name. That
    /// fallback is resolved the broad, `current_module`-first way as the registry's own
    /// `method_type`/`method_scheme_for` (metel-core#1125's `resolve_type_id_broad`): a
    /// reconstructed generic body's `current_module` is its own declaring module, which need not
    /// be able to name a substituted type argument that came from the call site.
    fn concrete_method_with_id(
        &self,
        type_name: &str,
        known_id: Option<SymbolId>,
        method_name: &str,
    ) -> Option<&Type> {
        let owner = known_id.or_else(|| self.written_type_id(type_name))?;
        self.method_env.get(&owner)?.get(method_name)
    }

    /// Interned identity of the field selected by `object.field` (ADR-0054 /
    /// #1062). `object_ty` is the access base's type; references are peeled and
    /// a nominal owner `SymbolId` resolved through the registry, then looked up
    /// in the whole-graph member table. `None` — no member table, a structural
    /// (record / residual) base with no nominal owner, a block-local struct
    /// (which the name resolver mints no `(module, name)` symbol for), or a
    /// field the table never interned — is the sanctioned recovery state, never
    /// a fabricated id.
    fn field_id_for(&self, object_ty: &Type, field: &str) -> Option<FieldId> {
        let members = self.identity.members;
        let Type::Named(name, ..) = peel_type_references(object_ty) else {
            return None;
        };
        let owner = self.written_type_id(name)?;
        members.field(owner, field)
    }

    /// Interned identity of the enum variant an enum-variant `StructLiteral`
    /// constructs (ADR-0054 / #1062). `enum_id` is the literal's
    /// already-resolved enum `type_id`; `variant` is the last path segment.
    /// `None` for a plain struct literal (no `enum_id`), without a member table,
    /// or for a variant the table never interned — never a fabricated id.
    fn variant_id_for(&self, enum_id: Option<SymbolId>, variant: &str) -> Option<VariantId> {
        self.identity.members.variant(enum_id?, variant)
    }

    /// Interned identity of a struct field named in a pattern (ADR-0054 /
    /// #1062b). `owner` is the struct declaration `SymbolId` resolved from the
    /// pattern's own nominal spelling. `None` without a member table or for an
    /// un-interned member (e.g. a block-local struct) — never fabricated.
    fn member_field_id(&self, owner: Option<SymbolId>, field: &str) -> Option<FieldId> {
        self.identity.members.field(owner?, field)
    }

    /// Interned identity of an enum-variant field named in a pattern. Variant
    /// fields are interned on the enum owner under the variant-qualified key
    /// `"Variant::field"` so `V.x` and `W.x` stay distinct (see
    /// `identity::collect_members`).
    fn variant_field_id(
        &self,
        enum_id: Option<SymbolId>,
        variant: &str,
        field: &str,
    ) -> Option<FieldId> {
        self.identity
            .members
            .field(enum_id?, &format!("{variant}::{field}"))
    }

    /// The resolved identity of the value reference at `span` (ADR-0054 /
    /// #1052), from the transient span → `BindingId` bridge. Falls back to
    /// the reference-resolver's own `Def` table (metel-core#1116) when the
    /// identity walker has nothing at this span: that pass's walk isn't
    /// scoped to `Fun`/`Let`/`Mut`/`Impl`/`Aspect` bodies the way the
    /// identity walker's is, so a top-level bare statement's reference to a
    /// module-level declaration (`add5.print();` outside any `fun`) resolves
    /// here even though the identity walker never visited that statement at
    /// all. The reference table only ever holds `Def` (global) entries, never
    /// `Local` ones, so this can't shadow a real local's identity. `None`
    /// when neither source has anything for this span (e.g. a
    /// construction-synthesised node, or a genuinely unresolved name).
    /// The scheme of the declaration the use or binding site at `span` resolves to.
    fn scheme_at(&self, span: &Span) -> Option<&'a TypeScheme> {
        self.scheme_ids.get(&self.binding_id_at(span)?)
    }

    fn binding_id_at(&self, span: &Span) -> Option<BindingId> {
        self.identity.binding_spans.get(span)
    }

    /// The identity of the binding *defined* by the declaration at `span`: a local, or the symbol
    /// of a module-level declaration (only at module level).
    fn definition_binder_at(&self, span: &Span) -> Option<BindingId> {
        let binder = self.identity.binding_spans.get(span)?;
        (matches!(binder, BindingId::Local(_)) || self.env.len() == 1).then_some(binder)
    }

    /// The `SymbolId` of the module-level declaration written at `span`: a top-level `fun`,
    /// `let` or `var`, whose own span the identity walk maps to its symbol.
    fn declared_symbol_at(&self, span: &Span) -> Option<SymbolId> {
        match self.identity.binding_spans.get(span)? {
            BindingId::Global(symbol) => Some(symbol),
            BindingId::Local(_) => None,
        }
    }

    /// The lexical identity of the binding *defined* at `span` (a `let` / `mut`
    /// name, a loop binding, a pattern binding). `None` for a module-level
    /// definition (a `SymbolId`, not a `LocalId`) or a synthesised node.
    fn local_binding_at(&self, span: &Span) -> Option<crate::identity::LocalId> {
        self.binding_id_at(span)?.as_local()
    }

    /// Lexical identity of each parameter, parallel to `params` (ADR-0054 /
    /// #1052).
    fn param_local_ids(&self, params: &[Param]) -> Vec<Option<crate::identity::LocalId>> {
        params
            .iter()
            .map(|p| self.local_binding_at(&p.span))
            .collect()
    }

    /// Lexical identity of the enclosing-scope binding each capture names,
    /// parallel to `captures`. The identity walk records a capture-list entry as
    /// a *use* of the outer binding, so it resolves like any reference.
    fn capture_local_ids(
        &self,
        captures: &[crate::data::ast::CaptureSpec],
    ) -> Vec<Option<crate::identity::LocalId>> {
        use crate::data::ast::CaptureSpec;
        captures
            .iter()
            .map(|c| {
                let span = match c {
                    CaptureSpec::Owned { span, .. }
                    | CaptureSpec::SharedRef { span, .. }
                    | CaptureSpec::MutRef { span, .. }
                    | CaptureSpec::Init { span, .. }
                    | CaptureSpec::Clone { span, .. } => span,
                };
                self.local_binding_at(span)
            })
            .collect()
    }

    fn capture_entry_type(&self, span: &Span) -> Option<Type> {
        self.narrowed_type(&self.flow_root_at(span))
            .or_else(|| self.lookup_at(span).cloned())
    }

    fn capture_entry_types(&self, captures: &[crate::data::ast::CaptureSpec]) -> Vec<Option<Type>> {
        captures
            .iter()
            .map(|capture| self.capture_entry_type(super::closure_uses::capture_span(capture)))
            .collect()
    }

    fn capture_types(
        &self,
        captures: &[crate::data::ast::CaptureSpec],
        inits: &[Option<TypedExpr>],
    ) -> Vec<CaptureType> {
        use crate::data::ast::CaptureSpec;
        captures
            .iter()
            .zip(inits)
            .filter_map(|(capture, init)| {
                // RFC-0273: an introduced name enters the body with the type of its initializer.
                if let (CaptureSpec::Init { span, .. }, Some(init)) = (capture, init) {
                    return Some(CaptureType {
                        local_id: self.local_binding_at(span),
                        ty: init.ty().clone(),
                        moved_fields: Vec::new(),
                    });
                }
                let (span, owned) = match capture {
                    CaptureSpec::Owned { span, .. } | CaptureSpec::Clone { span, .. } => {
                        (span, true)
                    }
                    CaptureSpec::Init { .. } => return None,
                    CaptureSpec::SharedRef { span, .. } | CaptureSpec::MutRef { span, .. } => {
                        (span, false)
                    }
                };
                let root = self.flow_root_at(span);
                let declared = self.lookup_at(span)?;
                let (ty, moved_fields) = if owned {
                    (declared.clone(), self.flow.moved_shallow_projections(&root))
                } else {
                    (
                        self.narrowed_type(&root)
                            .unwrap_or_else(|| declared.clone()),
                        Vec::new(),
                    )
                };
                Some(CaptureType {
                    local_id: self.resolve_local(span),
                    ty,
                    moved_fields,
                })
            })
            .collect()
    }

    fn push_return_type(&mut self, ty: Option<Type>) -> Option<Type> {
        std::mem::replace(&mut self.current_return_ty, ty)
    }
    fn pop_return_type(&mut self, prev: Option<Type>) {
        self.current_return_ty = prev;
    }

    fn push_self_type_name(&mut self, name: Option<String>) -> Option<String> {
        std::mem::replace(&mut self.current_self_type_name, name)
    }
    fn pop_self_type_name(&mut self, prev: Option<String>) {
        self.current_self_type_name = prev;
    }
    fn push_break_type(&mut self, ty: Option<Type>) -> Option<Type> {
        std::mem::replace(&mut self.current_break_ty, ty)
    }
    fn pop_break_type(&mut self, prev: Option<Type>) {
        self.current_break_ty = prev;
    }

    fn enter_loop(&mut self) {
        self.loop_depth += 1;
    }
    fn exit_loop(&mut self) {
        debug_assert!(self.loop_depth > 0, "loop depth underflow");
        self.loop_depth -= 1;
    }
    fn push_loop_depth_reset(&mut self) -> usize {
        std::mem::replace(&mut self.loop_depth, 0)
    }
    fn pop_loop_depth(&mut self, prev: usize) {
        self.loop_depth = prev;
    }
    fn is_in_loop(&self) -> bool {
        self.loop_depth > 0
    }

    /// Convert a type expression to an `InferType`, substituting generic param names
    /// to their `TypeVars` when `self.generic_params` is populated (construction-at-call-time).
    /// `Self` resolves through `current_self_type_name` when set (#774, revised) --
    /// e.g. a body-internal `let x: Self.{ field }` inside an impl-block method.
    /// The type an annotation expects of its initializer.
    ///
    /// An annotation with an anonymous open-record tail (`let a: { x: u8, .. } := v`) has no
    /// concrete type of its own: the tail is a fresh inference variable per occurrence. For it
    /// the type comes from what inference recorded for the binding, solved through the
    /// substitution, so the fixed fields still type the initializer's literals (`x` is a `u8`)
    /// and the remainder is the initializer's own (metel-core#1478).
    fn annotation_expected_type(
        &self,
        ann: &TypeExpr,
        span: &Span,
    ) -> Result<Option<Type>, MetelError> {
        if crate::pipeline::type_checking::conversions::type_expr_has_anonymous_open_record(ann) {
            return self
                .resolved_facts
                .definition_binding_type(span)
                .map(|ty| resolved_to_type(ty, self.subst, span))
                .transpose();
        }
        resolved_to_type(&self.type_expr_to_infer_ctx(ann), self.subst, span).map(Some)
    }

    fn type_expr_to_infer_ctx(&self, te: &TypeExpr) -> InferType {
        let assoc_ctx = AssocResolveCtx {
            registry: self.registry,
            current_module: self.current_module,
            current_aspect: None,
            local_types: &self.local_struct_ids,
        };
        type_expr_to_infer_by_identity(
            te,
            GenericScope::ById {
                spans: self.identity.binding_spans,
                vars: &self.generic_params,
                names: None,
            },
            self.current_self_type_name.as_deref(),
            &assoc_ctx,
        )
    }
}

fn unqualified_variant_needs_annotation_error(name: &str, span: &Span) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0002,
        format!("cannot infer type of `{name}`; add a type annotation"),
        span,
    )
}

fn resolve_expected_enum<'a>(
    expected_ty: Option<&'a Type>,
    span: &Span,
    ctx: &'a ConstructCtx<'_>,
) -> Result<(&'a String, &'a EnumInfo), MetelError> {
    let expected_ty = expected_ty.ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0002,
            "cannot infer type; add a type annotation",
            span,
        )
    })?;
    match expected_ty {
        Type::Named(enum_name, ..) => {
            let enum_info = ctx.enum_info_of(expected_ty).ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0001,
                    format!("expected enum type, found `{expected_ty}`"),
                    span,
                )
            })?;
            Ok((enum_name, enum_info))
        }
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0001,
            format!("expected enum type, found `{expected_ty}`"),
            span,
        )),
    }
}

fn resolve_unqualified_variant_expr(
    variant_name: &str,
    expected_ty: Option<&Type>,
    span: &Span,
    ctx: &ConstructCtx<'_>,
) -> Result<TypedExpr, MetelError> {
    let expected_ty = expected_ty
        .cloned()
        .ok_or_else(|| unqualified_variant_needs_annotation_error(variant_name, span))?;
    let (enum_name, enum_info) = resolve_expected_enum(Some(&expected_ty), span, ctx)?;
    let enum_name = enum_name.clone();
    let variant = enum_info
        .variants
        .iter()
        .find(|variant| variant.name == variant_name)
        .ok_or_else(|| {
            MetelError::type_error(
                TypeErrorCode::T0001,
                format!("cannot unify `{variant_name}` with `{expected_ty}`"),
                span,
            )
        })?;
    if !variant.fields.is_empty() {
        return Err(MetelError::type_error(
            TypeErrorCode::T0003,
            format!("missing fields for `{enum_name}::{variant_name}`"),
            span,
        ));
    }
    let type_id = ctx.type_symbol_id(&enum_name);
    Ok(TypedExpr::StructLiteral {
        path: vec![enum_name.clone(), variant_name.to_string()],
        fields: vec![],
        ty: expected_ty,
        type_id,
        variant_id: ctx.variant_id_for(type_id, variant_name),
        span: span.clone(),
    })
}

/// Construct a `TypedBlock` for a generic (polymorphic) function body at call time.
///
/// RFC-0053 §4 (metel-core#757): `[T; N]` coerces to `T[]`, never the reverse
/// -- a `T[]` value has no statically-known length, so accepting it where a
/// specific `[T; N]` is expected defeats the type's entire point.
///
/// `construct_expr`'s `expected_ty`/`hint` parameter is advisory, not
/// enforced, for an argument that already has a fully-determined type of its
/// own (a bare identifier, unlike an array literal, which `Expr::Array`'s own
/// branch does shape against the hint) -- nothing else here rejects a `T[]`
/// argument passed where the hint specifically requires a `[T; N]`.
///
/// This is deliberately its own narrow, direction-aware check rather than a
/// change to `unify()`'s general Array/SizedArray matching: `unify()` is
/// shared by many symmetric/structural unification call sites throughout the
/// typechecker that have nothing to do with actual-vs-expected coercion
/// checking, and making it asymmetric there breaks real, legitimate uses of
/// the *valid* `[T; N]` -> `T[]` direction (confirmed directly -- an earlier
/// attempt that changed `unify()` itself passed the two repros in the linked
/// issue but failed 5 existing fixtures elsewhere in the corpus, plus a
/// generic-method case and a match-pattern-exhaustiveness case found by hand
/// that weren't in the corpus at all). Call this explicitly at every place an
/// argument's constructed type needs checking against its expected/declared
/// type instead.
fn reject_dynamic_array_where_sized_expected(
    expected: Option<&Type>,
    actual: &TypedExpr,
) -> Result<(), MetelError> {
    if let (Some(Type::SizedArray(_, n)), Type::Array(_)) =
        (expected, peel_type_references(actual.ty()))
    {
        return Err(MetelError::type_error(
            TypeErrorCode::T0001,
            format!("expected a fixed-size array of {n} element(s), got a dynamically-sized array"),
            actual.span(),
        ));
    }
    Ok(())
}

/// Instantiates `scheme` with fresh type vars, unifies each instantiated parameter
/// type with the corresponding runtime argument type (via `arg_types`), then runs the
/// construction pass on `body` with the resulting substitution.
/// Construct method-call arguments, hinting each with the corresponding non-self
/// parameter type from a concrete method function type so integer/float literals
/// adopt the expected element type (e.g. `List<i32>.push(5)` → `I32`).
fn construct_method_args(
    method_fun_ty: &Type,
    args: &[crate::data::ast::Expr],
    ctx: &mut ConstructCtx,
) -> Result<Vec<TypedExpr>, crate::data::error::MetelError> {
    if let Type::Fun(params, ..) = method_fun_ty {
        // params[0] is self/receiver; the rest correspond to args.
        let arg_params: Vec<Option<&Type>> = params
            .iter()
            .skip(1)
            .map(Some)
            .chain(std::iter::repeat(None))
            .take(args.len())
            .collect();
        args.iter()
            .zip(arg_params.iter())
            .map(|(a, hint)| {
                let typed = construct_expr(a, *hint, ctx)?;
                reject_dynamic_array_where_sized_expected(*hint, &typed)?;
                // RFC-0008 §6: same gap, same fix, as `try_generic_method_scheme`
                // below — a concrete (non-generic) method whose param is itself
                // `dyn Aspect` (e.g. `fun bar(&self, x: dyn Display)`).
                match hint {
                    Some(h) => maybe_dyn_coerce(h, typed, a.span(), ctx),
                    None => Ok(typed),
                }
            })
            .collect()
    } else {
        args.iter().map(|a| construct_expr(a, None, ctx)).collect()
    }
}

/// Every aspect and argument list the bounds of a scheme's parameter at `index` prove.
fn proven_bound_arguments(
    scheme: &TypeScheme,
    index: usize,
    registry: &TypeDefinitionRegistry,
    module: &[String],
) -> Vec<(String, Vec<InferType>)> {
    let named = scheme
        .aspect_arguments
        .get(index)
        .map_or(&[][..], Vec::as_slice);
    let mut found: Vec<(String, Vec<InferType>)> = named.to_vec();
    let bounds = scheme.bounds.get(index).map_or(&[][..], Vec::as_slice);
    for bound in bounds.iter().filter_map(GenericBound::aspect_name) {
        let mut written: Vec<Vec<InferType>> = named
            .iter()
            .filter(|(name, _)| name == bound)
            .map(|(_, arguments)| arguments.clone())
            .collect();
        if written.is_empty() {
            written.push(Vec::new());
        }
        let proven = written.into_iter().flat_map(|arguments| {
            super::inference::proven_aspects(
                registry,
                module,
                bound,
                arguments,
                &InferType::Var(scheme.quantified_vars[index]),
            )
        });
        for proven in proven {
            let witness = (proven.name, proven.arguments);
            // An aspect without arguments is a witness too: a call through its bound must reach its
            // method even when the type has an inherent method of the same name (metel-core#2479).
            if !found.contains(&witness) {
                found.push(witness);
            }
        }
    }
    found
}

/// The aspects a generic function's bounds prove at known type arguments (`X: Conv<i64>`, or a super-aspect
/// entry of `X`'s bound, metel-core#2136), as concrete types for one call: the type each type parameter stands
/// for, the aspect, and the arguments (metel-core#1987).
fn aspect_witnesses(
    scheme: &TypeScheme,
    registry: &TypeDefinitionRegistry,
    module: &[String],
    renaming: &HashMap<TypeVar, TypeVar>,
    subst: &Substitution,
    span: &crate::data::ast::Span,
) -> Vec<AspectWitness> {
    use super::conversions::infer_type_to_type;
    let mut rename = Substitution::new();
    for (original, fresh) in renaming {
        rename.bind(*original, InferType::Var(*fresh));
    }
    let mut witnesses = Vec::new();
    for (index, variable) in scheme.quantified_vars.iter().enumerate() {
        let Some(fresh) = renaming.get(variable) else {
            continue;
        };
        let Ok(receiver) = infer_type_to_type(&subst.apply(&InferType::Var(*fresh)), span) else {
            continue;
        };
        for (aspect, arguments) in proven_bound_arguments(scheme, index, registry, module) {
            let arguments: Result<Vec<_>, _> = arguments
                .iter()
                .map(|argument| infer_type_to_type(&subst.apply(&rename.apply(argument)), span))
                .collect();
            if let Ok(arguments) = arguments {
                witnesses.push(AspectWitness {
                    receiver: receiver.clone(),
                    aspect,
                    arguments,
                });
            }
        }
    }
    witnesses
}

// limit: ["LIMIT-EVALUATION-001"]
pub(super) fn construct_generic_body(
    scheme: &TypeScheme,
    params: &[crate::data::ast::Param],
    arg_types: &[crate::data::types::Type],
    body: &crate::data::ast::Block,
    span: &crate::data::ast::Span,
    type_ctx: &crate::pipeline::type_checking::type_engine::TypeCtx,
    options: crate::pipeline::type_checking::GenericBodyOptions<'_>,
) -> Result<crate::data::typed_ast::TypedBlock, crate::data::error::MetelError> {
    use super::conversions::{infer_type_to_type, type_to_infer};
    use crate::pipeline::type_checking::type_engine::{
        TypeVarGenerator, instantiate_with_renaming,
    };

    // Draw from the construction range, disjoint from the registry TypeVars (the local range,
    // allocated from 0 during build_registry). The substitution built here would otherwise
    // incorrectly resolve registry TypeVars when ConstructCtx::new applies it.
    let mut type_var_gen =
        TypeVarGenerator::in_range(crate::pipeline::type_checking::type_engine::CONSTRUCTION);

    let (instance, renaming) = instantiate_with_renaming(scheme, &mut type_var_gen);
    let InferType::Fun(param_infertypes, ret_infertype, ..) = instance else {
        return Err(crate::data::error::MetelError::internal(
            "construct_generic_body: scheme is not a function type",
        ));
    };

    // Unify instantiated param types with concrete arg types from runtime values.
    // Unification failures are skipped (not errors) — the typechecker already validated
    // the program; here we only need a "good enough" substitution for construction.
    // This handles cases where generic type parameters can't be recovered from runtime
    // values (e.g. `Named("MyResult", [])` vs `Named("MyResult", [T, E])`).
    let mut subst = Substitution::new();
    let values = arg_types.iter().map(type_to_infer);
    type_engine::bind_expected_found(
        &mut subst,
        param_infertypes.iter().zip(values),
        &type_ctx.registry,
        &type_ctx.current_module,
    );

    // metel-core#716: a type parameter that appears only in the return position (no
    // argument mentions it — `fun make<V>() -> V[]`, `List::new<T>() -> List<T>`) gets
    // nothing from the loop above. Before falling back to Never (which follows), also try
    // the caller's own expected return type — already correctly resolved at the call site
    // (the same computation `instantiate_scheme_with_expected_ret` does for the outer
    // call's own signature; this is that information's only path into the body's own
    // construction, which arg_types alone can never carry for a no-argument call).
    // Unification failures here are skipped for the same "good enough substitution"
    // reason as the argument loop above.
    if let Some(expected) = options.expected_ret
        && let Ok(s) = type_engine::unify(&subst.apply(&ret_infertype), &type_to_infer(expected))
    {
        subst = subst.compose(&s);
    }

    bind_evidence(scheme, &renaming, options.type_arguments, &mut subst);

    calls::backfill_row_remainders(
        scheme,
        &renaming,
        &mut subst,
        span,
        &type_ctx.registry,
        &type_ctx.current_module,
    )?;

    // Fill any still-unresolved type vars with Never (not Unit) so
    // `infer_type_to_type` does not error during construction. `unify` treats
    // `Never` as the bottom type and no-ops instead of binding (see `unify`'s
    // `(Never, _) | (_, Never) => Ok(Substitution::new())` arm), which is
    // exactly why a var can still be unresolved here even after the loop above
    // -- e.g. `value_to_type`'s own placeholder for an empty collection's
    // element type (#271) unifies as a no-op, leaving the element TypeVar
    // unbound. Defaulting to `Unit` here (as opposed to `Never`) would make
    // that placeholder look like a real concrete type to everything
    // downstream, which previously produced spurious construction errors for
    // any dead branch that called a non-Unit method on it; `Never` coerces to
    // any type through the rest of construction (binops, method-call
    // receivers) and defers to the evaluator's runtime dynamic dispatch
    // instead, matching this function's own "evaluation correctness is
    // unaffected -- runtime dispatch goes by value kind" contract.
    let all_free: std::collections::HashSet<_> = param_infertypes
        .iter()
        .chain(std::iter::once(&*ret_infertype))
        .flat_map(type_engine::free_vars)
        .collect();
    for v in all_free {
        if subst.lookup(v).is_none() {
            subst.bind(v, InferType::Never);
        }
    }

    let ret_ty = infer_type_to_type(
        &type_ctx
            .registry
            .resolve_row_views(&type_ctx.current_module, &subst.apply(&ret_infertype)),
        span,
    )
    .ok();

    // Generic bodies are reconstructed at runtime; their inner direct calls are
    // re-resolved here without a reference table (callee_id stamping is skipped),
    // and without pass 1's write-through analysis (empty set — same limitation).
    let resolved_facts = ResolvedInferenceFacts::empty();
    // `body` is the exact same `ast::Block` the ahead-of-time identity walk
    // already processed (every function body is walked regardless of whether
    // it turns out generic), so its `binding_spans` entries for spans inside
    // `body` already exist and apply unchanged across every monomorphizing
    // call — a binding's `LocalId`/`FieldId` is a property of its lexical
    // position, not of the concrete type args this call inferred
    // (ADR-0054 / metel-core#1052).
    let identity = FrozenIdentity {
        members: &type_ctx.members,
        binding_spans: &type_ctx.binding_spans,
    };
    let mut ctx = ConstructCtx::new(
        &subst,
        &type_ctx.scheme_ids,
        &type_ctx.registry,
        type_var_gen,
        // metel-core#1125: pass the frozen generic's own `current_module`
        // through so a static-method/constructor `Path` inside the
        // reconstructed body resolves its owning type by identity
        // (`ctx.written_type_id`) instead of falling back to `runtime`'s
        // global, cross-module, bare-name-keyed type table -- the root cause
        // of metel-core#1120.
        &type_ctx.current_module,
        &resolved_facts,
        identity,
    )?;

    // Map each declared parameter's identity to its fresh TypeVar so type annotations like `T[]`
    // in the body resolve to concrete types. `scheme.param_ids[i]` corresponds to
    // `quantified_vars[i]`, and `renaming` maps original TypeVar → fresh TypeVar.
    if !scheme.param_names.is_empty() {
        let mut gp: HashMap<crate::identity::TypeParamId, TypeVar> = HashMap::new();
        for (orig_var, id) in scheme.quantified_vars.iter().zip(&scheme.param_ids) {
            if let (Some(&fresh_var), Some(id)) = (renaming.get(orig_var), id) {
                gp.insert(*id, fresh_var);
            }
        }
        ctx.generic_params = gp;
    }
    ctx.generic_param_names = generic_param_names(scheme, &renaming);

    ctx.aspect_witnesses = aspect_witnesses(
        scheme,
        ctx.registry,
        ctx.current_module,
        &renaming,
        &subst,
        span,
    );

    ctx.push_scope();
    let saved_flow = ctx.flow_enter_body();
    for capture in options.capture_types {
        ctx.bind_capture(capture, span);
    }
    for (param, param_it) in params.iter().zip(param_infertypes.iter()) {
        let concrete_ty = infer_type_to_type(&subst.apply(param_it), span)
            .unwrap_or(crate::data::types::Type::unit());
        ctx.bind(&param.name, &param.span, concrete_ty);
    }
    let saved_return = ctx.push_return_type(ret_ty.clone());
    let typed_block = construct_block(body, ret_ty.as_ref(), &mut ctx)?;
    ctx.pop_return_type(saved_return);
    ctx.flow_exit_body(saved_flow);
    ctx.pop_scope();

    Ok(typed_block)
}

#[allow(clippy::too_many_arguments)]
// arch-implements: ["arch.type-inference.requirement-4"]
pub(super) fn construct_program(
    program: &Program,
    subst: &Substitution,
    scheme_ids: &SchemeIds,
    registry: &TypeDefinitionRegistry,
    type_var_gen: TypeVarGenerator,
    current_module: &[String],
    resolved_facts: &ResolvedInferenceFacts,
    identity: FrozenIdentity<'_>,
) -> Result<TypedProgram, MetelError> {
    let mut ctx = ConstructCtx::new(
        subst,
        scheme_ids,
        registry,
        type_var_gen,
        current_module,
        resolved_facts,
        identity,
    )?;

    // metel-core#736 / RFC-0138: hoist every top-level `FunDecl`'s own shape into
    // `ctx.fn_table` before constructing any declaration, so a bare reference to a
    // generic function (`let alias = identity;`) can find it regardless of
    // declaration order -- mirroring the local-struct hoist in `construct_block`.
    for decl in &program.decls {
        if let Decl::Fun(fd) = decl {
            ctx.register_fn_decl(
                fd.name.clone(),
                &fd.span,
                fd.params.clone(),
                fd.return_type.clone(),
                fd.body.clone(),
            );
        }
    }

    let mut out = vec![];
    for decl in &program.decls {
        let mut typed = construct_decl(decl, &mut ctx)?;
        // Assign each top-level function its stable identity so the
        // evaluator can register and dispatch it by `SymbolId` (METEL-187). Only
        // genuine top-level declarations are post-processed here; methods and
        // nested/local functions keep `def_id: None`.
        if let (TypedDecl::Fun(f), Decl::Fun(fd)) = (&mut typed, decl) {
            f.def_id = ctx.declared_symbol_at(&fd.span);
        }
        // Same identity assignment for top-level `let`/`mut` (ADR-0042): only
        // module-level bindings reach this loop, so this never touches a block-local
        // or `for`-init binding (those keep `def_id: None` from construction).
        if let (TypedDecl::Let(ld), Decl::Let(d)) = (&mut typed, decl) {
            ld.def_id = ctx.declared_symbol_at(&d.span);
        }
        if let (TypedDecl::Mut(md), Decl::Mut(d)) = (&mut typed, decl) {
            md.def_id = ctx.declared_symbol_at(&d.span);
        }
        construct_local_items_of_generic_bodies(&typed, &mut ctx);
        out.push(typed);
    }
    out.append(&mut ctx.lifted_local_impls);
    Ok(out)
}

/// A generic body is only constructed per call, at run time, which discards the impls it lifts. A type
/// declared in such a body, and its impls, name none of the enclosing generics or bindings, so they are
/// the same for every call: each block of the body that declares any is constructed once, here, from the
/// declarations alone, and the typed impls it lifts join the module's (metel-core#1979). The block itself is
/// not kept. A failure is left to the per-call construction, which reports it against the call.
fn construct_local_items_of_generic_bodies(typed: &TypedDecl, ctx: &mut ConstructCtx) {
    let mut bodies: Vec<&Block> = Vec::new();
    match typed {
        TypedDecl::Fun(function) => {
            if let FunBody::Generic(body) = &function.body {
                bodies.push(body);
            }
        }
        TypedDecl::Impl(implementation) => {
            for method in &implementation.methods {
                if let FunBody::Generic(body) = &method.body {
                    bodies.push(body);
                }
            }
        }
        _ => {}
    }
    let mut blocks: Vec<&Block> = Vec::new();
    for body in bodies {
        crate::data::decl_walk::for_each_block(body, &mut |block| blocks.push(block));
    }
    for block in blocks {
        let items: Vec<Decl> = block
            .stmts
            .iter()
            .filter(|statement| {
                matches!(statement, Decl::Struct(_) | Decl::Enum(_) | Decl::Impl(_))
            })
            .cloned()
            .collect();
        if !items.iter().any(|item| matches!(item, Decl::Impl(_))) {
            continue;
        }
        let items = Block {
            stmts: items,
            tail: None,
            span: block.span.clone(),
        };
        let _ = construct_block(&items, None, ctx);
    }
}

mod narrowing;

mod declarations;
use declarations::construct_decl;

fn construct_block(
    block: &Block,
    expected_tail_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedBlock, MetelError> {
    ctx.push_scope();
    ctx.push_struct_scope();
    ctx.flow.push_scope();
    // Hoist struct/enum declarations defined in this block so they are available
    // for any expression in the block regardless of declaration order.
    for decl in &block.stmts {
        if let Decl::Struct(sd) = decl {
            let fields = sd
                .fields
                .iter()
                .map(|f| {
                    let ty = resolved_to_type(
                        &ctx.type_expr_to_infer_ctx(&f.type_ann),
                        ctx.subst,
                        &f.span,
                    )?;
                    Ok((f.name.clone(), ty, f.span.clone()))
                })
                .collect::<Result<_, MetelError>>()?;
            ctx.register_local_struct(sd.name.clone(), fields, &sd.span);
        }
        if let Decl::Enum(ed) = decl {
            ctx.register_local_enum(ed.name.clone(), &ed.span);
        }
    }
    // metel-core#736 / RFC-0138: hoist this block's own nested `FunDecl`s the same
    // way, so a bare reference to a nested generic function works regardless of
    // whether the reference textually precedes or follows the declaration --
    // matching how `hoist_fun_decls` already makes nested mutual recursion work
    // on the inference side.
    for decl in &block.stmts {
        if let Decl::Fun(fd) = decl {
            ctx.register_fn_decl(
                fd.name.clone(),
                &fd.span,
                fd.params.clone(),
                fd.return_type.clone(),
                fd.body.clone(),
            );
        }
    }
    let mut stmts = vec![];
    for stmt in &block.stmts {
        let typed = construct_decl(stmt, ctx)?;
        if let TypedDecl::Impl(implementation) = &typed
            && matches!(
                implementation.target_type_id,
                Some(crate::identity::symbols::SymbolId::BlockLocal(_))
            )
        {
            ctx.lifted_local_impls.push(typed.clone());
        }
        stmts.push(typed);
    }
    let tail = match &block.tail {
        Some(e) => {
            let constructed = construct_expr(e, expected_tail_ty, ctx)?;
            let constructed = match expected_tail_ty {
                Some(t) => {
                    let constructed =
                        maybe_singleton_coerce(t, constructed, e.span(), ctx.registry)?;
                    maybe_dyn_coerce(t, constructed, e.span(), ctx)?
                }
                None => constructed,
            };
            Some(Box::new(constructed))
        }
        None => None,
    };
    ctx.pop_struct_scope();
    ctx.pop_scope();
    // Bindings introduced in this block leave move tracking; a partial move of an
    // *outer* binding made inside the block survives the pop (it is not in this
    // scope's shadow list), which is what an `if` / `match` join then reads.
    ctx.flow.pop_scope();
    Ok(TypedBlock {
        stmts,
        tail,
        span: block.span.clone(),
    })
}

mod expressions;
use expressions::{construct_expr, construct_stmt};

mod patterns;
pub(super) use patterns::{
    NominalPatternKind, PatternTypes, resolve_bare_variant, resolve_nested_patterns,
    resolve_struct_pattern,
};
use patterns::{
    block_result_type, builtin_pattern_method_expr, construct_enum_literal_ty, construct_match,
    enum_variant_type_param_remap, find_loop_break_type, fun_body_diverges, is_variant_uninhabited,
    merge_branch_types,
};

mod calls;
use calls::{
    GenericArgs, GenericMethodCall, check_fun_call_aspect_arguments, check_fun_call_assoc_eq,
    check_fun_call_bounds, check_fun_call_neg_bounds, check_scheme_aspect_arguments,
    check_scheme_assoc_eq, check_scheme_bounds, check_scheme_neg_bounds,
    check_type_aspect_arguments, check_type_does_not_satisfy_bound, check_type_satisfies_bounds,
    construct_call, dispatch_for_resolved_method, instantiate_scheme_for_call, resolve_aspect_id,
    resolve_generic_method_call,
};

#[cfg(test)]
mod tests;

/// Whether `ty` is a type an unsuffixed literal can take: any integer or float type for an integer
/// literal, either float type for a float literal.
fn literal_can_take(lit: &Literal, ty: &Type) -> bool {
    match lit {
        Literal::Int(_) => integer_range(ty).is_some() || matches!(ty, Type::F32 | Type::F64),
        Literal::Float(_) => matches!(ty, Type::F32 | Type::F64),
        _ => false,
    }
}

/// Whether the position's expected type already decides the literal's type, so that
/// `construct_literal_type` did not fall through to its `i64` / `f64` default.
fn expected_fixes_literal(lit: &Literal, expected: Option<&Type>) -> bool {
    match (lit, expected) {
        (Literal::Int(_), Some(t)) => {
            integer_range(t).is_some() || matches!(t, Type::F32 | Type::F64)
        }
        (Literal::Float(_), Some(t)) => matches!(t, Type::F32 | Type::F64),
        _ => false,
    }
}

fn construct_literal_type(
    lit: &Literal,
    expected_ty: Option<&Type>,
    span: &Span,
) -> Result<Type, MetelError> {
    use crate::data::ast::{FloatKind, IntKind};
    match lit {
        Literal::Int(n) => match expected_ty {
            Some(Type::I8) => Ok(Type::I8),
            Some(Type::I16) => Ok(Type::I16),
            Some(Type::I32) => Ok(Type::I32),
            Some(Type::U8) => Ok(Type::U8),
            Some(Type::U16) => Ok(Type::U16),
            Some(Type::U32) => Ok(Type::U32),
            Some(Type::U64) => {
                if *n < 0 {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0005,
                        format!(
                            "integer literal `{n}` is negative and cannot be used as a u64 index"
                        ),
                        span,
                    ));
                }
                Ok(Type::U64)
            }
            Some(Type::F32) => Ok(Type::F32),
            Some(Type::F64) => Ok(Type::F64),
            _ => Ok(Type::I64),
        },
        Literal::Float(_) => match expected_ty {
            Some(Type::F32) => Ok(Type::F32),
            _ => Ok(Type::F64),
        },
        Literal::SizedInt { kind, .. } => Ok(match kind {
            IntKind::I8 => Type::I8,
            IntKind::I16 => Type::I16,
            IntKind::I32 => Type::I32,
            IntKind::I64 => Type::I64,
            IntKind::U8 => Type::U8,
            IntKind::U16 => Type::U16,
            IntKind::U32 => Type::U32,
            IntKind::U64 => Type::U64,
        }),
        Literal::SizedFloat { kind, .. } => Ok(match kind {
            FloatKind::F32 => Type::F32,
            FloatKind::F64 => Type::F64,
        }),
        Literal::Char(_) => Ok(Type::Char),
        Literal::Boolean(_) => Ok(Type::Boolean),
        Literal::Str(_) => Ok(Type::Str),
        Literal::Unit => Ok(Type::unit()),
    }
}

// arch-implements: ["arch.type-construction.requirement-7"]
// limit: ["LIMIT-TYPE-CONSTRUCTION-003"]
fn construct_binop(
    lhs: &Expr,
    op: &BinOp,
    rhs: &Expr,
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let lhs_built = construct_expr(lhs, None, ctx)?;
    let rhs_built = construct_expr(rhs, None, ctx)?;
    // If one operand is a polymorphic literal that defaulted to i64/f64, and the other
    // has a more specific numeric type, re-build the literal with the concrete type.
    let lt = lhs_built.ty().clone();
    let rt = rhs_built.ty().clone();
    let (lhs, rhs) = if (lt == Type::I64 || lt == Type::F64) && rt.is_numeric() && rt != lt {
        (construct_expr(lhs, Some(&rt), ctx)?, rhs_built)
    } else if (rt == Type::I64 || rt == Type::F64) && lt.is_numeric() && lt != rt {
        (lhs_built, construct_expr(rhs, Some(&lt), ctx)?)
    } else {
        (lhs_built, rhs_built)
    };
    let ty = match op {
        BinOp::Add => {
            let t = lhs.ty();
            if !matches!(t, Type::Str | Type::Never) && !t.is_numeric() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0005,
                    format!("`+` requires a numeric type or String operands, got `{t}`"),
                    span,
                ));
            }
            t.clone()
        }
        BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
            let t = lhs.ty();
            if !matches!(t, Type::Never) && !t.is_numeric() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0005,
                    format!("arithmetic operator requires a numeric type operand, got `{t}`"),
                    span,
                ));
            }
            t.clone()
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let t = lhs.ty();
            if !matches!(t, Type::Str | Type::Char | Type::Never) && !t.is_numeric() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0005,
                    format!(
                        "ordering comparison requires a numeric type or String operands, got `{t}`"
                    ),
                    span,
                ));
            }
            Type::Boolean
        }
        BinOp::Eq | BinOp::Ne => {
            // metel-core#279: this arm previously returned `Type::Boolean` with no
            // operand check at all, sitting right beside the ordering arm above that
            // does check. Pass 1 only constrains the two operands to unify *with each
            // other*, so mixed types were caught by unification while same-type-on-both
            // -sides reached an evaluator that only has `==` arms for the primitive
            // scalars — producing an I0001 internal error at run time for references,
            // structs, enums (including `Option`), arrays, tuples and unit.
            //
            // Deliberately *rejects* rather than peeling references: peeling would
            // silently commit the language to referent-equality semantics, and whether
            // two references should compare referents (Rust) or identity (Go) is an open
            // design question (metel-core#263 was the tracking issue; it has since been
            // retargeted to Copy rules, so this question has no open issue). Rejecting is direction-neutral, and
            // status-quo-preserving since these already failed, just badly.
            //
            // The real fix is routing `==` through the `Eq` aspect (RFC-0062);
            // this guard relaxes as that lands. Recorded as LIMIT-TYPE-CONSTRUCTION-003.
            let t = lhs.ty();
            if !matches!(t, Type::Str | Type::Char | Type::Boolean | Type::Never) && !t.is_numeric()
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0005,
                    format!(
                        "equality comparison requires a primitive operand (numeric, \
                         boolean, String, or char), got `{t}`; `==` does not yet dispatch \
                         through the `Eq` aspect — use `.eq(..)` on a type that implements it"
                    ),
                    span,
                ));
            }
            Type::Boolean
        }
        BinOp::And | BinOp::Or => Type::Boolean,
        BinOp::Range | BinOp::RangeInclusive => Type::Named(
            "Range".to_string(),
            vec![Type::I64],
            crate::data::types::NominalId::NONE,
        ),
    };
    Ok(TypedExpr::BinOp(
        Box::new(lhs),
        op.clone(),
        Box::new(rhs),
        ty,
        span.clone(),
    ))
}

fn type_to_type_expr(ty: &Type) -> TypeExpr {
    let named = |s: &str| TypeExpr::Named(s.to_string(), vec![], Span::new(0, 0, "").into());
    match ty {
        Type::I64 => named("i64"),
        Type::F64 => named("f64"),
        Type::Boolean => named("boolean"),
        Type::Char => named("Char"),
        Type::Str => named("String"),
        Type::Never => named("!"),
        Type::I8 => named("i8"),
        Type::I16 => named("i16"),
        Type::I32 => named("i32"),
        Type::U8 => named("u8"),
        Type::U16 => named("u16"),
        Type::U32 => named("u32"),
        Type::U64 => named("u64"),
        Type::F32 => named("f32"),
        Type::Record(fields) => TypeExpr::Record(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), type_to_type_expr(ty)))
                .collect(),
        ),
        Type::OpenRecord { fields, tail } => TypeExpr::OpenRecord(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), type_to_type_expr(ty)))
                .collect(),
            crate::data::ast::RowTail {
                var: Some(tail.to_string()),
                span: Span::new(0, 0, ""),
                bare: false,
            },
        ),
        Type::SymbolicRow { name, .. } => named(name),
        Type::Array(item) => TypeExpr::Array(Box::new(type_to_type_expr(item))),
        Type::SizedArray(item, n) => TypeExpr::SizedArray(Box::new(type_to_type_expr(item)), *n),
        Type::Reference(item) => TypeExpr::Reference(Box::new(type_to_type_expr(item))),
        Type::MutReference(item) => TypeExpr::MutReference(Box::new(type_to_type_expr(item))),
        Type::Fun(params, ret, call_multiplicity, use_multiplicity, call_mutation) => {
            TypeExpr::Fun {
                params: params.iter().map(type_to_type_expr).collect(),
                return_type: Some(Box::new(type_to_type_expr(ret))),
                call_multiplicity: *call_multiplicity,
                call_mutation: *call_mutation,
                use_multiplicity: *use_multiplicity,
            }
        }
        Type::Named(name, args, ..) => TypeExpr::Named(
            name.clone(),
            args.iter().map(type_to_type_expr).collect(),
            Span::new(0, 0, "").into(),
        ),
        Type::Residual {
            brand,
            args,
            fields,
        } => TypeExpr::RecordProjection {
            path: vec![brand.clone()],
            args: args.iter().map(type_to_type_expr).collect(),
            fields: fields.iter().map(|(name, _)| name.clone()).collect(),
            span: Span::new(0, 0, ""),
        },
        Type::Dyn {
            aspect, type_args, ..
        } => TypeExpr::DynAspect {
            bound: Box::new(TypeExpr::Named(
                aspect.clone(),
                type_args.iter().map(type_to_type_expr).collect(),
                Span::new(0, 0, "").into(),
            )),
            markers: Vec::new(),
            span: Span::new(0, 0, ""),
        },
    }
}

/// A synthetic `Result::<variant>` / `Option::<variant>` pattern for the `?` desugar,
/// carrying the interned variant / field identities (ADR-0054 / #1062b). `field` is
/// `None` for a unit variant (`None`).
fn core_variant_pattern(
    ctx: &ConstructCtx,
    owner: (&str, crate::identity::symbols::SymbolId),
    variant: &str,
    field: Option<&str>,
    local_id: Option<crate::identity::LocalId>,
    span: &Span,
) -> TypedPattern {
    let (enum_name, enum_symbol) = owner;
    let enum_id = Some(enum_symbol);
    TypedPattern::EnumVariant {
        path: vec![enum_name.to_string(), variant.to_string()],
        variant_id: ctx.variant_id_for(enum_id, variant),
        fields: field
            .map(|field| {
                (
                    field.to_string(),
                    ctx.variant_field_id(enum_id, variant, field),
                    local_id,
                )
            })
            .into_iter()
            .collect(),
        rest: false,
        span: span.clone(),
    }
}

/// The core `Result`/`Option` a resolved type names (RFC-0182): by declaration identity,
/// falling back to the bare spelling only when no identity was resolved.
fn core_head(
    ty: &Type,
    name: &str,
    symbol: crate::identity::symbols::SymbolId,
    arity: usize,
) -> bool {
    matches!(ty, Type::Named(n, args, id)
        if args.len() == arity && match id.get() { Some(id) => id == symbol, None => n == name })
}

fn construct_propagate_error(
    expr: &Expr,
    span: &Span,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    // The `?`-desugar's synthesized `Ok`/`Some`-arm `value` and `Err`-arm `error`
    // bindings share one id, bound by the identity walk at the `?`'s own
    // span (metel-core#1098 / allocate.rs's `PropagateError` case) — the two
    // are mutually exclusive match arms, so one frame slot serves both.
    let local_id = ctx.local_binding_at(span);
    let scrutinee = construct_expr(expr, None, ctx)?;
    let option_id = crate::identity::symbols::SYM_TYPE_OPTION;
    if core_head(scrutinee.ty(), "Option", option_id, 1) {
        return construct_propagate_option(scrutinee, span, local_id, ctx);
    }
    construct_propagate_result(scrutinee, span, local_id, ctx)
}

/// The `error` value a `?` on a `Result` returns: the bound error itself, or `E2::from(error)`.
fn propagate_err_value(
    source_err_ty: Type,
    target_err_ty: Type,
    local_id: Option<crate::identity::LocalId>,
    span: &Span,
) -> TypedExpr {
    if source_err_ty == target_err_ty {
        TypedExpr::Ident(
            "error".to_string(),
            local_id.map(crate::identity::BindingId::Local),
            source_err_ty,
            span.clone(),
        )
    } else {
        TypedExpr::Cast {
            expr: Box::new(TypedExpr::Ident(
                "error".to_string(),
                local_id.map(crate::identity::BindingId::Local),
                source_err_ty,
                span.clone(),
            )),
            target_type: type_to_type_expr(&target_err_ty),
            ty: target_err_ty,
            span: span.clone(),
        }
    }
}

/// `e?` for `e: Result<T, E1>` in a function returning `Result<U, E2>`: the `Ok` value, or an
/// early `Err` with `E2::from(error)` when the error types differ.
fn construct_propagate_result(
    scrutinee: TypedExpr,
    span: &Span,
    local_id: Option<crate::identity::LocalId>,
    ctx: &ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let result_id = crate::identity::symbols::SYM_TYPE_RESULT;
    let (ok_ty, source_err_ty) = match scrutinee.ty() {
        Type::Named(..) if core_head(scrutinee.ty(), "Result", result_id, 2) => {
            let Type::Named(_, args, ..) = scrutinee.ty() else {
                unreachable!("core_head matched a Named type")
            };
            (args[0].clone(), args[1].clone())
        }
        other => {
            return Err(MetelError::type_error(
                TypeErrorCode::T0005,
                format!("`?` requires a Result<T, E> or Option<T> expression, got `{other}`"),
                span,
            ));
        }
    };

    let return_ty = ctx.current_return_ty.clone().ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0005,
            "`?` can only be used inside a function or closure that returns Result<T, E> or Option<T>",
            span,
        )
    })?;
    let target_err_ty = match &return_ty {
        Type::Named(_, args, ..) if core_head(&return_ty, "Result", result_id, 2) => {
            args[1].clone()
        }
        other => {
            return Err(MetelError::type_error(
                TypeErrorCode::T0005,
                format!(
                    "`?` requires the enclosing function to return Result<T, E>, got `{other}`"
                ),
                span,
            ));
        }
    };

    let ok_arm = TypedMatchArm {
        pattern: core_variant_pattern(
            ctx,
            ("Result", result_id),
            "Ok",
            Some("value"),
            local_id,
            span,
        ),
        guard: None,
        body: TypedBlock {
            stmts: vec![],
            tail: Some(Box::new(TypedExpr::Ident(
                "value".to_string(),
                local_id.map(crate::identity::BindingId::Local),
                ok_ty.clone(),
                span.clone(),
            ))),
            span: span.clone(),
        },
        span: span.clone(),
    };

    let err_value = propagate_err_value(source_err_ty, target_err_ty, local_id, span);
    let err_arm = TypedMatchArm {
        pattern: core_variant_pattern(
            ctx,
            ("Result", result_id),
            "Err",
            Some("error"),
            local_id,
            span,
        ),
        guard: None,
        body: TypedBlock {
            stmts: vec![TypedDecl::Stmt(Box::new(TypedStmt::Expr(
                TypedExpr::Return(TypedReturnExpr {
                    value: Some(Box::new(TypedExpr::StructLiteral {
                        path: vec!["Result".to_string(), "Err".to_string()],
                        fields: vec![("error".to_string(), err_value)],
                        ty: return_ty,
                        type_id: Some(crate::identity::symbols::SYM_TYPE_RESULT),
                        variant_id: ctx
                            .variant_id_for(Some(crate::identity::symbols::SYM_TYPE_RESULT), "Err"),
                        span: span.clone(),
                    })),
                    span: span.clone(),
                }),
            )))],
            tail: None,
            span: span.clone(),
        },
        span: span.clone(),
    };

    Ok(TypedExpr::Match(TypedMatchExpr {
        scrutinee: Box::new(scrutinee),
        arms: vec![ok_arm, err_arm],
        expr_type: ok_ty,
        span: span.clone(),
    }))
}

/// RFC-0182: `e?` for `e: Option<T>` in a function returning `Option<U>`.
/// Desugars to `match e { Some { value } => value, None => return None }`.
fn construct_propagate_option(
    scrutinee: TypedExpr,
    span: &Span,
    local_id: Option<crate::identity::LocalId>,
    ctx: &ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    let option_id = crate::identity::symbols::SYM_TYPE_OPTION;
    let Type::Named(_, args, ..) = scrutinee.ty() else {
        unreachable!("core_head matched a Named type")
    };
    let ok_ty = args[0].clone();
    let return_ty = ctx.current_return_ty.clone().ok_or_else(|| {
        MetelError::type_error(
            TypeErrorCode::T0005,
            "`?` can only be used inside a function or closure that returns Result<T, E> or Option<T>",
            span,
        )
    })?;
    if !core_head(&return_ty, "Option", option_id, 1) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0005,
            format!(
                "`?` on an Option requires the enclosing function to return Option<T>, got `{return_ty}`"
            ),
            span,
        ));
    }

    let some_arm = TypedMatchArm {
        pattern: core_variant_pattern(
            ctx,
            ("Option", option_id),
            "Some",
            Some("value"),
            local_id,
            span,
        ),
        guard: None,
        body: TypedBlock {
            stmts: vec![],
            tail: Some(Box::new(TypedExpr::Ident(
                "value".to_string(),
                local_id.map(crate::identity::BindingId::Local),
                ok_ty.clone(),
                span.clone(),
            ))),
            span: span.clone(),
        },
        span: span.clone(),
    };
    let none_arm = TypedMatchArm {
        pattern: core_variant_pattern(ctx, ("Option", option_id), "None", None, local_id, span),
        guard: None,
        body: TypedBlock {
            stmts: vec![TypedDecl::Stmt(Box::new(TypedStmt::Expr(
                TypedExpr::Return(TypedReturnExpr {
                    value: Some(Box::new(TypedExpr::StructLiteral {
                        path: vec!["Option".to_string(), "None".to_string()],
                        fields: vec![],
                        ty: return_ty,
                        type_id: Some(option_id),
                        variant_id: ctx.variant_id_for(Some(option_id), "None"),
                        span: span.clone(),
                    })),
                    span: span.clone(),
                }),
            )))],
            tail: None,
            span: span.clone(),
        },
        span: span.clone(),
    };

    Ok(TypedExpr::Match(TypedMatchExpr {
        scrutinee: Box::new(scrutinee),
        arms: vec![some_arm, none_arm],
        expr_type: ok_ty,
        span: span.clone(),
    }))
}

/// The first shared-reference type encountered walking an lvalue path towards its root,
/// if any. Mirrors `typed_ast::is_lvalue_path`'s shape deliberately: the two must agree on
/// what a path *is*, or one admits a form the other rejects (see #313).
fn shared_reference_root_in_lvalue_path(expr: &TypedExpr) -> Option<&Type> {
    match expr {
        TypedExpr::FieldAccess { object, .. }
        | TypedExpr::Index { object, .. }
        | TypedExpr::UnaryOp(UnaryOp::Deref, object, _, _) => {
            if let Type::Reference(inner) = object.ty() {
                Some(inner.as_ref())
            } else {
                shared_reference_root_in_lvalue_path(object)
            }
        }
        _ => None,
    }
}

/// The inclusive range of values an integer type holds, or `None` for a type that is not an integer.
fn integer_range(ty: &Type) -> Option<(i128, i128)> {
    Some(match ty {
        Type::I8 => (i128::from(i8::MIN), i128::from(i8::MAX)),
        Type::I16 => (i128::from(i16::MIN), i128::from(i16::MAX)),
        Type::I32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        Type::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
        Type::U8 => (0, i128::from(u8::MAX)),
        Type::U16 => (0, i128::from(u16::MAX)),
        Type::U32 => (0, i128::from(u32::MAX)),
        Type::U64 => (0, i128::from(u64::MAX)),
        _ => return None,
    })
}

/// An unsuffixed integer literal must fit the type inference gave it (metel-core#1482). `negated`
/// is set for the operand of a unary minus, which is judged as the negative value it writes, so
/// `-128` fits `i8` although `128` does not.
fn check_integer_literal_fits(
    value: i64,
    negated: bool,
    ty: &Type,
    span: &Span,
) -> Result<(), MetelError> {
    let Some((min, max)) = integer_range(ty) else {
        return Ok(());
    };
    let written = if negated {
        -i128::from(value)
    } else {
        i128::from(value)
    };
    if (min..=max).contains(&written) {
        return Ok(());
    }
    let sign = if negated { "-" } else { "" };
    Err(MetelError::parse(
        crate::data::error::ParseErrorCode::P0002,
        format!("integer literal `{sign}{value}` does not fit `{ty}` ({min}..={max})"),
        span,
    ))
}

impl ConstructCtx<'_> {
    /// Construct an unsuffixed or suffixed literal expression, range-checking an integer literal
    /// against the type inference solved for it, falling back to the expected type.
    fn construct_literal_expr(
        &self,
        lit: &Literal,
        expected_ty: Option<&Type>,
        span: &Span,
        negated: bool,
    ) -> Result<TypedExpr, MetelError> {
        let mut ty = construct_literal_type(lit, expected_ty, span)?;
        let inferred = self
            .resolved_facts
            .definition_expression_types()
            .get(span)
            .and_then(|inferred| resolved_to_type(inferred, self.subst, span).ok());
        // The expected type is only a hint from the position the literal sits in. Where the position
        // gives none (the right-hand side of an assignment to a field or element, a variant field,
        // a sibling operand), inference has still fixed the literal's type, and the run-time value
        // must be of that type or the next operation on it sees an `i64` where it expects a `u8`.
        if let Some(fixed) = inferred.as_ref().filter(|t| literal_can_take(lit, t))
            && !expected_fixes_literal(lit, expected_ty)
        {
            ty = fixed.clone();
        }
        if let Literal::Int(value) = lit {
            let judged = inferred.as_ref().filter(|t| integer_range(t).is_some());
            check_integer_literal_fits(*value, negated, judged.unwrap_or(&ty), span)?;
        }
        Ok(TypedExpr::Literal(lit.clone(), ty, span.clone()))
    }
}

// arch-implements: ["arch.type-construction.requirement-7"]
fn construct_unaryop(
    op: &UnaryOp,
    operand: &Expr,
    span: &Span,
    expected_ty: Option<&Type>,
    ctx: &mut ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    // RFC-0248: the argument a final `..` leaves to the callee's default takes the parameter's type;
    // its `()` operand is a placeholder, never checked against it.
    if matches!(op, UnaryOp::Omitted) {
        return Ok(TypedExpr::UnaryOp(
            UnaryOp::Omitted,
            Box::new(TypedExpr::Literal(
                Literal::Unit,
                Type::unit(),
                span.clone(),
            )),
            expected_ty.cloned().unwrap_or(Type::Never),
            span.clone(),
        ));
    }
    let operand = match (op, operand) {
        (UnaryOp::Neg, Expr::Literal(lit @ Literal::Int(_), literal_span)) => {
            ctx.construct_literal_expr(lit, expected_ty, literal_span, true)?
        }
        _ => construct_expr(operand, expected_ty, ctx)?,
    };
    let ty = match op {
        UnaryOp::Neg => {
            let t = operand.ty();
            if !matches!(t, Type::Never) && !t.is_numeric() {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0005,
                    format!("unary negation requires a numeric type operand, got `{t}`"),
                    span,
                ));
            }
            t.clone()
        }
        UnaryOp::Not | UnaryOp::Absent => Type::Boolean,
        UnaryOp::Omitted => unreachable!("an omitted argument returns above"),
        // metel-core#280: addressability is checked here, not at run time. The rule is
        // purely syntactic on the typed AST, so it was always static-determinable; the
        // evaluator used to decide it with the same predicate and raise
        // `MetelError::internal` on failure — an internal error for a documented,
        // user-reachable rejection (RFC-0044 §9), raised only after any side effects in
        // the surrounding statement had already run.
        UnaryOp::Ref | UnaryOp::RefMut => {
            if !crate::data::typed_ast::is_lvalue_path(&operand) {
                // `&<rvalue>` / `&var <rvalue>` is temporary lifetime extension
                // (matching Rust/C++: `foo(&Vec::new())`, `foo(&mut Vec::new())`):
                // materialize the value into a fresh, independent storage cell
                // instead of requiring the caller to bind it to a name first. Sound
                // for both forms — nothing outside this expression can ever alias the
                // cell, so a mutable reference to it can never conflict with anything.
                let mutable = matches!(op, UnaryOp::RefMut);
                let inner_ty = operand.ty().clone();
                let ty = if mutable {
                    Type::MutReference(Box::new(inner_ty))
                } else {
                    Type::Reference(Box::new(inner_ty))
                };
                return Ok(TypedExpr::RefTemp {
                    init: Box::new(operand),
                    mutable,
                    ty,
                    span: span.clone(),
                });
            }
            if matches!(op, UnaryOp::RefMut) {
                // `&var` cannot manufacture exclusive access out of any shared
                // reference encountered along the lvalue path, whether spelled
                // explicitly (`&var *r`) or through selectors (`&var r.field`).
                if let Some(shared_inner) = shared_reference_root_in_lvalue_path(&operand) {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0006,
                        format!(
                            "cannot take `&var` through a shared reference `&{shared_inner}`; \
                             a shared reference never grants write access"
                        ),
                        span,
                    ));
                }
            }
            if matches!(op, UnaryOp::RefMut) {
                Type::MutReference(Box::new(operand.ty().clone()))
            } else {
                Type::Reference(Box::new(operand.ty().clone()))
            }
        }
        UnaryOp::Deref => match operand.ty() {
            Type::Reference(inner) | Type::MutReference(inner) => *inner.clone(),
            t => {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0002,
                    format!("cannot dereference non-pointer type `{t}`"),
                    span,
                ));
            }
        },
    };
    Ok(TypedExpr::UnaryOp(
        op.clone(),
        Box::new(operand),
        ty,
        span.clone(),
    ))
}

/// Peels every reference layer of a chain down to the first non-reference type
/// (RFC-0067a §3's auto-deref chain guarantee — `&&T` derefs through both levels —
/// applies uniformly to field access and method dispatch; a single-level
/// peel leaves a receiver like `&&mut Counter` still wrapped after one step).
fn peel_type_references(ty: &Type) -> &Type {
    match ty {
        Type::Reference(inner) | Type::MutReference(inner) => peel_type_references(inner),
        other => other,
    }
}

fn type_chain_provides_mut_access(ty: &Type) -> bool {
    match ty {
        Type::MutReference(_) => true,
        Type::Reference(inner) => type_chain_provides_mut_access(inner),
        _ => false,
    }
}

/// RFC-0078 §3.3: the inhabited-singleton coercion. If `actual`'s type is a named
/// enum with more than one variant, exactly one of which is inhabited (by the same
/// rule `check_match_exhaustiveness` uses) with exactly one field, and that field's
/// (substituted) type equals `expected`, wrap `actual` in `SingletonCoerce`.
/// Otherwise return `actual` unchanged. Mirrors `maybe_dyn_coerce`'s shape and
/// call-site pattern — called from the same handful of sites that have a genuine
/// expected type in hand.
fn maybe_singleton_coerce(
    expected: &Type,
    actual: TypedExpr,
    span: &Span,
    registry: &TypeDefinitionRegistry,
) -> Result<TypedExpr, MetelError> {
    let actual_ty = actual.ty().clone();
    if &actual_ty == expected {
        return Ok(actual);
    }
    // RFC-0151: a record literal (a tuple is one) coerces its fields one by one to the expected row.
    if let (
        Type::Record(expected_fields),
        TypedExpr::RecordLiteral {
            fields,
            spread: None,
            span: literal_span,
            ..
        },
    ) = (expected, &actual)
        && fields.len() == expected_fields.len()
        && fields
            .iter()
            .zip(expected_fields)
            .all(|((label, _), (expected_label, _))| label == expected_label)
    {
        let fields = fields
            .iter()
            .cloned()
            .zip(expected_fields)
            .map(|((label, item), (_, expected))| {
                Ok((
                    label,
                    maybe_singleton_coerce(expected, item, span, registry)?,
                ))
            })
            .collect::<Result<Vec<_>, MetelError>>()?;
        return Ok(TypedExpr::RecordLiteral {
            fields,
            spread: None,
            ty: expected.clone(),
            span: literal_span.clone(),
        });
    }
    let Type::Named(name, type_args, ..) = &actual_ty else {
        return Ok(actual);
    };
    let Some(enum_info) = registry.enum_info_by_decl_name(name) else {
        return Ok(actual);
    };
    if enum_info.variants.len() <= 1 {
        return Ok(actual);
    }
    let remap = enum_variant_type_param_remap(enum_info, type_args);
    let mut inhabited: Option<&VariantInfo> = None;
    for v in &enum_info.variants {
        if is_variant_uninhabited(v, &remap, span) {
            continue;
        }
        if v.fields.len() != 1 || inhabited.is_some() {
            // Zero/multi-field sole-inhabited variant, or more than one inhabited
            // variant: the conditions for the rule don't hold (RFC-0078 §3.3).
            return Ok(actual);
        }
        inhabited = Some(v);
    }
    let Some(variant) = inhabited else {
        return Ok(actual);
    };
    let field = &variant.fields[0];
    let field_ty = infer_type_to_type(&remap.apply(&field.ty), &field.span)?;
    if &field_ty != expected {
        return Ok(actual);
    }
    Ok(TypedExpr::SingletonCoerce {
        inner: Box::new(actual),
        variant: variant.name.clone(),
        field: field.name.clone(),
        ty: field_ty,
        span: span.clone(),
    })
}

/// RFC-0008 §6: implicit coercion of a concrete value to an aspect object (`dyn
/// Aspect`). Mirrors `maybe_singleton_coerce`'s shape and
/// call-site pattern — called from the same handful of sites that have a genuine
/// expected type in hand, plus the monomorphic argument-construction site (which
/// those two don't reach; argument-passing is checked by direct `Type` equality,
/// not through these coercion hooks).
///
/// Object safety is not re-checked here: `expected` being `Type::Dyn` at all
/// already passed `ty_at`'s `TypeExpr::DynAspect` arm (`projections.rs`), which
/// runs in a separate, earlier whole-program pass before Pass 1 inference even
/// starts — by construction, every `Type::Dyn` this function ever sees names an
/// object-safe aspect.
fn maybe_dyn_coerce(
    expected: &Type,
    actual: TypedExpr,
    span: &Span,
    ctx: &ConstructCtx,
) -> Result<TypedExpr, MetelError> {
    // RFC-0219: every site that coerces a value to its expected type (a binding, a return, a block or branch
    // tail, an array element, a call argument) requires a copyable function value where `copy fun(T): U` is
    // expected: `unify` accepts the other direction, so the requirement is checked here.
    if let (
        Type::Fun(.., crate::data::types::UseMultiplicity::Copy, _),
        Type::Fun(.., crate::data::types::UseMultiplicity::Move, _),
    ) = (expected, actual.ty())
    {
        return Err(copy_requirement_error(expected, actual.ty(), span));
    }
    if let Some((aspect_id, methods)) = callable_object_evidence(expected, actual.ty(), span, ctx)?
    {
        return Ok(TypedExpr::DynCoerce {
            inner: Box::new(actual),
            aspect_id,
            methods,
            ty: expected.clone(),
            span: span.clone(),
        });
    }
    let (target, source) = match (expected, actual.ty()) {
        (
            Type::Reference(target) | Type::MutReference(target),
            Type::Reference(source) | Type::MutReference(source),
        ) if matches!(target.as_ref(), Type::Dyn { .. }) => {
            if matches!(expected, Type::MutReference(_))
                && matches!(actual.ty(), Type::Reference(_))
            {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0006,
                    format!("cannot coerce a shared reference to `{expected}`"),
                    span,
                ));
            }
            (target.as_ref(), source.as_ref())
        }
        (target @ Type::Dyn { .. }, source) => (target, source),
        _ => return Ok(actual),
    };
    let Type::Dyn {
        aspect,
        aspect_id,
        type_args,
    } = target
    else {
        unreachable!("the erasure target is an aspect object");
    };
    let actual_ty = source.clone();
    if &actual_ty == target {
        if matches!(expected, Type::Reference(_)) && matches!(actual.ty(), Type::MutReference(_)) {
            let referent =
                TypedExpr::UnaryOp(UnaryOp::Deref, Box::new(actual), actual_ty, span.clone());
            return Ok(TypedExpr::UnaryOp(
                UnaryOp::Ref,
                Box::new(referent),
                expected.clone(),
                span.clone(),
            ));
        }
        return Ok(actual);
    }
    if actual_ty == Type::Never {
        return Ok(actual);
    }
    // RFC-0232 rule 3: a function value is the callable object of its row as it is; inference has matched
    // the row and checked the level, and a callable aspect's method is called on a function value directly.
    if matches!(actual_ty, Type::Fun(..))
        && aspect_id.is_some_and(crate::identity::symbols::is_callable_aspect)
    {
        return Ok(actual);
    }
    if matches!(actual_ty, Type::Dyn { .. }) {
        return Err(MetelError::type_error(
            TypeErrorCode::T0012,
            format!("cannot coerce `{actual_ty}` to `{expected}`"),
            span,
        ));
    }
    let unsupported = || {
        MetelError::type_error(
            TypeErrorCode::T0012,
            format!(
                "`{actual_ty}` does not implement `{}` (required for erasure)",
                target.to_string().trim_start_matches("dyn "),
            ),
            span,
        )
    };
    let aspect_id = aspect_id
        .or_else(|| resolve_aspect_id(ctx, aspect))
        .ok_or_else(unsupported)?;
    let methods = ctx
        .registry
        .erased_method_evidence(ctx.current_module, &actual_ty, aspect, aspect_id, type_args)
        .ok_or_else(unsupported)?;
    Ok(TypedExpr::DynCoerce {
        inner: Box::new(actual),
        aspect_id,
        methods,
        ty: expected.clone(),
        span: span.clone(),
    })
}

/// RFC-0232 rule 5: a value of a type other than a function type, stored in a slot of a written function
/// type by value or behind `&`, becomes the slot's callable object (rule 1): the evidence is that of the
/// slot's aspect at the slot's argument row and result, and a `copy` slot takes only a `Copy` value
/// (rule 9). `None` when `expected` is no such slot or `actual` no such value; an exclusive borrow never
/// gets here (rule 10), inference has already rejected it.
fn callable_object_evidence(
    expected: &Type,
    actual: &Type,
    span: &Span,
    ctx: &ConstructCtx,
) -> Result<Option<(SymbolId, Vec<crate::data::typed_ast::ErasedMethod>)>, MetelError> {
    let (slot, source) = match (expected, actual) {
        (Type::Reference(slot), Type::Reference(source) | Type::MutReference(source)) => {
            (slot.as_ref(), source.as_ref())
        }
        (slot, source) => (slot, source),
    };
    if matches!(
        source,
        Type::Fun(..) | Type::Never | Type::Dyn { .. } | Type::Reference(_) | Type::MutReference(_)
    ) {
        return Ok(None);
    }
    let Some(object) = type_engine::function_object(slot) else {
        return Ok(None);
    };
    let Type::Dyn {
        aspect,
        aspect_id: Some(aspect_id),
        type_args,
    } = &object
    else {
        unreachable!("a function type's object names a builtin callable aspect");
    };
    let aspect_id = *aspect_id;
    let refused = |reason: String| {
        MetelError::type_error(
            TypeErrorCode::T0012,
            format!("`{source}` cannot be stored as `{slot}`: {reason}"),
            span,
        )
    };
    if matches!(
        slot,
        Type::Fun(.., crate::data::types::UseMultiplicity::Copy, _)
    ) && !matches!(expected, Type::Reference(_))
        && !ctx.registry.type_is_copy(ctx.current_module, source)
    {
        return Err(refused("it is not `Copy`".to_owned()));
    }
    let methods = ctx
        .registry
        .erased_method_evidence(ctx.current_module, source, aspect, aspect_id, type_args)
        .ok_or_else(|| {
            refused(format!(
                "it does not implement `{}`",
                object.to_string().trim_start_matches("dyn ")
            ))
        })?;
    Ok(Some((aspect_id, methods)))
}

/// RFC-0166: a written function type `fun(T): U` is move-only. When a `let` / `var`
/// binding (or a `for`-init binding) is annotated with a function type, the
/// binding takes that written type — not the value's own. A function value the
/// compiler proved copyable (a named function, a capture-free closure) is
/// accepted into the slot by moving; its `Copy`-ness is dropped at the boundary
/// and not re-derived downstream. Re-stamping the RHS node's stated type here is
/// what makes the move checker (which reads `let_decl.value.ty()`) see the
/// binding as move-only.
///
/// Only the outer use-multiplicity axis can differ at this point — Pass 1's
/// `unify` already accepted the first-order `Copy → Move` direction and rejected
/// every genuine mismatch, so this never masks an error. `expected` not being a
/// function type, or `actual` already carrying it, is the no-op path.
fn maybe_fn_move_coerce(
    expected: &Type,
    actual: TypedExpr,
    span: &Span,
) -> Result<TypedExpr, MetelError> {
    if !matches!(expected, Type::Fun(..)) || actual.ty() == expected {
        return Ok(actual);
    }
    // RFC-0219: a `copy` slot takes only a function value proved copyable.
    if let (
        Type::Fun(.., crate::data::types::UseMultiplicity::Copy, _),
        Type::Fun(.., crate::data::types::UseMultiplicity::Move, _),
    ) = (expected, actual.ty())
    {
        return Err(copy_requirement_error(expected, actual.ty(), span));
    }
    if matches!(actual.ty(), Type::Fun(..)) {
        return Ok(actual.with_ty(expected.clone()));
    }
    Ok(actual)
}

/// RFC-0219 (metel-core#2175): `copy` written in the prefix of a closure literal asserts that the closure is copyable, which
/// holds exactly when every capture is `Copy`. A shared reference is `Copy`; an exclusive reference `[&var x]` is not; an owned
/// or cloned capture is `Copy` when its type is. Returns the error for the first capture that is not, naming it.
fn closure_copy_assertion_error(
    captures: &[crate::data::ast::CaptureSpec],
    ctx: &ConstructCtx<'_>,
) -> Option<MetelError> {
    use crate::data::ast::CaptureSpec;
    for capture in captures {
        let (name, span, why) = match capture {
            // An initializer's type is not known here; the assertion is checked on the typed closure.
            CaptureSpec::SharedRef { .. } | CaptureSpec::Init { .. } => continue,
            CaptureSpec::MutRef { name, span } => (
                name,
                span,
                "an exclusive reference `&var` is never `Copy`".to_string(),
            ),
            CaptureSpec::Owned { name, span } | CaptureSpec::Clone { name, span } => {
                match ctx.lookup_at(span) {
                    Some(ty) if ctx.registry.type_is_copy(ctx.current_module, ty) => continue,
                    Some(ty) => (
                        name,
                        span,
                        format!("`{name}` has type `{ty}`, which is not `Copy`"),
                    ),
                    None => (
                        name,
                        span,
                        format!("the type of `{name}` is not known to be `Copy`"),
                    ),
                }
            }
        };
        return Some(MetelError::type_error(
            TypeErrorCode::T0001,
            format!(
                "this closure is written `copy`, but its capture `{name}` is not copyable: {why}. A `copy` closure's captures \
                 must all be `Copy`; drop `copy` to let the closure be move-only"
            ),
            span,
        ));
    }
    None
}

/// RFC-0219: the error for a function value that is not copyable where a `copy` function type is required.
pub(super) fn copy_requirement_error(
    expected: impl std::fmt::Display,
    actual: impl std::fmt::Display,
    span: &Span,
) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0001,
        format!(
            "expected `{expected}`, got `{actual}`: a function value is copyable only if it is a named function \
             or a closure whose captures are all `Copy` (a `[&var x]` capture is not)"
        ),
        span,
    )
}

// ── Typed place construction ──────────────────────────────────────────────────

fn assign_target_to_typed_place(
    target: &AssignTarget,
    ctx: &mut ConstructCtx<'_>,
) -> Result<TypedPlace, MetelError> {
    match target {
        AssignTarget::Ident(name, span) => Ok(TypedPlace::Ident(
            name.clone(),
            ctx.binding_id_at(span),
            span.clone(),
        )),
        AssignTarget::FieldAccess {
            object,
            field,
            span,
        } => Ok(TypedPlace::Field {
            object: Box::new(expr_to_typed_place(object, ctx)?),
            field: field.clone(),
            span: span.clone(),
        }),
        AssignTarget::Index {
            object,
            index,
            span,
        } => {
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
            Ok(TypedPlace::Index {
                object: Box::new(expr_to_typed_place(object, ctx)?),
                index: Box::new(typed_idx),
                span: span.clone(),
            })
        }
        // RFC-0110: `*p = v`. `*` must name a `&var T` — writing through a shared `&T`
        // is not permitted, matching `&`'s read-only contract.
        AssignTarget::Deref { object, span } => {
            let typed_object = construct_expr(object, None, ctx)?;
            match typed_object.ty() {
                Type::MutReference(_) => Ok(TypedPlace::Deref {
                    object: Box::new(typed_object),
                    span: span.clone(),
                }),
                t => Err(MetelError::type_error(
                    TypeErrorCode::T0002,
                    format!("cannot write through `{t}`; `&var T` required"),
                    span,
                )),
            }
        }
    }
}

fn expr_to_typed_place(expr: &Expr, ctx: &mut ConstructCtx<'_>) -> Result<TypedPlace, MetelError> {
    match expr {
        Expr::Ident(name, span) => Ok(TypedPlace::Ident(
            name.clone(),
            ctx.binding_id_at(span),
            span.clone(),
        )),
        Expr::FieldAccess {
            object,
            field,
            span,
        } => Ok(TypedPlace::Field {
            object: Box::new(expr_to_typed_place(object, ctx)?),
            field: field.clone(),
            span: span.clone(),
        }),
        Expr::Index {
            object,
            index,
            span,
        } => {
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
            Ok(TypedPlace::Index {
                object: Box::new(expr_to_typed_place(object, ctx)?),
                index: Box::new(typed_idx),
                span: span.clone(),
            })
        }
        Expr::UnaryOp(UnaryOp::Deref, inner, span) => Ok(TypedPlace::Deref {
            object: Box::new(construct_expr(inner, None, ctx)?),
            span: span.clone(),
        }),
        _ => Err(MetelError::internal(
            "invalid sub-expression in assignment target",
        )),
    }
}

fn typed_place_ty(
    place: &TypedPlace,
    ctx: &mut ConstructCtx<'_>,
    span: &Span,
) -> Result<Type, MetelError> {
    match place {
        TypedPlace::Ident(name, _, ident_span) => {
            ctx.lookup_at(ident_span).cloned().ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("use of undeclared variable `{name}`"),
                    ident_span,
                )
            })
        }
        TypedPlace::Deref { object, .. } => match object.ty() {
            Type::MutReference(inner) => Ok((**inner).clone()),
            t => Err(MetelError::type_error(
                TypeErrorCode::T0002,
                format!("cannot write through `{t}`; `&var T` required"),
                span,
            )),
        },
        TypedPlace::Field {
            object,
            field,
            span: field_span,
        } => {
            // Reach through a reference at any step of the path, not just the root:
            // `s.t.0 = v` for `s: &var S` resolves `s.t` through this arm.
            let object_ty = peel_type_references(&typed_place_ty(object, ctx, field_span)?).clone();
            typed_place_field_ty(&object_ty, field, field_span, ctx)
        }
        TypedPlace::Index { object, .. } => {
            let object_ty = peel_type_references(&typed_place_ty(object, ctx, span)?).clone();
            match object_ty {
                Type::SizedArray(elem, _) => Ok((*elem).clone()),
                // Not T0002 (#633): the element type is already known here --
                // `values: i64[]` is fully annotated -- and no annotation
                // could fix this. `T[]` views are unconditionally immutable
                // through an index (RFC-0126), independent of whether the
                // binding itself is `var`; that's a different failure shape
                // than T0006's three forms (all of which name a `let`
                // binding that a `var` would fix).
                Type::Array(_) => Err(MetelError::type_error(
                    TypeErrorCode::T0023,
                    "cannot assign through `[T]`: array views are immutable; use `[T; N]` or `List<T>`",
                    span,
                )),
                _ => Err(MetelError::type_error(
                    TypeErrorCode::T0002,
                    "cannot infer array type for assignment; add a type annotation",
                    span,
                )),
            }
        }
    }
}

fn typed_place_field_ty(
    object_ty: &Type,
    field: &str,
    field_span: &Span,
    ctx: &mut ConstructCtx<'_>,
) -> Result<Type, MetelError> {
    match object_ty {
        Type::Record(fields) => fields
            .iter()
            .find(|(name, _)| name == field)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field}` on record"),
                    field_span,
                )
            }),
        // metel-core#1465: a residual reached through `&var` is only writable at
        // the fields it still has; widening back to the full brand needs the
        // owning binding, not a reference.
        Type::Residual { brand, fields, .. } => fields
            .iter()
            .find(|(name, _)| name == field)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| {
                MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!("no field `{field}` on `{brand}.{{ .. }}`"),
                    field_span,
                )
            }),
        Type::Named(struct_name, type_args, nominal_id) => {
            // metel-core#1222: prefer the identity the value's own type
            // already carries over a bare-name re-lookup, which conflates
            // same-named structs declared in different modules.
            let struct_id = nominal_id
                .get()
                .or_else(|| ctx.written_type_id(struct_name));
            if let Some(type_params) =
                struct_id.and_then(|id| ctx.registry.raw_struct_type_params().get(&id))
            {
                let raw_fields = struct_id
                    .and_then(|id| ctx.registry.raw_struct_env().get(&id))
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("unknown type `{struct_name}`"),
                            field_span,
                        )
                    })?;
                let raw_ty = raw_fields
                    .iter()
                    .find(|entry| entry.name == field)
                    .map(|entry| entry.ty.clone())
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("no field `{field}` on `{struct_name}`"),
                            field_span,
                        )
                    })?;
                let mut remap = Substitution::new();
                for (&tp, arg) in type_params.iter().zip(type_args.iter()) {
                    remap.bind(tp, type_to_infer(arg));
                }
                infer_type_to_type(&remap.apply(&raw_ty), field_span)
            } else if let Some(raw_fields) =
                struct_id.and_then(|id| ctx.registry.raw_struct_env().get(&id))
            {
                let raw_ty = raw_fields
                    .iter()
                    .find(|entry| entry.name == field)
                    .map(|entry| entry.ty.clone())
                    .ok_or_else(|| {
                        MetelError::type_error(
                            TypeErrorCode::T0003,
                            format!("no field `{field}` on `{struct_name}`"),
                            field_span,
                        )
                    })?;
                infer_type_to_type(&ctx.subst.apply(&raw_ty), field_span)
            } else {
                let fields = ctx.get_struct_fields(struct_name).ok_or_else(|| {
                    MetelError::type_error(
                        TypeErrorCode::T0003,
                        format!("unknown type `{struct_name}`"),
                        field_span,
                    )
                })?;
                let field_entry =
                    fields
                        .iter()
                        .find(|entry| entry.0 == field)
                        .ok_or_else(|| {
                            MetelError::type_error(
                                TypeErrorCode::T0003,
                                format!("no field `{field}` on `{struct_name}`"),
                                field_span,
                            )
                        })?;
                Ok(field_entry.1.clone())
            }
        }
        _ => Err(MetelError::type_error(
            TypeErrorCode::T0002,
            "cannot infer struct type for field assignment; add a type annotation",
            field_span,
        )),
    }
}

/// RFC-0282 decision 1 (metel-core#2482): bind each evidence parameter of a rebuilt body to the type the
/// call passed for it. It occurs in no parameter and not in the result, so the argument types and the
/// expected result never name it.
fn bind_evidence(
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    type_arguments: &[crate::data::types::Type],
    subst: &mut Substitution,
) {
    for (position, ty) in scheme.evidence_positions().into_iter().zip(type_arguments) {
        if let Some(&fresh) = scheme
            .quantified_vars
            .get(position)
            .and_then(|var| renaming.get(var))
            && subst.lookup(fresh).is_none()
        {
            subst.bind(fresh, super::conversions::type_to_infer(ty));
        }
    }
}

/// A rebuilt generic body's type parameters by name, each as its fresh variable (RFC-0282 `T::f`).
fn generic_param_names(
    scheme: &TypeScheme,
    renaming: &HashMap<TypeVar, TypeVar>,
    // resolution-freeze-allow: the type parameter names of the one generic body being rebuilt, unique within that function's scheme; a `T` written in its body is a path segment, read once at `T::f` (RFC-0282).
) -> HashMap<String, TypeVar> {
    scheme
        .param_names
        .iter()
        .zip(&scheme.quantified_vars)
        .filter_map(|(name, orig_var)| Some((name.clone(), *renaming.get(orig_var)?)))
        .collect()
}
