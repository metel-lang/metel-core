//! Eager validation of names used in annotation positions.
//!
//! ## Why this is a separate pass
//!
//! Resolving `Handle.{ fd }` to a row needs the struct's field types, so it happens in
//! `conversions::resolve_record_projection_type` — which is **infallible**, because every
//! `TypeExpr` → `InferType` conversion path is. That means it cannot report *why* a
//! projection failed; it can only return a stand-in that fails later, somewhere else,
//! with a message about the wrong thing.
//!
//! This pass exists so the diagnosis happens where an error *can* be returned. It runs
//! after the registry is complete and before inference. In addition to record projections,
//! it rejects named types and aspects that cannot resolve in their declaring scope.
//!
//! - the projected type does not exist,
//! - it exists but is not a struct (only structs have rows to project),
//! - it is a struct but has no such field,
//! - a named type or aspect does not exist.
//!
//! ## Coverage, and why under-coverage is the safe direction
//!
//! It walks every type-bearing annotation position, including bounds, generic closure
//! signatures, casts, ascriptions, and explicit call type arguments. The verdict reuses
//! registry lookups rather than re-deriving visibility rules, so imports and qualified
//! paths agree with the rest of the typechecker.

use std::collections::{HashMap, HashSet};

use super::inference::primitive_type_from_name;
use super::object_safety::check_object_safe;
use super::object_safety::mentions_self;
use crate::data::ast::{
    AspectDecl, AspectMethod, AssignTarget, Block, Bound, BoundHead, Decl, Expr, ForInit, FunDecl,
    GenericParam, ImplBlock, Param, Program, Span, Stmt, TypeExpr, Visibility, WhereClause,
};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::pipeline::type_checking::type_engine::{TypeDefinitionRegistry, VisibleTypeKind};

/// Entry in a generics set that marks "an anonymous row argument is allowed here" (a function
/// parameter's type). It cannot collide with a generic's name.
const ANONYMOUS_ROW_MARKER: &str = "..<anonymous>";

/// Check every type and aspect name reachable in an annotation position.
///
/// # Errors
/// Returns `T0003` for an unknown type/aspect or an invalid record projection.
pub(super) fn check(
    program: &Program,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<(), MetelError> {
    // Declaration order of top-level structs, used only for the forward-reference case
    // below. Struct *field* types are converted while the registry is still being built,
    // so a field projecting a struct declared later resolves against an incomplete
    // registry and silently stores a stand-in. This pass runs against the *complete*
    // registry and would otherwise call that fine, leaving the mistake to surface much
    // later as a bare `cannot unify … with B.{ x }`.
    let struct_order: HashMap<&str, usize> = program
        .decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| match d {
            Decl::Struct(sd) => Some((sd.name.as_str(), i)),
            _ => None,
        })
        .collect();

    let cx = Cx {
        registry,
        current_module,
        struct_order,
    };
    for (index, decl) in program.decls.iter().enumerate() {
        cx.decl(decl, Some(index), &HashSet::new(), false, None, &[])?;
    }
    Ok(())
}

/// Where an anonymous open record was written, for the wording of its `T0032` (metel-core#1484).
/// The advice differs by position because what works does: a closure infers the exact
/// record when its return annotation is omitted, a named function, a method or an aspect method
/// declaration that omits it returns `()` (RFC-0193), and a closure cannot name a row parameter.
#[derive(Clone, Copy)]
enum OpenRecordPosition {
    FunctionReturn,
    MethodReturn,
    AspectMethodReturn,
    ClosureReturn,
    FunctionType,
}

impl OpenRecordPosition {
    /// The rest of the message after "is not supported in": the position and what works there.
    fn explanation(self) -> &'static str {
        match self {
            Self::FunctionReturn => {
                "a return type; instead, write the record in full (`-> { x: i64, y: i64 }`), name \
                 a `record` or a type alias for it, or name a `record`-kinded generic parameter \
                 when the row comes from an argument (`-> { x: i64, ..R }`). A function with no \
                 return type returns `()` and never infers it (RFC-0181, RFC-0193)"
            }
            Self::MethodReturn => {
                "a return type; instead, write the record in full (`-> { x: i64, y: i64 }`), or \
                 name a `row`-kinded generic parameter when the row comes from an argument \
                 (`-> { x: i64, ..R }`). A method does not infer its return type: leaving it out \
                 makes it return `()` (RFC-0181)"
            }
            Self::AspectMethodReturn => {
                "a return type; instead, write the record in full (`-> { x: i64, y: i64 }`), or \
                 name a `row`-kinded generic parameter when the row comes from an argument \
                 (`-> { x: i64, ..R }`). An aspect method declaration does not infer its return \
                 type: leaving it out makes it return `()` (RFC-0181)"
            }
            Self::ClosureReturn => {
                "a return type; instead, omit the closure's return annotation so the exact record \
                 is inferred, or write the record in full (`-> { x: i64, y: i64 }`). A closure \
                 cannot name a row parameter (RFC-0181)"
            }
            Self::FunctionType => {
                "a function type; name a `row`-kinded generic parameter (`..R`) instead, and \
                 share the one `R` between the parameter and the result when the callback maps \
                 records of one shape (RFC-0181)"
            }
        }
    }
}

struct Cx<'a> {
    registry: &'a TypeDefinitionRegistry,
    current_module: &'a [String],
    struct_order: HashMap<&'a str, usize>,
}

impl Cx<'_> {
    #[allow(clippy::too_many_arguments)]
    fn decl(
        &self,
        decl: &Decl,
        at: Option<usize>,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        match decl {
            Decl::Fun(fun) => {
                self.fun(fun, generics, self_allowed, self_target, local_types, true)?;
            }
            Decl::Let(d) => {
                if let Some(t) = &d.type_ann {
                    self.ty(t, &d.span, generics, self_allowed, self_target, local_types)?;
                }
                self.expr(&d.value, generics, self_allowed, self_target, local_types)?;
            }
            Decl::LetPattern(d) => {
                self.expr(&d.value, generics, self_allowed, self_target, local_types)?;
            }
            Decl::Mut(d) => {
                if let Some(t) = &d.type_ann {
                    self.ty(t, &d.span, generics, self_allowed, self_target, local_types)?;
                }
                self.expr(&d.value, generics, self_allowed, self_target, local_types)?;
            }
            Decl::Struct(sd) => {
                let scope = Self::with_generics(generics, &sd.generics);
                self.bounds(
                    &sd.generics,
                    sd.where_clause.as_ref(),
                    &sd.span,
                    &scope,
                    local_types,
                )?;
                for f in &sd.fields {
                    if sd.visibility == Visibility::Public && f.visibility == Visibility::Public {
                        let what = format!("public field `{}` of `{}`", f.name, sd.name);
                        self.no_private_names(&f.type_ann, &f.span, None, &what)?;
                    }
                    // `at` marks this struct's own position, so a field projecting a
                    // struct declared later can be reported precisely.
                    self.ty_at(
                        &f.type_ann,
                        &f.span,
                        at,
                        &scope,
                        false,
                        None,
                        false,
                        local_types,
                    )?;
                }
            }
            Decl::Enum(ed) => {
                let scope = Self::with_generics(generics, &ed.generics);
                self.bounds(
                    &ed.generics,
                    ed.where_clause.as_ref(),
                    &ed.span,
                    &scope,
                    local_types,
                )?;
                for v in &ed.variants {
                    for f in &v.fields {
                        self.ty(&f.type_ann, &f.span, &scope, false, None, local_types)?;
                    }
                }
            }
            Decl::Impl(ib) => {
                self.impl_block(ib, generics, local_types)?;
            }
            Decl::Aspect(ad) => self.aspect(ad, generics, local_types)?,
            Decl::TypeAlias(_) => {
                unreachable!("RFC-0160 type aliases are expanded before projection checking")
            }
            Decl::Stmt(stmt) => {
                self.stmt(stmt, generics, self_allowed, self_target, local_types)?;
            }
        }
        Ok(())
    }

    fn fun(
        &self,
        fun: &FunDecl,
        inherited_generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
        public_api: bool,
    ) -> Result<(), MetelError> {
        if public_api && fun.visibility == Visibility::Public {
            let what = format!("public function `{}`", fun.name);
            for p in &fun.params {
                if let Some(t) = &p.type_ann {
                    self.no_private_names(t, &p.span, self_target, &what)?;
                }
            }
            if let Some(t) = &fun.return_type {
                self.no_private_names(t, &fun.span, self_target, &what)?;
            }
        }
        let generics = Self::with_generics(inherited_generics, &fun.generics);
        self.bounds(
            &fun.generics,
            fun.where_clause.as_ref(),
            &fun.span,
            &generics,
            local_types,
        )?;
        self.opaque_tails(fun, public_api && fun.visibility == Visibility::Public)?;
        // RFC-0121 item 2 / #1381: an anonymous row argument (`Builder<..>`) is
        // allowed throughout a function's reusable type positions. Inference gives
        // each occurrence a fresh row variable; the marker is carried through the
        // whole function scope so returns, locals, and nested annotations use the
        // same validation path as parameters.
        let mut param_generics = generics.clone();
        param_generics.insert(ANONYMOUS_ROW_MARKER.to_string());
        for p in &fun.params {
            self.param(p, &param_generics, self_allowed, self_target, local_types)?;
        }
        if let Some(t) = &fun.return_type {
            let position = if self_target.is_some() {
                OpenRecordPosition::MethodReturn
            } else {
                OpenRecordPosition::FunctionReturn
            };
            Self::reject_anonymous_open_record(t, position)?;
            self.ty_return(
                t,
                &fun.span,
                &param_generics,
                self_allowed,
                self_target,
                local_types,
            )?;
        }
        self.block(
            &fun.body,
            &param_generics,
            self_allowed,
            self_target,
            local_types,
        )
    }

    fn block(
        &self,
        block: &Block,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        let mut types = HashSet::new();
        for decl in &block.stmts {
            match decl {
                Decl::Struct(sd) => {
                    types.insert(sd.name.clone());
                }
                Decl::Enum(ed) => {
                    types.insert(ed.name.clone());
                }
                _ => {}
            }
        }
        let mut nested_local_types = local_types.to_vec();
        nested_local_types.push(types);
        for d in &block.stmts {
            self.decl(
                d,
                None,
                generics,
                self_allowed,
                self_target,
                &nested_local_types,
            )?;
        }
        if let Some(tail) = &block.tail {
            self.expr(
                tail,
                generics,
                self_allowed,
                self_target,
                &nested_local_types,
            )?;
        }
        Ok(())
    }

    fn stmt(
        &self,
        stmt: &Stmt,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        match stmt {
            Stmt::While(w) => {
                self.expr(
                    &w.condition,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )?;
                self.block(&w.body, generics, self_allowed, self_target, local_types)
            }
            Stmt::For(f) => {
                if let Some(init) = &f.init {
                    match init {
                        ForInit::Let(d) => self.decl(
                            &Decl::Let(d.clone()),
                            None,
                            generics,
                            self_allowed,
                            self_target,
                            local_types,
                        )?,
                        ForInit::Mut(d) => self.decl(
                            &Decl::Mut(d.clone()),
                            None,
                            generics,
                            self_allowed,
                            self_target,
                            local_types,
                        )?,
                        ForInit::Expr(e) => {
                            self.expr(e, generics, self_allowed, self_target, local_types)?;
                        }
                    }
                }
                if let Some(condition) = &f.condition {
                    self.expr(condition, generics, self_allowed, self_target, local_types)?;
                }
                if let Some(step) = &f.step {
                    self.expr(step, generics, self_allowed, self_target, local_types)?;
                }
                self.block(&f.body, generics, self_allowed, self_target, local_types)
            }
            Stmt::ForIn(f) => {
                self.expr(
                    &f.iterable,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )?;
                self.block(&f.body, generics, self_allowed, self_target, local_types)
            }
            Stmt::Expr(e) => self.expr(e, generics, self_allowed, self_target, local_types),
        }
    }

    fn ty(
        &self,
        te: &TypeExpr,
        span: &Span,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        self.ty_at(
            te,
            span,
            None,
            generics,
            self_allowed,
            self_target,
            false,
            local_types,
        )
    }

    /// `T0032` for an anonymous open record (`{ x: T, .. }`) in a position whose meaning is not
    /// settled: a return type or a written function type. Its tail would be a fresh variable at
    /// each occurrence, which has no clear reading there (an existential for a return, a
    /// rank-1 or rank-2 row for a function type). RFC-0181 decides that both stay unsupported;
    /// the message names what works instead, which differs by position (metel-core#1484).
    fn reject_anonymous_open_record(
        te: &TypeExpr,
        position: OpenRecordPosition,
    ) -> Result<(), MetelError> {
        match crate::pipeline::type_checking::conversions::find_anonymous_open_record_tail(te) {
            Some(tail) => Err(MetelError::type_error(
                TypeErrorCode::T0032,
                format!(
                    "an anonymous open record (`{{ x: T, .. }}`) is not supported in {}",
                    position.explanation()
                ),
                &tail.span,
            )),
            None => Ok(()),
        }
    }

    fn ty_return(
        &self,
        te: &TypeExpr,
        span: &Span,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        self.ty_at(
            te,
            span,
            None,
            generics,
            self_allowed,
            self_target,
            true,
            local_types,
        )
    }

    /// Recurse through a type expression, checking every projection inside it — so a
    /// projection nested in `{ inner: Handle.{ fd } }` or `Handle.{ fd }[]` is checked too.
    ///
    /// `field_of` is `Some(index)` only when this type is a struct field's annotation; see
    /// the forward-reference note in `check`.
    ///
    /// `self_target` is the enclosing impl block's own concrete target name, when known
    /// (#774) — distinct from `self_allowed`, since `Self` is legal but has no concrete
    /// name to resolve to inside an aspect's own (abstract) method declaration. Only a
    /// `RecordProjection` whose path is exactly `Self` ever reads it.
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn ty_at(
        &self,
        te: &TypeExpr,
        span: &Span,
        field_of: Option<usize>,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        impl_aspect_allowed: bool,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        match te {
            TypeExpr::RecordProjection {
                path,
                args,
                fields,
                span,
            } => {
                self.residual_base(path, args, generics, span)?;
                // RFC-0253: an instantiated base is checked as the named type it spells.
                if !args.is_empty() {
                    self.ty_at(
                        &TypeExpr::Named(path.join("::"), args.clone(), span.clone().into()),
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                self.projection(path, fields, span, field_of, self_target)
            }
            TypeExpr::Named(name, args, _) => {
                if !self.is_type_name(name, generics, self_allowed, local_types) {
                    return Err(Self::unknown_type(name, span));
                }
                // RFC-0121 item 2: a `row`-kinded parameter's argument must be
                // a record type or a spliced row variable, never an ordinary
                // type (and a `row` argument can't stand in for an ordinary one).
                // Types with no `row` parameters have no registered kinds:
                // every parameter is then ordinary.
                let kinds = self
                    .registry
                    .type_param_row_kinds_for(self.current_module, name)
                    .cloned()
                    .unwrap_or_default();
                for (i, a) in args.iter().enumerate() {
                    let wants_row = kinds.get(i).copied().unwrap_or(false);
                    // A record type is a valid argument for either kind
                    // (`Box<{ x: i64 }>`); only the `..R` splice is
                    // row-only.
                    let fits = if wants_row {
                        matches!(
                            a,
                            TypeExpr::RowArg(_)
                                | TypeExpr::RowArgLiteral(_)
                                | TypeExpr::Record(_)
                                | TypeExpr::OpenRecord(..)
                        )
                    } else {
                        !matches!(a, TypeExpr::RowArg(_) | TypeExpr::RowArgLiteral(_))
                    };
                    if !fits {
                        let param = self
                            .registry
                            .struct_generic_names_for(self.current_module, name)
                            .and_then(|names| names.get(i))
                            .map_or_else(
                                || format!("generic parameter {}", i + 1),
                                |param| format!("generic parameter `{param}`"),
                            );
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0012,
                            if wants_row {
                                // row-binders legality-5: a type where a row is expected is
                                // an error suggesting the row of that type, `..T`.
                                let suggestion = match a {
                                    TypeExpr::Named(written, written_args, _)
                                        if written_args.is_empty() =>
                                    {
                                        format!("; to use the public fields of `{written}`, write `..{written}`")
                                    }
                                    _ => String::new(),
                                };
                                format!(
                                    "{param} of `{name}` is `row`-kinded; its argument must be \
                                     a record type, a row variable (`..R`) or a literal row \
                                     (`..{{ x: T, .. }}`){suggestion}"
                                )
                            } else {
                                format!(
                                    "{param} of `{name}` is an ordinary type, not a `row`; \
                                     a row argument (`..R` or `..{{ x: T }}`) is not allowed here"
                                )
                            },
                            span,
                        ));
                    }
                }
                for a in args {
                    self.ty_at(
                        a,
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                Ok(())
            }
            TypeExpr::Record(fields) => {
                for (_, t) in fields {
                    self.ty_at(
                        t,
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                Ok(())
            }
            // RFC-0121: reaching here, an open record is nested (a function
            // parameter's top-level one is handled by `param`). Its tail must
            // name a declared row parameter, and every fixed field remains an
            // ordinary type annotation checked in the same generic scope.
            TypeExpr::OpenRecord(fields, tail) => {
                for (_, field_ty) in fields {
                    self.ty_at(
                        field_ty,
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                Self::row_var_use(tail, generics, span)
            }
            TypeExpr::Array(inner)
            | TypeExpr::SizedArray(inner, _)
            | TypeExpr::Reference(inner)
            | TypeExpr::MutReference(inner)
            // RFC-0180: `Req<..{ host: String, ..R }>`. The literal is an ordinary
            // record type once bound, so its fields and tail are checked like a
            // nested record's; the kind check above has already run.
            | TypeExpr::RowArgLiteral(inner) => self.ty_at(
                inner,
                span,
                field_of,
                generics,
                self_allowed,
                self_target,
                impl_aspect_allowed,
                local_types,
            ),
            TypeExpr::Fun {
                params,
                return_type: ret,
                ..
            } => {
                for p in params {
                    Self::reject_anonymous_open_record(p, OpenRecordPosition::FunctionType)?;
                }
                if let Some(r) = ret {
                    Self::reject_anonymous_open_record(r, OpenRecordPosition::FunctionType)?;
                }
                for p in params {
                    self.ty_at(
                        p,
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                if let Some(r) = ret {
                    self.ty_at(
                        r,
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                Ok(())
            }
            TypeExpr::ImplAspect { bound, .. } => {
                if !impl_aspect_allowed {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0022,
                        "`extends Aspect` is only allowed in parameter or return position"
                            .to_owned(),
                        span,
                    ));
                }
                self.aspect_type(
                    bound,
                    span,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )
            }
            TypeExpr::Projection { base, .. } => self.ty_at(
                base,
                span,
                field_of,
                generics,
                self_allowed,
                self_target,
                impl_aspect_allowed,
                local_types,
            ),
            // RFC-0008: `dyn Aspect`. Unlike `ImplAspect`, this is a real existential
            // type -- no `impl_aspect_allowed` positional gate -- so it's legal
            // anywhere an ordinary type is. `aspect_type` confirms the operand names
            // a real, visible aspect; object safety is then checked independently,
            // since a `dyn` bound additionally requires RFC-0008 §3's three rules,
            // which an `impl Aspect`/generic bound never needed.
            TypeExpr::DynAspect { bound, markers, .. } => {
                self.aspect_type(
                    bound,
                    span,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )?;
                let TypeExpr::Named(aspect_name, aspect_args, _) = bound.as_ref() else {
                    unreachable!("dyn_type grammar only ever produces a named_type bound")
                };
                let aspect_id = self.registry.resolve_type_id(self.current_module, aspect_name);
                if aspect_id.is_some_and(crate::identity::symbols::is_callable_aspect) {
                    return self.callable_object_type(aspect_name, aspect_args, markers, span);
                }
                if !markers.is_empty() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0025,
                        format!(
                            "`dyn {aspect_name}` cannot add an aspect with `+`: only a callable object may add `+ Copy`"
                        ),
                        span,
                    ));
                }
                let name = self.registry.canonicalize_type_name(self.current_module, aspect_name);
                for (name, _, entry) in self.registry.erased_aspect_interface(
                    self.current_module, name.as_deref().unwrap_or(aspect_name), aspect_id,
                ) {
                    let assoc_type_names = entry.assoc_type_decls.iter()
                        .map(|decl| decl.name.as_str()).collect();
                    if entry
                        .super_arguments
                        .iter()
                        .any(|(_, written)| written.iter().any(mentions_self))
                    {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0025,
                            format!(
                                "aspect {aspect_name} is not object-safe\n       reason: {name} requires an aspect at an argument that mentions Self"
                            ),
                            span,
                        ));
                    }
                    if let Err(violation) = check_object_safe(&entry.method_defs, &assoc_type_names) {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0025,
                            format!(
                                "aspect {aspect_name} is not object-safe\n       reason: {name}::{} {}\n       use impl {aspect_name} (static dispatch) instead",
                                violation.method_name, violation.reason
                            ),
                            span,
                        ));
                    }
                }
                Ok(())
            }
            // RFC-0121 installment 2: `Handle.{ fd, ..R }` needs its own
            // brand checked exactly like a closed `RecordProjection`'s; the
            // tail's row-variable name is checked against the enclosing
            // `fun_decl`'s declared `row` params separately, in
            // `infer_fun_decl`, which has that generic-param context and
            // this pass does not.
            TypeExpr::OpenRecordProjection {
                path,
                args,
                fields,
                span,
                ..
            } => {
                self.residual_base(path, args, generics, span)?;
                if !args.is_empty() {
                    self.ty_at(
                        &TypeExpr::Named(path.join("::"), args.clone(), span.clone().into()),
                        span,
                        field_of,
                        generics,
                        self_allowed,
                        self_target,
                        impl_aspect_allowed,
                        local_types,
                    )?;
                }
                self.projection(path, fields, span, field_of, self_target)
            }
            // RFC-0121 item 2: `Session<..R>` -- a row variable as a generic
            // argument. It must name a declared `row`-kinded generic; once
            // bound, a row argument is an ordinary closed record type.
            TypeExpr::RowArg(tail) => {
                // RFC-0254 (row-extraction legality-1): `..Point` names a type, not a row
                // parameter, and is the row of that type's public fields.
                if let Some(name) = tail.var.as_deref()
                    && !generics.contains(name)
                    && self.is_type_name(name, generics, self_allowed, local_types)
                {
                    return Ok(());
                }
                Self::row_var_use(tail, generics, span)
            }
        }
    }

    /// RFC-0253 (open-rows legality-8, visibility legality-8): an open tail anchored on a named
    /// type (`Handle.{ .name, R }`) binds every remaining field, private ones included. Where a
    /// remaining field is not visible to this module, `R` is opaque, and in a `pub` signature it is
    /// opaque whenever a remaining field is private: it is only inferred, and passed on only in
    /// another residual anchored on the same type, never as `.{ R }`, as a row argument, or in a
    /// `where` clause.
    fn opaque_tails(&self, fun: &FunDecl, public: bool) -> Result<(), MetelError> {
        let mut anchored: Vec<(String, String, bool)> = vec![];
        for p in &fun.params {
            if let Some(t) = &p.type_ann {
                self.collect_anchored_tails(t, public, &mut anchored);
            }
        }
        for (var, base, api_only) in &anchored {
            let err = |span: &Span| {
                let reason = if *api_only {
                    format!("in the public function `{}`", fun.name)
                } else {
                    "outside its module".to_string()
                };
                MetelError::type_error(
                    TypeErrorCode::T0009,
                    format!(
                        "`{var}` is an opaque tail of `{base}`: it binds fields of `{base}` that are \
                         private {reason}, so it can only be passed on in another `{base}.{{ … }}` \
                         residual, never as `.{{ {var} }}`, a row argument or in a `where` clause"
                    ),
                    span,
                )
            };
            let mut types: Vec<(&TypeExpr, &Span)> = fun
                .params
                .iter()
                .filter_map(|p| p.type_ann.as_ref().map(|t| (t, &p.span)))
                .collect();
            if let Some(ret) = &fun.return_type {
                types.push((ret, &fun.span));
            }
            for (t, span) in types {
                if mentions_tail_outside(t, var, base) {
                    return Err(err(span));
                }
            }
            if let Some(wc) = &fun.where_clause {
                let in_where = wc.constraints.iter().any(|c| c.name == *var)
                    || wc.field_wise.iter().any(|c| c.var == *var)
                    || wc.row_equations.iter().any(|eq| {
                        eq.var == *var
                            || eq.tail.var.as_deref() == Some(var.as_str())
                            || eq
                                .fields
                                .iter()
                                .any(|(_, ty)| mentions_tail_outside(ty, var, base))
                    });
                if in_where {
                    return Err(err(&fun.span));
                }
            }
        }
        Ok(())
    }

    /// The opaque anchored tails `(binder, base, opaque only for the API)` written in `te`.
    fn collect_anchored_tails(
        &self,
        te: &TypeExpr,
        public: bool,
        out: &mut Vec<(String, String, bool)>,
    ) {
        match te {
            TypeExpr::OpenRecordProjection {
                path, fields, tail, ..
            } => {
                let Some(var) = tail.var.clone() else {
                    return;
                };
                let name = path.join("::");
                let Some((id, _, declared)) = self
                    .registry
                    .projection_struct_fields(self.current_module, &name)
                else {
                    return;
                };
                let home = self.registry.struct_declaring_module_by_id(id);
                let foreign = home.is_some_and(|m| m.as_slice() != self.current_module);
                let private_remainder = declared
                    .iter()
                    .any(|f| f.visibility != Visibility::Public && !fields.contains(&f.name));
                if private_remainder && (foreign || public) {
                    out.push((var, name, !foreign));
                }
            }
            TypeExpr::Reference(inner) | TypeExpr::MutReference(inner) => {
                self.collect_anchored_tails(inner, public, out);
            }
            _ => {}
        }
    }

    /// RFC-0253 (narrowing legality-6): a residual's base is a nominal type with all its type
    /// arguments, or `Self`. A type parameter is not a base, and a generic base's arguments are
    /// never inferred.
    fn residual_base(
        &self,
        path: &[String],
        args: &[TypeExpr],
        generics: &HashSet<String>,
        span: &Span,
    ) -> Result<(), MetelError> {
        let name = path.join("::");
        if path.len() == 1 && path[0] == "Self" {
            return Ok(());
        }
        if path.len() == 1 && generics.contains(&name) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0001,
                format!(
                    "the type parameter `{name}` is not a residual base: a residual names a \
                     nominal type, `Box<T>.{{ .value }}`"
                ),
                span,
            ));
        }
        let expected = self
            .registry
            .struct_generic_names_for(self.current_module, &name)
            .map_or(0, Vec::len);
        if expected != args.len() {
            return Err(MetelError::type_error(
                TypeErrorCode::T0004,
                format!(
                    "`{name}` takes {expected} type argument(s) but its residual base gives {}; \
                     a residual base is written with all its arguments (`{name}<…>.{{ … }}`)",
                    args.len()
                ),
                span,
            ));
        }
        Ok(())
    }

    fn impl_block(
        &self,
        ib: &ImplBlock,
        inherited_generics: &HashSet<String>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        let mut generics = Self::with_generics(inherited_generics, &ib.generics);
        generics.extend(self.inherited_impl_generics(&ib.target_type));
        self.bounds(
            &ib.generics,
            ib.where_clause.as_ref(),
            &ib.span,
            &generics,
            local_types,
        )?;
        // `Self` becomes meaningful only inside an extend block, where it names this
        // concrete target. It cannot name the target itself: no enclosing type exists
        // at that point.
        self.ty(
            &ib.target_type,
            &ib.span,
            &generics,
            false,
            None,
            local_types,
        )?;
        if let Some(aspect) = &ib.aspect_name
            && !self.registry.is_visible_aspect(self.current_module, aspect)
        {
            return Err(Self::unknown_aspect(aspect, &ib.span));
        }
        // #774: the concrete name `Self` resolves to inside this block, threaded through
        // so a `Self.{ field }` record projection (not just bare `Self`) can resolve it
        // too. `impl_target_head` mirrors how `inference.rs` recovers the same name for
        // the actual signature/body resolution this pass validates ahead of.
        let self_target = crate::pipeline::type_checking::impl_target_head(&ib.target_type);
        for arg in &ib.aspect_type_args {
            self.ty(arg, &ib.span, &generics, true, self_target, local_types)?;
        }
        for assoc in &ib.assoc_type_defs {
            self.ty(
                &assoc.ty,
                &assoc.span,
                &generics,
                true,
                self_target,
                local_types,
            )?;
        }
        for method in &ib.methods {
            // Method parameters use the same anonymous-row meaning as free-function
            // parameters: each `..` generic argument gets its own fresh scheme variable.
            // An aspect impl's methods take their visibility from the aspect, so the
            // public-signature rule is for the type's own inherent methods.
            self.fun(
                method,
                &generics,
                true,
                self_target,
                local_types,
                ib.aspect_name.is_none(),
            )?;
        }
        Ok(())
    }

    fn aspect(
        &self,
        aspect: &AspectDecl,
        inherited_generics: &HashSet<String>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        let mut generics = inherited_generics.clone();
        generics.extend(aspect.generics.iter().cloned());
        for entry in &aspect.supers {
            for argument in &entry.args {
                self.ty(argument, &entry.span, &generics, true, None, local_types)?;
            }
        }
        for assoc in &aspect.assoc_types {
            for bound in &assoc.bounds {
                self.bound(bound, &assoc.span, &generics, true, None, local_types)?;
            }
        }
        // RFC-0082 §1.2: inside an aspect's own method signatures, a bare
        // associated-type name is sugar for `Self::Name`. Treat those names as
        // in-scope for validation just as the converter does; method-level generic
        // parameters are added by `aspect_method` below.
        let mut method_scope = generics.clone();
        method_scope.extend(aspect.assoc_types.iter().map(|assoc| assoc.name.clone()));
        for method in &aspect.methods {
            self.aspect_method(method, &method_scope, local_types)?;
        }
        Ok(())
    }

    fn aspect_method(
        &self,
        method: &AspectMethod,
        inherited_generics: &HashSet<String>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        let generics = Self::with_generics(inherited_generics, &method.generics);
        // `Self` is legal here (an aspect method may take or return `Self`) but has no
        // concrete name yet -- an aspect declares an interface, not a specific
        // implementor, so `self_target` stays `None`; a `Self.{ field }` projection
        // still cannot resolve inside an aspect's own abstract declaration, same as
        // before this fix (#774 is about impl blocks, which do have a concrete target).
        for param in &method.params {
            self.param(param, &generics, true, None, local_types)?;
        }
        if let Some(ret) = &method.return_type {
            Self::reject_anonymous_open_record(ret, OpenRecordPosition::AspectMethodReturn)?;
            self.ty_return(ret, &method.span, &generics, true, None, local_types)?;
        }
        if let Some(body) = &method.default_body {
            self.block(body, &generics, true, None, local_types)?;
        }
        Ok(())
    }

    fn param(
        &self,
        param: &Param,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        if let Some(ty) = &param.type_ann {
            // RFC-0121: a function parameter's *top-level* open record
            // (`{ x: T, ..R }`) is the row-bound parameter form (its row
            // variable is validated in `infer_fun_decl`) -- only its named
            // fields are type positions to check here. Nested, an open
            // record means something else (see `ty_at`).
            if let TypeExpr::OpenRecord(fields, _tail) = ty {
                for (_, field_ty) in fields {
                    self.ty(
                        field_ty,
                        &param.span,
                        generics,
                        self_allowed,
                        self_target,
                        local_types,
                    )?;
                }
                return Ok(());
            }
            self.ty(
                ty,
                &param.span,
                generics,
                self_allowed,
                self_target,
                local_types,
            )?;
        }
        Ok(())
    }

    fn bounds(
        &self,
        generic_params: &[GenericParam],
        where_clause: Option<&WhereClause>,
        span: &Span,
        generics: &HashSet<String>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        for param in generic_params {
            for bound in &param.bounds {
                self.bound(bound, span, generics, false, None, local_types)?;
            }
        }
        if let Some(where_clause) = where_clause {
            for constraint in &where_clause.constraints {
                for bound in &constraint.bounds {
                    self.bound(bound, span, generics, false, None, local_types)?;
                }
            }
            // RFC-0121 §2's row decomposition (`where R = { extra: i64,
            // ..Rest }`): the equation's own named fields need the same
            // "unknown type" check an `OpenRecord` parameter's literal
            // fields already get (its own `ty_at` arm, elsewhere in this
            // file) -- the tail itself carries no `TypeExpr` to check.
            for equation in &where_clause.row_equations {
                for (_, ty) in &equation.fields {
                    self.ty_at(ty, span, None, generics, false, None, false, local_types)?;
                }
            }
        }
        Ok(())
    }

    fn bound(
        &self,
        bound: &Bound,
        fallback_span: &Span,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        match &bound.head {
            BoundHead::Aspect(aspect) => {
                self.aspect_type(
                    aspect,
                    &bound.span,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )?;
            }
            BoundHead::Row(row) => {
                for field in &row.fields {
                    if let Some(ty) = &field.ty {
                        self.ty(
                            ty,
                            fallback_span,
                            generics,
                            self_allowed,
                            self_target,
                            local_types,
                        )?;
                    }
                }
            }
        }
        for (_, ty) in &bound.assoc_bindings {
            self.ty(
                ty,
                &bound.span,
                generics,
                self_allowed,
                self_target,
                local_types,
            )?;
        }
        Ok(())
    }

    /// RFC-0232 rules 1, 7 and 9: a callable object is object-safe although `call_once` takes `self` by
    /// value, and may add `+ Copy` and nothing else. Its argument row is written out, `.{ .0: P₀, … }`,
    /// since it is the written function type of that row.
    fn callable_object_type(
        &self,
        aspect: &str,
        args: &[TypeExpr],
        markers: &[TypeExpr],
        span: &Span,
    ) -> Result<(), MetelError> {
        if let Some(marker) = markers.iter().find(|marker| {
            !matches!(marker, TypeExpr::Named(name, marker_args, _)
                if marker_args.is_empty() && self.registry.is_copy_aspect(self.current_module, name))
        }) {
            let marker = match marker {
                TypeExpr::Named(name, ..) => name.as_str(),
                _ => "this type",
            };
            return Err(MetelError::type_error(
                TypeErrorCode::T0025,
                format!(
                    "`dyn {aspect}` cannot add `{marker}`: a callable object may add `+ Copy` and no other aspect"
                ),
                span,
            ));
        }
        let positional = |fields: &[(String, TypeExpr)]| {
            let mut positions: Vec<usize> = fields
                .iter()
                .filter_map(|(label, _)| label.parse().ok())
                .collect();
            positions.sort_unstable();
            positions.len() == fields.len() && positions.iter().copied().eq(0..fields.len())
        };
        // A row parameter (`dyn CallMut<Args, Ret>`, rule 3) is the function type of whatever row it is
        // instantiated with; a written row names positions.
        match args.first() {
            Some(TypeExpr::Record(fields)) if !positional(fields) => Err(MetelError::type_error(
                TypeErrorCode::T0025,
                format!(
                    "`dyn {aspect}` takes its arguments by position: write its row as `.{{ .0: T, .1: U }}`"
                ),
                span,
            )),
            Some(TypeExpr::Record(_)) => Ok(()),
            // Over a row parameter the object stays an aspect object, which is never `Copy` (RFC-0008).
            _ if !markers.is_empty() => Err(MetelError::type_error(
                TypeErrorCode::T0025,
                format!(
                    "`dyn {aspect}` over a row parameter cannot add `+ Copy`: write its row out, as in \
                     `dyn {aspect}<.{{ .0: T }}, R> + Copy`"
                ),
                span,
            )),
            _ => Ok(()),
        }
    }

    fn aspect_type(
        &self,
        aspect: &TypeExpr,
        span: &Span,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        let TypeExpr::Named(name, args, _) = aspect else {
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                "aspect bounds must name an aspect",
                span,
            ));
        };
        if !self.registry.is_visible_aspect(self.current_module, name) {
            return Err(Self::unknown_aspect(name, span));
        }
        for arg in args {
            self.ty(arg, span, generics, self_allowed, self_target, local_types)?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_lines)]
    fn expr(
        &self,
        expr: &Expr,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        match expr {
            Expr::Literal(_, _)
            | Expr::UseDefaults(_)
            | Expr::Ident(_, _)
            | Expr::Path(..)
            | Expr::ResolvedPath { .. }
            | Expr::RecordProjection { .. }
            | Expr::Continue(_) => Ok(()),
            Expr::Array(items, _) => {
                for item in items {
                    self.expr(item, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::RecordLiteral { fields, spread, .. } => {
                for (_, value) in fields {
                    self.expr(value, generics, self_allowed, self_target, local_types)?;
                }
                if let Some((value, _, _)) = spread {
                    self.expr(value, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::StructLiteral { fields, .. } => {
                for (_, value) in fields {
                    self.expr(value, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::RepeatArray(value, _, _)
            | Expr::UnaryOp(_, value, _)
            | Expr::NamedArg { value, .. }
            | Expr::ParamAbsent { operand: value, .. }
            | Expr::FieldAccess { object: value, .. }
            | Expr::PropagateError { expr: value, .. } => {
                self.expr(value, generics, self_allowed, self_target, local_types)
            }
            Expr::BinOp(left, _, right, _)
            | Expr::Index {
                object: left,
                index: right,
                ..
            } => {
                self.expr(left, generics, self_allowed, self_target, local_types)?;
                self.expr(right, generics, self_allowed, self_target, local_types)
            }
            Expr::Assign { target, value, .. } => {
                self.assign_target(target, generics, self_allowed, self_target, local_types)?;
                self.expr(value, generics, self_allowed, self_target, local_types)
            }
            Expr::Call {
                callee,
                type_args,
                args,
                span,
                ..
            } => {
                self.expr(callee, generics, self_allowed, self_target, local_types)?;
                for ty in type_args {
                    self.ty(ty, span, generics, self_allowed, self_target, local_types)?;
                }
                for arg in args {
                    self.expr(arg, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::MethodCall {
                receiver,
                type_args,
                args,
                span,
                ..
            } => {
                self.expr(receiver, generics, self_allowed, self_target, local_types)?;
                for ty in type_args {
                    self.ty(ty, span, generics, self_allowed, self_target, local_types)?;
                }
                for arg in args {
                    self.expr(arg, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::Cast {
                expr,
                target_type,
                span,
            } => {
                self.expr(expr, generics, self_allowed, self_target, local_types)?;
                self.ty(
                    target_type,
                    span,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )
            }
            Expr::Ascribe { expr, ann, span } => {
                self.expr(expr, generics, self_allowed, self_target, local_types)?;
                self.ty(ann, span, generics, self_allowed, self_target, local_types)
            }
            Expr::Match(m) => {
                self.expr(
                    &m.scrutinee,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )?;
                for arm in &m.arms {
                    if let Some(guard) = &arm.guard {
                        self.expr(guard, generics, self_allowed, self_target, local_types)?;
                    }
                    self.block(&arm.body, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.expr(condition, generics, self_allowed, self_target, local_types)?;
                self.block(
                    then_branch,
                    generics,
                    self_allowed,
                    self_target,
                    local_types,
                )?;
                if let Some(else_branch) = else_branch {
                    self.block(
                        else_branch,
                        generics,
                        self_allowed,
                        self_target,
                        local_types,
                    )?;
                }
                Ok(())
            }
            Expr::Loop { body, .. } => {
                self.block(body, generics, self_allowed, self_target, local_types)
            }
            Expr::Closure {
                params,
                return_type,
                body,
                span,
                ..
            } => {
                for param in params {
                    self.param(param, generics, self_allowed, self_target, local_types)?;
                }
                if let Some(ret) = return_type {
                    Self::reject_anonymous_open_record(ret, OpenRecordPosition::ClosureReturn)?;
                    self.ty_return(ret, span, generics, self_allowed, self_target, local_types)?;
                }
                self.block(body, generics, self_allowed, self_target, local_types)
            }
            Expr::Return(ret) => {
                if let Some(value) = &ret.value {
                    self.expr(value, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
            Expr::Break(ret) => {
                if let Some(value) = &ret.value {
                    self.expr(value, generics, self_allowed, self_target, local_types)?;
                }
                Ok(())
            }
        }
    }

    fn assign_target(
        &self,
        target: &AssignTarget,
        generics: &HashSet<String>,
        self_allowed: bool,
        self_target: Option<&str>,
        local_types: &[HashSet<String>],
    ) -> Result<(), MetelError> {
        match target {
            AssignTarget::Ident(_, _) => Ok(()),
            AssignTarget::FieldAccess { object, .. } | AssignTarget::Deref { object, .. } => {
                self.expr(object, generics, self_allowed, self_target, local_types)
            }
            AssignTarget::Index { object, index, .. } => {
                self.expr(object, generics, self_allowed, self_target, local_types)?;
                self.expr(index, generics, self_allowed, self_target, local_types)
            }
        }
    }

    fn with_generics(inherited: &HashSet<String>, params: &[GenericParam]) -> HashSet<String> {
        let mut result = inherited.clone();
        for param in params {
            result.insert(param.name.clone());
            let row = format!("..{}", param.name);
            if param.is_row {
                result.insert(row);
            } else {
                result.remove(&row);
            }
        }
        result
    }

    /// RFC-0121 item 2 / #1381: a row variable used as a generic argument
    /// (`Session<..R>`) or as a tail-only open record. Named tails must name a
    /// declared `row`-kinded generic; anonymous tails are admitted only when the
    /// enclosing reusable type scope opted into anonymous rows.
    fn row_var_use(
        tail: &crate::data::ast::RowTail,
        generics: &HashSet<String>,
        span: &Span,
    ) -> Result<(), MetelError> {
        let Some(name) = &tail.var else {
            if generics.contains(ANONYMOUS_ROW_MARKER) {
                return Ok(());
            }
            return Err(MetelError::type_error(
                TypeErrorCode::T0032,
                "an anonymous row (`..`) is only supported in reusable type positions \
                 whose enclosing declaration permits anonymous rows; here, name a `row`-kinded \
                 generic parameter (`..R`)"
                    .to_string(),
                &tail.span,
            ));
        };
        if !generics.contains(name) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!(
                    "undefined row variable `{name}` -- declare it as a generic \
                     row parameter (`<..{name}>`)"
                ),
                span,
            ));
        }
        if !generics.contains(&format!("..{name}")) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0012,
                format!(
                    "`{name}` is not a row parameter; declare it `<..{name}>`, \
                     not `<{name}>`"
                ),
                &tail.span,
            ));
        }
        Ok(())
    }

    /// Inherent impl blocks on generic nominal types use the declaration's type
    /// parameter names without repeating an `impl<T>` binder (`extend Option<T>`).
    /// Treat only an argument that repeats its declared parameter name as that inherited
    /// binder; `extend Option<i64>` must not accidentally make a free `T` valid.
    fn inherited_impl_generics(&self, target: &TypeExpr) -> HashSet<String> {
        let TypeExpr::Named(name, args, _) = target else {
            return HashSet::new();
        };
        let Some(declared) = self
            .registry
            .struct_generic_names_for(self.current_module, name)
        else {
            return HashSet::new();
        };
        declared
            .iter()
            .zip(args)
            .filter_map(|(declared_name, arg)| match arg {
                TypeExpr::Named(actual_name, nested, _)
                    if nested.is_empty() && actual_name == declared_name =>
                {
                    Some(actual_name.clone())
                }
                _ => None,
            })
            .collect()
    }

    fn is_type_name(
        &self,
        name: &str,
        generics: &HashSet<String>,
        self_allowed: bool,
        local_types: &[HashSet<String>],
    ) -> bool {
        (name == "Self" && self_allowed)
            || generics.contains(name)
            || local_types.iter().rev().any(|scope| scope.contains(name))
            || primitive_type_from_name(name).is_some()
            // These are the two non-registry named forms accepted directly by the
            // TypeExpr -> InferType conversion.
            || matches!(name, "Array" | "Never")
            || self
                .registry
                .visible_type_kind(self.current_module, name)
                .is_some()
    }

    fn unknown_type(name: &str, span: &Span) -> MetelError {
        MetelError::type_error(TypeErrorCode::T0003, format!("unknown type `{name}`"), span)
    }

    fn unknown_aspect(name: &str, span: &Span) -> MetelError {
        MetelError::type_error(
            TypeErrorCode::T0003,
            format!("unknown aspect `{name}`"),
            span,
        )
    }

    /// A public signature (or public field) may not name a private field in a residual
    /// type: the name would become part of the module's API. The residual is still
    /// usable (a caller can pass it along), it just cannot be spelled with a private
    /// field name. Names of another module's private fields are rejected by
    /// [`Self::projection`] already.
    fn no_private_names(
        &self,
        te: &TypeExpr,
        span: &Span,
        self_target: Option<&str>,
        what: &str,
    ) -> Result<(), MetelError> {
        let go = |t: &TypeExpr| self.no_private_names(t, span, self_target, what);
        match te {
            TypeExpr::RecordProjection { path, fields, .. }
            | TypeExpr::OpenRecordProjection { path, fields, .. } => {
                let target = if path.len() == 1 && path[0] == "Self" {
                    self_target.map_or_else(|| "Self".to_string(), str::to_string)
                } else {
                    path.join("::")
                };
                let Some((_, struct_name, raw_fields)) = self
                    .registry
                    .projection_struct_fields(self.current_module, &target)
                else {
                    return Ok(());
                };
                for field in fields {
                    if raw_fields
                        .iter()
                        .any(|e| e.name == *field && e.visibility == Visibility::Private)
                    {
                        return Err(MetelError::type_error(
                            TypeErrorCode::T0009,
                            format!(
                                "visibility error: {what} names private field `{field}` of \
                                 `{struct_name}` in its signature; a private field name may \
                                 not appear in a public signature"
                            ),
                            span,
                        ));
                    }
                }
                Ok(())
            }
            TypeExpr::Named(_, items, _) => items.iter().try_for_each(go),
            TypeExpr::Record(fields) | TypeExpr::OpenRecord(fields, _) => {
                fields.iter().try_for_each(|(_, t)| go(t))
            }
            TypeExpr::Array(inner)
            | TypeExpr::SizedArray(inner, _)
            | TypeExpr::Reference(inner)
            | TypeExpr::MutReference(inner)
            | TypeExpr::RowArgLiteral(inner)
            | TypeExpr::Projection { base: inner, .. } => go(inner),
            TypeExpr::Fun {
                params,
                return_type,
                ..
            } => {
                params.iter().try_for_each(go)?;
                return_type.as_deref().map_or(Ok(()), go)
            }
            TypeExpr::ImplAspect { bound, .. } | TypeExpr::DynAspect { bound, .. } => go(bound),
            TypeExpr::RowArg(_) => Ok(()),
        }
    }

    fn projection(
        &self,
        path: &[String],
        fields: &[String],
        span: &Span,
        field_of: Option<usize>,
        self_target: Option<&str>,
    ) -> Result<(), MetelError> {
        // #774: `Self` resolves to the enclosing impl's own concrete target the same way
        // it does for a plain `TypeExpr::Named("Self", ..)` -- see `conversions.rs`'s own
        // fix for the same gap in the actual (fallible-free) resolution this pass guards.
        let resolved_owned;
        let target: &str = if path.len() == 1 && path[0] == "Self" {
            match self_target {
                Some(t) => {
                    resolved_owned = t.to_string();
                    &resolved_owned
                }
                // No concrete target known here (inside an aspect's own abstract
                // declaration) -- fall through to the pre-existing "unknown type Self"
                // diagnosis below; still spelled `Self` in that case, since there is no
                // real name to substitute.
                None => "Self",
            }
        } else {
            resolved_owned = path.join("::");
            &resolved_owned
        };
        let spelling = format!("{}.{{ {} }}", path.join("::"), fields.join(", "));

        // Forward reference from a struct field: the registry is complete *here*, so the
        // lookups below would succeed, but the field's stored type was converted before
        // the target existed and is already a stand-in. Report it now rather than let it
        // reappear as an opaque `cannot unify … with B.{ x }` at the first use.
        if let (Some(site), Some(&target_at)) = (field_of, self.struct_order.get(target))
            && target_at > site
        {
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!(
                    "invalid record projection `{spelling}`: `{target}` is declared later in this module; a struct field cannot project a struct that is not yet declared — move `{target}` above it"
                ),
                span,
            ));
        }

        let Some((struct_id, struct_name, raw_fields)) = self
            .registry
            .projection_struct_fields(self.current_module, target)
        else {
            // Not a projectable struct. Distinguish "wrong kind of type" from "no such
            // type" — the fix differs, and the blunt version of this message was the
            // reason this pass exists.
            let reason = match self.registry.visible_type_kind(self.current_module, target) {
                Some(VisibleTypeKind::Enum) => format!(
                    "`{target}` is an enum; only structs have a row to project (an enum is a sum, not a product)"
                ),
                // A struct the registry knows but cannot project here: either declared later than
                // this use, or not visible from this module.
                Some(VisibleTypeKind::Struct) => format!(
                    "`{target}` is not available at this point — a projection cannot refer to a struct declared later in the same module"
                ),
                None => format!("unknown type `{target}`"),
            };
            return Err(MetelError::type_error(
                TypeErrorCode::T0003,
                format!("invalid record projection `{spelling}`: {reason}"),
                span,
            ));
        };

        for field_name in fields {
            if !raw_fields.iter().any(|e| e.name == *field_name) {
                let mut known: Vec<&str> = raw_fields.iter().map(|e| e.name.as_str()).collect();
                known.sort_unstable();
                return Err(MetelError::type_error(
                    TypeErrorCode::T0003,
                    format!(
                        "invalid record projection `{spelling}`: struct `{struct_name}` has no field `{field_name}` (it has: {})",
                        known.join(", ")
                    ),
                    span,
                ));
            }
        }
        // RFC-0032: a private field can only be named from its declaring module, here
        // as much as in a pattern or a field access. Without this, a residual type
        // written outside the module would spell a private field's name.
        for field_name in fields {
            if let Some(entry) = raw_fields.iter().find(|e| e.name == *field_name) {
                super::inference::check_field_visibility(
                    entry,
                    struct_name,
                    self.current_module,
                    self.registry.struct_declaring_module_by_id(struct_id),
                    self.registry.struct_visibility_by_id(struct_id),
                    span,
                    "project",
                )?;
            }
        }
        Ok(())
    }
}

/// Whether `te` mentions the row binder `var` anywhere other than as the tail of a residual
/// anchored on `base`.
fn mentions_tail_outside(te: &TypeExpr, var: &str, base: &str) -> bool {
    let named = |tail: &crate::data::ast::RowTail| tail.var.as_deref() == Some(var);
    match te {
        TypeExpr::OpenRecordProjection {
            path, tail, args, ..
        } => {
            (named(tail) && path.join("::") != base)
                || args.iter().any(|a| mentions_tail_outside(a, var, base))
        }
        TypeExpr::RecordProjection { args, .. } => {
            args.iter().any(|a| mentions_tail_outside(a, var, base))
        }
        TypeExpr::OpenRecord(fields, tail) => {
            named(tail)
                || fields
                    .iter()
                    .any(|(_, ty)| mentions_tail_outside(ty, var, base))
        }
        TypeExpr::RowArg(tail) => named(tail),
        TypeExpr::Named(name, args, _) => {
            name == var || args.iter().any(|a| mentions_tail_outside(a, var, base))
        }
        TypeExpr::Record(fields) => fields
            .iter()
            .any(|(_, ty)| mentions_tail_outside(ty, var, base)),
        TypeExpr::RowArgLiteral(inner)
        | TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner)
        | TypeExpr::ImplAspect { bound: inner, .. }
        | TypeExpr::DynAspect { bound: inner, .. }
        | TypeExpr::Projection { base: inner, .. } => mentions_tail_outside(inner, var, base),
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            params.iter().any(|p| mentions_tail_outside(p, var, base))
                || return_type
                    .as_ref()
                    .is_some_and(|r| mentions_tail_outside(r, var, base))
        }
    }
}
