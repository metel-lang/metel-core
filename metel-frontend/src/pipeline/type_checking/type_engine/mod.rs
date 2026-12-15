//! Type inference module for Metel.
//!
//! Implements Hindley-Milner type inference with let-polymorphism.
//! See `metel-frontend/docs/typechecker.md` for theory and implementation notes.

use super::conversions::type_expr_to_infer_with_generics;
use crate::data::ast::{
    AspectMethod, AssocTypeDecl, EnumDecl, ReceiverKind, RowBound, Span, StructDecl, TypeExpr,
    Visibility,
};
use crate::data::error::MetelError;
use crate::data::types::{
    CallMultiplicity, CallMutation, Type, UseMultiplicity, is_dense_tuple_row, write_tuple_row,
};
use crate::identity::symbols::{Namespace, SymbolId};
use crate::identity::{BindingSpans, FieldId, MemberTable, VariantId};
use crate::pipeline::name_resolution::name_resolver::{
    GlobTier, ModuleScope, resolve_name_provided_by_module,
};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;
use std::time::Instant;

mod callable;
pub use callable::{function_object, object_function_type};
mod erasure;
mod variance;
pub(in crate::pipeline::type_checking) use erasure::{InstanceSolution, InstanceSupply};
mod ownership_rules;

use erasure::ErasedImpl;

// ── Phase 1: Type Variables ───────────────────────────────────────────────────

/// A type variable representing an unknown type during inference.
/// Each type variable has a unique ID.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeVar(pub u32);

impl std::fmt::Display for TypeVar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "?t{}", self.0)
    }
}

mod type_var_space;
pub use ownership_rules::CopyBlame;
pub use type_var_space::{CONSTRUCTION, EXPORT, LOCAL, PRELUDE, TypeVarGenerator, TypeVarRange};

// ── Phase 2: Inference Types ──────────────────────────────────────────────────

/// A type that may contain unresolved type variables.
/// Used during inference before all types are known.
/// Distinct from `Type`, which is fully resolved and contains no variables.
#[derive(Debug, Clone, PartialEq)]
pub enum InferType {
    /// A fully resolved concrete type.
    Concrete(Type),
    /// An unknown type represented by a type variable.
    Var(TypeVar),
    /// The bottom type `!` — produced by diverging expressions (infinite loops with
    /// no reachable `break`, `return`, `panic!`). Unifies with any type.
    Never,
    /// A function type with parameter types, a return type, and closure axes.
    Fun(
        Vec<InferType>,
        Box<InferType>,
        CallMultiplicity,
        UseMultiplicity,
        CallMutation,
    ),
    /// A tuple type.
    /// A closed anonymous record type with lexicographically sorted labels.
    Record(Vec<(String, InferType)>),
    /// Anonymous row of a record-kinded type, retaining its source until resolved.
    RowView(Box<InferType>),
    /// A record assembled from fixed fields and an open-row tail. This exists
    /// only while inferring a generic declaration: construction requires the
    /// tail to resolve and emits an ordinary closed `Record`.
    RowExtend {
        fields: Vec<(String, InferType)>,
        tail: Box<InferType>,
    },
    /// A homogeneous array type.
    Array(Box<InferType>),
    /// A fixed-size array type `[T; N]`.
    SizedArray(Box<InferType>, u64),
    /// A shared pointer type.
    Reference(Box<InferType>),
    /// A mutable pointer type.
    MutReference(Box<InferType>),
    /// A named type (struct, enum) with type arguments. The third field is the
    /// resolved declaration identity (metel-core#1129) -- see
    /// [`crate::data::types::NominalId`]'s doc for why it is excluded from equality.
    Named(String, Vec<InferType>, crate::data::types::NominalId),
    /// A narrowed residual of a struct's own row (RFC-0137, metel-core#857/#836) --
    /// mirrors `Type::Residual`; see that variant's doc comment for the invariants
    /// (`fields` lexicographically sorted, always a strict non-empty subset of the
    /// brand's declared row, distinct from `Record` specifically so it never unifies
    /// with a same-shaped anonymous record).
    Residual {
        brand: String,
        /// RFC-0253: the instantiation's type arguments; see `Type::Residual`.
        args: Vec<InferType>,
        fields: Vec<(String, InferType)>,
    },
    /// `dyn Aspect` (RFC-0008, metel-core#865) -- mirrors `Type::Dyn`; see that
    /// variant's doc comment for the invariants (unifies only with another `Dyn`
    /// of the same aspect and args, never with a `Named` concrete implementor).
    Dyn {
        aspect: String,
        aspect_id: Option<crate::identity::symbols::SymbolId>,
        type_args: Vec<InferType>,
    },
}

impl InferType {
    #[must_use]
    pub fn int() -> Self {
        InferType::Concrete(Type::I64)
    }
    #[must_use]
    pub fn float() -> Self {
        InferType::Concrete(Type::F64)
    }
    #[must_use]
    pub fn bool() -> Self {
        InferType::Concrete(Type::Boolean)
    }
    #[must_use]
    pub fn str() -> Self {
        InferType::Concrete(Type::Str)
    }
    #[must_use]
    pub fn unit() -> Self {
        InferType::Record(Vec::new())
    }
    #[must_use]
    pub fn never() -> Self {
        InferType::Never
    }
    #[must_use]
    pub fn fun(params: Vec<InferType>, ret: impl Into<InferType>) -> Self {
        InferType::Fun(
            params,
            Box::new(ret.into()),
            CallMultiplicity::Many,
            UseMultiplicity::Copy,
            CallMutation::Reading,
        )
    }
    #[allow(dead_code)] // public API used by type_engine test suite
    #[must_use]
    pub fn var(v: TypeVar) -> Self {
        InferType::Var(v)
    }
}

impl From<Box<InferType>> for InferType {
    fn from(value: Box<InferType>) -> Self {
        *value
    }
}

impl std::fmt::Display for InferType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            InferType::Concrete(t) => write!(f, "{t}"),
            InferType::Var(v) => write!(f, "{v}"),
            InferType::Never => write!(f, "!"),
            InferType::Fun(params, ret, call_mult, use_mult, call_mutation) => {
                // RFC-0219: a copyable function type is written `copy fun(T): U`.
                if *use_mult == UseMultiplicity::Copy {
                    write!(f, "copy ")?;
                }
                if *call_mult == CallMultiplicity::Once {
                    write!(f, "once ")?;
                }
                if *call_mutation == CallMutation::Mutating {
                    write!(f, "var ")?;
                }
                write!(f, "fun(")?;
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{p}")?;
                }
                write!(f, "): {ret}")
            }
            // RFC-0151: a one-element tuple is written `(A,)`.
            // The empty closed row is the unit type and prints as `()` (RFC-0231).
            InferType::Record(fields) if fields.is_empty() => write!(f, "()"),
            InferType::Record(fields) if is_dense_tuple_row(fields) => write_tuple_row(f, fields),
            InferType::Record(fields) => {
                write!(f, ".{{ ")?;
                for (i, (name, ty)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, ".{name}: {ty}")?;
                }
                write!(f, " }}")
            }
            InferType::RowView(source) => write!(f, ".{{ ..{source} }}"),
            InferType::RowExtend { fields, tail } => {
                write!(f, ".{{ ")?;
                for (i, (name, ty)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, ".{name}: {ty}")?;
                }
                if !fields.is_empty() {
                    write!(f, ", ")?;
                }
                write!(f, "..{tail} }}")
            }
            InferType::Array(t) => write!(f, "[{t}]"),
            InferType::SizedArray(t, n) => write!(f, "[{t}; {n}]"),
            InferType::Reference(t) => write!(f, "&{t}"),
            InferType::MutReference(t) => write!(f, "&var {t}"),
            InferType::Named(name, args, ..) => {
                write!(f, "{name}")?;
                if !args.is_empty() {
                    write!(f, "<")?;
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{a}")?;
                    }
                    write!(f, ">")?;
                }
                Ok(())
            }
            InferType::Residual {
                brand,
                args,
                fields,
            } => {
                write!(f, "{brand}")?;
                write_type_args(f, args)?;
                write_residual_fields(f, brand, fields)
            }
            InferType::Dyn {
                aspect, type_args, ..
            } => {
                write!(f, "dyn {aspect}")?;
                if !type_args.is_empty() {
                    write!(f, "<")?;
                    for (i, a) in type_args.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{a}")?;
                    }
                    write!(f, ">")?;
                }
                Ok(())
            }
        }
    }
}

/// Render one or more `InferType`s together for a single diagnostic message,
/// giving every distinct free `TypeVar` among them a stable, message-local
/// name (`?1`, `?2`, ...) instead of leaking `TypeVar`'s raw, globally
/// incrementing id (#266).
///
/// The label depends only on the *structure* of the types passed to one call,
/// in left-to-right depth-first encounter order — never on how much unrelated
/// inference ran earlier in the file, which is what made the raw id unstable
/// under an edit nowhere near the error site (`?t18` becoming `?t19` because
/// an unrelated struct was declared above it). The same `TypeVar` occurring in
/// more than one of `tys` gets the same local label in both, so `cannot unify
/// ?1 with ?1` (an occurs-check-shaped message) still reads as "these two are
/// the same still-unknown type," not two unrelated ones.
///
/// The other half of #266 — rendering a var under a *declared* generic
/// parameter's name, where one is known — is covered too, via `known_names`
/// (`TypeVar` → declared name, e.g. `InferContext::declared_var_names`).
/// Consulted before the local placeholder, so a struct/enum literal's own
/// type parameter shows as `T`, not `?1`. Only some instantiation sites tag
/// `known_names` today (struct/enum literal construction; see
/// `InferContext::tag_declared_var_name`'s callers) — a var with no tag
/// falls back to the placeholder exactly as before, so passing an empty map
/// reproduces the placeholder-only behavior unchanged.
#[must_use]
pub(crate) fn render_types(
    tys: &[&InferType],
    known_names: &HashMap<TypeVar, String>,
) -> Vec<String> {
    let mut local_names: HashMap<TypeVar, String> = HashMap::new();
    let mut next = 1usize;
    for ty in tys {
        collect_free_vars_in_order(ty, known_names, &mut local_names, &mut next);
    }
    tys.iter()
        .map(|ty| render_with_names(ty, known_names, &local_names))
        .collect()
}

fn collect_free_vars_in_order(
    ty: &InferType,
    known: &HashMap<TypeVar, String>,
    local: &mut HashMap<TypeVar, String>,
    next: &mut usize,
) {
    match ty {
        InferType::Var(v) => {
            if known.contains_key(v) {
                return;
            }
            local.entry(*v).or_insert_with(|| {
                let label = format!("?{next}");
                *next += 1;
                label
            });
        }
        InferType::Fun(params, ret, ..) => {
            for p in params {
                collect_free_vars_in_order(p, known, local, next);
            }
            collect_free_vars_in_order(ret, known, local, next);
        }
        InferType::Record(fields) => {
            for (_, t) in fields {
                collect_free_vars_in_order(t, known, local, next);
            }
        }
        InferType::Residual { args, fields, .. } => {
            for t in args.iter().chain(fields.iter().map(|(_, t)| t)) {
                collect_free_vars_in_order(t, known, local, next);
            }
        }
        InferType::RowExtend { fields, tail } => {
            for (_, field_ty) in fields {
                collect_free_vars_in_order(field_ty, known, local, next);
            }
            collect_free_vars_in_order(tail, known, local, next);
        }
        InferType::RowView(t)
        | InferType::Array(t)
        | InferType::SizedArray(t, _)
        | InferType::Reference(t)
        | InferType::MutReference(t) => collect_free_vars_in_order(t, known, local, next),
        InferType::Named(_, args, ..)
        | InferType::Dyn {
            type_args: args, ..
        } => {
            for a in args {
                collect_free_vars_in_order(a, known, local, next);
            }
        }
        InferType::Concrete(_) | InferType::Never => {}
    }
}

fn render_with_names(
    ty: &InferType,
    known: &HashMap<TypeVar, String>,
    local: &HashMap<TypeVar, String>,
) -> String {
    match ty {
        InferType::Var(v) => known
            .get(v)
            .or_else(|| local.get(v))
            .cloned()
            .unwrap_or_else(|| ty.to_string()),
        InferType::Fun(params, ret, call_mult, use_mult, call_mutation) => format!(
            "{}{}{}fun({}): {}",
            if *use_mult == UseMultiplicity::Copy {
                "copy "
            } else {
                ""
            },
            if *call_mult == CallMultiplicity::Once {
                "once "
            } else {
                ""
            },
            if *call_mutation == CallMutation::Mutating {
                "var "
            } else {
                ""
            },
            params
                .iter()
                .map(|p| render_with_names(p, known, local))
                .collect::<Vec<_>>()
                .join(", "),
            render_with_names(ret, known, local)
        ),
        InferType::Record(fields) if fields.is_empty() => "()".to_string(),
        InferType::Record(fields) if is_dense_tuple_row(fields) => format!(
            "({}{})",
            fields
                .iter()
                .map(|(_, t)| render_with_names(t, known, local))
                .collect::<Vec<_>>()
                .join(", "),
            if fields.len() == 1 { "," } else { "" }
        ),
        InferType::Record(fields) => format!(
            ".{{ {} }}",
            fields
                .iter()
                .map(|(n, t)| format!(".{n}: {}", render_with_names(t, known, local)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        InferType::Array(t) => format!("[{}]", render_with_names(t, known, local)),
        InferType::SizedArray(t, n) => format!("[{}; {n}]", render_with_names(t, known, local)),
        InferType::Reference(t) => format!("&{}", render_with_names(t, known, local)),
        InferType::MutReference(t) => format!("&var {}", render_with_names(t, known, local)),
        InferType::Named(name, args, ..) if !args.is_empty() => format!(
            "{name}<{}>",
            args.iter()
                .map(|a| render_with_names(a, known, local))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => ty.to_string(),
    }
}

// ── Phase 3: Substitution ─────────────────────────────────────────────────────

/// A map from type variables to their resolved `InferType`s.
/// The right-hand side may still contain variables — `apply` chases them transitively.
#[derive(Debug, Clone, Default)]
pub struct Substitution {
    bindings: HashMap<TypeVar, InferType>,
    /// Reverse index: `rev[u]` is the set of keys `k` such that `bindings[k]`'s
    /// *value* mentions the variable `u`. Maintained by every mutation below.
    ///
    /// This is what lets `compose`/`compose_in_place` rewrite only the bindings a
    /// delta can actually change, instead of re-applying (and deep-cloning) every
    /// binding on every call — the O(depth^3) term in
    /// `docs/benchmarks/solve-cubic-cost/baseline.md`, where a `solve()` over an
    /// `n`-deep nested generic composes `n` single-key deltas over `n` binding
    /// values that keep getting re-cloned even though the delta touches none.
    rev: HashMap<TypeVar, HashSet<TypeVar>>,
}

impl Substitution {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Add `key`'s membership in the reverse index for every variable in `value`.
    fn index(&mut self, key: TypeVar, value: &InferType) {
        let mut vs = HashSet::new();
        collect_free_vars(value, &mut vs);
        for u in vs {
            self.rev.entry(u).or_default().insert(key);
        }
    }

    /// Remove `key`'s membership in the reverse index for every variable in `value`.
    fn deindex(&mut self, key: TypeVar, value: &InferType) {
        let mut vs = HashSet::new();
        collect_free_vars(value, &mut vs);
        for u in vs {
            if let Some(set) = self.rev.get_mut(&u) {
                set.remove(&key);
                if set.is_empty() {
                    self.rev.remove(&u);
                }
            }
        }
    }

    /// Insert or replace `key -> value`, keeping the reverse index consistent.
    fn put(&mut self, key: TypeVar, value: InferType) {
        if let Some(old) = self.bindings.get(&key).cloned() {
            self.deindex(key, &old);
        }
        self.index(key, &value);
        self.bindings.insert(key, value);
    }

    /// Remove `key`'s binding, keeping the reverse index consistent.
    fn drop_key(&mut self, key: TypeVar) {
        if let Some(old) = self.bindings.remove(&key) {
            self.deindex(key, &old);
        }
    }

    /// The keys whose value mentions any variable bound by `other` — the only
    /// bindings a `compose*` with `other` can change.
    fn affected_by(&self, other: &Substitution) -> HashSet<TypeVar> {
        let mut out = HashSet::new();
        for k in other.bindings.keys() {
            if let Some(set) = self.rev.get(k) {
                out.extend(set.iter().copied());
            }
        }
        out
    }

    /// Record that `var` maps to `ty`.
    ///
    /// An identity binding (`?v → ?v`) is a semantic no-op and is dropped: it can
    /// arise when `compose` resolves a chain back to its own key (e.g. composing
    /// `{a→b}` with `{b→a}`), and storing it would make `apply` recurse forever.
    pub fn bind(&mut self, var: TypeVar, ty: InferType) {
        if matches!(ty, InferType::Var(v) if v == var) {
            self.drop_key(var);
            return;
        }
        self.put(var, ty);
    }

    /// Look up the direct binding for `var`, if any.
    #[must_use]
    pub fn lookup(&self, var: TypeVar) -> Option<&InferType> {
        self.bindings.get(&var)
    }

    /// Recursively replace all type variables in `ty` using this substitution.
    #[must_use]
    pub fn apply(&self, ty: &InferType) -> InferType {
        // Fast path: an empty substitution is the identity — skip the deep
        // `clone()` walk. `unify_seq` and `compose_in_place` both call `apply`
        // with an empty running accumulator all the way down a deeply-nested
        // equal type (see `docs/benchmarks/solve-cubic-cost/baseline.md`).
        if self.bindings.is_empty() {
            return ty.clone();
        }
        match ty {
            InferType::Concrete(_) | InferType::Never => ty.clone(),
            InferType::Var(v) => match self.bindings.get(v) {
                Some(resolved) => self.apply(resolved),
                None => ty.clone(),
            },
            InferType::Fun(params, ret, call_mult, use_mult, call_mutation) => InferType::Fun(
                params.iter().map(|p| self.apply(p)).collect(),
                Box::new(self.apply(ret)),
                *call_mult,
                *use_mult,
                *call_mutation,
            ),
            InferType::Record(fields) => InferType::Record(
                fields
                    .iter()
                    .map(|(name, ty)| (name.clone(), self.apply(ty)))
                    .collect(),
            ),
            InferType::RowExtend { fields, tail } => flatten_row_extend(
                fields
                    .iter()
                    .map(|(name, ty)| (name.clone(), self.apply(ty)))
                    .collect(),
                self.apply(tail),
            ),
            InferType::RowView(t) => {
                let source = self.apply(t);
                match source {
                    InferType::Record(_) | InferType::RowExtend { .. } | InferType::RowView(_) => {
                        source
                    }
                    _ => InferType::RowView(Box::new(source)),
                }
            }
            InferType::Array(t) => InferType::Array(Box::new(self.apply(t))),
            InferType::SizedArray(t, n) => InferType::SizedArray(Box::new(self.apply(t)), *n),
            InferType::Reference(t) => InferType::Reference(Box::new(self.apply(t))),
            InferType::MutReference(t) => InferType::MutReference(Box::new(self.apply(t))),
            InferType::Named(name, args, id) => InferType::Named(
                name.clone(),
                args.iter().map(|a| self.apply(a)).collect(),
                id.clone(),
            ),
            InferType::Residual {
                brand,
                args,
                fields,
            } => InferType::Residual {
                brand: brand.clone(),
                args: args.iter().map(|a| self.apply(a)).collect(),
                fields: fields
                    .iter()
                    .map(|(name, ty)| (name.clone(), self.apply(ty)))
                    .collect(),
            },
            InferType::Dyn {
                aspect,
                type_args,
                aspect_id,
            } => InferType::Dyn {
                aspect_id: *aspect_id,
                aspect: aspect.clone(),
                type_args: type_args.iter().map(|a| self.apply(a)).collect(),
            },
        }
    }

    /// Produce a substitution equivalent to applying `self` first, then `other`
    /// (i.e. `other ∘ self` in mathematical notation).
    ///
    /// `self` wins on overlap: if both substitutions bind `?t0`, `other` is applied
    /// to `self`'s value — not to the variable itself — so a concrete value from
    /// `self` passes through `other` unchanged. This matches Algorithm W, where a
    /// variable is unified at most once and later substitutions refine free variables
    /// in the *values*, not the *keys*.
    #[must_use]
    pub fn compose(&self, other: &Substitution) -> Substitution {
        if other.bindings.is_empty() {
            return self.clone();
        }
        if self.bindings.is_empty() {
            return other.clone();
        }
        let affected = self.affected_by(other);
        let mut result = Substitution::new();
        for (var, ty) in &self.bindings {
            if affected.contains(var) {
                result.bind(*var, other.apply(ty));
            } else {
                // The delta cannot mention any variable in this value, so
                // `other.apply(ty) == *ty` — carry it through without the walk.
                result.put(*var, ty.clone());
            }
        }
        for (var, ty) in &other.bindings {
            if !result.bindings.contains_key(var) {
                result.put(*var, ty.clone());
            }
        }
        result
    }

    /// Update this substitution in place so it becomes equivalent to
    /// `other ∘ self`, avoiding the temporary map allocation from `compose`.
    pub fn compose_in_place(&mut self, other: &Substitution) {
        // Fast path: composing an empty delta changes nothing.
        if other.bindings.is_empty() {
            return;
        }
        // Only bindings whose value mentions a variable `other` binds can
        // change; the old code re-applied (and deep-cloned) *every* binding
        // here, which is the O(depth^3) cost in baseline.md.
        for key in self.affected_by(other) {
            let Some(old) = self.bindings.get(&key).cloned() else {
                continue;
            };
            let new = other.apply(&old);
            if new == old {
                continue;
            }
            if matches!(&new, InferType::Var(v) if *v == key) {
                // Composition produced an identity binding — drop it, as `bind`
                // would, so `apply` can't recurse forever.
                self.drop_key(key);
            } else {
                self.put(key, new);
            }
        }
        for (var, ty) in &other.bindings {
            if !self.bindings.contains_key(var) {
                self.put(*var, ty.clone());
            }
        }
    }
}

/// A `Substitution` (`base`) chained with a small literal-defaulting overlay
/// -- see [`InferContext::default_literal_vars`], which builds this instead
/// of a merged, cloned `Substitution`.
pub struct DefaultedSubstitution<'a> {
    base: &'a Substitution,
    literal_defaults: Substitution,
}

impl DefaultedSubstitution<'_> {
    /// Resolves `ty` through `base` first, then through this call's own
    /// (small) literal-defaulting overlay -- the same result
    /// `default_literal_vars`'s old merged substitution gave, without ever
    /// materializing that merge.
    #[must_use]
    pub fn apply(&self, ty: &InferType) -> InferType {
        self.literal_defaults.apply(&self.base.apply(ty))
    }

    /// Materializes the merge as one owned `Substitution`, for the rare
    /// caller that needs a real `&Substitution` (to `compose` with another,
    /// or pass to a function expecting one) rather than just `.apply`ing it.
    /// This is the clone `default_literal_vars` used to always pay -- fine
    /// for a call site that only reaches it conditionally (RFC-0037 opaque
    /// returns, associated-type projections), not for every function.
    #[must_use]
    pub fn to_substitution(&self) -> Substitution {
        let mut merged = self.base.clone();
        for (&var, ty) in &self.literal_defaults.bindings {
            merged.bind(var, ty.clone());
        }
        merged
    }
}

// ── Phase 4: Unification ──────────────────────────────────────────────────────

/// Returns true if `var` appears anywhere inside `ty`.
/// Used by the occurs check to prevent infinite types like `?t0 = Array<?t0>`.
fn occurs_in(var: TypeVar, ty: &InferType) -> bool {
    match ty {
        InferType::Concrete(_) | InferType::Never => false,
        InferType::Var(v) => *v == var,
        InferType::Fun(params, ret, ..) => {
            params.iter().any(|p| occurs_in(var, p)) || occurs_in(var, ret)
        }
        InferType::Record(fields) => fields.iter().any(|(_, ty)| occurs_in(var, ty)),
        InferType::RowExtend { fields, tail } => {
            fields.iter().any(|(_, ty)| occurs_in(var, ty)) || occurs_in(var, tail)
        }
        InferType::RowView(t)
        | InferType::Array(t)
        | InferType::SizedArray(t, _)
        | InferType::Reference(t)
        | InferType::MutReference(t) => occurs_in(var, t),
        InferType::Named(_, args, ..) => args.iter().any(|a| occurs_in(var, a)),
        InferType::Residual { args, fields, .. } => {
            args.iter().any(|ty| occurs_in(var, ty))
                || fields.iter().any(|(_, ty)| occurs_in(var, ty))
        }
        InferType::Dyn { type_args, .. } => type_args.iter().any(|a| occurs_in(var, a)),
    }
}

/// Bind `var` to `ty`, failing if the occurs check would create an infinite type.
fn bind_var(var: TypeVar, ty: &InferType) -> Result<Substitution, MetelError> {
    if let InferType::Var(v) = ty
        && *v == var
    {
        return Ok(Substitution::new());
    }
    if occurs_in(var, ty) {
        return Err(MetelError::internal(format!(
            "occurs check failed: {var} occurs in {ty}"
        )));
    }
    let mut s = Substitution::new();
    s.bind(var, ty.clone());
    Ok(s)
}

/// Unify `x` and `y` under the running accumulator `acc`, folding the result
/// back into `acc`. Skips the `acc.apply(...)` deep-clone of both operands when
/// `acc` is still empty — the common case walking down a deeply-nested equal
/// type, where each level would otherwise re-clone the whole remaining subtree
/// (the O(depth^3) term in `docs/benchmarks/solve-cubic-cost/baseline.md`).
///
/// # Errors
/// Propagates a unification failure from `unify`.
fn unify_seq(
    acc: &mut Substitution,
    x: &InferType,
    y: &InferType,
    is_anonymous_row: &impl Fn(TypeVar) -> bool,
) -> Result<(), MetelError> {
    // RFC-0166: a written function type is move-only (no use-multiplicity
    // qualifier in the surface). A concrete `Copy` function value is accepted
    // into a written (`Move`) slot at a first-order site by moving — that is the
    // one Copy-to-Move step, and it stays first-order only. Call multiplicity
    // and mutation remain exact below the first function level (RFC-0152), and
    // as of RFC-0166 so does the use axis (see `nested_fun_axes_match`).
    let y_normalized = match (x, y) {
        (
            InferType::Fun(_, _, _, UseMultiplicity::Move, _),
            InferType::Fun(params, ret, call, UseMultiplicity::Copy, mutation),
        ) => Some(InferType::Fun(
            params.clone(),
            ret.clone(),
            *call,
            UseMultiplicity::Move,
            *mutation,
        )),
        _ => None,
    };
    let y = y_normalized.as_ref().unwrap_or(y);
    let s = if acc.bindings.is_empty() {
        unify_with_rows(x, y, is_anonymous_row)?
    } else {
        let ax = acc.apply(x);
        let ay = acc.apply(y);
        unify_with_rows(&ax, &ay, is_anonymous_row)?
    };
    acc.compose_in_place(&s);
    Ok(())
}

/// `unify` for the construction pass's instantiation of a scheme, which puts the expected type on the left
/// so that its variables are bound from the value found. An exclusive reference found where a shared one is
/// expected is read as shared first (metel-core#2326).
///
/// # Errors
/// As [`unify`].
pub(in crate::pipeline::type_checking) fn unify_expected_found(
    expected: &InferType,
    found: &InferType,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> Result<Substitution, MetelError> {
    let expected = accept_shared_parameters(found, expected);
    let found = share_where_expected(&expected, found, registry, current_module);
    unify(&expected, &found)
}

/// Bind `subst` from values found where each expected type is declared, skipping a pair that does not unify:
/// for the callers that only recover type arguments from values already checked.
pub(in crate::pipeline::type_checking) fn bind_expected_found<'a>(
    subst: &mut Substitution,
    pairs: impl Iterator<Item = (&'a InferType, InferType)>,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) {
    for (expected, found) in pairs {
        if let Ok(s) =
            unify_expected_found(&subst.apply(expected), &found, registry, current_module)
        {
            *subst = subst.compose(&s);
        }
    }
}

/// `expected`, with a function parameter's `&var` rewritten to `&` where the function found takes `&`: a
/// caller that passes an exclusive reference can call a function that only reads (metel-core#2326). Only
/// for the parameters of the function type itself. `unify` stays strict, so this applies where the direction
/// is known.
fn accept_shared_parameters(found: &InferType, expected: &InferType) -> InferType {
    match (found, expected) {
        (InferType::Reference(found), InferType::Reference(expected)) => {
            InferType::Reference(Box::new(accept_shared_parameters(found, expected)))
        }
        (
            InferType::Fun(found_params, ..),
            InferType::Fun(params, ret, call, use_multiplicity, mutation),
        ) if found_params.len() == params.len() => InferType::Fun(
            found_params
                .iter()
                .zip(params)
                .map(|(found, expected)| match (found, expected) {
                    (InferType::Reference(_), InferType::MutReference(referent)) => {
                        InferType::Reference(referent.clone())
                    }
                    _ => expected.clone(),
                })
                .collect(),
            ret.clone(),
            *call,
            *use_multiplicity,
            *mutation,
        ),
        _ => expected.clone(),
    }
}

/// `found`, with each `&var` that sits where `expected` has `&` rewritten to `&`, and each function type
/// whose qualifiers widen to those `expected` has there given them (RFC-0232 rule 6). Not below a function
/// type or an `&var`, where a reference keeps its kind, and in a type argument only where the type holds
/// that parameter by value (metel-core#2337, #2339). `unify` does none of this under a nominal type itself.
fn share_where_expected(
    expected: &InferType,
    found: &InferType,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> InferType {
    let share = |e: &InferType, f: &InferType| share_where_expected(e, f, registry, current_module);
    let boxed = |e: &InferType, f: &InferType| Box::new(share(e, f));
    match (expected, found) {
        (InferType::Reference(e), InferType::MutReference(f) | InferType::Reference(f)) => {
            InferType::Reference(boxed(e, f))
        }
        (InferType::Concrete(e @ Type::Named(..)), InferType::Named(..)) => {
            share(&type_to_infer(e), found)
        }
        (InferType::Named(..), InferType::Concrete(f @ Type::Named(..))) => {
            share(expected, &type_to_infer(f))
        }
        (InferType::Named(_, e, _), InferType::Named(name, f, id)) => InferType::Named(
            name.clone(),
            f.iter()
                .enumerate()
                .map(|(i, f)| {
                    let Some(shared) = e.get(i).map(|e| share(e, f)) else {
                        return f.clone();
                    };
                    // The definition is read only where weakening would change something.
                    if shared != *f
                        && registry.type_argument_is_covariant(current_module, name, id, i)
                    {
                        shared
                    } else {
                        f.clone()
                    }
                })
                .collect(),
            id.clone(),
        ),
        (InferType::Array(e) | InferType::SizedArray(e, _), InferType::Array(f)) => {
            InferType::Array(boxed(e, f))
        }
        (InferType::Array(e) | InferType::SizedArray(e, _), InferType::SizedArray(f, n)) => {
            InferType::SizedArray(boxed(e, f), *n)
        }
        (InferType::Fun(..), InferType::Fun(..)) => {
            widen_callables(expected, found, true, registry, current_module)
        }
        (InferType::Record(e), InferType::Record(f)) => InferType::Record(
            f.iter()
                .map(|(label, f)| {
                    let shared = e
                        .iter()
                        .find(|(other, _)| other == label)
                        .map_or_else(|| f.clone(), |(_, e)| share(e, f));
                    (label.clone(), shared)
                })
                .collect(),
        ),
        _ => found.clone(),
    }
}

/// `found`, with each function type in it read at the qualifiers `expected` gives it where that is a widening
/// (RFC-0232 rule 6 and legality-8). `covariant` says which way a widening runs here: a value position takes a
/// stronger function than it promises, and a parameter, which runs the other way, a weaker one. A result,
/// an element of a record or an array, a shared referent and a type argument the type holds by value keep
/// the direction; a parameter flips it; anything else, such as the referent of an `&var`, is kept as found.
/// Only the qualifiers change: a function value is called the same way at either (metel-core#2159).
fn widen_callables(
    expected: &InferType,
    found: &InferType,
    covariant: bool,
    registry: &TypeDefinitionRegistry,
    current_module: &[String],
) -> InferType {
    let same =
        |e: &InferType, f: &InferType| widen_callables(e, f, covariant, registry, current_module);
    match (expected, found) {
        (
            InferType::Fun(e_params, e_ret, call, use_multiplicity, mutation),
            InferType::Fun(params, ret, found_call, found_use, found_mutation),
        ) if e_params.len() == params.len() => {
            let expected_qualifiers = (*call, *use_multiplicity, *mutation);
            let found_qualifiers = (*found_call, *found_use, *found_mutation);
            let widens = if covariant {
                fun_qualifiers_widen(found_qualifiers, expected_qualifiers)
            } else {
                fun_qualifiers_widen(expected_qualifiers, found_qualifiers)
            };
            let (call, use_multiplicity, mutation) = if widens {
                expected_qualifiers
            } else {
                found_qualifiers
            };
            InferType::Fun(
                params
                    .iter()
                    .zip(e_params)
                    .map(|(f, e)| widen_callables(e, f, !covariant, registry, current_module))
                    .collect(),
                Box::new(same(e_ret, ret)),
                call,
                use_multiplicity,
                mutation,
            )
        }
        (InferType::Record(e), InferType::Record(f)) => InferType::Record(
            f.iter()
                .map(|(label, f)| {
                    let widened = e
                        .iter()
                        .find(|(other, _)| other == label)
                        .map_or_else(|| f.clone(), |(_, e)| same(e, f));
                    (label.clone(), widened)
                })
                .collect(),
        ),
        (InferType::Array(e) | InferType::SizedArray(e, _), InferType::Array(f)) => {
            InferType::Array(Box::new(same(e, f)))
        }
        (InferType::Array(e) | InferType::SizedArray(e, _), InferType::SizedArray(f, n)) => {
            InferType::SizedArray(Box::new(same(e, f)), *n)
        }
        (InferType::Reference(e), InferType::Reference(f)) => {
            InferType::Reference(Box::new(same(e, f)))
        }
        (InferType::Named(_, e, _), InferType::Named(name, f, id)) => InferType::Named(
            name.clone(),
            f.iter()
                .enumerate()
                .map(|(i, f)| match e.get(i) {
                    Some(e) if registry.type_argument_is_covariant(current_module, name, id, i) => {
                        same(e, f)
                    }
                    _ => f.clone(),
                })
                .collect(),
            id.clone(),
        ),
        _ => found.clone(),
    }
}

/// Whether two types that unified give every function type in them the same qualifiers, below the top: a
/// function type in a record, an array or a shared referent is widened only where the direction is known
/// (`widen_callables`), never by `unify`, whose callers do not all keep the order (metel-core#2159).
fn element_qualifiers_match(a: &InferType, b: &InferType) -> bool {
    match (a, b) {
        (InferType::Fun(..), InferType::Fun(..)) => nested_fun_axes_match_at(a, b, 1),
        (InferType::Record(a), InferType::Record(b)) => a
            .iter()
            .zip(b)
            .all(|((_, a), (_, b))| element_qualifiers_match(a, b)),
        (
            InferType::Array(a) | InferType::SizedArray(a, _),
            InferType::Array(b) | InferType::SizedArray(b, _),
        )
        | (
            InferType::Reference(a) | InferType::MutReference(a),
            InferType::Reference(b) | InferType::MutReference(b),
        ) => element_qualifiers_match(a, b),
        (InferType::Named(_, a, _), InferType::Named(_, b, _)) => {
            a.iter().zip(b).all(|(a, b)| element_qualifiers_match(a, b))
        }
        _ => true,
    }
}

/// Whether a function value of type `found` may be passed where `expected` is the parameter type, on the
/// capability chain alone (closures legality-29). Unification does not decide this while either type still
/// has a variable in it, so the call site asks it again once the argument's type is known (legality-18).
/// Both must be function types; anything else fits here and is judged by unification.
#[must_use]
pub(in crate::pipeline::type_checking) fn function_capability_fits(
    expected: &InferType,
    found: &InferType,
) -> bool {
    match (expected, found) {
        (
            InferType::Fun(_, _, call, _, mutation),
            InferType::Fun(_, _, found_call, _, found_mutation),
        ) => fun_qualifiers_widen(
            (*found_call, UseMultiplicity::Move, *found_mutation),
            (*call, UseMultiplicity::Move, *mutation),
        ),
        _ => true,
    }
}

/// Whether a function type with the `found` qualifiers may be read as one with the `expected` ones: by
/// dropping `Copy`, a many call to a once one, a reading one to a mutating one (RFC-0232 rule 6).
fn fun_qualifiers_widen(
    (found_call, found_use, found_mutation): (CallMultiplicity, UseMultiplicity, CallMutation),
    (call, use_multiplicity, mutation): (CallMultiplicity, UseMultiplicity, CallMutation),
) -> bool {
    // The capability chain, reusable < `var` < `once` (closures legality-29): a closure fits a slot
    // that asks for as much of it as the closure gives, or more. `once var` is `once`.
    let rank = |call: CallMultiplicity, mutation: CallMutation| match (call, mutation) {
        (CallMultiplicity::Once, _) => 2,
        (_, CallMutation::Mutating) => 1,
        _ => 0,
    };
    rank(found_call, found_mutation) <= rank(call, mutation)
        && (found_use == use_multiplicity || found_use == UseMultiplicity::Copy)
}

/// Whether two types that unified take the same kind of reference, and function types the same qualifiers,
/// everywhere. A type argument is not weakened by unification, whichever side it is on (metel-core#2337,
/// #2339): `share_where_expected` does that where the type holds the argument by value.
fn reference_kinds_match(a: &InferType, b: &InferType) -> bool {
    match (a, b) {
        (InferType::Reference(_), InferType::MutReference(_))
        | (InferType::MutReference(_), InferType::Reference(_)) => false,
        (InferType::Reference(a), InferType::Reference(b))
        | (InferType::MutReference(a), InferType::MutReference(b))
        | (
            InferType::Array(a) | InferType::SizedArray(a, _),
            InferType::Array(b) | InferType::SizedArray(b, _),
        ) => reference_kinds_match(a, b),
        (
            InferType::Fun(a_params, a_ret, a_call, a_use, a_mutation),
            InferType::Fun(b_params, b_ret, b_call, b_use, b_mutation),
        ) => {
            a_call == b_call
                && a_use == b_use
                && a_mutation == b_mutation
                && a_params
                    .iter()
                    .zip(b_params)
                    .all(|(a, b)| reference_kinds_match(a, b))
                && reference_kinds_match(a_ret, b_ret)
        }
        (InferType::Record(a), InferType::Record(b)) => a
            .iter()
            .zip(b)
            .all(|((_, a), (_, b))| reference_kinds_match(a, b)),
        (InferType::Named(_, a, _), InferType::Named(_, b, _)) => {
            a.iter().zip(b).all(|(a, b)| reference_kinds_match(a, b))
        }
        _ => true,
    }
}

/// Whether a declared type writes a `&` that a value's `&var` could be read as, so not one below a function
/// type or an `&var`.
pub(in crate::pipeline::type_checking) fn writes_shared_reference(declared: &InferType) -> bool {
    match declared {
        InferType::Reference(_) => true,
        InferType::Array(inner) | InferType::SizedArray(inner, _) => writes_shared_reference(inner),
        InferType::Named(_, args, _) => args.iter().any(writes_shared_reference),
        InferType::Record(fields) => fields.iter().any(|(_, ty)| writes_shared_reference(ty)),
        _ => false,
    }
}

/// The type that sibling values (branches, arms, elements) join at where they hold references of both kinds
/// in the same position: a shared reference there, which an exclusive one is usable as (metel-core#2326).
/// Looks through records, arrays and generic arguments. `None` when no position has both kinds, which
/// leaves the join as it is.
pub(in crate::pipeline::type_checking) fn shared_reference_join(
    types: &[InferType],
) -> Option<InferType> {
    let types: Vec<&InferType> = types
        .iter()
        .filter(|ty| !matches!(ty, InferType::Never))
        .collect();
    join_exclusive_parameters(&types).or_else(|| join_shared(&types))
}

/// The same join for sibling function values whose parameters take references of both kinds. A parameter
/// is the other way round: the joined function takes `&var`, which a function taking `&` accepts.
fn join_exclusive_parameters(types: &[&InferType]) -> Option<InferType> {
    let functions: Vec<&Vec<InferType>> = types
        .iter()
        .map(|ty| match ty {
            InferType::Fun(params, ..) => Some(params),
            _ => None,
        })
        .collect::<Option<_>>()?;
    let InferType::Fun(params, ret, call, use_multiplicity, mutation) = *types.first()? else {
        return None;
    };
    if functions.iter().any(|other| other.len() != params.len()) {
        return None;
    }
    let mut changed = false;
    let joined = params
        .iter()
        .enumerate()
        .map(|(i, own)| {
            let shared = functions
                .iter()
                .any(|f| matches!(f[i], InferType::Reference(_)));
            let exclusive = functions.iter().find_map(|f| match &f[i] {
                InferType::MutReference(referent) => Some(referent),
                _ => None,
            });
            match exclusive {
                Some(referent)
                    if shared
                        && functions.iter().all(|f| {
                            matches!(f[i], InferType::Reference(_) | InferType::MutReference(_))
                        }) =>
                {
                    changed = true;
                    InferType::MutReference(referent.clone())
                }
                _ => own.clone(),
            }
        })
        .collect();
    changed.then(|| InferType::Fun(joined, ret.clone(), *call, *use_multiplicity, *mutation))
}

fn join_shared(types: &[&InferType]) -> Option<InferType> {
    let first = *types.first()?;
    let referents: Option<Vec<&InferType>> = types
        .iter()
        .map(|ty| match ty {
            InferType::Reference(inner) | InferType::MutReference(inner) => Some(inner.as_ref()),
            _ => None,
        })
        .collect();
    if let Some(referents) = referents {
        let shared = types.iter().any(|ty| matches!(ty, InferType::Reference(_)));
        let exclusive = types
            .iter()
            .any(|ty| matches!(ty, InferType::MutReference(_)));
        return (shared && exclusive).then(|| InferType::Reference(Box::new(referents[0].clone())));
    }
    // The positions below `first`'s head, taken from every sibling; `None` unless all have the same shape.
    let column = |index: usize| -> Option<Vec<&InferType>> {
        types
            .iter()
            .map(|ty| match (first, *ty) {
                (InferType::Record(a), InferType::Record(b)) if a.len() == b.len() => b
                    .get(index)
                    .filter(|(label, _)| a.get(index).is_some_and(|(other, _)| other == label))
                    .map(|(_, ty)| ty),
                (InferType::Named(a, x, _), InferType::Named(b, y, _))
                    if a == b && x.len() == y.len() =>
                {
                    y.get(index)
                }
                (InferType::Array(_), InferType::Array(inner)) => Some(inner.as_ref()),
                (InferType::SizedArray(_, n), InferType::SizedArray(inner, m)) if n == m => {
                    Some(inner.as_ref())
                }
                _ => None,
            })
            .collect()
    };
    let mut changed = false;
    let mut join_at = |index: usize, own: &InferType| -> InferType {
        match column(index).and_then(|column| join_shared(&column)) {
            Some(joined) => {
                changed = true;
                joined
            }
            None => own.clone(),
        }
    };
    let joined = match first {
        InferType::Record(fields) => InferType::Record(
            fields
                .iter()
                .enumerate()
                .map(|(i, (label, ty))| (label.clone(), join_at(i, ty)))
                .collect(),
        ),
        InferType::Named(name, args, id) => InferType::Named(
            name.clone(),
            args.iter()
                .enumerate()
                .map(|(i, ty)| join_at(i, ty))
                .collect(),
            id.clone(),
        ),
        InferType::Array(inner) => InferType::Array(Box::new(join_at(0, inner))),
        InferType::SizedArray(inner, n) => InferType::SizedArray(Box::new(join_at(0, inner)), *n),
        _ => return None,
    };
    changed.then_some(joined)
}

/// Structural axis check for the parameter / return types of a first-order
/// function-type unification.
///
/// `depth == 0` is a direct argument / return slot of that first-order match — a
/// `Copy` function value handed to a `Move` (written) parameter is accepted by
/// moving (RFC-0152 first-order; RFC-0166). `depth >= 1` is a genuinely nested
/// callback — a callback *of* a callback — where every axis, the by-value use
/// axis included, must match exactly, just as `once` / `var` do below the first
/// function level (RFC-0166).
fn nested_fun_axes_match(a: &InferType, b: &InferType) -> bool {
    nested_fun_axes_match_at(a, b, 0)
}

fn nested_fun_axes_match_at(a: &InferType, b: &InferType, fun_depth: usize) -> bool {
    // Structural recursion (tuple / record / array / named / reference) keeps the
    // same function-nesting depth — a `Copy` function value inside a tuple that
    // is a first-order argument is still a first-order coercion site. Only
    // descending through the parameters / return of a `Fun` goes one function
    // level deeper.
    let same = |a: &InferType, b: &InferType| nested_fun_axes_match_at(a, b, fun_depth);
    let deeper = |a: &InferType, b: &InferType| nested_fun_axes_match_at(a, b, fun_depth + 1);
    match (a, b) {
        // Below a function type or an `&var`, a reference keeps its kind (metel-core#2326).
        (InferType::Reference(_), InferType::MutReference(_))
        | (InferType::MutReference(_), InferType::Reference(_)) => false,
        (InferType::Fun(..), InferType::Dyn { .. })
        | (InferType::Dyn { .. }, InferType::Fun(..))
            if callable::function_against_object(a, b).is_some() =>
        {
            callable::function_against_object(a, b)
                .is_some_and(|(order, _)| order == std::cmp::Ordering::Equal)
        }
        (InferType::Fun(ap, ar, ac, au, am), InferType::Fun(bp, br, bc, bu, bm)) => {
            let use_ok = au == bu
                || (fun_depth == 0
                    && matches!((au, bu), (UseMultiplicity::Move, UseMultiplicity::Copy)));
            ac == bc
                && use_ok
                && am == bm
                && ap.len() == bp.len()
                && ap.iter().zip(bp).all(|(a, b)| deeper(a, b))
                && deeper(ar, br)
        }
        (InferType::Record(as_), InferType::Record(bs)) => {
            as_.len() == bs.len()
                && as_
                    .iter()
                    .zip(bs)
                    .all(|((an, a), (bn, b))| an == bn && same(a, b))
        }
        (
            InferType::Array(a) | InferType::SizedArray(a, _),
            InferType::Array(b) | InferType::SizedArray(b, _),
        )
        | (InferType::Reference(a), InferType::Reference(b))
        | (InferType::MutReference(a), InferType::MutReference(b)) => same(a, b),
        (InferType::Named(an, as_, aid), InferType::Named(bn, bs, bid)) => {
            nominal_heads_match(an, aid, bn, bid)
                && as_.len() == bs.len()
                && as_.iter().zip(bs).all(|(a, b)| same(a, b))
        }
        (
            InferType::Residual {
                brand: ab,
                args: aa,
                fields: af,
            },
            InferType::Residual {
                brand: bb,
                args: ba,
                fields: bf,
            },
        ) => {
            ab == bb
                && aa.len() == ba.len()
                && aa.iter().zip(ba).all(|(a, b)| same(a, b))
                && af.len() == bf.len()
                && af
                    .iter()
                    .zip(bf)
                    .all(|((an, a), (bn, b))| an == bn && same(a, b))
        }
        (
            InferType::Dyn {
                aspect: aa,
                aspect_id: aid,
                type_args: at,
            },
            InferType::Dyn {
                aspect: ba,
                aspect_id: bid,
                type_args: bt,
            },
        ) => {
            dyn_heads_match(aa, *aid, ba, *bid)
                && at.len() == bt.len()
                && at.iter().zip(bt).all(|(a, b)| same(a, b))
        }
        _ => true,
    }
}

fn dyn_heads_match(a: &str, a_id: Option<SymbolId>, b: &str, b_id: Option<SymbolId>) -> bool {
    match (a_id, b_id) {
        (Some(a), Some(b)) => a == b,
        (None, None) => a == b,
        _ => false,
    }
}

fn contains_type_var(ty: &InferType) -> bool {
    match ty {
        InferType::Var(_) => true,
        InferType::Fun(params, ret, ..) => {
            params.iter().any(contains_type_var) || contains_type_var(ret)
        }
        InferType::Record(fields) => fields.iter().any(|(_, ty)| contains_type_var(ty)),
        InferType::RowExtend { fields, tail } => {
            fields.iter().any(|(_, ty)| contains_type_var(ty)) || contains_type_var(tail)
        }
        InferType::RowView(item)
        | InferType::Array(item)
        | InferType::SizedArray(item, _)
        | InferType::Reference(item)
        | InferType::MutReference(item) => contains_type_var(item),
        InferType::Named(_, args, ..)
        | InferType::Dyn {
            type_args: args, ..
        } => args.iter().any(contains_type_var),
        InferType::Residual { args, fields, .. } => {
            args.iter().any(contains_type_var) || fields.iter().any(|(_, ty)| contains_type_var(ty))
        }
        InferType::Concrete(_) | InferType::Never => false,
    }
}

/// Rebuild a row extension after its tail has been substituted, merging the
/// tail's own fields in when it has resolved to a record or to another row
/// extension (metel-core#1472).
///
/// Without this a second extension of the same row stays a nested
/// `{ port, ..{ host, ..{} } }`, and a field lookup that only inspects the outer
/// layer misses `host`. A closed record tail yields the closed record; an
/// extension tail yields one extension over the inner tail. The merge is skipped
/// when a label occurs on both sides: that is a duplicate-label error to report
/// where it was introduced, and flattening would silently drop one of the two.
/// A residual tail is left alone, since it carries a brand.
fn flatten_row_extend(mut fields: Vec<(String, InferType)>, tail: InferType) -> InferType {
    let disjoint = |inner: &[(String, InferType)], outer: &[(String, InferType)]| {
        !inner
            .iter()
            .any(|(name, _)| outer.iter().any(|(other, _)| other == name))
    };
    match tail {
        InferType::Record(mut inner) if disjoint(&inner, &fields) => {
            inner.append(&mut fields);
            inner.sort_by(|(left, _), (right, _)| left.cmp(right));
            InferType::Record(inner)
        }
        InferType::RowExtend {
            fields: mut inner,
            tail: inner_tail,
        } if disjoint(&inner, &fields) => {
            inner.append(&mut fields);
            inner.sort_by(|(left, _), (right, _)| left.cmp(right));
            InferType::RowExtend {
                fields: inner,
                tail: inner_tail,
            }
        }
        tail => InferType::RowExtend {
            fields,
            tail: Box::new(tail),
        },
    }
}

/// Unify two inference types, returning a substitution that makes them equal.
///
/// # Errors
/// Returns an error if the types are structurally incompatible or if the occurs
/// check detects an infinite type.
// arch-implements: ["arch.type-inference.requirement-6"]
pub fn unify(a: &InferType, b: &InferType) -> Result<Substitution, MetelError> {
    unify_with_rows(a, b, &|_| false)
}

// The row identity check needs the same recursive walk as structural unification.
// clippy-allow: exhaustive type-pair dispatch keeps recursive cases in one place
#[allow(clippy::too_many_lines)]
fn unify_with_rows(
    a: &InferType,
    b: &InferType,
    is_anonymous_row: &impl Fn(TypeVar) -> bool,
) -> Result<Substitution, MetelError> {
    // A row view of a known anonymous record is that same row. The proof
    // follows the type variable through compound types, even nominal arguments.
    if (a == b && (!contains_dyn_erasure(a) || nested_fun_axes_match_at(a, b, 1)))
        || matches!((a, b),
        (value @ InferType::Var(var), InferType::RowView(source))
        | (InferType::RowView(source), value @ InferType::Var(var))
            if source.as_ref() == value && is_anonymous_row(*var))
    {
        return Ok(Substitution::new());
    }
    if let (InferType::RowExtend { fields, tail }, InferType::RowView(source))
    | (InferType::RowView(source), InferType::RowExtend { fields, tail }) = (a, b)
        && fields.is_empty()
    {
        if tail == source {
            return Ok(Substitution::new());
        }
        // A remainder may already point at a declared row binder. Preserve
        // that binder when a constructor infers its row from the remainder.
        if matches!(tail.as_ref(), InferType::Var(var) if is_anonymous_row(*var)) {
            return unify_with_rows(source, tail, is_anonymous_row);
        }
        return unify_with_rows(source, &InferType::RowView(tail.clone()), is_anonymous_row);
    }
    // A row with no added fields is its tail. Normalize before variable
    // binding so `{ ..R } = R` does not spuriously fail the occurs check.
    if let InferType::RowExtend { fields, tail } = a
        && fields.is_empty()
    {
        return unify_with_rows(tail, b, is_anonymous_row);
    }
    if let InferType::RowExtend { fields, tail } = b
        && fields.is_empty()
    {
        return unify_with_rows(a, tail, is_anonymous_row);
    }
    match (a, b) {
        // Never is the bottom type — it coerces to any type.
        (InferType::Never, _) | (_, InferType::Never) => Ok(Substitution::new()),
        (InferType::Concrete(t1), InferType::Concrete(t2)) => {
            if t1 == t2 {
                Ok(Substitution::new())
            } else {
                Err(MetelError::internal(format!("cannot unify {a} with {b}")))
            }
        }
        (InferType::Var(v), _) => bind_var(*v, b),
        (_, InferType::Var(v)) => bind_var(*v, a),
        (InferType::RowView(a), InferType::RowView(b)) => unify_with_rows(a, b, is_anonymous_row),
        (
            InferType::RowView(source),
            record @ (InferType::Record(_) | InferType::RowExtend { .. }),
        )
        | (
            record @ (InferType::Record(_) | InferType::RowExtend { .. }),
            InferType::RowView(source),
        ) => unify_with_rows(source, record, is_anonymous_row),
        // RFC-0232 rule 3: a function type is the callable object of its row; it may be stronger than the
        // object, never weaker (and is exactly as strong behind `&var`, `nested_fun_axes_match_at`).
        (InferType::Fun(..), InferType::Dyn { .. })
        | (InferType::Dyn { .. }, InferType::Fun(..))
            if callable::function_against_object(a, b).is_some() =>
        {
            let Some((order, pairs)) = callable::function_against_object(a, b) else {
                unreachable!("checked by the guard");
            };
            if order == std::cmp::Ordering::Less {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            for (left, right) in &pairs {
                unify_seq(&mut subst, left, right, is_anonymous_row)?;
            }
            Ok(subst)
        }
        (
            InferType::Fun(params1, ret1, call1, use1, mut1),
            InferType::Fun(params2, ret2, call2, use2, mut2),
        ) => {
            if params1.len() != params2.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            // Function capability widening is directional: callers pass the actual type on
            // the left and the expected type on the right. A many/reading/Copy function can
            // satisfy once/var/non-Copy storage, but never the reverse.
            let multiplicity_ok =
                *call1 == CallMultiplicity::Many || *call2 == CallMultiplicity::Once;
            let mutation_ok = *mut1 == CallMutation::Reading || *mut2 == CallMutation::Mutating;
            // Construction can check a generic scheme in either direction while
            // recovering its concrete instantiation. A Copy value is compatible
            // with a conservative non-Copy slot in either orientation here; the
            // first-order direction is enforced at the concrete call sites.
            let use_ok =
                *use1 == *use2 || *use1 == UseMultiplicity::Copy || *use2 == UseMultiplicity::Copy;
            let generic_axes = params1.iter().any(contains_type_var)
                || contains_type_var(ret1)
                || params2.iter().any(contains_type_var)
                || contains_type_var(ret2);
            if (!multiplicity_ok || !use_ok || !mutation_ok) && !generic_axes {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            // Below the top, qualifiers match exactly: `widen_callables` widens a parameter or result where
            // the direction is known (metel-core#2159).
            for (p1, p2) in params1.iter().zip(params2.iter()) {
                if !nested_fun_axes_match_at(p1, p2, 1) {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
                unify_seq(&mut subst, p1, p2, is_anonymous_row)?;
            }
            if !nested_fun_axes_match_at(ret1, ret2, 1) {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            unify_seq(&mut subst, ret1, ret2, is_anonymous_row)?;
            Ok(subst)
        }
        (InferType::Record(fields1), InferType::Record(fields2)) => {
            if fields1.len() != fields2.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            for ((name1, ty1), (name2, ty2)) in fields1.iter().zip(fields2.iter()) {
                if name1 != name2 {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
                unify_seq(&mut subst, ty1, ty2, is_anonymous_row)?;
                if !element_qualifiers_match(&subst.apply(ty1), &subst.apply(ty2)) {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
            }
            Ok(subst)
        }
        (InferType::RowExtend { fields, tail }, InferType::Record(record))
        | (InferType::Record(record), InferType::RowExtend { fields, tail }) => {
            let mut subst = Substitution::new();
            let mut remainder = record.clone();
            for (name, expected) in fields {
                let Some(index) = remainder.iter().position(|(actual, _)| actual == name) else {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                };
                let (_, actual) = remainder.remove(index);
                unify_seq(&mut subst, expected, &actual, is_anonymous_row)?;
            }
            unify_seq(
                &mut subst,
                tail,
                &InferType::Record(remainder),
                is_anonymous_row,
            )?;
            Ok(subst)
        }
        (
            InferType::RowExtend {
                fields: left_fields,
                tail: left_tail,
            },
            InferType::RowExtend {
                fields: right_fields,
                tail: right_tail,
            },
        ) => {
            if left_fields.len() != right_fields.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            for ((left_name, left), (right_name, right)) in left_fields.iter().zip(right_fields) {
                if left_name != right_name {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
                unify_seq(&mut subst, left, right, is_anonymous_row)?;
            }
            let left_tail = subst.apply(left_tail);
            let right_tail = subst.apply(right_tail);
            let same_row = matches!((&left_tail, &right_tail),
                (InferType::RowView(source), other) | (other, InferType::RowView(source))
                    if source.as_ref() == other);
            if !same_row {
                let delta = unify_with_rows(&left_tail, &right_tail, is_anonymous_row)?;
                subst = subst.compose(&delta);
            }
            Ok(subst)
        }
        (InferType::SizedArray(t1, n1), InferType::SizedArray(t2, n2)) => {
            if n1 != n2 {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            unify_with_rows(t1, t2, is_anonymous_row)
        }
        (InferType::Reference(left), InferType::MutReference(right))
        | (InferType::MutReference(left), InferType::Reference(right))
            if contains_dyn_erasure(left) || contains_dyn_erasure(right) =>
        {
            Err(MetelError::internal(format!("cannot unify {a} with {b}")))
        }
        // A shared reference is never an exclusive one (metel-core#2326). `a` is what was found.
        (InferType::Reference(_), InferType::MutReference(_)) => {
            Err(MetelError::internal(format!("cannot unify {a} with {b}")))
        }
        // The referent of `&var` is written through it, so nothing in it may be weakened: a slot of type
        // `&T` reached this way could be filled with a shared reference where `&var T` is held.
        (InferType::MutReference(t1), InferType::MutReference(t2)) => {
            let mut subst = Substitution::new();
            unify_seq(&mut subst, t1, t2, is_anonymous_row)?;
            if !nested_fun_axes_match(&subst.apply(t1), &subst.apply(t2)) {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            Ok(subst)
        }
        // [T; N] coerces to T[] (one-directional). `unify` callers use the
        // actual type on the left and the expected type on the right.
        (InferType::Array(t1) | InferType::SizedArray(t1, _), InferType::Array(t2))
        | (InferType::Array(t1), InferType::SizedArray(t2, _))
        | (InferType::Reference(t1) | InferType::MutReference(t1), InferType::Reference(t2)) => {
            let mut subst = Substitution::new();
            unify_seq(&mut subst, t1, t2, is_anonymous_row)?;
            if !element_qualifiers_match(&subst.apply(t1), &subst.apply(t2)) {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            Ok(subst)
        }
        (InferType::Named(n1, args1, id1), InferType::Named(n2, args2, id2)) => {
            if !nominal_heads_match(n1, id1, n2, id2) || args1.len() != args2.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                unify_seq(&mut subst, a1, a2, is_anonymous_row)?;
                if !reference_kinds_match(&subst.apply(a1), &subst.apply(a2)) {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
            }
            Ok(subst)
        }
        // RFC-0137 (metel-core#857): a residual unifies only with another residual of
        // the *same brand* and the *same field set* -- deliberately not with a bare
        // Record of matching shape (that's the whole point of branding it), and not
        // with the brand's own whole Named type either (a genuine Residual, by
        // construction, is never full-width -- see `Type::Residual`'s own doc comment).
        (
            InferType::Residual {
                brand: brand1,
                args: args1,
                fields: fields1,
            },
            InferType::Residual {
                brand: brand2,
                args: args2,
                fields: fields2,
            },
        ) => {
            if brand1 == brand2 && fields1.len() != fields2.len() {
                // RFC-0137 slice 2: two residuals of the same brand with different
                // rows — one side moved a field the other still holds.
                return Err(MetelError::internal(format!(
                    "a partially-moved `{brand1}` here has row `{{ {} }}` but `{{ {} }}` is required",
                    fields1
                        .iter()
                        .map(|(n, _)| n.as_str())
                        .collect::<Vec<_>>()
                        .join(", "),
                    fields2
                        .iter()
                        .map(|(n, _)| n.as_str())
                        .collect::<Vec<_>>()
                        .join(", "),
                )));
            }
            if brand1 != brand2 || fields1.len() != fields2.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            // RFC-0253: the type arguments are compared positionally and invariantly.
            if args1.len() != args2.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            for (arg1, arg2) in args1.iter().zip(args2) {
                unify_seq(&mut subst, arg1, arg2, is_anonymous_row)?;
                if !reference_kinds_match(&subst.apply(arg1), &subst.apply(arg2)) {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
            }
            for ((name1, ty1), (name2, ty2)) in fields1.iter().zip(fields2.iter()) {
                if name1 != name2 {
                    return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
                }
                unify_seq(&mut subst, ty1, ty2, is_anonymous_row)?;
            }
            Ok(subst)
        }
        // RFC-0008 (metel-core#865): `dyn Aspect` unifies only with another `dyn`
        // of the *same* principal aspect and the *same* type arguments --
        // deliberately never with a `Named` concrete implementor (that asymmetry
        // is the entire point of an existential type: the concrete type behind
        // the fat pointer is erased, so nothing downstream may recover it by
        // unifying against it directly).
        (
            InferType::Dyn {
                aspect: aspect1,
                aspect_id: id1,
                type_args: args1,
            },
            InferType::Dyn {
                aspect: aspect2,
                aspect_id: id2,
                type_args: args2,
            },
        ) => {
            if !dyn_heads_match(aspect1, *id1, aspect2, *id2) || args1.len() != args2.len() {
                return Err(MetelError::internal(format!("cannot unify {a} with {b}")));
            }
            let mut subst = Substitution::new();
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                unify_seq(&mut subst, a1, a2, is_anonymous_row)?;
            }
            Ok(subst)
        }
        // RFC-0137 slice 2 (metel-core#858): a narrowed residual meeting the whole
        // brand it came from, or a wider residual of it, is a partially-moved
        // value used where more of it is required. Name that specifically rather
        // than as a bare structural mismatch.
        (
            InferType::Residual {
                brand: rb, fields, ..
            },
            InferType::Named(nb, ..),
        )
        | (
            InferType::Named(nb, ..),
            InferType::Residual {
                brand: rb, fields, ..
            },
        ) if rb == nb => {
            let row = fields
                .iter()
                .map(|(name, _)| name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            Err(MetelError::internal(format!(
                "a partially-moved `{rb}` (now `{rb}.{{ {row} }}`) cannot be used where the whole `{rb}` is required"
            )))
        }
        _ => Err(MetelError::internal(format!("cannot unify {a} with {b}"))),
    }
}

fn nominal_heads_match(
    left: &str,
    left_id: &crate::data::types::NominalId,
    right: &str,
    right_id: &crate::data::types::NominalId,
) -> bool {
    match (left_id.get(), right_id.get()) {
        (Some(left), Some(right)) => left == right,
        _ => left == right,
    }
}

// ── Phase 5: Constraints ──────────────────────────────────────────────────────

/// A deferred type equation: `lhs` and `rhs` must unify, recorded with the
/// source `span` so that failures produce actionable error messages.
#[derive(Debug, Clone)]
pub struct Constraint {
    pub lhs: InferType,
    pub rhs: InferType,
    pub span: Span,
    /// The binary operator this constraint came from, if any. Constraints are otherwise
    /// anonymous, so a failure could only ever report `cannot unify X with Y` — accurate
    /// but silent about *why* the two had to agree. Set for operand-agreement
    /// constraints so the failure can name the operator, which is the form
    /// `error-codes.md` documents for T0005.
    pub operator: Option<&'static str>,
    /// `lhs` is the value found and `rhs` the type the position requires (a call argument against
    /// its parameter, an initializer against its annotation). Constraints are otherwise
    /// symmetric, so a diagnostic that depends on the direction of the mismatch can only be
    /// worded for it when the site says so (metel-core#1458).
    pub found_then_expected: bool,
}

impl Constraint {
    #[must_use]
    pub fn new(lhs: InferType, rhs: InferType, span: Span) -> Self {
        Self {
            lhs,
            rhs,
            span,
            operator: None,
            found_then_expected: false,
        }
    }

    /// A constraint between the type of a value (`found`) and the type its position requires
    /// (`expected`), so a failure can say which way the mismatch runs.
    #[must_use]
    pub fn expecting(found: InferType, expected: InferType, span: Span) -> Self {
        Self {
            found_then_expected: true,
            ..Self::new(found, expected, span)
        }
    }

    /// A constraint that exists because a binary operator requires its operands to agree.
    #[must_use]
    pub fn for_operator(lhs: InferType, rhs: InferType, span: Span, op: &'static str) -> Self {
        Self {
            lhs,
            rhs,
            span,
            operator: Some(op),
            found_then_expected: false,
        }
    }
}

/// A deferred `Rest = R minus removed` derivation (RFC-0121 §2): once `r`
/// resolves to a closed record, `rest` must equal it without the `removed` labels.
#[derive(Debug, Clone)]
struct PendingRowRemainder {
    r: TypeVar,
    removed: Vec<String>,
    rest: TypeVar,
    /// Where the instantiation happened, for the mismatch diagnostic; stamped by
    /// the call site via `InferContext::stamp_row_remainders`.
    span: Option<Span>,
}

/// A symbolic row-decomposition fact retained while both sides are still
/// abstract.  Unlike [`PendingRowRemainder`], this is the declaration-facing
/// form: it deliberately carries neither call-site span nor construction
/// machinery, so an enclosing generic declaration can retain and re-export
/// the relationship it learned from a generic call.
#[derive(Debug, Clone)]
pub(crate) struct RowRemainderFact {
    pub source: TypeVar,
    pub removed: Vec<String>,
    pub remainder: TypeVar,
}

fn is_integer_type(t: &Type) -> bool {
    matches!(
        t,
        Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::U8 | Type::U16 | Type::U32 | Type::U64
    )
}

fn is_float_type(t: &Type) -> bool {
    matches!(t, Type::F32 | Type::F64)
}

/// Solve a list of constraints by unifying each `lhs`/`rhs` pair in order.
///
/// The running substitution is applied to both sides before each unification
/// so that earlier bindings propagate into later constraints. Errors are
/// reported with the source span of the offending constraint.
///
/// Integer/float literal `TypeVars` are validated: if one resolves to a concrete
/// non-numeric type, T0001 is raised at the constraint site.
///
/// # Errors
/// Returns an error if any constraint fails to unify, or if an integer/float
/// literal type variable resolves to a non-numeric concrete type (T0001).
#[allow(dead_code)]
// kept as a standalone solver helper for tests and profiling comparisons
// Not generalized over `S: BuildHasher` -- this is single-binary interpreter
// code with one hasher throughout, never swapped; the generic bound would add
// noise with no real caller benefit.
#[allow(clippy::implicit_hasher)]
pub fn solve_constraints(
    constraints: Vec<Constraint>,
    integer_literal_vars: &HashSet<TypeVar>,
    float_literal_vars: &HashSet<TypeVar>,
) -> Result<Substitution, MetelError> {
    let mut subst = Substitution::new();
    let no_declared_names = HashMap::new();
    for c in constraints {
        apply_constraint(
            &mut subst,
            &c,
            integer_literal_vars,
            float_literal_vars,
            &no_declared_names,
        )?;
    }
    Ok(subst)
}

/// Format a failed operand-agreement constraint. When the constraint knows which operator
/// required the two sides to agree, report it the way `error-codes.md` documents for
/// T0005 — naming the operator — rather than the bare `cannot unify`, which says the two
/// types disagree but never says why they had to match in the first place.
fn operand_mismatch_error(
    constraint: &Constraint,
    lhs: &InferType,
    rhs: &InferType,
    known_names: &HashMap<TypeVar, String>,
) -> MetelError {
    // RFC-0137 slice 2 (metel-core#858): one side is a narrowed residual of the
    // brand the other side names in full (or wider) — a partially-moved value
    // used where more of it is required. Name that, not a bare shape mismatch.
    if let Some(msg) = partial_move_mismatch_message(lhs, rhs, constraint.found_then_expected) {
        return MetelError::type_error(
            crate::data::error::TypeErrorCode::T0001,
            msg,
            &constraint.span,
        );
    }
    let mut rendered = render_types(&[lhs, rhs], known_names);
    let rhs = rendered.pop().unwrap_or_else(|| rhs.to_string());
    let lhs = rendered.pop().unwrap_or_else(|| lhs.to_string());
    match constraint.operator {
        Some(op) => MetelError::type_error(
            crate::data::error::TypeErrorCode::T0005,
            format!("operator `{op}` cannot be applied to `{lhs}` and `{rhs}`"),
            &constraint.span,
        ),
        None => MetelError::type_error(
            crate::data::error::TypeErrorCode::T0001,
            format!("cannot unify {lhs} with {rhs}"),
            &constraint.span,
        ),
    }
}

/// RFC-0185: `found` is a reference whose referent (through every layer) would satisfy
/// `expected`, and `expected` is not itself a reference — the program wanted the value
/// read out of the reference, which is spelled `*r`.
fn reads_through_reference(found: &InferType, expected: &InferType) -> bool {
    if matches!(
        expected,
        InferType::Reference(_) | InferType::MutReference(_)
    ) {
        return false;
    }
    let mut peeled = found;
    let mut any = false;
    while let InferType::Reference(inner) | InferType::MutReference(inner) = peeled {
        peeled = inner;
        any = true;
    }
    any && unify(peeled, expected).is_ok()
}

/// A diagnostic for a residual meeting a wider row / whole brand of itself. `found_then_expected`
/// says that `a` is the value and `b` the type its position requires (metel-core#1458); without
/// it the direction is unknown and the message is worded to be true either way.
fn partial_move_mismatch_message(
    a: &InferType,
    b: &InferType,
    found_then_expected: bool,
) -> Option<String> {
    let row = |fields: &[(String, InferType)]| {
        fields
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    match (a, b) {
        (
            InferType::Residual {
                brand: rb, fields, ..
            },
            InferType::Named(nb, ..),
        )
        | (
            InferType::Named(nb, ..),
            InferType::Residual {
                brand: rb, fields, ..
            },
        ) if rb == nb => {
            let residual_is_found = matches!(a, InferType::Residual { .. });
            let (shape, names) = (format!("{rb}.{{ {} }}", row(fields)), row(fields));
            Some(match (found_then_expected, residual_is_found) {
                // a partially-moved value used where the whole is required
                (true, true) => format!(
                    "a partially-moved `{rb}` (now `{shape}`) cannot be used where the whole `{rb}` is required"
                ),
                // a whole value where a narrowed type is required: nothing was moved
                (true, false) => format!(
                    "`{rb}` is a whole value, but this position requires the narrowed `{shape}`; \
                     narrowing happens through an explicit move or projection (`value.{{ {names} }}`), \
                     not at a call or binding"
                ),
                // direction unknown
                (false, _) => format!(
                    "`{rb}` and `{shape}` do not match: a partially-moved `{rb}` cannot be used where \
                     the whole `{rb}` is required, and a whole `{rb}` is not narrowed to `{shape}` \
                     implicitly (use an explicit move or projection, `value.{{ {names} }}`)"
                ),
            })
        }
        (
            InferType::Residual {
                brand: b1,
                fields: f1,
                ..
            },
            InferType::Residual {
                brand: b2,
                fields: f2,
                ..
            },
        ) if b1 == b2 && f1.len() != f2.len() => Some(format!(
            "a partially-moved `{b1}` here has row `{{ {} }}` but `{{ {} }}` is required",
            row(f1),
            row(f2)
        )),
        // metel-core#1445; RFC-0243 (metel-core#2138): a residual and an anonymous record with the
        // same fields never unify. The rest of a struct pattern (`..rest`) keeps the brand, and only
        // an owned spread converts. Say so instead of a bare structural mismatch.
        (InferType::Residual { brand, fields, .. }, InferType::Record(record))
        | (InferType::Record(record), InferType::Residual { brand, fields, .. })
            if fields.len() == record.len()
                && fields
                    .iter()
                    .all(|(name, _)| record.iter().any(|(other, _)| other == name)) =>
        {
            let shape = if fields.is_empty() {
                format!("{brand}.{{}}")
            } else {
                format!("{brand}.{{ {} }}", row(fields))
            };
            Some(format!(
                "`{shape}` is not an anonymous record: a residual keeps its brand, as the rest of a \
                 struct pattern (`..rest`) does; convert it with an owned spread, `.{{ ..value }}`"
            ))
        }
        // No record-specific message: a narrowed anonymous record is just a
        // `Record` with fewer fields, structurally identical to any other
        // narrower record, so there is no unambiguous "was partially moved"
        // signal here the way `Type::Residual` gives one for a struct. The
        // generic "cannot unify `{ x }` with `{ x, y }`" stands (still a T0001).
        _ => None,
    }
}

/// A type as a user should read it in a diagnostic (metel-core#1483): an unresolved integer or
/// float literal prints as `integer` / `float`, an open row tail as `..`, and any other unresolved
/// variable as `_`, never as an internal `?1` / `?t21`.
fn render_for_user(
    ty: &InferType,
    integer_vars: &HashSet<TypeVar>,
    float_vars: &HashSet<TypeVar>,
    known: &HashMap<TypeVar, String>,
) -> String {
    let go = |t: &InferType| render_for_user(t, integer_vars, float_vars, known);
    let fields = |fs: &[(String, InferType)]| {
        fs.iter()
            .map(|(n, t)| format!(".{n}: {}", go(t)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match ty {
        InferType::Var(v) => known.get(v).cloned().unwrap_or_else(|| {
            if integer_vars.contains(v) {
                "integer".to_string()
            } else if float_vars.contains(v) {
                "float".to_string()
            } else {
                "_".to_string()
            }
        }),
        InferType::Record(fs) if fs.is_empty() => "()".to_string(),
        InferType::Record(fs) if is_dense_tuple_row(fs) => format!(
            "({}{})",
            fs.iter().map(|(_, t)| go(t)).collect::<Vec<_>>().join(", "),
            if fs.len() == 1 { "," } else { "" }
        ),
        InferType::Record(fs) => format!(".{{ {} }}", fields(fs)),
        InferType::RowExtend { fields: fs, tail } => match tail.as_ref() {
            InferType::Var(_) if fs.is_empty() => ".{ .. }".to_string(),
            InferType::Var(_) => format!(".{{ {}, .. }}", fields(fs)),
            other => format!(".{{ {}, ..{} }}", fields(fs), go(other)),
        },
        InferType::Array(t) => format!("[{}]", go(t)),
        InferType::SizedArray(t, n) => format!("[{}; {n}]", go(t)),
        InferType::Reference(t) => format!("&{}", go(t)),
        InferType::MutReference(t) => format!("&var {}", go(t)),
        InferType::Named(name, args, ..) if !args.is_empty() => {
            format!(
                "{name}<{}>",
                args.iter().map(go).collect::<Vec<_>>().join(", ")
            )
        }
        _ => ty.to_string(),
    }
}

/// The labelled fields of a record-shaped type and whether more fields may follow.
fn record_shape(ty: &InferType) -> Option<(&[(String, InferType)], bool)> {
    match ty {
        InferType::Record(fields) => Some((fields.as_slice(), false)),
        InferType::RowExtend { fields, .. } => Some((fields.as_slice(), true)),
        _ => None,
    }
}

/// A record's labelled fields, the quoted names in `labels`, and whether `label` is among them.
type Fields = [(String, InferType)];

fn has_label(fields: &Fields, label: &str) -> bool {
    fields.iter().any(|(n, _)| n == label)
}

fn quote_labels(labels: &[&str]) -> String {
    labels
        .iter()
        .map(|l| format!("`{l}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The labels of `from` that `other` lacks.
fn labels_not_in<'a>(from: &'a Fields, other: &Fields) -> Vec<&'a str> {
    from.iter()
        .map(|(n, _)| n.as_str())
        .filter(|n| !has_label(other, n))
        .collect()
}

/// A record diff for a failed unification of two record-shaped types (metel-core#1483): which
/// field is missing, which is not part of a closed target, or which has the wrong type, in the
/// wording of the row-bound messages (`T0012`), instead of the raw types. `None` when the two are
/// not both records, or differ in a way this does not name (a nested mismatch), so the generic
/// message stands. With the direction unknown (`found_then_expected` false) the message names the
/// difference between the two without saying which one was expected.
fn record_diff_message(
    lhs: &InferType,
    rhs: &InferType,
    found_then_expected: bool,
    integer_vars: &HashSet<TypeVar>,
    float_vars: &HashSet<TypeVar>,
    known: &HashMap<TypeVar, String>,
) -> Option<String> {
    let ((l_fields, l_open), (r_fields, r_open)) = (record_shape(lhs)?, record_shape(rhs)?);
    // The empty closed row is the unit type (RFC-0231): a mismatch with it is a mismatch with `()`, which the
    // generic message states (and the omitted-return advice recognises), not a record diff.
    if (l_fields.is_empty() && !l_open) || (r_fields.is_empty() && !r_open) {
        return None;
    }
    let show = |t: &InferType| render_for_user(t, integer_vars, float_vars, known);
    // Fields both sides have, whose types cannot be made equal: (label, lhs type, rhs type).
    let mismatched: Vec<(&str, &InferType, &InferType)> = l_fields
        .iter()
        .filter_map(|(n, lt)| {
            r_fields
                .iter()
                .find(|(m, _)| m == n)
                .filter(|(_, rt)| unify(lt, rt).is_err())
                .map(|(_, rt)| (n.as_str(), lt, rt))
        })
        .collect();
    let mut parts: Vec<String> = Vec::new();
    if found_then_expected {
        // lhs is the value, rhs the type its position requires.
        let missing = labels_not_in(r_fields, l_fields);
        let extra = labels_not_in(l_fields, r_fields);
        if !missing.is_empty() && !l_open {
            let noun = if missing.len() == 1 {
                "field"
            } else {
                "fields"
            };
            parts.push(format!(
                "the record is missing {noun} {}",
                quote_labels(&missing)
            ));
        }
        if !extra.is_empty() && !r_open {
            let (noun, verb) = if extra.len() == 1 {
                ("field", "is")
            } else {
                ("fields", "are")
            };
            parts.push(format!(
                "{noun} {} {verb} not part of `{}`",
                quote_labels(&extra),
                show(rhs)
            ));
        }
        for (name, found, expected) in &mismatched {
            parts.push(format!(
                "field `{name}`: expected `{}`, found `{}`",
                show(expected),
                show(found)
            ));
        }
        if parts.is_empty() {
            return None;
        }
        // A wrong field type names the field and both types, and an extra field names the target;
        // the whole records follow only when a label is missing.
        if missing.is_empty() || l_open {
            return Some(parts.join("; "));
        }
        return Some(format!(
            "{} (expected `{}`, found `{}`)",
            parts.join("; "),
            show(rhs),
            show(lhs)
        ));
    }
    let (only_l, only_r) = (
        labels_not_in(l_fields, r_fields),
        labels_not_in(r_fields, l_fields),
    );
    if !only_l.is_empty() && !r_open {
        parts.push(format!("only the first has {}", quote_labels(&only_l)));
    }
    if !only_r.is_empty() && !l_open {
        parts.push(format!("only the second has {}", quote_labels(&only_r)));
    }
    for (name, first, second) in &mismatched {
        parts.push(format!(
            "field `{name}` is `{}` in the first and `{}` in the second",
            show(first),
            show(second)
        ));
    }
    if parts.is_empty() {
        return None;
    }
    Some(format!(
        "the records `{}` and `{}` differ: {}",
        show(lhs),
        show(rhs),
        parts.join("; ")
    ))
}

/// As `operand_mismatch_error`, for a numeric literal bound to an incompatible type.
fn literal_mismatch_error(
    operator: Option<&'static str>,
    kind: &str,
    other: &InferType,
    span: &Span,
    known_names: &HashMap<TypeVar, String>,
) -> MetelError {
    let other = render_types(&[other], known_names)
        .pop()
        .unwrap_or_else(|| other.to_string());
    match operator {
        Some(op) => MetelError::type_error(
            crate::data::error::TypeErrorCode::T0005,
            format!("operator `{op}` cannot be applied to {kind} and `{other}`"),
            span,
        ),
        None => MetelError::type_error(
            crate::data::error::TypeErrorCode::T0001,
            format!("cannot unify {kind} with `{other}`"),
            span,
        ),
    }
}

fn apply_constraint(
    subst: &mut Substitution,
    constraint: &Constraint,
    integer_literal_vars: &HashSet<TypeVar>,
    float_literal_vars: &HashSet<TypeVar>,
    known_names: &HashMap<TypeVar, String>,
) -> Result<(), MetelError> {
    let lhs = subst.apply(&constraint.lhs);
    let rhs = subst.apply(&constraint.rhs);
    let solved = unify(&lhs, &rhs)
        .map_err(|_| operand_mismatch_error(constraint, &lhs, &rhs, known_names))?;
    subst.compose_in_place(&solved);
    validate_literal_bindings(
        constraint.operator,
        subst,
        integer_literal_vars,
        float_literal_vars,
        &constraint.span,
        known_names,
    )
}

pub(super) fn contains_dyn_erasure(ty: &InferType) -> bool {
    match ty {
        InferType::Dyn { .. } => true,
        InferType::RowView(inner)
        | InferType::Reference(inner)
        | InferType::MutReference(inner)
        | InferType::Array(inner)
        | InferType::SizedArray(inner, _) => contains_dyn_erasure(inner),
        InferType::Named(_, items, _) => items.iter().any(contains_dyn_erasure),
        InferType::Record(fields) => fields.iter().any(|(_, ty)| contains_dyn_erasure(ty)),
        InferType::Residual { args, fields, .. } => {
            args.iter().any(contains_dyn_erasure)
                || fields.iter().any(|(_, ty)| contains_dyn_erasure(ty))
        }
        InferType::RowExtend { fields, tail } => {
            fields.iter().any(|(_, ty)| contains_dyn_erasure(ty)) || contains_dyn_erasure(tail)
        }
        InferType::Fun(params, ret, ..) => {
            params.iter().any(contains_dyn_erasure) || contains_dyn_erasure(ret)
        }
        InferType::Var(_) | InferType::Concrete(_) | InferType::Never => false,
    }
}

/// Erasure changes the type at a value boundary, including through one borrow.
pub(super) fn unify_dyn_boundary(
    found: &InferType,
    expected: &InferType,
) -> Option<Result<Substitution, MetelError>> {
    let source = match (found, expected) {
        (InferType::MutReference(source), InferType::Reference(target))
            if matches!(source.as_ref(), InferType::Dyn { .. })
                && matches!(target.as_ref(), InferType::Dyn { .. }) =>
        {
            return Some(unify(source, target));
        }
        (
            InferType::Reference(source) | InferType::MutReference(source),
            InferType::Reference(target),
        )
        | (InferType::MutReference(source), InferType::MutReference(target))
            if matches!(target.as_ref(), InferType::Dyn { .. }) =>
        {
            source.as_ref()
        }
        (source, InferType::Dyn { .. }) => source,
        _ => return None,
    };
    // RFC-0232 rule 3: a function type meets a callable object by unification, which binds the object's row.
    let target = match expected {
        InferType::Reference(target) | InferType::MutReference(target) => target.as_ref(),
        target => target,
    };
    if matches!(source, InferType::Fun(..)) && callable::is_callable_object(target) {
        return None;
    }
    (!matches!(
        source,
        InferType::Dyn { .. } | InferType::Var(_) | InferType::Never
    ))
    .then(|| Ok(Substitution::new()))
}

/// Registry-aware counterpart of `apply_constraint`, used by `InferContext::solve`.
/// RFC-0078 §3.3: when a constraint's two sides are substituted to (by now, usually
/// fully concrete) types that don't unify directly, retry via inhabited-singleton
/// coercion before giving up — either side might name a singleton-coercible enum
/// reducible to the other side's type. This mirrors `construction.rs`'s
/// `maybe_singleton_coerce`, just at the constraint-solving level rather than at a
/// specific AST construction site, since a call's return type is often still an
/// unresolved type variable at the point its enclosing `let`/`return`/etc. records
/// its own constraint — only by the time `solve` substitutes and unifies is it
/// actually known to be a concrete, possibly singleton-coercible, enum type.
// arch-implements: ["arch.type-construction.requirement-3"]
// clippy-allow: one solver step over every constraint-side shape; splitting it scatters the retry order across helpers
#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
fn apply_constraint_with_coercion(
    subst: &mut Substitution,
    constraint: &Constraint,
    integer_literal_vars: &HashSet<TypeVar>,
    float_literal_vars: &HashSet<TypeVar>,
    opaque_return_vars: &HashSet<TypeVar>,
    registry: &TypeDefinitionRegistry,
    module: &[String],
    known_names: &HashMap<TypeVar, String>,
    anonymous_row_vars: &HashSet<TypeVar>,
) -> Result<(), MetelError> {
    let lhs = registry.resolve_row_views(module, &subst.apply(&constraint.lhs));
    let rhs = registry.resolve_row_views(module, &subst.apply(&constraint.rhs));
    let rhs = if constraint.found_then_expected {
        accept_shared_parameters(&lhs, &rhs)
    } else {
        rhs
    };
    let is_anonymous_row = |var| is_anonymous_row_var(anonymous_row_vars, subst, var);
    let erasure = if constraint.found_then_expected {
        registry
            .dyn_arguments_from_impl(module, &lhs, &rhs)
            .or_else(|| unify_dyn_boundary(&lhs, &rhs))
            .or_else(|| registry.callable_object_boundary(module, &lhs, &rhs))
    } else {
        None
    };
    let attempt = erasure.unwrap_or_else(|| {
        if constraint.found_then_expected {
            let found = share_where_expected(&rhs, &lhs, registry, module);
            unify_with_rows(&found, &rhs, &is_anonymous_row)
        } else {
            unify_with_rows(&lhs, &rhs, &is_anonymous_row)
        }
    });
    let solved = if let Ok(s) = attempt {
        s
    } else {
        let lhs_field = singleton_coerce_field_ty(registry, &lhs);
        let rhs_field = singleton_coerce_field_ty(registry, &rhs);
        let mk_err = || {
            if let Some(msg) =
                partial_move_mismatch_message(&lhs, &rhs, constraint.found_then_expected)
            {
                return MetelError::type_error(
                    crate::data::error::TypeErrorCode::T0001,
                    msg,
                    &constraint.span,
                );
            }
            if let Some(msg) = record_diff_message(
                &lhs,
                &rhs,
                constraint.found_then_expected,
                integer_literal_vars,
                float_literal_vars,
                known_names,
            ) {
                return MetelError::type_error(
                    crate::data::error::TypeErrorCode::T0001,
                    msg,
                    &constraint.span,
                );
            }
            let mut rendered = render_types(&[&lhs, &rhs], known_names);
            let rendered_rhs = rendered.pop().unwrap_or_else(|| rhs.to_string());
            let rendered_lhs = rendered.pop().unwrap_or_else(|| lhs.to_string());
            if constraint.found_then_expected && reads_through_reference(&lhs, &rhs) {
                return MetelError::type_error(
                    crate::data::error::TypeErrorCode::T0001,
                    format!(
                        "expected {rendered_rhs}, found {rendered_lhs}\n\
                         \x20      help: read the value out with `*r` (copies a Copy referent)"
                    ),
                    &constraint.span,
                );
            }
            MetelError::type_error(
                crate::data::error::TypeErrorCode::T0001,
                format!("cannot unify {rendered_lhs} with {rendered_rhs}"),
                &constraint.span,
            )
        };
        if let (Some(lf), Some(rf)) = (&lhs_field, &rhs_field) {
            let s = unify(lf, rf).map_err(|_| mk_err())?;
            // `compose_in_place`'s merge keeps the *first* binding for any var
            // (first-write-wins), so a var already bound earlier to the raw
            // enum type (e.g. from the call's own return-type instantiation)
            // would never observe this coercion through composition alone.
            // Rebind directly: every later use of that var (including through
            // an environment binding that's itself just this var, unresolved
            // until use) then sees the coerced type instead of the raw enum.
            if let InferType::Var(v) = &constraint.lhs {
                subst.bind(*v, lf.clone());
            }
            if let InferType::Var(v) = &constraint.rhs {
                subst.bind(*v, rf.clone());
            }
            s
        } else if let Some(field_ty) = &lhs_field {
            let s = unify(field_ty, &rhs).map_err(|_| mk_err())?;
            if let InferType::Var(v) = &constraint.lhs {
                subst.bind(*v, field_ty.clone());
            }
            s
        } else if let Some(field_ty) = &rhs_field {
            let s = unify(&lhs, field_ty).map_err(|_| mk_err())?;
            if let InferType::Var(v) = &constraint.rhs {
                subst.bind(*v, field_ty.clone());
            }
            s
        } else {
            return Err(mk_err());
        }
    };
    subst.compose_in_place(&solved);
    validate_literal_bindings(
        constraint.operator,
        subst,
        integer_literal_vars,
        float_literal_vars,
        &constraint.span,
        known_names,
    )?;
    // RFC-0037: an opaque-return marker var may unify with another type
    // variable (the ordinary case for threading it through further generic
    // bounds, e.g. passing it to a function with its own `impl Aspect`
    // parameter) but never resolve to a genuinely concrete type — that would
    // let the caller "name" the concrete type the return value erases.
    // Checked right after THIS constraint's own composition, not once at the
    // very end of a whole solve(): by the time solving finishes, a legitimate
    // var-to-var chain (opaque marker -> some other function's own generic
    // parameter) is typically still just a `Var` at this point (that other
    // function's own body is solved separately, in its own `solve()` call),
    // so checking here can't confuse "resolved via legitimate indirection"
    // with "the concrete type was actually named" the way a single check
    // after full program-wide solving would.
    for &var in opaque_return_vars {
        let resolved = subst.apply(&InferType::Var(var));
        if !matches!(resolved, InferType::Var(_) | InferType::Never) {
            let resolved = render_types(&[&resolved], known_names)
                .pop()
                .unwrap_or_else(|| resolved.to_string());
            return Err(MetelError::type_error(
                crate::data::error::TypeErrorCode::T0018,
                format!(
                    "cannot name the concrete type of an opaque `extends Aspect` return value; use `extends Aspect` or a generic bound instead (resolved to `{resolved}`)"
                ),
                &constraint.span,
            ));
        }
    }
    Ok(())
}

fn is_anonymous_row_var(vars: &HashSet<TypeVar>, subst: &Substitution, var: TypeVar) -> bool {
    vars.contains(&var)
        || vars
            .iter()
            .any(|&row| subst.apply(&InferType::Var(row)) == InferType::Var(var))
}

/// RFC-0078 §3.2-§3.3: if `actual` names an enum with more than one variant,
/// exactly one of which is inhabited (all others have some field substituted to
/// `!`) with exactly one field, return that field's (substituted) type.
pub(crate) fn singleton_coerce_field_ty(
    registry: &TypeDefinitionRegistry,
    actual: &InferType,
) -> Option<InferType> {
    let (name, args): (&str, Vec<InferType>) = match actual {
        InferType::Concrete(Type::Named(n, targs, ..)) => (
            n.as_str(),
            targs.iter().cloned().map(InferType::Concrete).collect(),
        ),
        InferType::Named(n, targs, ..) => (n.as_str(), targs.clone()),
        _ => return None,
    };
    let enum_info = registry.enum_info_by_decl_name(name)?;
    if enum_info.variants.len() <= 1 {
        return None;
    }
    let mut remap = Substitution::new();
    for (&tp, arg_ty) in enum_info.type_params.iter().zip(args.iter()) {
        remap.bind(tp, arg_ty.clone());
    }
    let mut inhabited: Option<InferType> = None;
    for v in &enum_info.variants {
        let uninhabited = v
            .fields
            .iter()
            .any(|f| matches!(remap.apply(&f.ty), InferType::Never));
        if uninhabited {
            continue;
        }
        if v.fields.len() != 1 || inhabited.is_some() {
            return None;
        }
        inhabited = Some(remap.apply(&v.fields[0].ty));
    }
    inhabited
}

fn validate_literal_bindings(
    operator: Option<&'static str>,
    subst: &Substitution,
    integer_literal_vars: &HashSet<TypeVar>,
    float_literal_vars: &HashSet<TypeVar>,
    span: &Span,
    known_names: &HashMap<TypeVar, String>,
) -> Result<(), MetelError> {
    // An integer literal and a float literal that were unified with each other (`let k := 10; k + 1.5`)
    // share one free variable and neither is a concrete mismatch yet; they can never both default.
    let mut integer_classes: HashSet<TypeVar> = HashSet::new();
    for &var in integer_literal_vars {
        if let InferType::Var(representative) = subst.apply(&InferType::Var(var)) {
            integer_classes.insert(representative);
        }
    }
    for &var in float_literal_vars {
        if let InferType::Var(representative) = subst.apply(&InferType::Var(var))
            && integer_classes.contains(&representative)
        {
            return Err(MetelError::type_error(
                crate::data::error::TypeErrorCode::T0001,
                match operator {
                    Some(op) => format!(
                        "cannot apply `{op}` to an integer literal and a float literal: cannot unify an integer literal with a float literal"
                    ),
                    None => "cannot unify an integer literal with a float literal".to_string(),
                },
                span,
            ));
        }
    }
    for &var in integer_literal_vars {
        match subst.apply(&InferType::Var(var)) {
            InferType::Concrete(t) if is_integer_type(&t) => {}
            // RFC-0008 §6's own flagship example: `let x: dyn Display = 42;`.
            // A literal var never unifies down to a *concrete* numeric type
            // through `Dyn` (the `Dyn` unify arm only matches another `Dyn`),
            // so without this the literal stays an unconstrained `Var` and
            // resolves to `Dyn` here directly. Accept it, same as `Var`/`Never`:
            // `construct_literal_type` (Pass 2) already falls through to its
            // ordinary untargeted default (`i64`/`f64`) for any non-numeric
            // `expected_ty`, `Dyn` included, and `maybe_dyn_coerce` then checks
            // that defaulted concrete type against the aspect for real, with a
            // precise T0012 if it doesn't satisfy it — this only defers that
            // check past Pass 1's literal-defaulting guard, it doesn't skip it.
            InferType::Var(_) | InferType::Never | InferType::Dyn { .. } => {}
            other => {
                return Err(literal_mismatch_error(
                    operator,
                    "an integer literal",
                    &other,
                    span,
                    known_names,
                ));
            }
        }
    }
    for &var in float_literal_vars {
        match subst.apply(&InferType::Var(var)) {
            InferType::Concrete(t) if is_float_type(&t) => {}
            // Same reasoning as the integer loop above.
            InferType::Var(_) | InferType::Never | InferType::Dyn { .. } => {}
            other => {
                return Err(literal_mismatch_error(
                    operator,
                    "a float literal",
                    &other,
                    span,
                    known_names,
                ));
            }
        }
    }
    Ok(())
}

// ── Phase 6: Type Schemes ─────────────────────────────────────────────────────

/// Collect all type variables that appear free in `ty`.
fn collect_free_vars(ty: &InferType, vars: &mut HashSet<TypeVar>) {
    match ty {
        InferType::Concrete(_) | InferType::Never => {}
        InferType::Var(v) => {
            vars.insert(*v);
        }
        InferType::Fun(params, ret, ..) => {
            for p in params {
                collect_free_vars(p, vars);
            }
            collect_free_vars(ret, vars);
        }
        InferType::Named(_, ts, ..) | InferType::Dyn { type_args: ts, .. } => {
            for t in ts {
                collect_free_vars(t, vars);
            }
        }
        InferType::Record(fields) => {
            for (_, ty) in fields {
                collect_free_vars(ty, vars);
            }
        }
        InferType::Residual { args, fields, .. } => {
            for ty in args.iter().chain(fields.iter().map(|(_, t)| t)) {
                collect_free_vars(ty, vars);
            }
        }
        InferType::RowExtend { fields, tail } => {
            for (_, field_ty) in fields {
                collect_free_vars(field_ty, vars);
            }
            collect_free_vars(tail, vars);
        }
        InferType::RowView(t)
        | InferType::Array(t)
        | InferType::SizedArray(t, _)
        | InferType::Reference(t)
        | InferType::MutReference(t) => collect_free_vars(t, vars),
    }
}

#[must_use]
pub fn free_vars(ty: &InferType) -> HashSet<TypeVar> {
    let mut vars = HashSet::new();
    collect_free_vars(ty, &mut vars);
    vars
}

/// A universally quantified type: `∀ quantified_vars. ty`.
///
/// Variables in `quantified_vars` are locally owned — each use site gets
/// fresh copies via `instantiate`, enabling let-polymorphism.
///
/// `param_names` optionally holds the source-level names of each quantified variable,
/// in the same sorted order as `quantified_vars`. Used during construction-at-call-time
/// to resolve type annotations like `T[]` inside generic function bodies.
#[derive(Debug, Clone)]
pub struct TypeScheme {
    pub quantified_vars: Vec<TypeVar>,
    /// Source-level names for quantified vars (same order). Empty for builtins.
    pub param_names: Vec<String>,
    /// The identity of each quantified var's declared generic parameter (same order). `None` for a
    /// variable no source parameter declares. Empty when the scheme was not built from a declaration
    /// the identity pass walked (a builtin, a derived scheme).
    pub param_ids: Vec<Option<crate::identity::TypeParamId>>,
    /// Positive bounds per quantified var (same order; empty Vec = unbounded).
    /// Bounds travel WITH the scheme so they survive prelude derivation and
    /// the export alpha-renaming, unlike the TypeVar-keyed `fun_bounds`
    /// registry (which only works within the defining module).
    pub bounds: Vec<Vec<GenericBound>>,
    /// Negative bounds per quantified var (same order as `quantified_vars`).
    pub neg_bounds: Vec<Vec<GenericBound>>,
    /// Record-kinded flags per quantified var (same order as `quantified_vars`).
    pub record_kinds: Vec<bool>,
    /// Per-quantified-var projection metadata (RFC-0082). Index-aligned with
    /// `quantified_vars`. `Some((position, aspect_name, assoc_name, placeholder_tv))` means the
    /// i-th quantified var has a projection `T::AssocName` through `aspect_name`.
    /// `placeholder_tv` is the original `TypeVar` of the projection placeholder (before renaming),
    /// used at instantiation time to find the fresh copy and bind it.
    /// `None` means no projection declared for this position. The `position` is
    /// the 0-based index into `quantified_vars` (redundant but explicit).
    pub assoc_projections: Vec<Option<(usize, String, String, TypeVar)>>,
    /// Definition-only projection origins. Several associated results can share
    /// a solved variable; retaining every origin prevents last-writer grants.
    pub body_projections: Vec<(usize, String, String, TypeVar)>,
    /// Per-quantified-var equality constraints (RFC-0082 §4).
    /// `assoc_eq_constraints[i]` lists `(left_proj, right_proj, type)` constraints
    /// where both sides resolve to the i-th quantified var's projection.
    pub assoc_eq_constraints: Vec<Vec<(String, String, InferType)>>,
    /// Per-quantified-var aspect type arguments a bound names (`X: Conv<i64>`), index-aligned with
    /// `quantified_vars`: `(aspect, arguments)` (metel-core#1984, #1988).
    pub aspect_arguments: Vec<Vec<(String, Vec<InferType>)>>,
    /// Per-quantified-var opaque-return metadata (RFC-0037). Index-aligned with
    /// `quantified_vars`. `Some((aspect_name, concrete_ty))` means the i-th
    /// quantified var is a return-position `impl Aspect` occurrence whose concrete
    /// type is fixed by the function's own body (not chosen per call, unlike an
    /// ordinary generic). The caller never sees `concrete_ty` directly — used only
    /// to (a) verify the aspect bound once at definition time, (b) let construction
    /// build a concrete `Type` for the call expression and the function's own
    /// eagerly-built body. `None` means no opaque return at this position.
    pub opaque_returns: Vec<Option<(String, Type)>>,
    /// RFC-0121 §4 (width subtyping): index-aligned flags marking the quantified
    /// vars that stand for a method's open-row-tailed *parameters*
    /// (`{ x, ..R }`), which are always taken by value -- see
    /// `check_width_subtyping`. Empty when no parameter is open-row-tailed.
    /// Deliberately not inferred from `record_kinds` + a `Row` bound: an
    /// explicitly declared `record T: { x, .. }` parameter shares that shape but
    /// can be taken by reference, where narrowing needs no `Copy` restriction.
    pub open_row_params: Vec<bool>,
    /// RFC-0121 §2 (row decomposition): index-aligned with `quantified_vars`.
    /// Each `(r_pos, removed)` marks the i-th quantified var as the `Rest` of a
    /// `where R = { removed.., ..Rest }` equation: once a call has resolved the
    /// `r_pos`-th var (`R`) to a closed record, `Rest` is that record minus the
    /// `removed` labels. Backfilled at instantiation, like `assoc_projections`.
    /// Multiple entries retain equality requirements when several parameters
    /// share one tail. Empty when the function has no decomposition equation.
    pub row_remainders: Vec<Vec<(usize, Vec<String>)>>,
    /// Parameters consumed by an owned conversion to their anonymous row.
    pub row_view_consumes: Vec<bool>,
    pub ty: InferType,
}

impl TypeScheme {
    #[must_use]
    pub fn with_row_view_consumes(mut self, vars: &HashSet<TypeVar>) -> Self {
        self.row_view_consumes = self
            .quantified_vars
            .iter()
            .map(|v| vars.contains(v))
            .collect();
        self
    }
    /// A monomorphic scheme — no quantified variables.
    #[must_use]
    pub fn mono(ty: InferType) -> Self {
        Self {
            quantified_vars: vec![],
            param_names: vec![],
            param_ids: vec![],
            bounds: vec![],
            neg_bounds: vec![],
            record_kinds: vec![],
            assoc_projections: vec![],
            body_projections: vec![],
            assoc_eq_constraints: vec![],
            aspect_arguments: vec![],
            opaque_returns: vec![],
            open_row_params: vec![],
            row_remainders: vec![],
            row_view_consumes: vec![],
            ty,
        }
    }

    /// Attach per-var aspect bounds, given a `TypeVar` → bounds map. Robust to
    /// quantifier ordering: each quantified var looks up its own entry.
    #[must_use]
    pub fn with_bounds(
        mut self,
        by_var: &std::collections::HashMap<TypeVar, Vec<GenericBound>>,
    ) -> Self {
        if by_var.values().all(std::vec::Vec::is_empty) {
            return self;
        }
        self.bounds = self
            .quantified_vars
            .iter()
            .map(|v| by_var.get(v).cloned().unwrap_or_default())
            .collect();
        self
    }

    /// Attach per-var negative aspect bounds, mirroring `with_bounds`.
    #[must_use]
    pub fn with_neg_bounds(
        mut self,
        by_var: &std::collections::HashMap<TypeVar, Vec<GenericBound>>,
    ) -> Self {
        if by_var.values().all(std::vec::Vec::is_empty) {
            return self;
        }
        self.neg_bounds = self
            .quantified_vars
            .iter()
            .map(|v| by_var.get(v).cloned().unwrap_or_default())
            .collect();
        self
    }

    /// Quantify `vars` too, in variable order with the others, so explicit type arguments still
    /// match the declared parameters by position. For a type parameter that carries evidence
    /// (RFC-0282 decision 1) but occurs in no parameter and not in the result; call before the
    /// `with_*` methods that build per-variable tables.
    #[must_use]
    pub fn with_evidence_vars(mut self, vars: &[TypeVar]) -> Self {
        for var in vars {
            if !self.quantified_vars.contains(var) {
                self.quantified_vars.push(*var);
            }
        }
        self.quantified_vars.sort();
        self
    }

    /// The positions of the quantified variables a call passes as type evidence: those the
    /// function type does not mention, kept in the scheme for the aspect bound they carry
    /// (RFC-0282 decision 1, metel-core#2482). A call names them only through explicit type
    /// arguments or the caller's own type parameters, and hands them to the rebuild of the body.
    #[must_use]
    pub fn evidence_positions(&self) -> Vec<usize> {
        let mentioned = free_vars(&self.ty);
        self.quantified_vars
            .iter()
            .enumerate()
            .filter(|(i, var)| {
                !mentioned.contains(var)
                    && self
                        .bounds
                        .get(*i)
                        .is_some_and(|bounds| bounds.iter().any(|b| b.aspect_name().is_some()))
            })
            .map(|(i, _)| i)
            .collect()
    }

    #[must_use]
    pub fn with_open_row_params(mut self, vars: &std::collections::HashSet<TypeVar>) -> Self {
        if vars.is_empty() {
            return self;
        }
        self.open_row_params = self
            .quantified_vars
            .iter()
            .map(|v| vars.contains(v))
            .collect();
        self
    }

    /// Record each `where R = { labels.., ..Rest }` equation on the scheme:
    /// `by_rest` maps the `Rest` var to its `R` var and the labels the equation
    /// removes. Intermediate sources in a derivation chain are quantified even
    /// when they do not appear directly in the function type.
    #[must_use]
    pub fn with_row_remainders(
        mut self,
        by_rest: &std::collections::HashMap<TypeVar, Vec<(TypeVar, Vec<String>)>>,
    ) -> Self {
        if by_rest.is_empty() {
            return self;
        }
        loop {
            let mut missing: Vec<_> = by_rest
                .iter()
                .flat_map(|(rest, sources)| sources.iter().map(move |(source, _)| (rest, source)))
                .filter(|(rest, source)| {
                    self.quantified_vars.contains(rest) || self.quantified_vars.contains(source)
                })
                .flat_map(|(rest, source)| [*rest, *source])
                .filter(|var| !self.quantified_vars.contains(var))
                .collect();
            missing.sort();
            missing.dedup();
            if missing.is_empty() {
                break;
            }
            self.quantified_vars.extend(missing);
        }
        self.row_remainders = self
            .quantified_vars
            .iter()
            .map(|rest| {
                by_rest
                    .get(rest)
                    .into_iter()
                    .flatten()
                    .filter_map(|(r, labels)| {
                        let r_pos = self.quantified_vars.iter().position(|v| v == r)?;
                        Some((r_pos, labels.clone()))
                    })
                    .collect()
            })
            .collect();
        self
    }

    #[must_use]
    pub fn with_record_kinds(mut self, by_var: &std::collections::HashMap<TypeVar, bool>) -> Self {
        if by_var.values().all(|flag| !*flag) {
            return self;
        }
        self.record_kinds = self
            .quantified_vars
            .iter()
            .map(|v| by_var.get(v).copied().unwrap_or(false))
            .collect();
        self
    }

    /// Attach per-quantified-var associated-type projection metadata (RFC-0082).
    /// Each entry in `proj_map` maps a quantified `TypeVar` to its projection info
    /// including the placeholder `TypeVar` for the projection.
    #[must_use]
    pub fn with_assoc_projections(
        mut self,
        proj_map: &std::collections::HashMap<TypeVar, (usize, String, String, TypeVar)>,
    ) -> Self {
        if proj_map.is_empty() {
            return self;
        }
        self.assoc_projections = self
            .quantified_vars
            .iter()
            .enumerate()
            .map(|(i, v)| {
                proj_map
                    .get(v)
                    .cloned()
                    .or_else(|| proj_map.values().find(|(pos, _, _, _)| *pos == i).cloned())
            })
            .collect();
        self
    }

    /// Attach per-var equality constraints (RFC-0082 §4), given a `TypeVar` →
    /// constraints map. Mirrors `with_bounds`/`with_neg_bounds`: robust to
    /// quantifier ordering, each quantified var looks up its own entry.
    #[must_use]
    pub fn with_assoc_eq_constraints(mut self, by_var: &AssocEqConstraints) -> Self {
        if by_var.values().all(std::vec::Vec::is_empty) {
            return self;
        }
        self.assoc_eq_constraints = self
            .quantified_vars
            .iter()
            .map(|v| by_var.get(v).cloned().unwrap_or_default())
            .collect();
        self
    }

    /// Attach the aspect type arguments each var's bounds name, given a `(TypeVar, aspect)` → arguments map.
    /// Positional like `with_assoc_eq_constraints`.
    #[must_use]
    pub fn with_aspect_arguments(mut self, by_var: &AspectTypeArguments) -> Self {
        if by_var.values().flatten().all(std::vec::Vec::is_empty) {
            return self;
        }
        self.aspect_arguments = self
            .quantified_vars
            .iter()
            .map(|v| {
                let mut named: Vec<(String, Vec<InferType>)> = by_var
                    .iter()
                    .filter(|((var, _), _)| var == v)
                    .flat_map(|((_, aspect), lists)| {
                        lists
                            .iter()
                            .filter(|args| !args.is_empty())
                            .map(|args| (aspect.clone(), args.clone()))
                    })
                    .collect();
                named.sort_by(|a, b| a.0.cmp(&b.0));
                named
            })
            .collect();
        self
    }

    /// Attach per-var opaque-return metadata (RFC-0037), given a `TypeVar` →
    /// `(aspect_name, concrete_type)` map. Mirrors `with_bounds`/`with_neg_bounds`:
    /// robust to quantifier ordering, each quantified var looks up its own entry.
    #[must_use]
    pub fn with_opaque_returns(
        mut self,
        by_var: &std::collections::HashMap<TypeVar, (String, Type)>,
    ) -> Self {
        if by_var.is_empty() {
            return self;
        }
        self.opaque_returns = self
            .quantified_vars
            .iter()
            .map(|v| by_var.get(v).cloned())
            .collect();
        self
    }
}

impl std::fmt::Display for TypeScheme {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.quantified_vars.is_empty() {
            write!(f, "{}", self.ty)
        } else {
            write!(f, "∀")?;
            for (i, v) in self.quantified_vars.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{v}")?;
            }
            write!(f, ". {}", self.ty)
        }
    }
}

/// Generalize `ty` into a type scheme by quantifying over all type variables
/// that appear free in `ty` but not in `env_free_vars`.
///
/// `env_free_vars` is the set of variables that are still being solved in the
/// surrounding environment — those must not be captured.
#[must_use]
// See `solve_constraints` above for why hasher-generalization isn't worthwhile here.
#[allow(clippy::implicit_hasher)]
// arch-implements: ["arch.type-inference.requirement-7"]
pub fn generalize(ty: InferType, env_free_vars: &HashSet<TypeVar>) -> TypeScheme {
    let mut quantified: Vec<TypeVar> = free_vars(&ty).difference(env_free_vars).copied().collect();
    quantified.sort();
    TypeScheme {
        quantified_vars: quantified,
        param_names: vec![],
        param_ids: vec![],
        bounds: vec![],
        neg_bounds: vec![],
        record_kinds: vec![],
        assoc_projections: vec![],
        body_projections: vec![],
        assoc_eq_constraints: vec![],
        aspect_arguments: vec![],
        opaque_returns: vec![],
        open_row_params: vec![],
        row_remainders: vec![],
        row_view_consumes: vec![],
        ty,
    }
}

/// Like `generalize` but also records the source-level name for each quantified variable.
/// `name_map` maps `TypeVar` ID → param name (e.g. `{5 → "T"}`).
#[must_use]
#[allow(clippy::implicit_hasher)]
pub fn generalize_with_names(
    ty: InferType,
    env_free_vars: &HashSet<TypeVar>,
    name_map: &HashMap<TypeVar, String>,
) -> TypeScheme {
    let mut scheme = generalize(ty, env_free_vars);
    scheme.param_names = scheme
        .quantified_vars
        .iter()
        .map(|v| name_map.get(v).cloned().unwrap_or_default())
        .collect();
    scheme
}

/// Instantiate a type scheme by replacing each quantified variable with a
/// fresh type variable from `gen`. Called once per use site.
// arch-implements: ["arch.type-inference.requirement-1"]
pub fn instantiate(scheme: &TypeScheme, type_var_gen: &mut TypeVarGenerator) -> InferType {
    reserve_scheme_variables(scheme, type_var_gen);
    let mut subst = Substitution::new();
    for &var in &scheme.quantified_vars {
        subst.bind(var, InferType::Var(type_var_gen.fresh()));
    }
    subst.apply(&scheme.ty)
}

/// Like `instantiate` but also returns the mapping from each original quantified
/// `TypeVar` to the fresh `TypeVar` it was replaced with.
pub fn instantiate_with_renaming(
    scheme: &TypeScheme,
    type_var_gen: &mut TypeVarGenerator,
) -> (InferType, HashMap<TypeVar, TypeVar>) {
    reserve_scheme_variables(scheme, type_var_gen);
    let mut renaming = HashMap::with_capacity(scheme.quantified_vars.len());
    let mut subst = Substitution::new();
    for &var in &scheme.quantified_vars {
        let fresh = type_var_gen.fresh();
        subst.bind(var, InferType::Var(fresh));
        renaming.insert(var, fresh);
    }
    (subst.apply(&scheme.ty), renaming)
}

fn reserve_scheme_variables(scheme: &TypeScheme, type_var_gen: &mut TypeVarGenerator) {
    // Imported schemes may retain registry IDs ahead of this module's generator.
    // Renaming into that same range can create a permutation cycle in `apply`.
    let highest = scheme
        .quantified_vars
        .iter()
        .copied()
        .chain(free_vars(&scheme.ty))
        .map(|var| var.0)
        .max();
    if let Some(highest) = highest {
        // Only a variable of the generator's own range can collide with its output; the ranges are
        // disjoint by construction (type_var_space), so an export, prelude or construction variable
        // needs no reservation.
        type_var_gen.reserve_past(TypeVar(highest));
    }
}

// ── Enum environment ─────────────────────────────────────────────────────────

/// A single field entry in a struct or enum variant, carrying its declaration metadata.
#[derive(Debug, Clone)]
pub struct FieldEntry {
    pub name: String,
    pub ty: InferType,
    pub span: Span,
    pub visibility: Visibility,
    /// Interned identity of this field declaration (ADR-0054 / #1068), stamped
    /// from the whole-graph [`MemberTable`] after the registry is built (see
    /// [`TypeDefinitionRegistry::stamp_member_ids`]). `None` before stamping,
    /// for a block-local type the member table never interned, or when no
    /// identity context is available — never a fabricated id.
    pub id: Option<FieldId>,
}

#[derive(Debug, Clone)]
pub struct VariantInfo {
    pub name: String,
    pub fields: Vec<FieldEntry>,
    /// Interned identity of this variant declaration (ADR-0054 / #1068), stamped
    /// alongside [`FieldEntry::id`]. `None` before stamping / without context.
    pub id: Option<VariantId>,
}

#[derive(Debug, Clone)]
pub struct EnumInfo {
    pub type_params: Vec<TypeVar>,
    pub variants: Vec<VariantInfo>,
}

// ── Type Definition Registry ──────────────────────────────────────────────────

/// Unified store of all named type definitions across all pipeline phases.
/// Created by `build_registry` and injected into `InferContext` before inference begins.
///
/// Owns the canonical description of every struct, enum, aspect, and impl in the
/// program. Both the inference pass (Pass 1) and the construction pass (Pass 2)
/// derive their type information from this registry instead of maintaining parallel
/// copies. Fields and variant payloads carry their declaration `Span` so that
/// downstream errors can point back to the source location.
///
/// ## Elaboration interface
///
/// The elaboration pass (`elaborator::elaborate`) uses two methods on this registry:
///
/// - `aspect_declaring_module(name)` — returns the module path that declared `name` as an
///   aspect; used to look up the aspect's `SymbolId` in the name-resolver's symbol table.
///
/// That `SymbolId` is the key stored in `TypedImplBlock::aspect_id` and in
/// `RuntimeAspectImpl::aspect_id`.  The elaboration pass has no other dependency on this
/// registry; it does not read or write inference-phase state.
/// RFC-0082 §4 equality constraints for one generic function/type var: a list
/// of `(aspect, assoc_name, expected_type)` triples.
pub type AssocEqConstraints = HashMap<TypeVar, Vec<(String, String, InferType)>>;
/// Typed row fields and the optional named open tail determined for a row variable.
pub type RowDecomposition = (Vec<(String, InferType)>, Option<TypeVar>);
/// Body-local decompositions keyed by the row variable they describe.
pub type RowDecompositions = HashMap<TypeVar, RowDecomposition>;
/// The argument lists of the bounds that name each aspect on a parameter, one per bound and in the order
/// written: a parameter may be bounded by one aspect more than once (`X: Conv<i64> + Conv<String>`,
/// metel-core#2317). A bound without arguments contributes an empty list.
/// One impl's associated-type bindings, with the aspect arguments it implements (RFC-0228 section 1.4).
pub type AssocTypesAt = (Vec<Type>, HashMap<String, Type>);

/// A generic impl's associated types, over the impl's own type parameters (metel-core#2376): the
/// target's arguments as a pattern, each binding as written (`type Out := C`), and the impl's
/// associated-type equalities (`F: Step<Out = C>`), which fix a parameter the target does not name.
#[derive(Debug, Clone)]
pub struct GenericAssocTemplate {
    pub target_args: Vec<InferType>,
    pub bindings: HashMap<String, InferType>,
    pub equalities: Vec<(TypeVar, String, String, InferType)>,
}

pub type AspectTypeArguments = HashMap<(TypeVar, String), Vec<Vec<InferType>>>;

/// The arguments of the one bound of `aspect` on the scheme's quantified variable `base`, with `apply`
/// taking them to the call's types; `None` when no bound or several name arguments, or they are not
/// concrete yet.
pub fn projection_bound_arguments(
    scheme: &TypeScheme,
    base: usize,
    aspect: &str,
    apply: impl Fn(&InferType) -> InferType,
) -> Option<Vec<Type>> {
    let mut lists = scheme
        .aspect_arguments
        .get(base)?
        .iter()
        .filter(|(name, arguments)| name == aspect && !arguments.is_empty());
    let (_, arguments) = lists.next()?;
    if lists.next().is_some() {
        return None;
    }
    arguments
        .iter()
        .map(|argument| {
            super::conversions::infer_type_to_type(&apply(argument), &Span::new(0, 0, "")).ok()
        })
        .collect()
}

/// Add the bounds of a second source to `into`, leaving out those it already states.
pub fn merge_aspect_arguments(into: &mut AspectTypeArguments, from: AspectTypeArguments) {
    for (bound, lists) in from {
        let known = into.entry(bound).or_default();
        let stated = known.len();
        for list in lists {
            if !known[..stated].contains(&list) {
                known.push(list);
            }
        }
    }
}
/// How a positive impl of an aspect for a nominal type came to exist.
#[derive(Debug, Clone)]
pub enum ImplOrigin {
    /// An `extend` written in the source, at this span.
    Written(Span),
    /// Generated by a `derives` clause or a class keyword.
    Derived,
}

#[derive(Debug, Clone)]
pub enum GenericBound {
    Aspect(String),
    Row(RowConstraint),
    /// RFC-0123 `where ..R: A`, on the type variable of an open-row-tailed
    /// parameter: every field of the argument *except* the labels in `except`
    /// (those the parameter's pattern, or a `where R = { .. }` decomposition,
    /// already names) satisfies each aspect in `aspects`.
    AllFields {
        aspects: Vec<String>,
        except: Vec<String>,
        /// RFC-0254: `where ..T: A` on a type parameter used as a type walks `T`'s extracted
        /// (interface) row, its public fields; an open-row tail walks the argument's own fields.
        interface: bool,
    },
}

#[derive(Debug, Clone)]
pub struct RowConstraint {
    pub fields: Vec<RowConstraintField>,
    pub open: bool,
    /// RFC-0243: the bound an anonymous-row parameter (`.{ .x: T, R }`, `&.{ … R }`) desugars to. Its
    /// argument must be an anonymous record: a nominal value converts only by an owned spread.
    pub anonymous: bool,
}

#[derive(Debug, Clone)]
pub struct RowConstraintField {
    pub label: String,
    pub ty: Option<TypeExpr>,
}

/// Result of checking a concrete row against one row-conditional impl.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RowConditionCheck {
    Satisfied,
    Unknown,
    Rejected(Vec<RowConditionFailure>),
}

/// A concrete reason a known row does not satisfy a row condition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RowConditionFailure {
    MissingLabel {
        label: String,
    },
    IncompatibleFieldType {
        label: String,
        expected: String,
        actual: String,
    },
    FieldTypeNotEntailed {
        label: String,
        expected: String,
    },
    UnexpectedLabels {
        labels: Vec<String>,
    },
    ExactRowNotEstablished,
    ForbiddenLabelPresent {
        label: String,
    },
}

impl fmt::Display for RowConditionFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingLabel { label } => write!(f, "missing required label `{label}`"),
            Self::IncompatibleFieldType {
                label,
                expected,
                actual,
            } => write!(
                f,
                "label `{label}` has type `{actual}`, expected `{expected}`"
            ),
            Self::FieldTypeNotEntailed { label, expected } => write!(
                f,
                "the declared row facts do not establish that label `{label}` has type `{expected}`"
            ),
            Self::UnexpectedLabels { labels } => {
                write!(f, "unexpected label(s) {}", labels.join(", "))
            }
            Self::ExactRowNotEstablished => {
                f.write_str("an open row does not establish an exact field set")
            }
            Self::ForbiddenLabelPresent { label } => {
                write!(f, "forbidden label `{label}` is present")
            }
        }
    }
}

/// Whether a row fact declared on a generic parameter proves a row condition.
/// A closed condition needs a closed fact with exactly its fields; an open
/// condition needs only the fields it names.  Type annotations are compared as
/// source-level type expressions because both originate in the declaration's
/// bounds and no inference is allowed in this entailment judgment.
fn row_bound_entails(actual: &RowConstraint, required: &RowConstraint) -> bool {
    if !required.open && (actual.open || actual.fields.len() != required.fields.len()) {
        return false;
    }
    required.fields.iter().all(|needed| {
        actual.fields.iter().any(|known| {
            known.label == needed.label
                && match (&known.ty, &needed.ty) {
                    (_, None) => true,
                    (Some(actual_ty), Some(required_ty)) => {
                        format!("{actual_ty:?}") == format!("{required_ty:?}")
                    }
                    (None, Some(_)) => false,
                }
        })
    })
}

/// Describe which facts a declared row bound fails to establish for an impl
/// requirement. This is the generic-row counterpart of `row_condition_check`.
fn row_bound_entailment_failures(
    actual: &RowConstraint,
    required: &RowConstraint,
) -> Vec<RowConditionFailure> {
    let mut failures = Vec::new();
    if !required.open && actual.open {
        failures.push(RowConditionFailure::ExactRowNotEstablished);
    }
    if !required.open {
        let labels: Vec<String> = actual
            .fields
            .iter()
            .filter(|actual_field| {
                !required
                    .fields
                    .iter()
                    .any(|required_field| required_field.label == actual_field.label)
            })
            .map(|field| field.label.clone())
            .collect();
        if !labels.is_empty() {
            failures.push(RowConditionFailure::UnexpectedLabels { labels });
        }
    }
    for needed in &required.fields {
        let Some(known) = actual
            .fields
            .iter()
            .find(|field| field.label == needed.label)
        else {
            failures.push(RowConditionFailure::MissingLabel {
                label: needed.label.clone(),
            });
            continue;
        };
        if let (Some(actual_ty), Some(required_ty)) = (&known.ty, &needed.ty)
            && format!("{actual_ty:?}") != format!("{required_ty:?}")
        {
            failures.push(RowConditionFailure::IncompatibleFieldType {
                label: needed.label.clone(),
                expected: row_field_type_display(needed).unwrap_or_else(|| "<any type>".into()),
                actual: row_field_type_display(known).unwrap_or_else(|| "<unknown type>".into()),
            });
        } else if known.ty.is_none()
            && let Some(expected) = row_field_type_display(needed)
        {
            failures.push(RowConditionFailure::FieldTypeNotEntailed {
                label: needed.label.clone(),
                expected,
            });
        }
    }
    failures
}

fn row_field_type_display(field: &RowConstraintField) -> Option<String> {
    let ty = field.ty.as_ref()?;
    let rendered = GenericBound::Row(RowConstraint {
        fields: vec![RowConstraintField {
            label: field.label.clone(),
            ty: Some(ty.clone()),
        }],
        open: true,
        anonymous: false,
    })
    .to_string();
    let prefix = format!("{{ {}: ", field.label);
    rendered
        .strip_prefix(&prefix)
        .and_then(|rest| rest.strip_suffix(", .. }"))
        .map(str::to_owned)
}

#[must_use]
pub fn row_bound_failures(
    actual: &[GenericBound],
    required: &RowConstraint,
) -> Vec<RowConditionFailure> {
    // Bounds are conjunctive, but repeated declarations can state the same
    // field. Combine facts before reporting so one bound can supply the field
    // and another can supply its more precise type.
    let mut known = RowConstraint {
        fields: Vec::new(),
        anonymous: false,
        // A set of open facts does not prove that the row is open: any
        // closed fact fixes the complete field set (and is the stronger fact).
        open: !actual
            .iter()
            .filter_map(|bound| match bound {
                GenericBound::Row(row) => Some(row.open),
                _ => None,
            })
            .any(|open| !open),
    };
    for row in actual.iter().filter_map(|bound| match bound {
        GenericBound::Row(row) => Some(row),
        _ => None,
    }) {
        for field in &row.fields {
            if let Some(existing) = known.fields.iter_mut().find(|f| f.label == field.label) {
                if existing.ty.is_none() {
                    existing.ty.clone_from(&field.ty);
                }
            } else {
                known.fields.push(field.clone());
            }
        }
    }
    known
        .fields
        .sort_by(|left, right| crate::data::types::label_cmp(&left.label, &right.label));
    row_bound_entailment_failures(&known, required)
}

/// Exclusions describe absent field patterns, not a row's exact field set.
#[must_use]
pub fn negative_row_bound_failures(
    actual: &[GenericBound],
    required: &RowConstraint,
) -> Vec<RowConditionFailure> {
    required
        .fields
        .iter()
        .filter_map(|needed| {
            let entailed = actual
                .iter()
                .filter_map(|bound| match bound {
                    GenericBound::Row(row) => {
                        row.fields.iter().find(|field| field.label == needed.label)
                    }
                    _ => None,
                })
                .any(|field| {
                    field.ty.is_none()
                        || field.ty.as_ref().map(|ty| format!("{ty:?}"))
                            == needed.ty.as_ref().map(|ty| format!("{ty:?}"))
                });
            (!entailed).then(|| RowConditionFailure::MissingLabel {
                label: needed.label.clone(),
            })
        })
        .collect()
}

impl From<&RowBound> for RowConstraint {
    fn from(value: &RowBound) -> Self {
        Self {
            fields: value
                .fields
                .iter()
                .map(|field| RowConstraintField {
                    label: field.label.clone(),
                    ty: field.ty.clone(),
                })
                .collect(),
            open: value.open,
            anonymous: false,
        }
    }
}

impl GenericBound {
    #[must_use]
    pub fn from_ast(bound: &crate::data::ast::Bound) -> Option<Self> {
        if let Some(row) = bound.row_bound() {
            return Some(Self::Row(RowConstraint::from(row)));
        }
        match &bound.head {
            crate::data::ast::BoundHead::Aspect(TypeExpr::Named(name, _, _)) => {
                Some(Self::Aspect(name.clone()))
            }
            _ => None,
        }
    }

    #[must_use]
    pub fn aspect_name(&self) -> Option<&str> {
        match self {
            Self::Aspect(name) => Some(name.as_str()),
            Self::Row(_) | Self::AllFields { .. } => None,
        }
    }
}

impl fmt::Display for GenericBound {
    // One dispatch table over TypeExpr so a bound prints exactly as written.
    #[allow(clippy::too_many_lines)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn write_type_expr(f: &mut fmt::Formatter<'_>, ty: &TypeExpr) -> fmt::Result {
            match ty {
                TypeExpr::Named(name, args, _) => {
                    f.write_str(name)?;
                    if !args.is_empty() {
                        f.write_str("<")?;
                        for (index, arg) in args.iter().enumerate() {
                            if index > 0 {
                                f.write_str(", ")?;
                            }
                            write_type_expr(f, arg)?;
                        }
                        f.write_str(">")?;
                    }
                    Ok(())
                }
                TypeExpr::Record(fields) if fields.is_empty() => f.write_str("()"),
                TypeExpr::Record(fields) => {
                    f.write_str("{ ")?;
                    for (index, (label, item_ty)) in fields.iter().enumerate() {
                        if index > 0 {
                            f.write_str(", ")?;
                        }
                        f.write_str(label)?;
                        f.write_str(": ")?;
                        write_type_expr(f, item_ty)?;
                    }
                    f.write_str(" }")
                }
                TypeExpr::Array(inner) => {
                    write_type_expr(f, inner)?;
                    f.write_str("[]")
                }
                TypeExpr::SizedArray(inner, size) => {
                    write_type_expr(f, inner)?;
                    write!(f, "[{size}]")
                }
                TypeExpr::Reference(inner) => {
                    f.write_str("&")?;
                    write_type_expr(f, inner)
                }
                TypeExpr::MutReference(inner) => {
                    f.write_str("&var ")?;
                    write_type_expr(f, inner)
                }
                TypeExpr::Fun {
                    params,
                    return_type: ret,
                    call_multiplicity,
                    call_mutation,
                    use_multiplicity,
                } => {
                    if *use_multiplicity == UseMultiplicity::Copy {
                        f.write_str("copy ")?;
                    }
                    if *call_multiplicity == CallMultiplicity::Once {
                        f.write_str("once ")?;
                    }
                    if *call_mutation == CallMutation::Mutating {
                        f.write_str("var ")?;
                    }
                    f.write_str("(")?;
                    for (index, param) in params.iter().enumerate() {
                        if index > 0 {
                            f.write_str(", ")?;
                        }
                        write_type_expr(f, param)?;
                    }
                    f.write_str(")")?;
                    if let Some(ret) = ret {
                        f.write_str(" -> ")?;
                        write_type_expr(f, ret)?;
                    }
                    Ok(())
                }
                TypeExpr::ImplAspect { bound, .. } => {
                    f.write_str("impl ")?;
                    write_type_expr(f, bound)
                }
                TypeExpr::Projection {
                    base, assoc_name, ..
                } => {
                    write_type_expr(f, base)?;
                    write!(f, "::{assoc_name}")
                }
                TypeExpr::RecordProjection { path, fields, .. } => {
                    write!(f, "{}.{{ {} }}", path.join("::"), fields.join(", "))
                }
                TypeExpr::DynAspect { bound, .. } => {
                    f.write_str("dyn ")?;
                    write_type_expr(f, bound)
                }
                TypeExpr::OpenRecord(fields, tail) => {
                    f.write_str("{ ")?;
                    for (index, (name, ty)) in fields.iter().enumerate() {
                        if index > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{name}: ")?;
                        write_type_expr(f, ty)?;
                    }
                    if !fields.is_empty() {
                        f.write_str(", ")?;
                    }
                    f.write_str("..")?;
                    if let Some(var) = &tail.var {
                        f.write_str(var)?;
                    }
                    f.write_str(" }")
                }
                // RFC-0121 installment 2: same restriction as `OpenRecord` above.
                TypeExpr::OpenRecordProjection { .. } => {
                    unreachable!("OpenRecordProjection cannot appear in a bound's type argument")
                }
                // RFC-0121 item 2 (metel-core#1310), representation-only
                // slice: `Session<..R>` -- unlike `OpenRecord`/
                // `OpenRecordProjection`, a row splice *can* appear in a
                // bound's own type argument (`Aspect<..R>`). Writing the
                // sugar back out literally is safe and informative, not a
                // guess at semantics that don't exist yet.
                TypeExpr::RowArg(tail) => {
                    f.write_str("..")?;
                    if let Some(var) = &tail.var {
                        f.write_str(var)?;
                    }
                    Ok(())
                }
                // RFC-0180: a literal row argument prints as the `..` plus the record.
                TypeExpr::RowArgLiteral(inner) => {
                    f.write_str("..")?;
                    write_type_expr(f, inner)
                }
            }
        }

        match self {
            Self::Aspect(name) => f.write_str(name),
            // The field-wise bound `where ..R: A` (the old `all R: A` spelling was removed).
            Self::AllFields { aspects, .. } => {
                write!(f, "every field: {}", aspects.join(" + "))
            }
            Self::Row(row) => {
                f.write_str("{ ")?;
                for (index, field) in row.fields.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    f.write_str(&field.label)?;
                    if let Some(ty) = &field.ty {
                        f.write_str(": ")?;
                        write_type_expr(f, ty)?;
                    }
                }
                if row.open {
                    if !row.fields.is_empty() {
                        f.write_str(", ")?;
                    }
                    f.write_str("..")?;
                }
                f.write_str(" }")
            }
        }
    }
}
/// Memo table for `InferContext::fresh_assoc_projection_var`: `(base_tv, aspect,
/// assoc_name)` -> the placeholder `TypeVar` already minted for that projection.
pub type AssocProjectionMemo = HashMap<(TypeVar, String, String), TypeVar>;
/// Insertion-order log of every projection placeholder minted during one
/// function/method body: `(base_tv, aspect, assoc_name, placeholder_tv)`.
pub type AssocProjectionLog = Vec<(TypeVar, String, String, TypeVar)>;
/// One conditional impl's per-position bound requirements: `(pos_bounds, neg_bounds)`,
/// see `TypeDefinitionRegistry::conditional_impl_bounds`.
pub type ConditionalImplBoundEntry = (Vec<Vec<GenericBound>>, Vec<Vec<GenericBound>>);
/// One registered method scheme variant: `(scheme, struct_tvars, aspect_name)`.
/// `aspect_name` is `None` for an inherent (non-aspect) method -- see
/// `TypeDefinitionRegistry::method_scheme_variants`. Carrying the aspect name
/// per variant (issue #272) lets a caller that picks a candidate by bound
/// satisfaction also stamp the winning aspect onto the call site's dispatch
/// mode, instead of leaving it `Dynamic` for a later, bound-unaware pass to
/// mis-resolve.
pub type MethodSchemeVariant = (TypeScheme, Vec<TypeVar>, Option<String>);
/// One registered array method scheme variant: `(scheme, element_tvars, aspect_name)`.
/// See `MethodSchemeVariant`'s doc for why `aspect_name` is carried here too.
pub type ArrayMethodSchemeVariant = (TypeScheme, Vec<TypeVar>, Option<String>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VisibleTypeKind {
    Struct,
    Enum,
}

/// Embed a concrete `Type` into inference space.
///
/// Structural rather than a blanket `InferType::Concrete` wrap: a named type
/// becomes `InferType::Named` with embedded arguments, so that one canonical
/// shape exists for each type regardless of which side it came from. The
/// aspect-satisfaction query below relies on that — it matches on
/// `InferType::Named`, and would miss a `Concrete(Type::Named(.., ..))`.
#[must_use]
pub fn type_to_infer(ty: &Type) -> InferType {
    match ty {
        Type::Never => InferType::Never,
        Type::Array(t) => InferType::Array(Box::new(type_to_infer(t))),
        Type::SizedArray(t, n) => InferType::SizedArray(Box::new(type_to_infer(t)), *n),
        Type::Record(fields) => InferType::Record(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), type_to_infer(ty)))
                .collect(),
        ),
        Type::Residual {
            brand,
            args,
            fields,
        } => InferType::Residual {
            brand: brand.clone(),
            args: args.iter().map(type_to_infer).collect(),
            fields: fields
                .iter()
                .map(|(name, ty)| (name.clone(), type_to_infer(ty)))
                .collect(),
        },
        Type::OpenRecord { fields, tail } => InferType::RowExtend {
            fields: fields
                .iter()
                .map(|(name, ty)| (name.clone(), type_to_infer(ty)))
                .collect(),
            tail: Box::new(type_to_infer(tail)),
        },
        Type::Reference(t) => InferType::Reference(Box::new(type_to_infer(t))),
        Type::MutReference(t) => InferType::MutReference(Box::new(type_to_infer(t))),
        Type::Fun(ps, ret, call_mult, use_mult, call_mutation) => InferType::Fun(
            ps.iter().map(type_to_infer).collect(),
            Box::new(type_to_infer(ret)),
            *call_mult,
            *use_mult,
            *call_mutation,
        ),
        Type::Named(n, args, id) => InferType::Named(
            n.clone(),
            args.iter().map(type_to_infer).collect(),
            id.clone(),
        ),
        Type::Dyn {
            aspect,
            aspect_id,
            type_args,
        } => InferType::Dyn {
            aspect: aspect.clone(),
            aspect_id: *aspect_id,
            type_args: type_args.iter().map(type_to_infer).collect(),
        },
        other => InferType::Concrete(other.clone()),
    }
}

/// Aspects assumed to hold for abstract type parameters, keyed by the type
/// variable standing for the parameter.
///
/// Keyed by `TypeVar`, not by name. A type parameter is not a named type that
/// happens to be spelled `T` — it is structurally a different thing, and
/// `InferType::Var` is where that distinction already lives. Keying on the
/// name conflated the two: a real `struct T` in scope would match an entry
/// meant for a parameter called `T` and inherit its assumed aspects.
pub type AspectAssumptions = HashMap<TypeVar, std::collections::HashSet<String>>;

/// Facts a generic body may use when selecting a conditional method impl.
#[derive(Clone, Copy)]
pub struct GenericMethodEntailment<'a> {
    pub aspect_assumptions: &'a AspectAssumptions,
    pub bounds: &'a HashMap<TypeVar, Vec<GenericBound>>,
    pub negative_bounds: &'a HashMap<TypeVar, Vec<GenericBound>>,
    pub generic_vars: &'a HashMap<String, TypeVar>,
}

/// One aspect declaration, indexed in `TypeDefinitionRegistry::aspects` under its bare
/// short name (metel-core#989). Everything the registry knows about an aspect lives here
/// together so the per-declaring-module facts can never drift out of alignment the way
/// five parallel name-keyed maps could.
#[derive(Debug, Clone)]
pub(crate) struct AspectEntry {
    /// Module path that declared this aspect.
    pub declaring_module: Vec<String>,
    /// Ordered method names — used to verify impl blocks are complete.
    pub method_names: Vec<String>,
    /// Ordered generic parameter names declared by the aspect.
    pub generics: Vec<String>,
    /// The names in `generics` declared as row binders.
    pub row_binders: Vec<String>,
    /// Full declared methods, including default bodies.
    pub method_defs: Vec<AspectMethod>,
    /// Declared associated-type members (name + optional bound), RFC-0082 §1.
    pub assoc_type_decls: Vec<AssocTypeDecl>,
    /// The direct positive super-aspects as written in the declaring module (RFC-0213).
    pub supers: Vec<String>,
    /// The arguments of the positive super-aspect entries that name some, by the aspect as written.
    pub super_arguments: Vec<(String, Vec<crate::data::ast::TypeExpr>)>,
    /// The aspects its negative entries exclude (`aspect A: !B`), as written in the declaring module.
    pub excludes: Vec<String>,
    /// The `implicit` property (RFC-0212): a by-value use of a type with the aspect copies it.
    pub implicit: bool,
}

/// A type registered in a lexical scope, and the bare-name bindings it replaced there.
///
/// Registering a type overwrites the registry's bare-name entry for that name. When the scope
/// closes the entry is removed, or, if an outer type of the same name was shadowed, put back
/// (metel-core#1561).
#[derive(Debug, Clone, Copy)]
struct ScopedType {
    id: SymbolId,
    /// What `type_decl_ids` held for the name before this registration.
    shadowed_decl: Option<SymbolId>,
    /// What `local_type_decl_ids` held for the name before this registration.
    shadowed_local: Option<SymbolId>,
}

/// One impl's method of a non-generic target whose aspect is applied to type arguments (`extend L: Conv<i64>`), kept
/// beside the single `(owner, name)` entry `method_env` holds so two impls of one aspect for different arguments
/// can be told apart (metel-core#1987).
#[derive(Debug, Clone)]
pub struct AspectMethodVariant {
    pub aspect: String,
    pub arguments: Vec<Type>,
    pub ty: Type,
    /// The declaration of the method: the runtime selects the impl by it.
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypeDefinitionRegistry {
    /// struct `SymbolId` → fields with declaration spans.
    ///
    /// Keyed by the declaration's `SymbolId`, not its surface name (metel-core#1060,
    /// ADR-0054 step 3): two modules each declaring `struct Point` must never
    /// conflate their field lists the way a name key made them (last-write-wins).
    /// A surface spelling reaches this map through
    /// [`resolve_type_position_id`](Self::resolve_type_position_id), the same
    /// shadowing-aware lookup `impl_aspect_env` already uses.
    struct_env: HashMap<SymbolId, Vec<FieldEntry>>,
    /// struct `SymbolId` → declaring module path.
    struct_decl_modules: HashMap<SymbolId, Vec<String>>,
    /// struct/enum `SymbolId` → its declared short name, for the reverse
    /// direction (rendering, and the runtime-reconstruction path in
    /// `infer_named_type_args`, which only has a bare `Value` name tag).
    type_decl_names: HashMap<SymbolId, String>,
    /// Declared short name → `SymbolId` for the few callers that genuinely have
    /// no module context (runtime type reconstruction from a `Value`). Mirrors
    /// the old name-keyed maps' last-write-wins across same-named declarations;
    /// every module-aware caller resolves through `resolve_type_position_id`
    /// instead. Merged across modules (a `Value`'s name tag is module-blind).
    type_decl_ids: HashMap<String, SymbolId>,
    /// Declared short name → synthetic `SymbolId` for **block-local** struct/enum
    /// declarations only. The name resolver assigns these no top-level symbol, so
    /// `resolve_type_key` consults this map as a fallback. Never merged across
    /// modules — a block-local type is torn down at its scope's end, within one
    /// module check — so it can never leak an unimported type into another module
    /// (metel-core#1060).
    local_type_decl_ids: HashMap<String, SymbolId>,
    /// Historical ids for block-local declarations. These survive lexical
    /// teardown so runtime generic-body reconstruction can recover a value's
    /// declaration identity after its defining block closes (#1307).
    archived_local_type_decl_ids: HashMap<String, Vec<SymbolId>>,
    /// Where each block-local struct or record was declared (the span of its whole declaration),
    /// by id. A declaration is identified by where it was written: its name and field names are not
    /// enough, and a type with no fields has no field spans to tell it from another (metel-core#1555).
    local_type_decl_spans: HashMap<SymbolId, Span>,
    /// struct `SymbolId` → the struct's own `pub`/private visibility (RFC-0032 §7,
    /// issue #776). Consulted alongside a field's own `visibility` by
    /// `check_field_visibility`: a `public` field on a private struct must not
    /// become reachable across a module boundary just because a value of that
    /// type was obtained some other way (e.g. via a public constructor
    /// function that never names the type itself).
    struct_visibility: HashMap<SymbolId, Visibility>,
    /// Ordered type-parameter `TypeVars` per generic struct (absent for non-generic structs).
    struct_type_params: HashMap<SymbolId, Vec<TypeVar>>,
    /// Ordered type-parameter names per generic struct/enum. Parallel to `struct_type_params`.
    /// Used when setting up impl method scopes so param names resolve to `TypeVars`.
    struct_generic_names: HashMap<SymbolId, Vec<String>>,
    /// Polymorphic method schemes for methods on generic structs that reference the struct's
    /// type params. Key: (type `SymbolId`, `method_name`) → (scheme, `struct_tvars_ordered`).
    /// `struct_tvars_ordered`[i] corresponds to the i-th type arg of the receiver at the call site.
    ///
    /// Keyed by `SymbolId`, not surface name (metel-core#1051/#1124): two modules
    /// each declaring a same-named generic struct/enum must not conflate their
    /// method schemes the way a name key made them (last-write-wins). A surface
    /// spelling reaches this map through [`resolve_type_key_broad`](Self::resolve_type_key_broad),
    /// the same fallback `struct_fields`/`enum_info` already use.
    method_scheme_env: HashMap<SymbolId, HashMap<String, (TypeScheme, Vec<TypeVar>)>>,
    /// RFC-0036 §3.1: multiple conditional impls of the same aspect for the same struct
    /// providing the same method name. Key: (type `SymbolId`, `method_name`) → Vec of
    /// (scheme, `struct_tvars`). `register_method_scheme_variant` pushes; `method_scheme_for`
    /// (singular) keeps returning the last-registered entry for backward compatibility.
    /// NOTE: nothing currently reads this list back to disambiguate between variants —
    /// see the open question flagged in commit e20718e / issue #264.
    ///
    /// Keyed by `SymbolId` for the same reason as `method_scheme_env` above
    /// (metel-core#1124).
    method_scheme_variants: HashMap<SymbolId, HashMap<String, Vec<MethodSchemeVariant>>>,
    /// The declaration span of each variant in `method_scheme_variants`, in the same order
    /// (metel-core#1322): lets a call that picked a variant say *which* impl's method it
    /// chose, so dispatch can follow the type checker's decision.
    method_variant_spans: HashMap<SymbolId, HashMap<String, Vec<Span>>>,
    /// Methods of impls that apply an aspect to type arguments, per `(owner, method)` (metel-core#1987).
    aspect_method_variants: HashMap<SymbolId, HashMap<String, Vec<AspectMethodVariant>>>,
    /// Method schemes for structural array targets (`impl<T> Aspect for T[]`). The
    /// pinned vars correspond to the receiver array's element type positions.
    array_method_scheme_env: HashMap<String, (TypeScheme, Vec<TypeVar>)>,
    /// Variant list mirroring `method_scheme_variants` for array-target impls.
    array_method_scheme_variants: HashMap<String, Vec<ArrayMethodSchemeVariant>>,
    /// Exact generic method scheme keyed by the method declaration's source span.
    /// Unlike the name-keyed environments above, this remains unambiguous when
    /// several conditional impls provide the same method name.
    generic_method_schemes_by_span: HashMap<Span, TypeScheme>,
    /// The aspect arguments of a generic target's impl method, over the target's type variables
    /// (`Conv<T>` in `extend<T> W<T>: Conv<T>`), by the method's declaration (RFC-0228, #2488).
    generic_method_aspect_arguments: HashMap<Span, Vec<InferType>>,
    method_receivers_by_span: HashMap<Span, ReceiverKind>,
    method_aspects_by_span: HashMap<Span, SymbolId>,
    // Candidate variables restart in each module. Provenance follows registration
    // order instead; registration and merging must append both vectors together.
    record_method_definition_spans: HashMap<String, Vec<Span>>,
    /// The aspect arguments of the record-target impl each method (by its span) belongs to, so a call
    /// through a bound picks the impl at the bound's arguments (metel-core#2314).
    record_method_aspect_arguments: HashMap<Span, Vec<Type>>,
    /// Per-type-param aspect bounds for generic structs and enums.
    /// Key: type `SymbolId`. Value: one Vec<String> per type param (same order as
    /// `struct_type_params`), each containing the aspect names that param must satisfy.
    type_param_bounds: HashMap<SymbolId, Vec<Vec<GenericBound>>>,
    type_param_aspect_arguments: HashMap<SymbolId, AspectTypeArguments>,
    /// Negative per-type-param aspect bounds (`T: !Aspect`) for generic structs and enums.
    /// Key: type `SymbolId`. Value: one Vec<String> per type param, each containing the
    /// aspect names that param must NOT satisfy (RFC-0072, issue #243).
    neg_type_param_bounds: HashMap<SymbolId, Vec<Vec<GenericBound>>>,
    /// Record-kinded flags for generic struct/enum params, keyed by type `SymbolId`
    /// and ordered to match `struct_type_params`.
    type_param_record_kinds: HashMap<SymbolId, Vec<bool>>,
    /// RFC-0121: which of a nominal type's own generic parameters are
    /// `row`-kinded (their argument is a record type / spliced row variable,
    /// never an ordinary type). Absent when none is.
    type_param_row_kinds: HashMap<SymbolId, Vec<bool>>,
    /// Aspect bounds per generic function. Key: function name.
    /// Value: map from each quantified `TypeVar` to the list of required aspect names.
    fun_bounds: HashMap<String, HashMap<TypeVar, Vec<GenericBound>>>,
    /// Negative aspect bounds per generic function (`T: !Aspect`). Key: function name.
    /// Value: map from each quantified `TypeVar` to the list of negated aspect names
    /// (RFC-0072, issue #243).
    neg_fun_bounds: HashMap<String, HashMap<TypeVar, Vec<GenericBound>>>,
    /// Record-kinded flags per generic function/type var.
    fun_record_kinds: HashMap<String, HashMap<TypeVar, bool>>,
    /// RFC-0121 installment 2: a `fun_decl` parameter's open-row-tailed
    /// residual-projection type (`Handle.{ fd, ..R }`) per generic
    /// function/type var -- `(expected brand, required fields, open)`. Unlike
    /// `fun_record_kinds`, this is *not* gated on `visible_type_kind` being
    /// `Record`: a residual-projection tail is RFC-0117/0137's existing
    /// narrowing mechanism (works on a plain `struct` too), not RFC-0120's
    /// row-bound-satisfaction mechanism (`record`-kind only) -- see
    /// `check_projection_tail_constraint`.
    fun_projection_tail_constraints: HashMap<String, HashMap<TypeVar, (String, RowConstraint)>>,
    /// RFC-0121 §4 (width subtyping, concrete case): the generic type vars
    /// standing for a function's open-row-tailed *parameters*
    /// (`{ x, ..R }` / `Handle.{ fd, ..R }`). Deliberately a dedicated set,
    /// not inferred from `fun_record_kinds` + a `Row` bound: an explicitly
    /// declared `<T: { x, .. }>` parameter shares that shape but can
    /// be taken by reference, where narrowing needs no `Copy` restriction.
    /// An open-row-tailed parameter's type is grammar-restricted to the
    /// top level of a `fun_decl_param` (never under `&`), so it is always
    /// taken by value -- see `check_width_subtyping`.
    fun_open_row_params: HashMap<String, HashSet<TypeVar>>,
    /// RFC-0082 §4: associated-type equality constraints per generic function.
    /// Key: function name. Value: map from each quantified `TypeVar` to the list of
    /// `(aspect, assoc_name, expected_type)` equality constraints.
    fun_assoc_eq_constraints: HashMap<String, AssocEqConstraints>,
    /// The type arguments a function's bounds name (`X: Conv<i64>`), by type variable and aspect, so a call
    /// can check the argument against the impl that satisfies the bound (metel-core#1984).
    fun_aspect_arguments: HashMap<String, AspectTypeArguments>,
    /// Tracks which struct `SymbolId`s were registered in each lexical scope so
    /// they can be removed on scope exit, together with the binding each one
    /// shadowed so it can be put back. The id is captured at registration
    /// time, not re-resolved at cleanup (the name may no longer resolve once its
    /// scope is being torn down). Empty when outside any scoped block.
    struct_scope_stack: Vec<Vec<ScopedType>>,
    /// Mints the `SymbolId`s of block-local struct/enum declarations. They are their own kind
    /// (`SymbolId::BlockLocal`), so they cannot collide with a name-resolver id.
    local_type_ids: crate::identity::symbols::BlockLocalAllocator,
    /// Concrete (non-generic) method signatures. Key: (type `SymbolId`,
    /// `method_name`). Keyed by `SymbolId`, not surface name (metel-core#1124),
    /// for the same reason as `method_scheme_env` above.
    method_env: HashMap<SymbolId, HashMap<String, InferType>>,
    /// Receiver kind (`self`/`&self`/`&var self`) per concrete method, mirroring
    /// `method_env`'s keying (metel-core#1124).
    method_receiver_env: HashMap<SymbolId, HashMap<String, ReceiverKind>>,
    /// The `(owner, name)` entries of `method_env` and `method_receiver_env` that an inherent block
    /// declared. An aspect implementation's function of the same name never replaces one: the
    /// inherent function is found first, by a type path and by a dot call alike
    /// (`implementing-an-aspect.legality-15`/`-16`, metel-core#2479).
    inherent_methods: HashSet<(SymbolId, String)>,
    array_method_env: HashMap<String, InferType>,
    array_method_receiver_env: HashMap<String, ReceiverKind>,
    /// Variant list for impls whose target is a record type (`extend { x: f64 }: A`,
    /// `extend<R: { x, .. }> { ..R }: A`): every candidate for a method name, each
    /// scheme's first quantified var standing for the receiver and carrying the impl's
    /// row condition as its bound, so a receiver is matched by the ordinary bound check.
    record_method_scheme_variants: HashMap<String, Vec<ArrayMethodSchemeVariant>>,
    record_method_receiver_env: HashMap<String, ReceiverKind>,
    /// enum `SymbolId` → its variants and type params (metel-core#1061). Like
    /// `struct_env`, keyed by the declaration id so two modules' same-named
    /// enums stay distinct; a spelling reaches it through `resolve_type_key`.
    enum_env: HashMap<SymbolId, EnumInfo>,
    /// bare variant spelling → the `SymbolId`s of every enum that declares a
    /// variant of that name. The **key stays a spelling**: an unqualified `Red`
    /// has no id until an enum is chosen for it. The values are ids
    /// (metel-core#1061).
    variant_declaring_enums: HashMap<String, Vec<SymbolId>>,
    /// enum `SymbolId` → declaring module path.
    enum_decl_modules: HashMap<SymbolId, Vec<String>>,
    /// aspect short name → one entry per declaring module (metel-core#989).
    ///
    /// Keyed by the bare, unqualified name, but a `Vec` because two modules may each
    /// declare an aspect with the same short name and both be compiled into one program.
    /// The bare accessors (`aspect_method_defs`, `aspect_generics`, …) return their field
    /// only when exactly one entry exists; a caller that has a module in hand disambiguates
    /// through the `_in` variants, which prefer a local declaration and otherwise resolve
    /// the name in that module's import scope.
    aspects: HashMap<String, Vec<AspectEntry>>,
    /// The module and name of the aspect declared `implicit` (RFC-0212); at most one exists.
    implicit_aspect: Option<(Vec<String>, String)>,
    /// Move-check reconstruction only: symbolic nominal placeholders and the
    /// aspect bounds already proved for their source generic parameters.
    symbolic_named_aspects: HashMap<String, HashSet<String>>,
    /// (`target_type_id`, `aspect_name`) → list of type-arg vectors, one per registered
    /// impl. E.g. (Int's id, "From") → [[`Type::F64`]] means `impl From<Float> for Int`.
    ///
    /// Target is keyed by `SymbolId`, not name (ADR-0042/issue #239): two modules each
    /// declaring a *type* with the same surface name must never conflate their impls,
    /// the same collision class ADR-0041 already fixed for runtime dispatch. Resolving
    /// a name to its id (`resolve_type_position_id`) needs to know which module the
    /// name is being read *from* — an impl's target type is very often imported, not
    /// locally declared — so this registry carries its own copies of the global symbol
    /// table and every module's import scope (both `Rc`-shared, set once when built) to
    /// do that resolution the same way `reference_resolver` does for expression
    /// `Ident`s.
    ///
    /// The **aspect stays name-keyed, deliberately** — unlike types, `From`/`Iterable`
    /// (and aspect names generally, for this bookkeeping) are treated as shared,
    /// program-wide protocol slots, not shadowable per-module declarations: a module
    /// declaring its own `aspect From<T>` for a domain conversion (e.g.
    /// `evaluator/types/60_from_cast.mtl`'s `Celsius`/`Fahrenheit`) still needs the
    /// *built-in* numeric `From` cross-product (`i64 as f64`) to resolve in the same
    /// file, registered from `std::core`'s own scope where "From" means the builtin.
    /// Resolving the aspect half through the same shadowing-aware lookup as the target
    /// would make a local `From`/`Iterable` declaration invisibly shadow the builtin
    /// one for this bookkeeping — a real regression caught by that exact test.
    impl_aspect_env: HashMap<(SymbolId, String), Vec<Vec<Type>>>,
    erased_impls: HashMap<SymbolId, Vec<ErasedImpl>>,
    /// Negative impls that name the aspect's arguments (`extend L: !Conv<String>`), by aspect: each
    /// removes the one identity it names, not the aspect (RFC-0228 section 1.3, metel-core#2061).
    erased_negatives: HashMap<SymbolId, Vec<ErasedImpl>>,
    /// Unlike the legacy name-keyed table, these entries identify the aspect
    /// and certify an unrestricted target rather than a concrete specialization.
    unconditional_ownership_impls: HashSet<(SymbolId, SymbolId)>,
    uncertain_ownership_impls: HashSet<(Option<SymbolId>, SymbolId)>,
    ownership_rules: HashMap<(SymbolId, SymbolId), Vec<Option<ownership_rules::OwnershipRule>>>,
    /// RFC-0036 §2.2/§3.1: per-conditional-impl bound metadata.
    /// Key: `(target_type_id, aspect_name)`. Value: Vec of `(pos_bounds, neg_bounds)`
    /// where `pos_bounds[i]` / `neg_bounds[i]` are the aspect names required / forbidden
    /// at the i-th type-argument position of the target type, for ONE conditional impl.
    /// Populated INSTEAD OF `impl_aspect_env` when `is_generic_target && (impl_bounds ||
    /// impl_neg_bounds non-empty)` — see `register_conditional_impl_bounds`.
    conditional_impl_bounds: HashMap<(SymbolId, String), Vec<ConditionalImplBoundEntry>>,
    /// Bare-parameter blanket impl metadata (`impl<T> Aspect for T`), keyed by
    /// aspect name alone because the target has no nominal head to resolve.
    bare_impl_bounds: HashMap<String, Vec<ConditionalImplBoundEntry>>,
    /// Conditions of impls whose target is a record type (`extend<R> { ..R }: Aspect`),
    /// keyed by aspect. Unlike `bare_impl_bounds` they apply only to a record-kinded type --
    /// an anonymous record, a residual, or a nominal `record` -- never to a `struct`.
    record_impl_bounds: HashMap<String, Vec<ConditionalImplBoundEntry>>,
    /// Conditional impl metadata for structural array targets (`impl<T: Bound> Aspect for T[]`).
    array_impl_bounds: HashMap<String, Vec<ConditionalImplBoundEntry>>,
    /// Generic negative impl metadata, keyed by `(target_type_id, aspect_name)`.
    /// Mirrors `conditional_impl_bounds`, but a matching entry means the aspect is
    /// explicitly absent for that instantiation (`impl<T> !Aspect for Foo<T> {}`),
    /// so `type_satisfies_aspect` must return false before consulting positive impls.
    neg_conditional_impl_bounds: HashMap<(SymbolId, String), Vec<ConditionalImplBoundEntry>>,
    /// Bare-parameter negative blanket impl metadata (`impl<T> !Aspect for T`).
    bare_neg_impl_bounds: HashMap<String, Vec<ConditionalImplBoundEntry>>,
    /// Negative conditional impl metadata for structural array targets.
    array_neg_impl_bounds: HashMap<String, Vec<ConditionalImplBoundEntry>>,
    /// RFC-0060 §5 / issue #244: concrete negative impls, keyed by
    /// `(target_type_id, aspect_name)`. Value: one `Vec<Type>` per registered
    /// negative impl, the target's own concrete type args (e.g. `[i64]` for
    /// `impl !Marker for Foo<i64> {}`) — consulted by `type_satisfies_aspect` to let
    /// an explicit negative impl override a blanket positive impl for this exact
    /// instantiation.
    neg_impl_env: HashMap<(SymbolId, String), Vec<Vec<Type>>>,
    /// Global `(module, name) -> SymbolId` table. See `impl_aspect_env`'s doc.
    symbols: Rc<crate::identity::symbols::SymbolMap>,
    /// Every module's resolved import scope. See `impl_aspect_env`'s doc.
    scopes: Rc<HashMap<Vec<String>, ModuleScope>>,
    /// (`target_type_id`, `aspect_name`) → assoc-type-name → concrete Type, RFC-0082 §2.
    /// Populated only for concrete (non-generic) impls.
    impl_assoc_types: HashMap<(SymbolId, String), HashMap<String, Type>>,
    /// The same bindings per aspect argument list: two impls of one aspect for different
    /// arguments may bind different associated types (RFC-0228 section 1.4, metel-core#2063).
    impl_assoc_types_at: HashMap<(SymbolId, String), Vec<AssocTypesAt>>,
    /// (`target_type_id`, `aspect_name`) → the associated types of each generic impl, instantiated
    /// at a concrete target by [`impl_assoc_type_of`](Self::impl_assoc_type_of).
    generic_impl_assoc_types: HashMap<(SymbolId, String), Vec<GenericAssocTemplate>>,
    /// Where each positive impl of an aspect for a nominal type came from, to say why it does not apply to a
    /// residual (RFC-0211 rule 7): written at a span, or derived by a clause.
    impl_origins: HashMap<(SymbolId, String), ImplOrigin>,
}

impl TypeDefinitionRegistry {
    /// For a `root`/`self`/`super`-qualified type-annotation name, find whichever
    /// explicit binding's *source* name matches the path's last segment, regardless
    /// of local alias -- mirrors `path_normalizer::try_resolve_path`'s handling of
    /// the same keywords for expression paths (#659). Returns
    /// `(declared_short_name, Some((local_name, binding)))` if such a binding
    /// exists, `(declared_short_name, None)` if the name isn't imported under any
    /// alias (the declared name should then be resolved bare, as if the prefix
    /// were stripped), or `None` if `name` isn't a `root`/`self`/`super`-qualified
    /// path at all.
    fn reserved_root_binding<'a>(
        &'a self,
        current_module: &[String],
        name: &'a str,
    ) -> Option<(
        &'a str,
        Option<(
            &'a str,
            &'a crate::pipeline::name_resolution::name_resolver::ImportBinding,
        )>,
    )> {
        let (prefix, short_name) = Self::split_qualified_type_name(name)?;
        let first = prefix.first()?;
        if !(first == "root" || first == "self" || first == "super") {
            return None;
        }
        let scope = self.scopes.get(current_module)?;
        let binding = scope
            .explicit
            .iter()
            .find(|((namespace, _), b)| {
                *namespace == Namespace::Type && b.source_name == short_name
            })
            .map(|((_, local), b)| (local.as_str(), b));
        Some((short_name, binding))
    }

    /// The name a struct/enum declaration is registered under, given a `SymbolId`
    /// known to identify it. Both `struct_env` and `enum_env` are id-keyed and
    /// record their declared name in `type_decl_names`, so this is a direct
    /// index lookup (metel-core#1060, metel-core#1061).
    fn declared_type_name_for_id(&self, id: SymbolId) -> Option<String> {
        self.type_decl_names.get(&id).cloned()
    }

    /// The declared short name of a type registered under `id`, borrowed. Only
    /// resolves ids the registry has actually registered a struct/enum for.
    pub(crate) fn declared_type_name(&self, id: SymbolId) -> Option<&str> {
        self.type_decl_names.get(&id).map(String::as_str)
    }

    /// Resolve a type-position spelling to its declaring `SymbolId` from
    /// `current_module`'s point of view — the public face of
    /// [`resolve_type_position_id`](Self::resolve_type_position_id) for callers
    /// outside this module that hold a spelling and need the id the
    /// definition registries are keyed by.
    #[must_use]
    pub fn resolve_type_id(&self, current_module: &[String], name: &str) -> Option<SymbolId> {
        self.resolve_type_key(current_module, name)
    }

    /// The name of the aspect that carries the `implicit` property (RFC-0212), empty when no declaration
    /// in the program has it (a program compiled without the prelude). This is what the compiler calls
    /// `Copy`: it is read from the declaration, never from a spelling (metel-core#1919).
    #[must_use]
    pub fn implicit_aspect_name(&self) -> &str {
        self.implicit_aspect
            .as_ref()
            .map_or("", |(_, name)| name.as_str())
    }

    /// The declaration identity of the `implicit` aspect.
    #[must_use]
    pub fn copy_aspect_id(&self) -> Option<SymbolId> {
        let (module, name) = self.implicit_aspect.as_ref()?;
        self.resolve_type_id(module, name)
    }

    /// Whether `name`, written in `current_module`, denotes the `implicit` aspect: a user aspect that
    /// merely shares its spelling is not it. A spelling that resolves to no aspect at all is compared
    /// with the declared name.
    #[must_use]
    pub fn is_copy_aspect(&self, current_module: &[String], name: &str) -> bool {
        match (
            self.resolve_type_id(current_module, name),
            self.copy_aspect_id(),
        ) {
            (Some(id), Some(copy)) => id == copy,
            _ => !name.is_empty() && name == self.implicit_aspect_name(),
        }
    }

    /// Whether `ty` has the `implicit` aspect (is copied by a by-value use) in `current_module`.
    #[must_use]
    pub fn type_is_copy(&self, current_module: &[String], ty: &Type) -> bool {
        self.type_satisfies_aspect(current_module, ty, self.implicit_aspect_name())
    }

    /// Whether the inference type `ty` has the `implicit` aspect in `current_module`, under `assumptions`.
    #[must_use]
    pub fn infer_type_is_copy(
        &self,
        current_module: &[String],
        ty: &InferType,
        assumptions: &AspectAssumptions,
    ) -> bool {
        self.infer_type_satisfies_aspect(
            current_module,
            ty,
            self.implicit_aspect_name(),
            assumptions,
        )
    }

    /// The aspects an impl of `name` may not share a type with: the ones its declaration excludes
    /// (`aspect A: !B`) and the ones that exclude it (RFC-0213 section 3).
    #[must_use]
    pub fn exclusion_partners(&self, current_module: &[String], name: &str) -> Vec<String> {
        let mut out: Vec<String> = self
            .aspect_entry_in(current_module, name)
            .map(|entry| entry.excludes.clone())
            .unwrap_or_default();
        for (other, entries) in &self.aspects {
            if entries
                .iter()
                .any(|entry| entry.excludes.iter().any(|excluded| excluded == name))
            {
                out.push(other.clone());
            }
        }
        out
    }

    /// Like [`resolve_type_id`](Self::resolve_type_id), but with
    /// [`resolve_type_key_broad`](Self::resolve_type_key_broad)'s fallback:
    /// accepts a bare declared name from *any* module as a last resort.
    ///
    /// For a construction pass reconstructing a generic body away from its
    /// call site (metel-core#1124/#1125's `construct_generic_body`): a
    /// substituted type argument's spelling need not be nameable from the
    /// generic's own declaring module (e.g. `std::core`'s own `Array: Eq`
    /// impl, instantiated with a caller-module `T`), the same gap
    /// `resolve_type_key_broad`'s other callers already accept.
    #[must_use]
    pub fn resolve_type_id_broad(&self, current_module: &[String], name: &str) -> Option<SymbolId> {
        self.resolve_type_key_broad(current_module, name)
    }

    /// The `SymbolId` the struct-definition maps are keyed by for `name` in
    /// `current_module`: the module- and import-aware resolution first, then the
    /// block-local index — the latter covers block-local type declarations, which
    /// the name resolver never assigns a top-level `(module, name)` symbol.
    ///
    /// This is the *strict* resolver: it will not reach a type that
    /// `current_module` cannot name. Annotation resolution, `visible_type_kind`,
    /// and projection use it, so an unimported type still surfaces as `T0003`.
    fn resolve_type_key(&self, current_module: &[String], name: &str) -> Option<SymbolId> {
        self.scoped_local_type_id(name)
            .or_else(|| self.resolve_type_position_id(current_module, name))
            .or_else(|| self.local_type_decl_ids.get(name).copied())
    }

    /// The `module::Type::member` path written at `span` in `current_module`, if the path normalizer
    /// rewrote one to `Type::member` (metel-core#1683): the type its module prefix names.
    #[must_use]
    pub fn qualified_path(
        &self,
        current_module: &[String],
        span: &Span,
    ) -> Option<&crate::pipeline::name_resolution::name_resolver::QualifiedPath> {
        self.scopes.get(current_module)?.qualified_paths.get(span)
    }

    /// The block-local type named `name` that is in scope now, if any. A declaration in an inner
    /// scope shadows an outer one (`spec.declarations.variables.scoping-and-shadowing.legality-1`),
    /// including a module-level, imported or `std::core` type, so this is consulted before the
    /// module-level resolution (metel-core#1615).
    ///
    /// Only a type registered in an open lexical scope counts. A placeholder minted by
    /// [`local_placeholder_id`](Self::local_placeholder_id) lives in the same table but has no
    /// scope, and must not shadow a real declaration.
    pub(crate) fn scoped_local_type_id(&self, name: &str) -> Option<SymbolId> {
        let id = *self.local_type_decl_ids.get(name)?;
        self.struct_scope_stack
            .iter()
            .flatten()
            .any(|scoped| scoped.id == id)
            .then_some(id)
    }

    /// Like [`resolve_type_key`](Self::resolve_type_key) but, as a last resort,
    /// accepts a bare declared name from *any* module.
    ///
    /// Field access / visibility checks start from a value whose `Type::Named`
    /// spelling inference already bound to a real declaration — but the typed IR
    /// does not yet carry that declaration's id (metel-core#1052 threaded the id
    /// through the evaluator, not through these sites; see metel-core#1222), and the
    /// spelling need not be importable from `current_module` (the value can
    /// arrive through a function return). Until the id rides on the typed node,
    /// those call sites fall back to the same name-approximate, cross-module
    /// lookup the pre-#1060 name-keyed maps did.
    // limit: ["LIMIT-RESOLUTION-002"]
    fn resolve_type_key_broad(&self, current_module: &[String], name: &str) -> Option<SymbolId> {
        self.resolve_type_key(current_module, name)
            .or_else(|| self.type_decl_ids.get(name).copied())
    }

    /// `enum_info` for a bare declared name with no module context — the same
    /// name-approximate path as [`type_id_for_decl_name`](Self::type_id_for_decl_name),
    /// for constraint-solving hooks that see only a `Type::Named` spelling.
    #[must_use]
    pub fn enum_info_by_decl_name(&self, name: &str) -> Option<&EnumInfo> {
        self.enum_env.get(&self.type_decl_ids.get(name).copied()?)
    }

    /// Mint a fresh `SymbolId` for a block-local struct/enum declaration. Its kind
    /// (`SymbolId::BlockLocal`) keeps it distinct from a name-resolver id.
    fn fresh_local_type_id(&mut self) -> SymbolId {
        self.local_type_ids.fresh()
    }

    /// The `SymbolId` for a bare name with no true declaration at all --
    /// minting and caching a fresh local one (via `local_type_decl_ids`, the
    /// same table block-local struct/enum declarations use) on first request.
    ///
    /// For callers with a genuine placeholder rather than a real struct/enum
    /// spelling (metel-core#1124): the move-checker's symbolic-aspect-method
    /// enrichment registers methods against a generic parameter's own
    /// placeholder name, which the name resolver never assigns a `SymbolId`
    /// to. `register_method`/`register_method_scheme`/etc. now key on
    /// `SymbolId`, so this is what that enrichment resolves the placeholder
    /// to before registering, and what `resolve_type_key`/`resolve_type_key_broad`
    /// resolve it back to afterward.
    pub fn local_placeholder_id(&mut self, name: &str) -> SymbolId {
        if let Some(id) = self.local_type_decl_ids.get(name) {
            return *id;
        }
        let id = self.fresh_local_type_id();
        self.local_type_decl_ids.insert(name.to_string(), id);
        id
    }

    /// Resolve a bare declared name with no module context — the
    /// runtime-reconstruction path (`infer_named_type_args`), where only a
    /// `Value`'s name tag is available. Mirrors the old name-keyed maps'
    /// last-write-wins across same-named declarations.
    #[must_use]
    pub fn type_id_for_decl_name(&self, name: &str) -> Option<SymbolId> {
        self.type_decl_ids.get(name).copied()
    }

    /// Canonicalize a type-annotation name to the same spelling a constructor
    /// expression for that type resolves to, covering two distinct spellings that
    /// can name an aliased import:
    ///
    /// - A `root`/`self`/`super`-qualified path (#659) -- e.g. `root::parser::Token`
    ///   becomes `Token`, so `let t: root::parser::Token = root::parser::Token { .. }`
    ///   unifies instead of looking like two unrelated types.
    /// - A plain `as Alias`-imported name used bare (#667) -- e.g. `import
    ///   lexer::Token as Tok;` then `let t: Tok = Token { .. }` needs `Tok` to mean
    ///   the same type `Token { .. }` constructs, not a second, unrelated `Tok`.
    ///
    /// Either way this resolves to the struct/enum's own *declared* name, not
    /// whatever local alias happened to match -- a struct literal's type identity is
    /// the declaration itself, not the value-level import alias used to reach it.
    /// Returns `None` for anything that isn't one of these two forms -- the caller
    /// should keep the original spelling in that case.
    pub(crate) fn canonicalize_type_name(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<String> {
        if let Some((short_name, binding)) = self.reserved_root_binding(current_module, name) {
            let id = binding
                .map(|(_, b)| b.symbol_id)
                .or_else(|| self.resolve_type_position_id(current_module, short_name));
            return Some(
                id.and_then(|id| self.declared_type_name_for_id(id))
                    .unwrap_or_else(|| short_name.to_string()),
            );
        }
        if !name.contains("::") {
            let binding = self
                .scopes
                .get(current_module)?
                .explicit
                .get(&(Namespace::Type, name.to_string()))?;
            return Some(
                self.declared_type_name_for_id(binding.symbol_id)
                    .unwrap_or_else(|| binding.source_name.clone()),
            );
        }
        None
    }

    fn split_qualified_type_name(name: &str) -> Option<(Vec<String>, &str)> {
        let (module_path, short_name) = name.rsplit_once("::")?;
        Some((
            module_path
                .split("::")
                .map(std::string::ToString::to_string)
                .collect(),
            short_name,
        ))
    }

    fn resolve_struct_id_from_projection(
        &self,
        current_module: &[String],
        type_name: &str,
    ) -> Option<SymbolId> {
        let id = self.resolve_type_key(current_module, type_name)?;
        self.struct_env.contains_key(&id).then_some(id)
    }

    /// The `SymbolId` `type_name` resolves to in `current_module`, if it names a
    /// visible enum. Mirrors [`resolve_struct_id_from_projection`] for enums.
    fn resolve_enum_id(&self, current_module: &[String], type_name: &str) -> Option<SymbolId> {
        let id = self.resolve_type_key(current_module, type_name)?;
        self.enum_env.contains_key(&id).then_some(id)
    }

    pub(crate) fn visible_type_kind(
        &self,
        current_module: &[String],
        type_name: &str,
    ) -> Option<VisibleTypeKind> {
        if self
            .resolve_struct_id_from_projection(current_module, type_name)
            .is_some()
        {
            return Some(VisibleTypeKind::Struct);
        }
        if self.resolve_enum_id(current_module, type_name).is_some() {
            return Some(VisibleTypeKind::Enum);
        }
        None
    }

    /// Resolve a type kind from an already-carried declaration identity.
    ///
    /// Block-local declarations do not have a name-resolver symbol, but they do
    /// receive a synthetic `SymbolId`.  Runtime generic-body reconstruction
    /// carries that identity on `Type::Named`, so kind checks must not fall back
    /// to the block-local bare-name index after the declaring block has closed.
    pub(crate) fn visible_type_kind_by_id(&self, id: SymbolId) -> Option<VisibleTypeKind> {
        if self.struct_env.contains_key(&id) {
            return Some(VisibleTypeKind::Struct);
        }
        self.enum_env
            .contains_key(&id)
            .then_some(VisibleTypeKind::Enum)
    }

    /// The resolved `(SymbolId, declared name, fields)` of the struct a
    /// projection spelling names in `current_module`, or `None` if it does not
    /// resolve to a visible struct.
    pub(crate) fn projection_struct_fields(
        &self,
        current_module: &[String],
        type_name: &str,
    ) -> Option<(SymbolId, &str, &Vec<FieldEntry>)> {
        let id = self.resolve_struct_id_from_projection(current_module, type_name)?;
        let name = self.type_decl_names.get(&id)?.as_str();
        let fields = self.struct_env.get(&id)?;
        Some((id, name, fields))
    }

    #[must_use]
    pub fn new() -> Self {
        Self {
            struct_env: HashMap::new(),
            struct_decl_modules: HashMap::new(),
            type_decl_names: HashMap::new(),
            type_decl_ids: HashMap::new(),
            local_type_decl_ids: HashMap::new(),
            archived_local_type_decl_ids: HashMap::new(),
            local_type_decl_spans: HashMap::new(),
            struct_visibility: HashMap::new(),
            struct_type_params: HashMap::new(),
            struct_generic_names: HashMap::new(),
            method_scheme_env: HashMap::new(),
            method_scheme_variants: HashMap::new(),
            method_variant_spans: HashMap::new(),
            aspect_method_variants: HashMap::new(),
            array_method_scheme_env: HashMap::new(),
            array_method_scheme_variants: HashMap::new(),
            generic_method_schemes_by_span: HashMap::new(),
            generic_method_aspect_arguments: HashMap::new(),
            method_receivers_by_span: HashMap::new(),
            method_aspects_by_span: HashMap::new(),
            record_method_definition_spans: HashMap::new(),
            record_method_aspect_arguments: HashMap::new(),
            type_param_bounds: HashMap::new(),
            type_param_aspect_arguments: HashMap::new(),
            neg_type_param_bounds: HashMap::new(),
            type_param_record_kinds: HashMap::new(),
            type_param_row_kinds: HashMap::new(),
            fun_bounds: HashMap::new(),
            neg_fun_bounds: HashMap::new(),
            fun_record_kinds: HashMap::new(),
            fun_projection_tail_constraints: HashMap::new(),
            fun_open_row_params: HashMap::new(),
            fun_assoc_eq_constraints: HashMap::new(),
            fun_aspect_arguments: HashMap::new(),
            struct_scope_stack: Vec::new(),
            local_type_ids: crate::identity::symbols::BlockLocalAllocator::new(),
            method_env: HashMap::new(),
            method_receiver_env: HashMap::new(),
            inherent_methods: HashSet::new(),
            array_method_env: HashMap::new(),
            array_method_receiver_env: HashMap::new(),
            record_method_scheme_variants: HashMap::new(),
            record_method_receiver_env: HashMap::new(),
            enum_env: HashMap::new(),
            variant_declaring_enums: HashMap::new(),
            enum_decl_modules: HashMap::new(),
            aspects: HashMap::new(),
            implicit_aspect: None,
            symbolic_named_aspects: HashMap::new(),
            impl_aspect_env: HashMap::new(),
            erased_impls: HashMap::new(),
            erased_negatives: HashMap::new(),
            unconditional_ownership_impls: HashSet::new(),
            uncertain_ownership_impls: HashSet::new(),
            ownership_rules: HashMap::new(),
            conditional_impl_bounds: HashMap::new(),
            bare_impl_bounds: HashMap::new(),
            record_impl_bounds: HashMap::new(),
            array_impl_bounds: HashMap::new(),
            neg_conditional_impl_bounds: HashMap::new(),
            bare_neg_impl_bounds: HashMap::new(),
            array_neg_impl_bounds: HashMap::new(),
            neg_impl_env: HashMap::new(),
            symbols: Rc::new(HashMap::new()),
            scopes: Rc::new(HashMap::new()),
            impl_assoc_types: HashMap::new(),
            impl_assoc_types_at: HashMap::new(),
            generic_impl_assoc_types: HashMap::new(),
            impl_origins: HashMap::new(),
        }
    }

    /// Give this registry the global symbol table and import scopes it needs to
    /// resolve impl target/aspect names to ids (see `impl_aspect_env`'s doc). Set once,
    /// right after `build_registry` constructs a fresh registry for a module; cheap to
    /// call repeatedly (an `Rc` clone, not a deep copy of either map).
    pub fn set_symbol_resolution(
        &mut self,
        symbols: Rc<crate::identity::symbols::SymbolMap>,
        scopes: Rc<HashMap<Vec<String>, ModuleScope>>,
    ) {
        self.symbols = symbols;
        self.scopes = scopes;
    }

    /// Resolve a type-position name (an impl's target type or aspect name) to its
    /// declaring `SymbolId`, from `current_module`'s point of view. Mirrors
    /// `reference_resolver::resolve_name`'s precedence for expression `Ident`s — local
    /// declaration, then explicit import, then glob imports (user tier before std) —
    /// applied to type positions, which have no resolver of their own otherwise.
    /// `None` if `name` isn't visible in `current_module` at all (or symbol resolution
    /// hasn't been wired up — the single-program/no-resolver path, if it's ever used
    /// with this registry, degrades to no impl-aspect tracking rather than panicking).
    fn resolve_type_position_id(&self, current_module: &[String], name: &str) -> Option<SymbolId> {
        if let Some(id) =
            self.symbols
                .get(&(current_module.to_vec(), Namespace::Type, name.to_string()))
        {
            return Some(*id);
        }
        let scope = self.scopes.get(current_module)?;
        if let Some(binding) = scope.explicit.get(&(Namespace::Type, name.to_string())) {
            return Some(binding.symbol_id);
        }
        let mut std_hit = None;
        for (tier, glob_module) in &scope.globs {
            if let Some(id) = resolve_name_provided_by_module(
                glob_module,
                name,
                Namespace::Type,
                &self.symbols,
                &self.scopes,
            ) {
                match tier {
                    GlobTier::User => return Some(id),
                    GlobTier::Std => std_hit = std_hit.or(Some(id)),
                }
            }
        }
        if let Some(id) = std_hit {
            return Some(id);
        }

        // A qualified annotation can name an imported module handle. Resolve that
        // handle (including aliases), then consult either the module's declaration
        // table or its re-export surface. This mirrors ordinary module-path lookup:
        // `facade::Token` is valid when `facade` re-exports `Token` from another
        // module, even though no `(facade, Token)` declaration exists in `symbols`.
        let (prefix, short_name) = Self::split_qualified_type_name(name)?;
        let (first, rest) = prefix.split_first()?;

        // `root`/`self`/`super` are reserved path roots, not ordinary imported module
        // handles bound in `scope.explicit` -- mirror `path_normalizer::try_resolve_path`'s
        // handling of the same keywords for expression paths (#659).
        if first == "root" || first == "self" || first == "super" {
            return self.reserved_root_binding(current_module, name).and_then(
                |(remainder, binding)| {
                    binding
                        .map(|(_, b)| b.symbol_id)
                        // Not explicitly imported under any alias -- fall back to
                        // resolving the bare declared name directly, as if the
                        // reserved prefix were stripped.
                        .or_else(|| self.resolve_type_position_id(current_module, remainder))
                },
            );
        }

        // `std::core` is in every module's scope without an import, so its explicit
        // path names its types too (`std::core::Option<i64>`), the same as the
        // expression-path form (spec.modules.std-core-auto-import.legality-1).
        if first == "std"
            && rest == ["core"]
            && !scope
                .explicit
                .contains_key(&(Namespace::Type, first.clone()))
        {
            return self
                .symbols
                .get(&(prefix.clone(), Namespace::Type, short_name.to_string()))
                .copied();
        }

        let binding = scope.explicit.get(&(Namespace::Type, first.clone()))?;
        if !matches!(
            binding.kind,
            crate::pipeline::name_resolution::name_resolver::BindingKind::Module
        ) {
            return None;
        }
        let mut module_path = binding.source_module.clone();
        module_path.extend_from_slice(rest);
        self.symbols
            .get(&(module_path.clone(), Namespace::Type, short_name.to_string()))
            .copied()
            .or_else(|| {
                self.scopes
                    .get(&module_path)
                    .and_then(|module_scope| {
                        module_scope
                            .re_exports
                            .get(&(Namespace::Type, short_name.to_string()))
                    })
                    .map(|binding| binding.symbol_id)
            })
    }

    /// Resolve a visible source spelling to the registry key used for its declaration.
    /// Registry maps are keyed by a declaration's original name, while a caller may use
    /// an import alias or a re-export path. Symbol identity bridges those spellings.
    fn visible_decl_name<T>(
        &self,
        current_module: &[String],
        spelling: &str,
        declarations: &HashMap<String, T>,
    ) -> Option<String> {
        if self.symbols.is_empty() {
            return declarations
                .contains_key(spelling)
                .then(|| spelling.to_string());
        }
        let id = self.resolve_type_position_id(current_module, spelling)?;
        self.symbols
            .iter()
            .find_map(|((_, namespace, name), candidate_id)| {
                (*namespace == Namespace::Type
                    && *candidate_id == id
                    && declarations.contains_key(name))
                .then(|| name.clone())
            })
    }

    /// Register a struct's fields under its declaration `SymbolId`. `name` is
    /// kept only for the reverse indices (`type_decl_names` / `type_decl_ids`)
    /// that serve rendering and the module-less runtime-reconstruction path.
    pub fn register_struct_fields(
        &mut self,
        owner: SymbolId,
        name: String,
        fields: Vec<FieldEntry>,
        declaring_module: Vec<String>,
        visibility: Visibility,
    ) {
        self.struct_env.insert(owner, fields);
        self.struct_decl_modules.insert(owner, declaring_module);
        self.struct_visibility.insert(owner, visibility);
        let shadowed_decl = self.type_decl_ids.insert(name.clone(), owner);
        self.type_decl_names.insert(owner, name);
        if let Some(scope) = self.struct_scope_stack.last_mut() {
            scope.push(ScopedType {
                id: owner,
                shadowed_decl,
                shadowed_local: None,
            });
        }
    }

    /// Register a block-local struct declaration — one the name resolver never
    /// assigned a top-level `(module, name)` symbol. A fresh synthetic id is
    /// minted; the bare-name index makes it reachable within the enclosing
    /// `push_struct_scope` / `pop_struct_scope` bracket.
    pub fn register_local_struct_fields(
        &mut self,
        name: String,
        fields: Vec<FieldEntry>,
        declaring_module: Vec<String>,
        visibility: Visibility,
        decl_span: Span,
    ) -> SymbolId {
        let owner = self.fresh_local_type_id();
        self.local_type_decl_spans.insert(owner, decl_span);
        self.register_struct_fields(owner, name.clone(), fields, declaring_module, visibility);
        let shadowed_local = self.local_type_decl_ids.insert(name.clone(), owner);
        if let Some(entry) = self
            .struct_scope_stack
            .last_mut()
            .and_then(|scope| scope.last_mut())
        {
            entry.shadowed_local = shadowed_local;
        }
        self.archived_local_type_decl_ids
            .entry(name)
            .or_default()
            .push(owner);
        owner
    }

    /// The ids of every block-local type registered under `name` in this registry, in no
    /// particular order. Unlike [`archived_local_type_ids`](Self::archived_local_type_ids) this
    /// includes the types merged in from dependency modules, so a test can check that they kept
    /// distinct ids (metel-core#1546).
    #[cfg(test)]
    pub(crate) fn block_local_ids_named(&self, name: &str) -> Vec<SymbolId> {
        self.type_decl_names
            .iter()
            .filter(|(id, declared)| {
                matches!(id, SymbolId::BlockLocal(_)) && declared.as_str() == name
            })
            .map(|(id, _)| *id)
            .collect()
    }

    /// The archived block-local struct or record named `name` that was declared at `decl_span`,
    /// when there is exactly one.
    ///
    /// A declaration is identified by where it was written. Its name and field names are not
    /// enough: two local types in one module can share both and differ only in their field types
    /// (metel-core#1553), or in being a `struct` and a `record` with no fields at all
    /// (metel-core#1555). `None` when no archived entry was declared there or several were (a
    /// declaration registered more than once).
    pub(crate) fn archived_local_type_id_declared_at(
        &self,
        name: &str,
        decl_span: &Span,
    ) -> Option<SymbolId> {
        let mut matches = self
            .archived_local_type_ids(name)
            .iter()
            .copied()
            .filter(|id| self.local_type_decl_spans.get(id) == Some(decl_span));
        let only = matches.next()?;
        matches.next().is_none().then_some(only)
    }

    /// Identity-only fallback for construction; ordinary lexical name
    /// resolution deliberately does not consult this archived index.
    pub(crate) fn archived_local_type_ids(&self, name: &str) -> &[SymbolId] {
        self.archived_local_type_decl_ids
            .get(name)
            .map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn struct_visibility_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Visibility> {
        self.struct_visibility
            .get(&self.resolve_type_key_broad(current_module, name)?)
    }

    pub fn push_struct_scope(&mut self) {
        self.struct_scope_stack.push(Vec::new());
    }

    pub fn pop_struct_scope(&mut self) {
        if let Some(scoped) = self.struct_scope_stack.pop() {
            // Undo in reverse, so a name declared twice in one scope unwinds to what the
            // enclosing scope had.
            for ScopedType {
                id,
                shadowed_decl,
                shadowed_local,
            } in scoped.into_iter().rev()
            {
                // Keep the id-keyed declaration metadata after lexical lookup
                // ends.  Runtime generic-body reconstruction can receive a
                // value of this block-local type later, carrying the synthetic
                // id on `Type::Named`; deleting the metadata here made the
                // record look like an ordinary struct at the call site
                // (#1307).  Only the bare-name indexes are scope-local.
                if let Some(name) = self.type_decl_names.get(&id).cloned() {
                    if self.type_decl_ids.get(&name) == Some(&id) {
                        match shadowed_decl {
                            Some(outer) => self.type_decl_ids.insert(name.clone(), outer),
                            None => self.type_decl_ids.remove(&name),
                        };
                    }
                    if self.local_type_decl_ids.get(&name) == Some(&id) {
                        match shadowed_local {
                            Some(outer) => self.local_type_decl_ids.insert(name, outer),
                            None => self.local_type_decl_ids.remove(&name),
                        };
                    }
                }
            }
        }
    }

    /// `owner`: the target type's `SymbolId` (metel-core#1124). Callers resolve
    /// it once via [`resolve_type_id`](Self::resolve_type_id) before registering.
    /// `inherent` says whether an inherent block declares the method: such an entry is never
    /// replaced by an aspect implementation's method of the same name, whatever the order the
    /// blocks are registered in (metel-core#2479).
    pub fn register_method(
        &mut self,
        owner: SymbolId,
        method_name: String,
        fun_ty: InferType,
        inherent: bool,
    ) {
        if !self.claim_method_slot(owner, &method_name, inherent) {
            return;
        }
        self.method_env
            .entry(owner)
            .or_default()
            .insert(method_name, fun_ty);
    }

    /// Whether a registration of `owner`'s `method_name` may write its slot: always for an inherent
    /// method (which then owns the slot), and for an aspect's only while no inherent method owns it.
    fn claim_method_slot(&mut self, owner: SymbolId, method_name: &str, inherent: bool) -> bool {
        let key = (owner, method_name.to_string());
        if inherent {
            self.inherent_methods.insert(key);
            true
        } else {
            !self.inherent_methods.contains(&key)
        }
    }

    /// Whether an inherent block of `owner` declares `method_name`.
    #[must_use]
    pub fn has_inherent_method(&self, owner: SymbolId, method_name: &str) -> bool {
        self.inherent_methods
            .contains(&(owner, method_name.to_string()))
    }

    /// `owner`: see [`register_method`](Self::register_method)'s doc.
    pub fn register_method_receiver(
        &mut self,
        owner: SymbolId,
        method_name: String,
        receiver_kind: ReceiverKind,
        inherent: bool,
    ) {
        if !inherent
            && self
                .inherent_methods
                .contains(&(owner, method_name.clone()))
        {
            return;
        }
        self.method_receiver_env
            .entry(owner)
            .or_default()
            .insert(method_name, receiver_kind);
    }

    pub(super) fn register_definition_receiver(&mut self, span: Span, receiver: ReceiverKind) {
        self.method_receivers_by_span.insert(span, receiver);
    }

    pub(crate) fn definition_receiver(&self, span: &Span) -> Option<&ReceiverKind> {
        self.method_receivers_by_span.get(span)
    }

    pub(super) fn register_definition_aspect(&mut self, span: Span, aspect: SymbolId) {
        self.method_aspects_by_span.insert(span, aspect);
    }

    pub(crate) fn definition_aspect(&self, span: &Span) -> Option<SymbolId> {
        self.method_aspects_by_span.get(span).copied()
    }

    pub(crate) fn register_record_method_aspect_arguments(
        &mut self,
        method_span: Span,
        arguments: Vec<Type>,
    ) {
        self.record_method_aspect_arguments
            .insert(method_span, arguments);
    }

    /// The aspect arguments of the record-target impl the method declared at `method_span` belongs to.
    #[must_use]
    pub(crate) fn record_method_aspect_arguments(&self, method_span: &Span) -> Option<&[Type]> {
        self.record_method_aspect_arguments
            .get(method_span)
            .map(Vec::as_slice)
    }

    /// The declaration spans of the record-target candidates for `method`, aligned with
    /// `record_method_scheme_variants_for`.
    #[must_use]
    pub(crate) fn record_method_definition_spans_for(&self, method: &str) -> &[Span] {
        self.record_method_definition_spans
            .get(method)
            .map_or(&[], Vec::as_slice)
    }

    pub(crate) fn record_method_definition(
        &self,
        method: &str,
        candidate: &ArrayMethodSchemeVariant,
    ) -> Option<&Span> {
        let index = self
            .record_method_scheme_variants_for(method)
            .iter()
            .position(|registered| std::ptr::eq(registered, candidate))?;
        self.record_method_definition_spans.get(method)?.get(index)
    }

    pub fn register_array_method(&mut self, method_name: String, fun_ty: InferType) {
        self.array_method_env.insert(method_name, fun_ty);
    }

    pub fn register_array_method_receiver(
        &mut self,
        method_name: String,
        receiver_kind: ReceiverKind,
    ) {
        self.array_method_receiver_env
            .insert(method_name, receiver_kind);
    }

    pub fn register_struct_type_params(&mut self, owner: SymbolId, type_params: Vec<TypeVar>) {
        self.struct_type_params.insert(owner, type_params);
    }

    pub fn register_struct_generic_names(&mut self, owner: SymbolId, param_names: Vec<String>) {
        self.struct_generic_names.insert(owner, param_names);
    }

    pub fn register_type_param_aspect_arguments(
        &mut self,
        owner: SymbolId,
        arguments: AspectTypeArguments,
    ) {
        self.type_param_aspect_arguments.insert(owner, arguments);
    }

    #[must_use]
    pub fn type_param_aspect_arguments_for(
        &self,
        module: &[String],
        name: &str,
    ) -> Option<&AspectTypeArguments> {
        self.type_param_aspect_arguments
            .get(&self.resolve_type_key_broad(module, name)?)
    }

    /// The aspect arguments the bounds of the type registered under `id` name (`struct Box<T: Conv<i64>>`), keyed
    /// by its type parameters.
    #[must_use]
    pub fn type_param_aspect_arguments_by_id(&self, id: SymbolId) -> Option<&AspectTypeArguments> {
        self.type_param_aspect_arguments.get(&id)
    }

    /// The declared generic parameter names of the struct or enum registered under `id`.
    #[must_use]
    pub fn struct_generic_names_by_id(&self, id: SymbolId) -> Option<&Vec<String>> {
        self.struct_generic_names.get(&id)
    }

    /// The declared bounds on each type parameter of the type registered under `id`.
    #[must_use]
    pub fn type_param_bounds_by_id(&self, id: SymbolId) -> Option<&Vec<Vec<GenericBound>>> {
        self.type_param_bounds.get(&id)
    }

    /// The declared negative bounds on each type parameter of the type registered under `id`.
    #[must_use]
    pub fn neg_type_param_bounds_by_id(&self, id: SymbolId) -> Option<&Vec<Vec<GenericBound>>> {
        self.neg_type_param_bounds.get(&id)
    }

    /// Which type parameters of the type registered under `id` are record-kinded.
    #[must_use]
    pub fn type_param_record_kinds_by_id(&self, id: SymbolId) -> Option<&Vec<bool>> {
        self.type_param_record_kinds.get(&id)
    }

    #[must_use]
    pub fn struct_generic_names_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<String>> {
        self.struct_generic_names
            .get(&self.resolve_type_key(current_module, name)?)
    }

    /// `owner`: see [`register_method`](Self::register_method)'s doc.
    pub fn register_method_scheme(
        &mut self,
        owner: SymbolId,
        method_name: String,
        scheme: TypeScheme,
        struct_tvars: Vec<TypeVar>,
    ) {
        self.method_scheme_env
            .entry(owner)
            .or_default()
            .insert(method_name, (scheme, struct_tvars));
    }

    /// `type_name` is resolved from `current_module`'s scope, falling back to
    /// the bare-name index when it can't be named there (metel-core#1124) --
    /// the same [`resolve_type_key_broad`](Self::resolve_type_key_broad)
    /// fallback `struct_fields`/`enum_info` already use.
    #[must_use]
    pub fn method_scheme_for(
        &self,
        current_module: &[String],
        type_name: &str,
        method_name: &str,
    ) -> Option<&(TypeScheme, Vec<TypeVar>)> {
        self.method_scheme_env
            .get(&self.resolve_type_key_broad(current_module, type_name)?)?
            .get(method_name)
    }

    /// The method scheme registered under the declaration `owner` itself (see
    /// [`method_scheme_for`](Self::method_scheme_for) for the spelling-keyed form).
    #[must_use]
    pub fn method_scheme_by_id(
        &self,
        owner: SymbolId,
        method_name: &str,
    ) -> Option<&(TypeScheme, Vec<TypeVar>)> {
        self.method_scheme_env.get(&owner)?.get(method_name)
    }

    /// Push a variant method scheme (RFC-0036 §3.1 multi-impl dispatch).
    /// `owner`: see [`register_method`](Self::register_method)'s doc.
    pub fn register_method_scheme_variant(
        &mut self,
        owner: SymbolId,
        method_name: String,
        scheme: TypeScheme,
        struct_tvars: Vec<TypeVar>,
        aspect_name: Option<String>,
        method_span: Span,
    ) {
        self.generic_method_schemes_by_span
            .insert(method_span.clone(), scheme.clone());
        self.method_variant_spans
            .entry(owner)
            .or_default()
            .entry(method_name.clone())
            .or_default()
            .push(method_span);
        self.method_scheme_variants
            .entry(owner)
            .or_default()
            .entry(method_name)
            .or_default()
            .push((scheme, struct_tvars, aspect_name));
    }

    pub fn register_aspect_method_variant(
        &mut self,
        owner: SymbolId,
        method_name: String,
        variant: AspectMethodVariant,
    ) {
        let variants = self
            .aspect_method_variants
            .entry(owner)
            .or_default()
            .entry(method_name)
            .or_default();
        // The module-level pass and the inference of the impl's body both record a module impl's methods.
        if !variants
            .iter()
            .any(|existing| existing.span == variant.span)
        {
            variants.push(variant);
        }
    }

    /// Every aspect implementation's method named `method_name` on `owner`, whether or not they
    /// compete.
    #[must_use]
    pub fn aspect_method_variants(
        &self,
        owner: SymbolId,
        method_name: &str,
    ) -> &[AspectMethodVariant] {
        self.aspect_method_variants
            .get(&owner)
            .and_then(|methods| methods.get(method_name))
            .map_or(&[][..], Vec::as_slice)
    }

    /// The impls of one aspect, for different type arguments, that provide `method_name` on `owner`; empty
    /// unless there are at least two, which is when a call by name no longer says which one it means.
    #[must_use]
    pub fn competing_aspect_methods(
        &self,
        owner: SymbolId,
        method_name: &str,
    ) -> &[AspectMethodVariant] {
        let variants = self
            .aspect_method_variants
            .get(&owner)
            .and_then(|methods| methods.get(method_name))
            .map_or(&[][..], Vec::as_slice);
        let competing = variants.iter().enumerate().any(|(index, variant)| {
            variants
                .iter()
                .skip(index + 1)
                .any(|other| other.aspect == variant.aspect && other.arguments != variant.arguments)
        });
        if competing { variants } else { &[] }
    }

    pub fn register_array_method_scheme(
        &mut self,
        method_name: String,
        scheme: TypeScheme,
        element_tvars: Vec<TypeVar>,
    ) {
        self.array_method_scheme_env
            .insert(method_name, (scheme, element_tvars));
    }

    #[must_use]
    pub fn array_method_scheme_for(
        &self,
        method_name: &str,
    ) -> Option<&(TypeScheme, Vec<TypeVar>)> {
        self.array_method_scheme_env.get(method_name)
    }

    pub fn register_array_method_scheme_variant(
        &mut self,
        method_name: String,
        scheme: TypeScheme,
        element_tvars: Vec<TypeVar>,
        aspect_name: Option<String>,
        method_span: Span,
    ) {
        self.generic_method_schemes_by_span
            .insert(method_span, scheme.clone());
        self.array_method_scheme_variants
            .entry(method_name)
            .or_default()
            .push((scheme, element_tvars, aspect_name));
    }

    /// Return the exact scheme inferred for one generic method declaration.
    #[must_use]
    pub fn generic_method_scheme_for_decl(&self, method_span: &Span) -> Option<&TypeScheme> {
        self.generic_method_schemes_by_span.get(method_span)
    }

    /// All registered schemes for `method_name` on a structural array target
    /// (issue #272) -- unlike `array_method_scheme_for`'s single slot (last
    /// registration wins), this returns every candidate so a caller can pick
    /// the one whose bounds the concrete element type actually satisfies.
    #[must_use]
    pub fn array_method_scheme_variants_for(
        &self,
        method_name: &str,
    ) -> &[ArrayMethodSchemeVariant] {
        self.array_method_scheme_variants
            .get(method_name)
            .map_or(&[], Vec::as_slice)
    }

    /// All registered schemes for `(type_name, method_name)` on a generic
    /// struct/enum target (issue #272) -- see
    /// `array_method_scheme_variants_for`'s doc for why a caller needs the
    /// full list rather than `method_scheme_for`'s single slot. `type_name`
    /// is resolved the same broad, `current_module`-first way as
    /// `method_scheme_for` (metel-core#1124).
    #[must_use]
    pub fn method_scheme_variants_for(
        &self,
        current_module: &[String],
        type_name: &str,
        method_name: &str,
    ) -> &[MethodSchemeVariant] {
        let Some(owner) = self.resolve_type_key_broad(current_module, type_name) else {
            return &[];
        };
        self.method_scheme_variants
            .get(&owner)
            .and_then(|m| m.get(method_name))
            .map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn method_scheme_variants_by_id(
        &self,
        owner: SymbolId,
        method_name: &str,
    ) -> &[MethodSchemeVariant] {
        self.method_scheme_variants
            .get(&owner)
            .and_then(|methods| methods.get(method_name))
            .map_or(&[], Vec::as_slice)
    }

    /// Record the aspect arguments of a generic target's impl method (RFC-0228, #2488).
    pub fn register_generic_method_aspect_arguments(
        &mut self,
        method_span: Span,
        arguments: Vec<InferType>,
    ) {
        self.generic_method_aspect_arguments
            .insert(method_span, arguments);
    }

    /// The aspect arguments of a generic target's impl method, over the target's type variables.
    #[must_use]
    pub fn generic_method_aspect_arguments(&self, method_span: &Span) -> Option<&[InferType]> {
        self.generic_method_aspect_arguments
            .get(method_span)
            .map(Vec::as_slice)
    }

    #[must_use]
    pub fn method_variant_spans_by_id(&self, owner: SymbolId, method_name: &str) -> &[Span] {
        self.method_variant_spans
            .get(&owner)
            .and_then(|methods| methods.get(method_name))
            .map_or(&[], Vec::as_slice)
    }

    /// The declaration spans of `method_scheme_variants_for`'s variants, index for index.
    #[must_use]
    pub fn method_variant_spans_for(
        &self,
        current_module: &[String],
        type_name: &str,
        method_name: &str,
    ) -> &[Span] {
        let Some(owner) = self.resolve_type_key_broad(current_module, type_name) else {
            return &[];
        };
        self.method_variant_spans
            .get(&owner)
            .and_then(|m| m.get(method_name))
            .map_or(&[], Vec::as_slice)
    }

    /// metel-core#1908, #1970: a positive impl written in a block body (`extend L: Copy;`, `extend L: Marker;`,
    /// or the one a block-local `copy struct` or `derives A` stands for, RFC-0207) for a block-local type. The
    /// module-level registration pass sees only module declarations, so the impl was accepted but never recorded,
    /// and the local type neither satisfied the aspect's bounds nor was `Copy`. Called when the block's
    /// declarations are hoisted, with the local type in scope: it records the impl under the local type's id,
    /// unconditionally or with the impl's bounds on the type's parameters, as the module-level pass does. An impl
    /// that names aspect type arguments or associated types, and a negative impl, are not recorded here.
    pub fn register_local_aspect_impl(
        &mut self,
        module: &[String],
        ib: &crate::data::ast::ImplBlock,
    ) {
        use super::registry::{
            collect_negative_type_param_bounds, collect_type_param_bounds,
            impl_generics_with_row_aliases, synth_generics_for_impl,
            type_expr_to_infer_for_registry,
        };
        use crate::data::ast::{Polarity, TypeExpr};
        let (Some(aspect), TypeExpr::Named(name, target_args, _)) =
            (ib.aspect_name.as_deref(), &ib.target_type)
        else {
            return;
        };
        let Some(id) = self.local_type_decl_ids.get(name).copied() else {
            return;
        };
        self.register_erased_impl(module, ib);
        let generic_names = self
            .struct_generic_names_by_id(id)
            .cloned()
            .unwrap_or_default();
        if let Some(aspect_id) = self.resolve_type_id(module, aspect) {
            self.record_nominal_ownership_candidate(module, ib, aspect_id, Some(id));
        }
        let (pos_bounds, neg_bounds) = if generic_names.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let synth = synth_generics_for_impl(
                &generic_names,
                &impl_generics_with_row_aliases(ib, &generic_names),
            );
            (
                collect_type_param_bounds(&synth, ib.where_clause.as_ref()),
                collect_negative_type_param_bounds(&synth, ib.where_clause.as_ref()),
            )
        };
        let conditional =
            pos_bounds.iter().any(|b| !b.is_empty()) || neg_bounds.iter().any(|b| !b.is_empty());
        let concrete = |types: &[TypeExpr], registry: &Self| -> Vec<Type> {
            types
                .iter()
                .filter_map(|te| {
                    match type_expr_to_infer_for_registry(te, &HashMap::new(), registry, module) {
                        InferType::Concrete(t) => Some(t),
                        InferType::Named(n, ..) => {
                            Some(Type::Named(n, vec![], crate::data::types::NominalId::NONE))
                        }
                        _ => None,
                    }
                })
                .collect()
        };
        if ib.polarity == Polarity::Negative {
            // A negative impl that names the aspect's arguments removes that one identity, which the
            // instance tables decide (`erased_negatives`); the aspect stays for the type's other impls.
            if !ib.aspect_type_args.is_empty() {
                return;
            }
            // A negative impl (RFC-0081): conditional on the target's parameters, or for one instantiation.
            if !ib.generics.is_empty() {
                self.neg_conditional_impl_bounds
                    .entry((id, aspect.to_string()))
                    .or_default()
                    .push((pos_bounds, neg_bounds));
                return;
            }
            let target_types = concrete(target_args, self);
            self.neg_impl_env
                .entry((id, aspect.to_string()))
                .or_default()
                .push(target_types);
            return;
        }
        self.impl_origins
            .entry((id, aspect.to_string()))
            .or_insert(if ib.from_clause {
                ImplOrigin::Derived
            } else {
                ImplOrigin::Written(ib.span.clone())
            });
        let type_args = concrete(&ib.aspect_type_args, self);
        if conditional {
            self.conditional_impl_bounds
                .entry((id, aspect.to_string()))
                .or_default()
                .push((pos_bounds, neg_bounds));
        } else {
            self.register_aspect_impl_by_id(id, aspect, type_args);
        }
        // Associated types are bound for a target that is not generic, as at module level.
        if generic_names.is_empty() && !ib.assoc_type_defs.is_empty() {
            let mut bindings = HashMap::new();
            for def in &ib.assoc_type_defs {
                let inferred = super::conversions::type_expr_to_infer_with_self(&def.ty, name);
                let span = Span::new(0, 0, "");
                if let Ok(ty) = super::conversions::infer_type_to_type(&inferred, &span) {
                    bindings.insert(def.name.clone(), ty);
                }
            }
            if !bindings.is_empty() {
                let arguments = concrete(&ib.aspect_type_args, self);
                self.register_impl_assoc_types(module, name, aspect, arguments, bindings);
            }
        }
    }

    /// Register the conditional impl bounds for a `(target_id, aspect)` key (RFC-0036).
    pub fn register_conditional_impl_bounds(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        let Some(target_id) = self.resolve_type_position_id(current_module, target) else {
            return;
        };
        self.conditional_impl_bounds
            .entry((target_id, aspect.to_string()))
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    /// Register a generic negative impl (RFC-0081): one conditional entry keyed by
    /// the target type head. Empty bound vectors represent an unconditional blanket
    /// negative impl such as `impl<T> !Aspect for Foo<T> {}`; non-empty vectors carry
    /// inline/where bounds for the target's type parameters.
    pub fn register_neg_conditional_impl_bounds(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        let Some(target_id) = self.resolve_type_position_id(current_module, target) else {
            return;
        };
        self.neg_conditional_impl_bounds
            .entry((target_id, aspect.to_string()))
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    pub fn register_bare_impl_bounds(
        &mut self,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        self.bare_impl_bounds
            .entry(aspect.to_string())
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    pub fn register_record_impl_bounds(
        &mut self,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        self.record_impl_bounds
            .entry(aspect.to_string())
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    /// Whether `ty` is a type a record-target impl can apply to: an anonymous row. RFC-0243
    /// (metel-core#2138): no nominal value, a struct or a residual of one, ever matches.
    pub(crate) fn is_record_kinded(ty: &InferType) -> bool {
        matches!(
            ty,
            InferType::Record(_)
                | InferType::RowView(_)
                | InferType::RowExtend { .. }
                | InferType::Concrete(Type::SymbolicRow { .. })
        )
    }

    pub fn register_symbolic_named_aspects(&mut self, name: String, aspects: HashSet<String>) {
        self.symbolic_named_aspects.insert(name, aspects);
    }

    pub(crate) fn type_contains_symbolic_parameters(&self, ty: &Type) -> bool {
        match ty {
            Type::Named(name, args, _) => {
                self.symbolic_named_aspects.contains_key(name)
                    || args
                        .iter()
                        .any(|arg| self.type_contains_symbolic_parameters(arg))
            }
            Type::Record(fields) => fields
                .iter()
                .any(|(_, field)| self.type_contains_symbolic_parameters(field)),
            Type::OpenRecord { .. } | Type::SymbolicRow { .. } => true,
            Type::Residual { brand, fields, .. } => {
                self.symbolic_named_aspects.contains_key(brand)
                    || fields
                        .iter()
                        .any(|(_, field)| self.type_contains_symbolic_parameters(field))
            }
            Type::Array(inner)
            | Type::SizedArray(inner, _)
            | Type::Reference(inner)
            | Type::MutReference(inner) => self.type_contains_symbolic_parameters(inner),
            Type::Fun(params, ret, ..) => {
                params
                    .iter()
                    .any(|param| self.type_contains_symbolic_parameters(param))
                    || self.type_contains_symbolic_parameters(ret)
            }
            Type::Dyn { type_args, .. } => type_args
                .iter()
                .any(|arg| self.type_contains_symbolic_parameters(arg)),
            _ => false,
        }
    }

    pub fn register_array_impl_bounds(
        &mut self,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        self.array_impl_bounds
            .entry(aspect.to_string())
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    pub fn register_neg_bare_impl_bounds(
        &mut self,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        self.bare_neg_impl_bounds
            .entry(aspect.to_string())
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    pub fn register_neg_array_impl_bounds(
        &mut self,
        aspect: &str,
        pos_bounds: Vec<Vec<GenericBound>>,
        neg_bounds: Vec<Vec<GenericBound>>,
    ) {
        self.array_neg_impl_bounds
            .entry(aspect.to_string())
            .or_default()
            .push((pos_bounds, neg_bounds));
    }

    /// Register a concrete negative impl (RFC-0060 §5 / issue #244): `impl !Aspect
    /// for Target`. `target_args` is the target's own concrete type-arg list
    /// (e.g. `[i64]` for `impl !Marker for Foo<i64> {}`).
    pub fn register_neg_impl(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        target_args: Vec<Type>,
    ) {
        let Some(target_id) = self.resolve_type_position_id(current_module, target) else {
            return;
        };
        self.neg_impl_env
            .entry((target_id, aspect.to_string()))
            .or_default()
            .push(target_args);
    }

    /// Whether the declaration of the nominal type `brand` grants `Copy` (derived, by `copy`, or conditionally for a
    /// generic type), whatever its arguments: the condition RFC-0211 rule 1 reads before looking at the fields.
    fn brand_grants_copy(&self, current_module: &[String], brand: &str) -> bool {
        let Some(id) = self.resolve_type_key_broad(current_module, brand) else {
            return false;
        };
        let key = (id, self.implicit_aspect_name().to_string());
        self.impl_aspect_env.contains_key(&key) || self.conditional_impl_bounds.contains_key(&key)
    }

    /// The answer RFC-0211 gives for a residual of a nominal brand, or `None` where the existing rules decide
    /// (`Send` and `Sync` by field composition, `Deinit` by its own dispatch, a residual of a `record`).
    ///
    /// - `Copy`: the brand's declaration grants it and every present field is `Copy` (rule 1). A brand that grants
    ///   nothing satisfies nothing (rule 4), so its residual moves even when the remaining fields are `Copy`.
    /// - `Clone`: only the one `Copy` provides. A written or derived `Clone` of the whole type does not apply to a
    ///   residual (rules 2 and 3).
    /// - Any other aspect is not satisfied through an impl of the whole type (rules 2 and 3).
    fn residual_satisfies(
        &self,
        current_module: &[String],
        brand: &str,
        fields: &[(String, InferType)],
        aspect_name: &str,
        assumptions: &AspectAssumptions,
    ) -> Option<bool> {
        if aspect_name == "Send" || aspect_name == "Sync" || aspect_name == "Deinit" {
            return None;
        }
        let copy = self.implicit_aspect_name();
        let is_copy = self.is_copy_aspect(current_module, aspect_name);
        if !is_copy && aspect_name != "Clone" {
            // Another aspect: through a blanket impl that names no type, the ordinary rules decide.
            return self
                .bare_impl_bounds
                .contains_key(aspect_name)
                .then_some(())
                .map_or(Some(false), |()| None);
        }
        Some(
            self.brand_grants_copy(current_module, brand)
                && fields.iter().all(|(_, field)| {
                    self.infer_type_satisfies_aspect(current_module, field, copy, assumptions)
                }),
        )
    }

    /// Whether an explicit negative impl exists for this exact concrete instantiation
    /// (RFC-0060 §5 priority: a negative impl overrides a blanket positive impl).
    fn neg_impl_overrides(
        &self,
        target_id: SymbolId,
        aspect_name: &str,
        type_args: &[InferType],
    ) -> bool {
        // Stored concrete args are embedded for the comparison rather than the
        // query args being lowered: a query arg may be a type *variable*, which
        // has no `Type` form. Embedding makes such an arg simply compare
        // unequal, which is the right answer — a negative impl written for one
        // concrete instantiation says nothing about an abstract parameter.
        self.neg_impl_env
            .get(&(target_id, aspect_name.to_string()))
            .is_some_and(|entries| {
                entries.iter().any(|args| {
                    args.len() == type_args.len()
                        && args
                            .iter()
                            .zip(type_args)
                            .all(|(stored, queried)| &type_to_infer(stored) == queried)
                })
            })
    }

    /// Check one conditional impl entry: for each type-argument position, every
    /// positive bound aspect must be satisfied and every negative bound aspect must
    /// not be satisfied.
    fn check_conditional_entry(
        &self,
        current_module: &[String],
        type_args: &[InferType],
        pos_bounds: &[Vec<GenericBound>],
        neg_bounds: &[Vec<GenericBound>],
        assumptions: &AspectAssumptions,
    ) -> bool {
        for (i, arg) in type_args.iter().enumerate() {
            if let Some(required) = pos_bounds.get(i) {
                for bound in required {
                    let holds = match bound {
                        GenericBound::Aspect(aspect) => self.infer_type_satisfies_aspect(
                            current_module,
                            arg,
                            aspect,
                            assumptions,
                        ),
                        GenericBound::Row(row) => {
                            self.row_condition_holds(current_module, arg, row, false)
                        }
                        GenericBound::AllFields {
                            aspects, except, ..
                        } => {
                            self.all_fields_hold(current_module, arg, aspects, except, assumptions)
                        }
                    };
                    if !holds {
                        return false;
                    }
                }
            }
            if let Some(forbidden) = neg_bounds.get(i) {
                for bound in forbidden {
                    let violated = match bound {
                        GenericBound::Aspect(aspect) => self.infer_type_satisfies_aspect(
                            current_module,
                            arg,
                            aspect,
                            assumptions,
                        ),
                        // A forbidden row that cannot be shown absent is not
                        // satisfied either: see `row_condition_holds`.
                        GenericBound::Row(row) => {
                            !self.row_condition_holds(current_module, arg, row, true)
                        }
                        GenericBound::AllFields { .. } => false,
                    };
                    if violated {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// RFC-0123 `where ..R: A` as an impl condition: does every field of `arg`'s row
    /// outside `except` satisfy each aspect? A type with no known row does not.
    fn all_fields_hold(
        &self,
        current_module: &[String],
        arg: &InferType,
        aspects: &[String],
        except: &[String],
        assumptions: &AspectAssumptions,
    ) -> bool {
        if let InferType::Concrete(Type::SymbolicRow { field_aspects, .. }) = arg {
            return aspects.iter().all(|aspect| field_aspects.contains(aspect));
        }
        if let InferType::RowExtend { fields, tail } = arg {
            return fields
                .iter()
                .filter(|(label, _)| !except.contains(label))
                .all(|(_, ty)| {
                    aspects.iter().all(|aspect| {
                        self.infer_type_satisfies_aspect(current_module, ty, aspect, assumptions)
                    })
                })
                && self.all_fields_hold(current_module, tail, aspects, except, assumptions);
        }
        let Some(fields) = self.row_condition_fields(current_module, arg) else {
            return false;
        };
        fields
            .iter()
            .filter(|(label, _)| !except.contains(label))
            .all(|(_, field_ty)| {
                aspects.iter().all(|aspect| {
                    self.infer_type_satisfies_aspect(current_module, field_ty, aspect, assumptions)
                })
            })
    }

    /// RFC-0121 item 5 (`spec.types.generics.row-conditional-impls.legality-1`): does a
    /// row-conditional impl's condition hold for the type argument `arg`?
    ///
    /// `forbidden == false` evaluates a row bound `{ l: T, .. }`: every listed label is
    /// present (with an equal type when one is written), and a closed bound matches
    /// exactly. `forbidden == true` evaluates `!{ l, .. }`: no listed label is present.
    /// This is the same rule `check_positive_row_bound` / `check_negative_row_bound`
    /// apply to a bounded parameter, as a yes/no for impl selection.
    ///
    /// An `arg` whose fields are not known (still a type variable, or not a record)
    /// holds *neither* form: inside a generic body over an unconstrained row nothing
    /// entails either condition, so the impl is not visible there (legality-3).
    fn row_condition_holds(
        &self,
        current_module: &[String],
        arg: &InferType,
        row: &RowConstraint,
        forbidden: bool,
    ) -> bool {
        matches!(
            self.row_condition_check(current_module, arg, row, forbidden),
            RowConditionCheck::Satisfied
        )
    }

    /// Check a concrete receiver row and retain why a row condition failed.
    /// `Unknown` means no structural row is available yet (for example, an
    /// unbounded generic parameter); it does not count as satisfying either
    /// a positive or negative condition.
    #[must_use]
    fn symbolic_row_condition_check(
        &self,
        current_module: &[String],
        arg: &InferType,
        row: &RowConstraint,
        forbidden: bool,
    ) -> Option<RowConditionCheck> {
        if let InferType::Concrete(Type::SymbolicRow {
            excluded_labels,
            forbidden_fields,
            ..
        }) = arg
        {
            if forbidden
                && row.fields.iter().all(|field| {
                    excluded_labels.contains(&field.label)
                        || forbidden_fields.iter().any(|(label, ty)| {
                            label == &field.label
                                && ty.as_ref().is_some_and(|ty| {
                                    field.ty.as_ref().is_some_and(|expected| {
                                        type_to_infer(ty)
                                            == super::registry::type_expr_to_infer_for_registry(
                                                expected,
                                                &HashMap::new(),
                                                self,
                                                current_module,
                                            )
                                    })
                                })
                        })
                })
            {
                return Some(RowConditionCheck::Satisfied);
            }
            return Some(if !forbidden && row.open && row.fields.is_empty() {
                RowConditionCheck::Satisfied
            } else {
                RowConditionCheck::Unknown
            });
        }
        if let InferType::RowExtend { tail, .. } = arg
            && !row.open
            && !forbidden
            && matches!(tail.as_ref(), InferType::Concrete(Type::SymbolicRow { .. }))
        {
            return Some(RowConditionCheck::Unknown);
        }
        None
    }

    #[must_use]
    pub fn row_condition_check(
        &self,
        current_module: &[String],
        arg: &InferType,
        row: &RowConstraint,
        forbidden: bool,
    ) -> RowConditionCheck {
        if let Some(result) = self.symbolic_row_condition_check(current_module, arg, row, forbidden)
        {
            return result;
        }
        if let InferType::RowExtend { tail, .. } = arg
            && matches!(
                self.row_condition_check(current_module, tail, row, true),
                RowConditionCheck::Unknown
            )
            && (forbidden || !row.open)
        {
            return RowConditionCheck::Unknown;
        }
        let Some(fields) = self.row_condition_fields(current_module, arg) else {
            return RowConditionCheck::Unknown;
        };
        if !forbidden
            && let InferType::RowExtend { tail, .. } = arg
            && let InferType::Concrete(Type::SymbolicRow {
                excluded_labels, ..
            }) = tail.as_ref()
            && row.fields.iter().any(|required| {
                !fields.iter().any(|(label, _)| label == &required.label)
                    && !excluded_labels.contains(&required.label)
            })
        {
            return RowConditionCheck::Unknown;
        }
        let mut failures = Vec::new();
        let field_matches = |required: &RowConstraintField, actual: &InferType| {
            required.ty.as_ref().is_none_or(|expected| {
                *actual
                    == super::registry::type_expr_to_infer_for_registry(
                        expected,
                        &HashMap::new(),
                        self,
                        current_module,
                    )
            })
        };
        if forbidden {
            for required in &row.fields {
                if fields.iter().any(|(label, actual)| {
                    label == &required.label && field_matches(required, actual)
                }) {
                    failures.push(RowConditionFailure::ForbiddenLabelPresent {
                        label: required.label.clone(),
                    });
                }
            }
        } else {
            if !row.open {
                let unexpected: Vec<String> = fields
                    .iter()
                    .filter(|(label, _)| !row.fields.iter().any(|field| &field.label == label))
                    .map(|(label, _)| label.clone())
                    .collect();
                if !unexpected.is_empty() {
                    failures.push(RowConditionFailure::UnexpectedLabels { labels: unexpected });
                }
            }
            for required in &row.fields {
                match fields.iter().find(|(label, _)| label == &required.label) {
                    None => failures.push(RowConditionFailure::MissingLabel {
                        label: required.label.clone(),
                    }),
                    Some((_, actual)) if !field_matches(required, actual) => {
                        let expected = required.ty.as_ref().map_or_else(
                            || "<any type>".to_string(),
                            |ty| {
                                super::registry::type_expr_to_infer_for_registry(
                                    ty,
                                    &HashMap::new(),
                                    self,
                                    current_module,
                                )
                                .to_string()
                            },
                        );
                        failures.push(RowConditionFailure::IncompatibleFieldType {
                            label: required.label.clone(),
                            expected,
                            actual: actual.to_string(),
                        });
                    }
                    Some(_) => {}
                }
            }
        }
        if failures.is_empty() {
            RowConditionCheck::Satisfied
        } else {
            RowConditionCheck::Rejected(failures)
        }
    }

    /// The labelled fields a row condition is evaluated against: a record type's own,
    /// or a nominal record's (non-generic or instantiated). `None` when unknown.
    fn row_condition_fields(
        &self,
        current_module: &[String],
        arg: &InferType,
    ) -> Option<Vec<(String, InferType)>> {
        match arg {
            InferType::Concrete(Type::SymbolicRow { .. }) => Some(Vec::new()),
            InferType::Record(fields) | InferType::Residual { fields, .. } => Some(fields.clone()),
            InferType::RowExtend { fields, tail } => {
                let mut fields = fields.clone();
                fields.extend(self.row_condition_fields(current_module, tail)?);
                fields.sort_by(|(left, _), (right, _)| crate::data::types::label_cmp(left, right));
                Some(fields)
            }
            InferType::Named(name, args, nominal) => {
                // The value's own declaration identity, when it carries one, beats a name
                // lookup from `current_module`: a generic body in another module (`println`
                // in `std::core`, say) reconstructed for a record the caller declared cannot
                // see that record's name.
                let (id, templates) = if let Some(id) = nominal.get()
                    && let Some(templates) = self.struct_fields_by_id(id)
                {
                    (id, templates)
                } else {
                    let (id, _, templates) = self.projection_struct_fields(current_module, name)?;
                    (id, templates)
                };
                let mut subst = Substitution::new();
                if let Some(params) = self.struct_type_params_by_id(id) {
                    for (&tv, concrete) in params.iter().zip(args.iter()) {
                        subst.bind(tv, concrete.clone());
                    }
                }
                let mut fields: Vec<(String, InferType)> = templates
                    .iter()
                    .map(|f| (f.name.clone(), subst.apply(&f.ty)))
                    .collect();
                fields.sort_by(|a, b| crate::data::types::label_cmp(&a.0, &b.0));
                Some(fields)
            }
            _ => None,
        }
    }

    /// RFC-0254 (row-extraction legality-1): `..T` of a known type. A struct's row is its public
    /// fields in every module (a `record`'s, all of them, until #2138); a reference's, its
    /// referent's; a primitive's, an enum's, an array's or a function's, empty. `None` while the
    /// source is still unknown.
    fn extracted_row_fields(
        &self,
        current_module: &[String],
        source: &InferType,
    ) -> Option<Vec<(String, InferType)>> {
        match source {
            InferType::Reference(inner) | InferType::MutReference(inner) => {
                self.extracted_row_fields(current_module, inner)
            }
            InferType::Concrete(ty) if ty.is_numeric() => Some(Vec::new()),
            InferType::Never
            | InferType::Fun(..)
            | InferType::Array(_)
            | InferType::SizedArray(..)
            | InferType::Concrete(
                Type::Boolean
                | Type::Str
                | Type::Char
                | Type::Never
                | Type::Array(_)
                | Type::SizedArray(..)
                | Type::Fun(..),
            ) => Some(Vec::new()),
            InferType::Named(name, _, nominal) => {
                let id = nominal
                    .get()
                    .filter(|id| self.struct_fields_by_id(*id).is_some())
                    .or_else(|| {
                        self.projection_struct_fields(current_module, name)
                            .map(|(id, _, _)| id)
                    });
                let Some(id) = id else {
                    return matches!(
                        self.visible_type_kind(current_module, name),
                        Some(VisibleTypeKind::Enum)
                    )
                    .then(Vec::new);
                };
                let fields = self.row_condition_fields(current_module, source)?;
                let public: Vec<&str> = self
                    .struct_fields_by_id(id)?
                    .iter()
                    .filter(|f| f.visibility == Visibility::Public)
                    .map(|f| f.name.as_str())
                    .collect();
                Some(
                    fields
                        .into_iter()
                        .filter(|(label, _)| public.contains(&label.as_str()))
                        .collect(),
                )
            }
            _ => self.row_condition_fields(current_module, source),
        }
    }

    /// Resolve row projections only after their source record is known.
    pub(crate) fn resolve_row_views(&self, module: &[String], ty: &InferType) -> InferType {
        let resolve = |ty: &InferType| self.resolve_row_views(module, ty);
        match ty {
            InferType::RowView(source) => {
                let source = resolve(source);
                if matches!(source, InferType::Concrete(Type::SymbolicRow { .. })) {
                    return source;
                }
                if let InferType::Concrete(ty @ (Type::Record(_) | Type::OpenRecord { .. })) =
                    &source
                {
                    return type_to_infer(ty);
                }
                self.extracted_row_fields(module, &source)
                    .map_or_else(|| InferType::RowView(Box::new(source)), InferType::Record)
            }
            InferType::Fun(args, ret, call, usage, mutation) => InferType::Fun(
                args.iter().map(resolve).collect(),
                Box::new(resolve(ret)),
                *call,
                *usage,
                *mutation,
            ),
            InferType::Record(fields) => InferType::Record(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), resolve(t)))
                    .collect(),
            ),
            InferType::RowExtend { fields, tail } => flatten_row_extend(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), resolve(t)))
                    .collect(),
                resolve(tail),
            ),
            InferType::Array(t) => InferType::Array(Box::new(resolve(t))),
            InferType::SizedArray(t, n) => InferType::SizedArray(Box::new(resolve(t)), *n),
            InferType::Reference(t) => InferType::Reference(Box::new(resolve(t))),
            InferType::MutReference(t) => InferType::MutReference(Box::new(resolve(t))),
            InferType::Named(n, args, id) => {
                InferType::Named(n.clone(), args.iter().map(resolve).collect(), id.clone())
            }
            InferType::Residual {
                brand,
                args,
                fields,
            } => InferType::Residual {
                brand: brand.clone(),
                args: args.iter().map(resolve).collect(),
                fields: fields
                    .iter()
                    .map(|(n, t)| (n.clone(), resolve(t)))
                    .collect(),
            },
            InferType::Dyn {
                aspect,
                type_args,
                aspect_id,
            } => InferType::Dyn {
                aspect_id: *aspect_id,
                aspect: aspect.clone(),
                type_args: type_args.iter().map(resolve).collect(),
            },
            InferType::Concrete(_) | InferType::Var(_) | InferType::Never => ty.clone(),
        }
    }

    /// Check whether a concrete `Type` satisfies `aspect_name`, recursing into
    /// nested generic type arguments. Consults `conditional_impl_bounds` (RFC-0036)
    /// in addition to the unconditional `impl_aspect_env`.
    #[must_use]
    pub fn type_satisfies_aspect(
        &self,
        current_module: &[String],
        ty: &Type,
        aspect_name: &str,
    ) -> bool {
        self.infer_type_satisfies_aspect(
            current_module,
            &type_to_infer(ty),
            aspect_name,
            &AspectAssumptions::new(),
        )
    }

    /// Retain argument-independent nominal ownership facts. Conditional
    /// candidates and negative overrides require a separate proof artifact;
    /// absence of a proof must not become a proof of absence.
    #[must_use]
    pub fn unconditional_nominal_aspect(
        &self,
        identity: &crate::data::types::NominalId,
        aspect: &str,
    ) -> Option<bool> {
        let id = identity.get()?;
        let aspect_id = self.resolve_type_id(&["std".to_string(), "core".to_string()], aspect)?;
        let key = (id, aspect.to_string());
        if self
            .uncertain_ownership_impls
            .contains(&(Some(id), aspect_id))
            || self.uncertain_ownership_impls.contains(&(None, aspect_id))
            || self.bare_impl_bounds.contains_key(aspect)
            || self.bare_neg_impl_bounds.contains_key(aspect)
            || self.conditional_impl_bounds.contains_key(&key)
            || self.neg_conditional_impl_bounds.contains_key(&key)
            || self.neg_impl_env.contains_key(&key)
        {
            return None;
        }
        if self
            .unconditional_ownership_impls
            .contains(&(id, aspect_id))
        {
            return Some(true);
        }
        if self.impl_aspect_env.contains_key(&key) {
            return None;
        }
        Some(false)
    }

    pub(super) fn register_nominal_ownership_candidate(
        &mut self,
        module: &[String],
        implementation: &crate::data::ast::ImplBlock,
    ) {
        use crate::data::ast::TypeExpr;
        let Some(aspect) = implementation.aspect_name.as_deref() else {
            return;
        };
        let Some(aspect_id) = self.resolve_type_id(module, aspect) else {
            return;
        };
        let target = match &implementation.target_type {
            TypeExpr::Named(name, _, _) => {
                if implementation
                    .generics
                    .iter()
                    .any(|generic| &generic.name == name)
                {
                    None
                } else {
                    self.resolve_type_id(module, name)
                }
            }
            _ => return,
        };
        self.record_nominal_ownership_candidate(module, implementation, aspect_id, target);
    }

    /// Records `implementation` as an ownership candidate of `target` (`None`: an impl over a type
    /// parameter) for the aspect `aspect_id`. A block-local impl supplies its own target id
    /// (metel-core#1969, #1970), which name resolution cannot find.
    pub(super) fn record_nominal_ownership_candidate(
        &mut self,
        module: &[String],
        implementation: &crate::data::ast::ImplBlock,
        aspect_id: SymbolId,
        target: Option<SymbolId>,
    ) {
        if let Some(target) = target {
            let rule = self.nominal_ownership_rule(module, target, implementation);
            self.ownership_rules
                .entry((target, aspect_id))
                .or_default()
                .push(rule);
        }
        if implementation.polarity == crate::data::ast::Polarity::Positive
            && target.is_some_and(|id| self.unrestricted_ownership_target(id, implementation))
        {
            self.unconditional_ownership_impls
                .insert((target.expect("matched target"), aspect_id));
        } else {
            // Aliases share the aspect identity, not its written spelling. A
            // conditional or negative alias must also block an absence proof.
            self.uncertain_ownership_impls.insert((target, aspect_id));
        }
    }

    fn unrestricted_ownership_target(
        &self,
        target_id: SymbolId,
        implementation: &crate::data::ast::ImplBlock,
    ) -> bool {
        use crate::data::ast::TypeExpr;
        let TypeExpr::Named(_, arguments, _) = &implementation.target_type else {
            return false;
        };
        if implementation.where_clause.is_some()
            || !implementation.aspect_type_args.is_empty()
            || implementation
                .generics
                .iter()
                .any(|generic| !generic.bounds.is_empty() || generic.is_record || generic.is_row)
        {
            return false;
        }
        let parameter_count = self
            .struct_type_params
            .get(&target_id)
            .map(Vec::len)
            .or_else(|| {
                self.enum_env
                    .get(&target_id)
                    .map(|info| info.type_params.len())
            })
            .unwrap_or(0);
        if arguments.len() != parameter_count || implementation.generics.len() != parameter_count {
            return false;
        }
        let names: HashSet<_> = implementation
            .generics
            .iter()
            .map(|generic| &generic.name)
            .collect();
        let mut used = HashSet::new();
        for argument in arguments {
            let TypeExpr::Named(name, inner, _) = argument else {
                return false;
            };
            if !inner.is_empty() || !names.contains(name) || !used.insert(name) {
                return false;
            }
        }
        true
    }

    /// Whether a negative impl of `aspect` is written for the nominal type `ty` itself, conditional on its
    /// arguments or for exactly this instantiation (metel-core#1985). A block-local type is found by its
    /// identity.
    fn explicitly_negated(
        &self,
        current_module: &[String],
        ty: &InferType,
        aspect_name: &str,
        assumptions: &AspectAssumptions,
    ) -> bool {
        let InferType::Named(name, inner_args, identity) = ty else {
            return false;
        };
        let Some(target_id) = identity
            .get()
            .or_else(|| self.resolve_type_key_broad(current_module, name))
        else {
            return false;
        };
        if let Some(entries) = self
            .neg_conditional_impl_bounds
            .get(&(target_id, aspect_name.to_string()))
        {
            for (pos_bounds, neg_bounds) in entries {
                if self.check_conditional_entry(
                    current_module,
                    inner_args,
                    pos_bounds,
                    neg_bounds,
                    assumptions,
                ) {
                    return true;
                }
            }
        }
        self.neg_impl_overrides(target_id, aspect_name, inner_args)
    }

    /// The aspect-satisfaction query, over `InferType` and under a set of
    /// assumptions about abstract type parameters.
    ///
    /// Stated over `InferType` rather than `Type` because a type parameter has
    /// to be *representable* for the question to be askable at all. Deciding
    /// `extend<T: Copy> Outer<T>: Copy` for `struct Outer<T> { inner: Inner<T> }`
    /// means asking whether `Inner<T>` is `Copy`, and `Type` cannot hold that
    /// question — its contract is that generics are already monomorphised away
    /// (issue #303). `InferType::Var` is the representation that already exists
    /// for "a type that is not a concrete named type", so the query lives here
    /// and `type_satisfies_aspect` embeds into it.
    ///
    /// A variable answers *only* from `assumptions`, and is never resolved
    /// against a declaration. That is the whole point of keying on `TypeVar`:
    /// a parameter and a same-named struct are different things, and only a
    /// structural distinction keeps them apart. An unbounded parameter has an
    /// empty assumption set and so satisfies nothing, which is the safe
    /// direction — it rejects rather than accepts.
    #[must_use]
    #[allow(clippy::too_many_lines)]
    // arch-implements: ["arch.type-construction.requirement-4"]
    // arch-implements: ["arch.type-inference.requirement-8"]
    pub fn infer_type_satisfies_aspect(
        &self,
        current_module: &[String],
        ty: &InferType,
        aspect_name: &str,
        assumptions: &AspectAssumptions,
    ) -> bool {
        let is_copy = self.is_copy_aspect(current_module, aspect_name);
        if let InferType::Concrete(Type::SymbolicRow { field_aspects, .. }) = ty
            && is_copy
        {
            return field_aspects
                .iter()
                .any(|aspect| self.is_copy_aspect(current_module, aspect));
        }
        if let InferType::Var(var) = ty {
            // An assumed aspect proves itself and its super-aspects (RFC-0213 section 1): `T: Copy`
            // proves `T: Clone`.
            return assumptions.get(var).is_some_and(|assumed| {
                assumed.contains(aspect_name)
                    || assumed.iter().any(|have| {
                        self.aspect_super_closure(current_module, have)
                            .iter()
                            .any(|sup| sup == aspect_name)
                    })
            });
        }
        if let InferType::Named(name, args, ..) = ty
            && args.is_empty()
            && self
                .symbolic_named_aspects
                .get(name)
                .is_some_and(|aspects| aspects.contains(aspect_name))
        {
            return true;
        }
        if self.condition_arguments_refuse(current_module, ty, aspect_name) {
            return false;
        }
        if let Some(entries) = self.bare_neg_impl_bounds.get(aspect_name) {
            for (pos_bounds, neg_bounds) in entries {
                if self.check_conditional_entry(
                    current_module,
                    std::slice::from_ref(ty),
                    pos_bounds,
                    neg_bounds,
                    assumptions,
                ) {
                    return false;
                }
            }
        }
        if let Some(entries) = self.bare_impl_bounds.get(aspect_name) {
            // A negative impl for the type itself overrides a blanket positive one (RFC-0060 section 5).
            if self.explicitly_negated(current_module, ty, aspect_name, assumptions) {
                return false;
            }
            for (pos_bounds, neg_bounds) in entries {
                if !self.blanket_misses_function(current_module, ty, pos_bounds)
                    && self.check_conditional_entry(
                        current_module,
                        std::slice::from_ref(ty),
                        pos_bounds,
                        neg_bounds,
                        assumptions,
                    )
                {
                    return true;
                }
            }
        }
        // RFC-0211: what a residual `T.{ .fields }` of a nominal type satisfies. `Copy` (and the `Clone` it provides)
        // is a property of the brand's declaration over the present fields; no other impl applies to a residual.
        if let InferType::Residual { brand, fields, .. } = ty
            && let Some(answer) =
                self.residual_satisfies(current_module, brand, fields, aspect_name, assumptions)
        {
            return answer;
        }
        if Self::is_record_kinded(ty)
            && let Some(entries) = self.record_impl_bounds.get(aspect_name)
        {
            for (pos_bounds, neg_bounds) in entries {
                if self.check_conditional_entry(
                    current_module,
                    std::slice::from_ref(ty),
                    pos_bounds,
                    neg_bounds,
                    assumptions,
                ) {
                    return true;
                }
            }
        }
        match ty {
            // RFC-0137 (metel-core#857): a residual auto-derives Send/Sync from its own
            // current fields' composition exactly like Record does -- narrowing/branding
            // only affects eligibility for row-bound/structural matching (see `unify`),
            // not this unrelated field-composition mechanism.
            InferType::Record(fields) | InferType::Residual { fields, .. } => {
                if aspect_name == "Send" || aspect_name == "Sync" {
                    return fields.iter().all(|(_, field_ty)| {
                        self.infer_type_satisfies_aspect(
                            current_module,
                            field_ty,
                            aspect_name,
                            assumptions,
                        )
                    });
                }
                false
            }
            InferType::RowExtend { fields, tail } => {
                is_copy
                    && fields.iter().all(|(_, ty)| {
                        self.infer_type_satisfies_aspect(
                            current_module,
                            ty,
                            aspect_name,
                            assumptions,
                        )
                    })
                    && self.infer_type_satisfies_aspect(
                        current_module,
                        tail,
                        aspect_name,
                        assumptions,
                    )
            }
            InferType::RowView(_) | InferType::Var(_) | InferType::Never => false,
            InferType::SizedArray(elem, _) => {
                if is_copy {
                    // #299: fixed-size-array `Copy` stays hardcoded here until const generics
                    // exist and the stdlib can express `[T; N]: Copy` directly.
                    return self.infer_type_satisfies_aspect(
                        current_module,
                        elem,
                        aspect_name,
                        assumptions,
                    );
                }
                // RFC-0177: structural aspect lookup may satisfy a sized
                // array through the existing one-way `[T; N]` -> `[T]`
                // coercion. Keep `Copy`'s fixed-array rule above: the view
                // itself is unconditionally Copy, while an owning fixed array
                // remains Copy only when its elements are.
                self.infer_type_satisfies_aspect(
                    current_module,
                    &InferType::Array(elem.clone()),
                    aspect_name,
                    assumptions,
                )
            }
            InferType::Reference(_) => {
                // `&T` is `Copy`, and so `Clone`, for every `T` (RFC-0206): the clone is another
                // reference.
                is_copy || aspect_name == "Clone"
            }
            InferType::MutReference(_) => {
                if is_copy {
                    return false;
                }
                false
            }
            InferType::Array(elem) => {
                if is_copy {
                    return true;
                }
                let inner_args = std::slice::from_ref(elem.as_ref());
                if let Some(entries) = self.array_neg_impl_bounds.get(aspect_name) {
                    for (pos_bounds, neg_bounds) in entries {
                        if self.check_conditional_entry(
                            current_module,
                            inner_args,
                            pos_bounds,
                            neg_bounds,
                            assumptions,
                        ) {
                            return false;
                        }
                    }
                }
                if let Some(entries) = self.array_impl_bounds.get(aspect_name) {
                    for (pos_bounds, neg_bounds) in entries {
                        if self.check_conditional_entry(
                            current_module,
                            inner_args,
                            pos_bounds,
                            neg_bounds,
                            assumptions,
                        ) {
                            return true;
                        }
                    }
                }
                false
            }
            InferType::Named(name, inner_args, id) => {
                let name = name.as_str();
                // metel-core#1129: prefer the type's own carried identity when
                // one is available -- populated from a source annotation
                // resolved in its own declaring module (`conversions.rs`), or
                // from a runtime value's own `type_id` (`value_to_type`). That
                // is a known-correct answer, not a guess, so it takes priority
                // over any name-based resolution below.
                //
                // metel-core#1125: a generic body reconstructed at call time
                // (`construct_generic_body`) is bound-checked against its
                // *own* declaring module (so a literal name written in the
                // body still resolves lexically -- metel-core#1120), but a
                // substituted type argument can come from any calling
                // module. When no carried identity is available, aspect
                // impls are still a global coherence fact once *some*
                // identity is known, so resolution falls back to the
                // bare-name index (`resolve_type_key_broad`, the same "no
                // reliable module context" fallback `resolve_type_key_broad`'s
                // other callers already use) -- a guess, unlike the carried
                // id above, and the reason metel-core#1129 exists: prefer
                // populating the id over relying on this fallback.
                let target_id_by_name = || self.resolve_type_key_broad(current_module, name);
                if let Some(target_id) = id.get().or_else(target_id_by_name) {
                    if let Some(entries) = self
                        .neg_conditional_impl_bounds
                        .get(&(target_id, aspect_name.to_string()))
                    {
                        for (pos_bounds, neg_bounds) in entries {
                            if self.check_conditional_entry(
                                current_module,
                                inner_args,
                                pos_bounds,
                                neg_bounds,
                                assumptions,
                            ) {
                                return false;
                            }
                        }
                    }
                    if self.neg_impl_overrides(target_id, aspect_name, inner_args) {
                        return false;
                    }
                    if self
                        .impl_aspect_env
                        .contains_key(&(target_id, aspect_name.to_string()))
                    {
                        return true;
                    }
                    if let Some(entries) = self
                        .conditional_impl_bounds
                        .get(&(target_id, aspect_name.to_string()))
                    {
                        for (pos_bounds, neg_bounds) in entries {
                            if self.check_conditional_entry(
                                current_module,
                                inner_args,
                                pos_bounds,
                                neg_bounds,
                                assumptions,
                            ) {
                                return true;
                            }
                        }
                    }
                }
                false
            }
            // `Var` is answered by the assumption lookup above and cannot
            // reach here; `Never` implements nothing.
            InferType::Fun(_, _, _, use_multiplicity, _) => {
                if self.function_type_is_callable(current_module, ty, aspect_name) {
                    return true;
                }
                // A `Copy` closure is `Clone`: the clone is the copy (RFC-0206 section 2).
                if is_copy || aspect_name == "Clone" {
                    *use_multiplicity == UseMultiplicity::Copy
                } else {
                    // A call of a `var` closure needs `&var self`, which a shared reference cannot
                    // supply, so the capability is no input to `Sync` (closures legality-14). What the
                    // captures allow is the closure environment's to say (RFC-0275).
                    aspect_name == "Sync"
                }
            }
            InferType::Concrete(other) => {
                let name = match other {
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
                    _ => return false,
                };
                let Some(target_id) = self.resolve_type_key_broad(current_module, name) else {
                    return false;
                };
                if let Some(entries) = self
                    .neg_conditional_impl_bounds
                    .get(&(target_id, aspect_name.to_string()))
                {
                    for (pos_bounds, neg_bounds) in entries {
                        if self.check_conditional_entry(
                            current_module,
                            &[],
                            pos_bounds,
                            neg_bounds,
                            assumptions,
                        ) {
                            return false;
                        }
                    }
                }
                if self.neg_impl_overrides(target_id, aspect_name, &[]) {
                    return false;
                }
                self.impl_aspect_env_has(current_module, name, aspect_name)
            }
            InferType::Dyn {
                aspect, aspect_id, ..
            } => self.erased_aspect_supports_bound(current_module, aspect, *aspect_id, aspect_name),
        }
    }

    /// Whether the bounds carried by a generic method's receiver parameters are
    /// entailed by the receiver arguments currently being inferred.  This is the
    /// definition-time counterpart of construction's scheme-bound check: the
    /// arguments may still be declared type parameters, so their declared aspect
    /// assumptions are the only facts available.
    #[must_use]
    pub fn generic_method_receiver_bounds_hold(
        &self,
        current_module: &[String],
        scheme: &TypeScheme,
        receiver_tvars: &[TypeVar],
        receiver_args: &[InferType],
        entailment: GenericMethodEntailment<'_>,
    ) -> bool {
        receiver_tvars
            .iter()
            .zip(receiver_args)
            .all(|(receiver_tv, receiver_arg)| {
                let Some(index) = scheme
                    .quantified_vars
                    .iter()
                    .position(|quantified| quantified == receiver_tv)
                else {
                    return true;
                };
                let pos_bounds = scheme.bounds.get(index).map_or(&[][..], Vec::as_slice);
                let neg_bounds = scheme.neg_bounds.get(index).map_or(&[][..], Vec::as_slice);
                pos_bounds.iter().all(|bound| match bound {
                    GenericBound::Aspect(aspect) => self.infer_type_satisfies_aspect(
                        current_module,
                        receiver_arg,
                        aspect,
                        entailment.aspect_assumptions,
                    ),
                    GenericBound::Row(row) => self.method_row_condition_holds(
                        current_module,
                        receiver_arg,
                        row,
                        false,
                        entailment,
                    ),
                    GenericBound::AllFields {
                        aspects, except, ..
                    } => self.method_row_fields_hold(
                        current_module,
                        receiver_arg,
                        aspects,
                        except,
                        entailment,
                    ),
                }) && neg_bounds.iter().all(|bound| match bound {
                    GenericBound::Row(row) => self.method_row_condition_holds(
                        current_module,
                        receiver_arg,
                        row,
                        true,
                        entailment,
                    ),
                    _ => self.negative_method_bound_holds(
                        current_module,
                        receiver_arg,
                        bound,
                        entailment,
                    ),
                })
            })
    }

    pub fn register_type_param_bounds(&mut self, owner: SymbolId, bounds: Vec<Vec<GenericBound>>) {
        self.type_param_bounds.insert(owner, bounds);
    }

    pub fn register_type_param_record_kinds(&mut self, owner: SymbolId, record_kinds: Vec<bool>) {
        self.type_param_record_kinds.insert(owner, record_kinds);
    }

    #[must_use]
    pub fn type_param_bounds_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<Vec<GenericBound>>> {
        self.type_param_bounds
            .get(&self.resolve_type_key(current_module, name)?)
    }

    pub fn register_type_param_row_kinds(&mut self, owner: SymbolId, row_kinds: Vec<bool>) {
        self.type_param_row_kinds.insert(owner, row_kinds);
    }

    #[must_use]
    pub fn type_param_row_kinds_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<bool>> {
        self.type_param_row_kinds
            .get(&self.resolve_type_key(current_module, name)?)
    }

    #[must_use]
    pub fn type_param_record_kinds_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<bool>> {
        self.type_param_record_kinds
            .get(&self.resolve_type_key(current_module, name)?)
    }

    pub fn register_neg_type_param_bounds(
        &mut self,
        owner: SymbolId,
        bounds: Vec<Vec<GenericBound>>,
    ) {
        self.neg_type_param_bounds.insert(owner, bounds);
    }

    #[must_use]
    pub fn neg_type_param_bounds_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<Vec<GenericBound>>> {
        self.neg_type_param_bounds
            .get(&self.resolve_type_key(current_module, name)?)
    }

    /// Returns true if `type_name` has a registered `impl AspectName` in the env.
    /// `type_name` is resolved from `current_module`'s own scope (see
    /// `resolve_type_position_id`); `aspect_name` is matched literally by name — see
    /// `impl_aspect_env`'s doc for why the aspect half stays name-keyed.
    #[must_use]
    pub fn impl_aspect_env_has(
        &self,
        current_module: &[String],
        type_name: &str,
        aspect_name: &str,
    ) -> bool {
        // metel-core#1125: see the matching comment in
        // `infer_type_satisfies_aspect`'s `InferType::Named` arm -- aspect
        // impls are a global coherence fact once a concrete type's identity
        // is known, so this falls back past `current_module`'s own scope.
        let Some(type_id) = self.resolve_type_key_broad(current_module, type_name) else {
            return false;
        };
        self.impl_aspect_env
            .contains_key(&(type_id, aspect_name.to_string()))
    }

    pub fn register_fun_bounds(
        &mut self,
        name: String,
        bounds: HashMap<TypeVar, Vec<GenericBound>>,
    ) {
        if !bounds.is_empty() {
            self.fun_bounds.insert(name, bounds);
        }
    }

    #[must_use]
    pub fn fun_bounds_for(&self, name: &str) -> Option<&HashMap<TypeVar, Vec<GenericBound>>> {
        self.fun_bounds.get(name)
    }

    pub fn register_fun_record_kinds(
        &mut self,
        name: String,
        record_kinds: HashMap<TypeVar, bool>,
    ) {
        if record_kinds.values().any(|flag| *flag) {
            self.fun_record_kinds.insert(name, record_kinds);
        }
    }

    #[must_use]
    pub fn fun_record_kinds_for(&self, name: &str) -> Option<&HashMap<TypeVar, bool>> {
        self.fun_record_kinds.get(name)
    }

    pub fn register_fun_projection_tail_constraints(
        &mut self,
        name: String,
        constraints: HashMap<TypeVar, (String, RowConstraint)>,
    ) {
        if !constraints.is_empty() {
            self.fun_projection_tail_constraints
                .insert(name, constraints);
        }
    }

    #[must_use]
    pub fn fun_projection_tail_constraints_for(
        &self,
        name: &str,
    ) -> Option<&HashMap<TypeVar, (String, RowConstraint)>> {
        self.fun_projection_tail_constraints.get(name)
    }

    pub fn register_fun_open_row_params(&mut self, name: String, vars: HashSet<TypeVar>) {
        if !vars.is_empty() {
            self.fun_open_row_params.insert(name, vars);
        }
    }

    #[must_use]
    pub fn fun_open_row_params_for(&self, name: &str) -> Option<&HashSet<TypeVar>> {
        self.fun_open_row_params.get(name)
    }

    pub fn register_neg_fun_bounds(
        &mut self,
        name: String,
        bounds: HashMap<TypeVar, Vec<GenericBound>>,
    ) {
        if !bounds.is_empty() {
            self.neg_fun_bounds.insert(name, bounds);
        }
    }

    #[must_use]
    pub fn neg_fun_bounds_for(&self, name: &str) -> Option<&HashMap<TypeVar, Vec<GenericBound>>> {
        self.neg_fun_bounds.get(name)
    }

    pub fn register_fun_assoc_eq_constraints(
        &mut self,
        name: String,
        constraints: AssocEqConstraints,
    ) {
        if !constraints.is_empty() {
            self.fun_assoc_eq_constraints.insert(name, constraints);
        }
    }

    #[must_use]
    pub fn fun_assoc_eq_constraints_for(&self, name: &str) -> Option<&AssocEqConstraints> {
        self.fun_assoc_eq_constraints.get(name)
    }

    /// Record the aspect type arguments a function's bounds name; an entry without arguments is dropped.
    pub fn register_fun_aspect_arguments(
        &mut self,
        name: String,
        mut arguments: AspectTypeArguments,
    ) {
        for lists in arguments.values_mut() {
            lists.retain(|args| !args.is_empty());
        }
        arguments.retain(|_, lists| !lists.is_empty());
        if !arguments.is_empty() {
            self.fun_aspect_arguments.insert(name, arguments);
        }
    }

    #[must_use]
    pub fn fun_aspect_arguments_for(&self, name: &str) -> Option<&AspectTypeArguments> {
        self.fun_aspect_arguments.get(name)
    }

    /// The type-argument lists of the unconditional impls of `aspect` recorded for `ty`, and `None` when
    /// the type has none recorded or a conditional or negative impl of that aspect makes the list not
    /// the whole story (the caller then says nothing). A block-local type is found by its identity.
    #[must_use]
    pub fn unconditional_aspect_impl_arguments(
        &self,
        current_module: &[String],
        ty: &Type,
        aspect: &str,
    ) -> Option<&Vec<Vec<Type>>> {
        let Type::Named(name, _, identity) = ty else {
            return None;
        };
        let id = identity
            .get()
            .or_else(|| self.resolve_type_key(current_module, name))?;
        let key = (id, aspect.to_string());
        if self.conditional_impl_bounds.contains_key(&key)
            || self.neg_conditional_impl_bounds.contains_key(&key)
            || self.bare_impl_bounds.contains_key(aspect)
        {
            return None;
        }
        self.impl_aspect_env.get(&key)
    }

    /// Register an enum under its declaration `SymbolId`. `name` is kept for the
    /// reverse indices (`type_decl_names` / `type_decl_ids`), the same as
    /// `register_struct_fields`.
    pub fn register_enum(
        &mut self,
        owner: SymbolId,
        name: String,
        info: EnumInfo,
        declaring_module: Vec<String>,
    ) {
        for variant in &info.variants {
            let entry = self
                .variant_declaring_enums
                .entry(variant.name.clone())
                .or_default();
            if !entry.contains(&owner) {
                entry.push(owner);
            }
        }
        self.enum_env.insert(owner, info);
        self.enum_decl_modules.insert(owner, declaring_module);
        self.type_decl_ids.insert(name.clone(), owner);
        self.type_decl_names.insert(owner, name);
    }

    /// Register a block-local enum declaration (see `infer_block`'s hoist pass) —
    /// one with no name-resolver symbol. Mints a synthetic local id, tracked in
    /// `local_type_decl_ids` so it is reachable by bare name within its scope.
    pub fn register_local_enum(
        &mut self,
        name: String,
        info: EnumInfo,
        declaring_module: Vec<String>,
        decl_span: Span,
    ) -> SymbolId {
        let owner = self.fresh_local_type_id();
        let shadowed_decl = self.type_decl_ids.get(&name).copied();
        self.register_enum(owner, name.clone(), info, declaring_module);
        self.local_type_decl_spans.insert(owner, decl_span);
        let shadowed_local = self.local_type_decl_ids.insert(name.clone(), owner);
        self.archived_local_type_decl_ids
            .entry(name)
            .or_default()
            .push(owner);
        if let Some(scope) = self.struct_scope_stack.last_mut() {
            scope.push(ScopedType {
                id: owner,
                shadowed_decl,
                shadowed_local,
            });
        }
        owner
    }

    #[must_use]
    pub fn struct_fields(&self, current_module: &[String], name: &str) -> Option<&Vec<FieldEntry>> {
        self.struct_env
            .get(&self.resolve_type_key_broad(current_module, name)?)
    }

    /// Fields of the struct registered under `id`, for callers that already
    /// resolved the declaration (e.g. from [`projection_struct_fields`]).
    ///
    /// [`projection_struct_fields`]: Self::projection_struct_fields
    #[must_use]
    pub fn struct_fields_by_id(&self, id: SymbolId) -> Option<&Vec<FieldEntry>> {
        self.struct_env.get(&id)
    }

    #[must_use]
    pub fn struct_type_params_for(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<TypeVar>> {
        self.struct_type_params
            .get(&self.resolve_type_key_broad(current_module, name)?)
    }

    /// Type parameters of the struct registered under `id`.
    #[must_use]
    pub fn struct_type_params_by_id(&self, id: SymbolId) -> Option<&Vec<TypeVar>> {
        self.struct_type_params.get(&id)
    }

    /// Visibility of the struct registered under `id` (metel-core#1222):
    /// callers that already resolved the declaration by identity, like
    /// [`struct_fields_by_id`](Self::struct_fields_by_id).
    #[must_use]
    pub fn struct_visibility_by_id(&self, id: SymbolId) -> Option<&Visibility> {
        self.struct_visibility.get(&id)
    }

    /// RFC-0253: for each struct brand declared outside `module`, its private field names.
    /// A diagnostic printed while checking `module` elides them from an inferred residual.
    #[must_use]
    pub fn private_fields_hidden_from(
        &self,
        module: &[String],
    ) -> HashMap<String, std::collections::HashSet<String>> {
        let mut hidden: HashMap<String, std::collections::HashSet<String>> = HashMap::new();
        for (id, fields) in &self.struct_env {
            if self
                .struct_decl_modules
                .get(id)
                .is_none_or(|home| home.as_slice() == module)
            {
                continue;
            }
            let Some(name) = self.declared_type_name(*id) else {
                continue;
            };
            let private: std::collections::HashSet<String> = fields
                .iter()
                .filter(|f| f.visibility != Visibility::Public)
                .map(|f| f.name.clone())
                .collect();
            if !private.is_empty() {
                hidden.entry(name.to_string()).or_default().extend(private);
            }
        }
        hidden
    }

    /// Declaring module of the struct registered under `id` (metel-core#1222).
    #[must_use]
    pub fn struct_declaring_module_by_id(&self, id: SymbolId) -> Option<&Vec<String>> {
        self.struct_decl_modules.get(&id)
    }

    /// `type_name` is resolved the same broad, `current_module`-first way as
    /// `struct_fields`/`method_scheme_for` (metel-core#1124).
    #[must_use]
    pub fn method_type(
        &self,
        current_module: &[String],
        type_name: &str,
        method_name: &str,
    ) -> Option<&InferType> {
        self.method_env
            .get(&self.resolve_type_key_broad(current_module, type_name)?)?
            .get(method_name)
    }

    #[must_use]
    pub fn method_type_by_id(&self, owner: SymbolId, method_name: &str) -> Option<&InferType> {
        self.method_env.get(&owner)?.get(method_name)
    }

    #[must_use]
    pub fn method_receiver_kind_by_id(
        &self,
        owner: SymbolId,
        method_name: &str,
    ) -> Option<&ReceiverKind> {
        self.method_receiver_env.get(&owner)?.get(method_name)
    }

    #[must_use]
    pub fn array_method_type(&self, method_name: &str) -> Option<&InferType> {
        self.array_method_env.get(method_name)
    }

    /// `type_name` is resolved the same broad, `current_module`-first way as
    /// `method_type` above (metel-core#1124).
    #[must_use]
    pub fn method_receiver_kind(
        &self,
        current_module: &[String],
        type_name: &str,
        method_name: &str,
    ) -> Option<&ReceiverKind> {
        self.method_receiver_env
            .get(&self.resolve_type_key_broad(current_module, type_name)?)?
            .get(method_name)
    }

    #[must_use]
    pub fn array_method_receiver_kind(&self, method_name: &str) -> Option<&ReceiverKind> {
        self.array_method_receiver_env.get(method_name)
    }

    pub fn register_record_method_scheme_variant(
        &mut self,
        method_name: String,
        scheme: TypeScheme,
        receiver_tvars: Vec<TypeVar>,
        aspect_name: Option<String>,
        method_span: Span,
    ) {
        self.record_method_definition_spans
            .entry(method_name.clone())
            .or_default()
            .push(method_span.clone());
        self.generic_method_schemes_by_span
            .insert(method_span, scheme.clone());
        self.record_method_scheme_variants
            .entry(method_name)
            .or_default()
            .push((scheme, receiver_tvars, aspect_name));
    }

    pub fn register_record_method_receiver(
        &mut self,
        method_name: String,
        receiver_kind: ReceiverKind,
    ) {
        self.record_method_receiver_env
            .insert(method_name, receiver_kind);
    }

    /// Every candidate scheme for `method_name` on a record-target impl, in
    /// registration order. A caller picks the one whose row condition the receiver
    /// satisfies (`resolve_generic_method_call` tries them in turn).
    #[must_use]
    pub fn record_method_scheme_variants_for(
        &self,
        method_name: &str,
    ) -> &[ArrayMethodSchemeVariant] {
        self.record_method_scheme_variants
            .get(method_name)
            .map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn record_method_receiver_kind(&self, method_name: &str) -> Option<&ReceiverKind> {
        self.record_method_receiver_env.get(method_name)
    }

    /// The scheme of the record-target impl method `method_name` whose row condition
    /// holds for `receiver` (an anonymous record or a nominal record's own row); the
    /// runtime uses this to type-check a deferred method body against its receiver.
    #[must_use]
    pub fn record_method_scheme_for_receiver(
        &self,
        current_module: &[String],
        method_name: &str,
        receiver: &Type,
    ) -> Option<&TypeScheme> {
        self.record_method_variant_for(current_module, method_name, &type_to_infer(receiver))
            .map(|(scheme, _, _)| scheme)
    }

    /// The last-registered record-target candidate for `method_name` whose row
    /// condition holds for `receiver`.
    #[must_use]
    pub fn record_method_variant_for(
        &self,
        current_module: &[String],
        method_name: &str,
        receiver: &InferType,
    ) -> Option<&ArrayMethodSchemeVariant> {
        // RFC-0243 (metel-core#2138): a nominal value, a struct or a residual of one, is never a
        // record receiver.
        if matches!(receiver, InferType::Named(..) | InferType::Residual { .. }) {
            return None;
        }
        self.record_method_scheme_variants_for(method_name)
            .iter()
            .rev()
            .find(|variant| self.record_variant_applies(current_module, receiver, variant))
    }

    /// Whether the row condition of a record-target candidate holds for `receiver`.
    #[must_use]
    pub fn record_variant_applies(
        &self,
        current_module: &[String],
        receiver: &InferType,
        (scheme, _, _): &ArrayMethodSchemeVariant,
    ) -> bool {
        scheme.bounds.first().is_none_or(|bounds| {
            bounds.iter().all(|bound| match bound {
                GenericBound::Row(row) => {
                    self.row_condition_holds(current_module, receiver, row, false)
                }
                _ => true,
            })
        })
    }

    #[must_use]
    pub fn enum_info(&self, current_module: &[String], name: &str) -> Option<&EnumInfo> {
        self.enum_env
            .get(&self.resolve_type_key_broad(current_module, name)?)
    }

    /// Variants and type params of the enum registered under `id`, for callers
    /// that already resolved the declaration.
    #[must_use]
    pub fn enum_info_by_id(&self, id: SymbolId) -> Option<&EnumInfo> {
        self.enum_env.get(&id)
    }

    #[must_use]
    pub fn has_variant_named(&self, variant_name: &str) -> bool {
        self.variant_declaring_enums.contains_key(variant_name)
    }

    /// The `SymbolId` of the enum `name` names in `current_module`, if it is a
    /// visible enum. `None` for a non-enum or unresolvable name.
    #[must_use]
    pub fn enum_id(&self, current_module: &[String], name: &str) -> Option<SymbolId> {
        self.resolve_enum_id(current_module, name)
    }

    #[must_use]
    pub fn struct_declaring_module(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<String>> {
        self.struct_decl_modules
            .get(&self.resolve_type_key_broad(current_module, name)?)
    }

    #[must_use]
    pub fn enum_declaring_module(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<String>> {
        self.enum_decl_modules
            .get(&self.resolve_type_key_broad(current_module, name)?)
    }

    /// The module that declared the enum registered under `id`.
    #[must_use]
    pub fn enum_declaring_module_by_id(&self, id: SymbolId) -> Option<&Vec<String>> {
        self.enum_decl_modules.get(&id)
    }

    /// Record everything the registry knows about one aspect declaration
    /// (metel-core#989). Re-registering the same `(name, declaring_module)` pair
    /// replaces the earlier entry; a different declaring module adds a sibling entry
    /// under the same short name rather than clobbering it.
    pub(crate) fn register_aspect_decl(&mut self, name: String, entry: AspectEntry) {
        if entry.implicit {
            self.implicit_aspect = Some((entry.declaring_module.clone(), name.clone()));
        }
        let entries = self.aspects.entry(name).or_default();
        if let Some(slot) = entries
            .iter_mut()
            .find(|e| e.declaring_module == entry.declaring_module)
        {
            *slot = entry;
        } else {
            entries.push(entry);
        }
    }

    /// Every direct and transitive positive super-aspect of `name`, as seen from `current_module`
    /// (RFC-0213 section 1): a proof of `T: name` proves each of them. Each is spelled as its
    /// declaring module wrote it, which is how that module's bounds name it.
    #[must_use]
    pub fn aspect_super_closure(&self, current_module: &[String], name: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let mut pending: Vec<(Vec<String>, String)> = Vec::new();
        if let Some(entry) = self.aspect_entry_in(current_module, name) {
            pending.extend(
                entry
                    .supers
                    .iter()
                    .map(|sup| (entry.declaring_module.clone(), sup.clone())),
            );
        }
        while let Some((module, sup)) = pending.pop() {
            if out.contains(&sup) {
                continue;
            }
            if let Some(entry) = self.aspect_entry_in(&module, &sup) {
                pending.extend(
                    entry
                        .supers
                        .iter()
                        .map(|next| (entry.declaring_module.clone(), next.clone())),
                );
            }
            out.push(sup);
        }
        out
    }

    /// `bounds` plus the super-aspects each aspect bound proves.
    pub(crate) fn with_super_aspect_bounds(
        &self,
        module: &[String],
        bounds: &[GenericBound],
    ) -> Vec<GenericBound> {
        let mut out = bounds.to_vec();
        for bound in bounds {
            let GenericBound::Aspect(name) = bound else {
                continue;
            };
            for sup in self.aspect_super_closure(module, name) {
                if !out
                    .iter()
                    .any(|b| matches!(b, GenericBound::Aspect(n) if *n == sup))
                {
                    out.push(GenericBound::Aspect(sup));
                }
            }
        }
        out
    }

    /// The one aspect entry for `name` — but only when it is unambiguous (exactly one
    /// module declares an aspect with this short name). A caller that has a module in
    /// hand should use `aspect_entry_in` instead; this returns `None` rather than guess.
    fn aspect_entry(&self, name: &str) -> Option<&AspectEntry> {
        match self.aspects.get(name)?.as_slice() {
            [single] => Some(single),
            _ => None,
        }
    }

    /// The aspect entry for `name` as seen from `current_module`:
    ///
    /// 1. a declaration in `current_module` itself wins — a local `aspect` shadows any
    ///    import, exactly as it does for every other name;
    /// 2. otherwise the bare name is resolved through that module's import scope to a
    ///    `SymbolId` and matched against each candidate entry's declaring module;
    /// 3. failing both, the sole entry when the short name is unambiguous, so builtin
    ///    aspects and the single-module pipeline keep working with no symbol table.
    pub(crate) fn aspect_entry_in(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&AspectEntry> {
        let entries = self.aspects.get(name)?;
        if let Some(local) = entries
            .iter()
            .find(|e| e.declaring_module.as_slice() == current_module)
        {
            return Some(local);
        }
        if let [single] = entries.as_slice() {
            return Some(single);
        }
        let id = self.resolve_type_position_id(current_module, name)?;
        entries.iter().find(|e| {
            self.symbols
                .get(&(
                    e.declaring_module.clone(),
                    Namespace::Type,
                    name.to_string(),
                ))
                .copied()
                == Some(id)
        })
    }

    fn negative_method_bound_holds(
        &self,
        module: &[String],
        receiver: &InferType,
        bound: &GenericBound,
        entailment: GenericMethodEntailment<'_>,
    ) -> bool {
        let source = match receiver {
            InferType::RowView(source) => source.as_ref(),
            other => other,
        };
        if let InferType::Var(var) = source {
            return entailment.negative_bounds.get(var).is_some_and(|bounds| {
                bounds.iter().any(|candidate| match (bound, candidate) {
                    (GenericBound::Aspect(required), GenericBound::Aspect(actual)) => {
                        required == actual
                    }
                    (
                        GenericBound::AllFields {
                            aspects, except, ..
                        },
                        GenericBound::AllFields {
                            aspects: actual_aspects,
                            except: actual_except,
                            ..
                        },
                    ) => aspects == actual_aspects && except == actual_except,
                    _ => false,
                })
            });
        }
        bound.aspect_name().is_none_or(|aspect| {
            !self.infer_type_satisfies_aspect(
                module,
                receiver,
                aspect,
                entailment.aspect_assumptions,
            )
        })
    }

    /// Check a method's shape condition against fixed fields and the remaining
    /// symbolic tail. A fixed label occurs only in the prefix of a well-formed extension.
    fn method_row_condition_holds(
        &self,
        module: &[String],
        receiver: &InferType,
        required: &RowConstraint,
        forbidden: bool,
        entailment: GenericMethodEntailment<'_>,
    ) -> bool {
        if required.fields.is_empty() && (required.open || forbidden) {
            return true;
        }
        let source = match receiver {
            InferType::RowView(source) => source.as_ref(),
            other => other,
        };
        match source {
            InferType::Var(var) if forbidden => {
                let bounds = entailment.negative_bounds.get(var).map_or(&[][..], Vec::as_slice);
                negative_row_bound_failures(bounds, required).is_empty()
            }
            InferType::Var(var) => entailment.bounds.get(var).is_some_and(|bounds| {
                bounds.iter().any(|bound| matches!(bound, GenericBound::Row(row) if row_bound_entails(row, required)))
            }),
            InferType::RowExtend { fields, tail } => {
                let (prefix, rest) = required.fields.iter().cloned().partition(|field| {
                    fields.iter().any(|(label, _)| &field.label == label)
                });
                self.row_condition_holds(
                    module,
                    &InferType::Record(fields.clone()),
                    &RowConstraint { fields: prefix, ..required.clone() },
                    forbidden,
                ) && self.method_row_condition_holds(
                    module,
                    tail,
                    &RowConstraint { fields: rest, ..required.clone() },
                    forbidden,
                    entailment,
                )
            }
            _ => self.row_condition_holds(module, receiver, required, forbidden),
        }
    }

    fn method_row_fields_hold(
        &self,
        module: &[String],
        row: &InferType,
        aspects: &[String],
        except: &[String],
        entailment: GenericMethodEntailment<'_>,
    ) -> bool {
        match row {
            InferType::RowView(source) => {
                self.method_row_fields_hold(module, source, aspects, except, entailment)
            }
            InferType::RowExtend { fields, tail } => {
                fields
                    .iter()
                    .filter(|(label, _)| !except.contains(label))
                    .all(|(_, ty)| {
                        aspects.iter().all(|aspect| {
                            self.infer_type_satisfies_aspect(
                                module,
                                ty,
                                aspect,
                                entailment.aspect_assumptions,
                            )
                        })
                    })
                    && self.method_row_fields_hold(module, tail, aspects, except, entailment)
            }
            InferType::Var(var) => {
                let bounds = entailment.bounds.get(var).map_or(&[][..], Vec::as_slice);
                self.all_fields_bound_entailed(module, aspects, except, bounds, entailment)
            }
            _ => self.all_fields_hold(module, row, aspects, except, entailment.aspect_assumptions),
        }
    }

    /// A record-target impl's field-wise requirement on the whole receiver can
    /// follow from the same requirement on an open tail plus typed facts for
    /// the receiver's explicitly named fields. Those fixed fields are exactly
    /// the exclusions carried by `..R: Aspect` on a `{ fixed, ..R }` bound.
    fn all_fields_bound_entailed(
        &self,
        current_module: &[String],
        aspects: &[String],
        except: &[String],
        declared: &[GenericBound],
        entailment: GenericMethodEntailment<'_>,
    ) -> bool {
        declared.iter().any(|bound| {
            let GenericBound::AllFields {
                aspects: declared_aspects,
                except: declared_except,
                ..
            } = bound
            else {
                return false;
            };
            // Keep RFC-0173 D6's exact field-wise forwarding rule: a bound
            // for a different aspect set does not imply this one.
            if declared_aspects != aspects {
                return false;
            }
            declared_except
                .iter()
                .filter(|label| !except.contains(label))
                .all(|label| {
                    let field_type = declared.iter().find_map(|bound| {
                        let GenericBound::Row(row) = bound else {
                            return None;
                        };
                        row.fields
                            .iter()
                            .find(|field| &field.label == label)
                            .and_then(|field| field.ty.as_ref())
                    });
                    let Some(field_type) = field_type else {
                        return false;
                    };
                    let field_type = super::registry::type_expr_to_infer_for_registry(
                        field_type,
                        entailment.generic_vars,
                        self,
                        current_module,
                    );
                    aspects.iter().all(|aspect| {
                        self.infer_type_satisfies_aspect(
                            current_module,
                            &field_type,
                            aspect,
                            entailment.aspect_assumptions,
                        )
                    })
                })
        })
    }

    #[must_use]
    pub fn aspect_generics(&self, name: &str) -> Option<&Vec<String>> {
        self.aspect_entry(name).map(|e| &e.generics)
    }

    /// Which of an aspect's parameters, in order, are row binders.
    #[must_use]
    pub(crate) fn aspect_row_parameters_in(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<Vec<(&str, bool)>> {
        self.aspect_entry_in(current_module, name).map(|e| {
            e.generics
                .iter()
                .map(|g| (g.as_str(), e.row_binders.contains(g)))
                .collect()
        })
    }

    /// `aspect_generics` scoped to `current_module` (metel-core#989).
    #[must_use]
    pub(crate) fn aspect_generics_in(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<String>> {
        self.aspect_entry_in(current_module, name)
            .map(|e| &e.generics)
    }

    /// Return the module path that declared aspect `name`, when unambiguous.
    ///
    /// Used by the **elaboration pass** to look up the aspect's `SymbolId` in the
    /// name-resolver symbol table — the only link between the string-keyed registry and the
    /// stable `SymbolId` world.
    #[must_use]
    pub fn aspect_declaring_module(&self, name: &str) -> Option<&Vec<String>> {
        self.aspect_entry(name).map(|e| &e.declaring_module)
    }

    /// `aspect_declaring_module` scoped to `current_module` (metel-core#989).
    #[must_use]
    pub(crate) fn aspect_declaring_module_in(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<String>> {
        self.aspect_entry_in(current_module, name)
            .map(|e| &e.declaring_module)
    }

    /// The `SymbolId` of the default method `method` of the aspect `aspect_identity`, declared in
    /// `declaring_module` under whatever name it was declared with there (the name an impl wrote
    /// may be an import alias).
    #[must_use]
    pub(crate) fn aspect_default_method_symbol(
        &self,
        declaring_module: &[String],
        aspect_identity: SymbolId,
        method: &str,
    ) -> Option<SymbolId> {
        let aspect_name = self
            .symbols
            .iter()
            .find_map(|((module, namespace, name), id)| {
                (module == declaring_module
                    && *namespace == Namespace::Type
                    && *id == aspect_identity)
                    .then_some(name.as_str())
            })?;
        let method_name = crate::pipeline::name_resolution::name_resolver::method_symbol_name(
            aspect_name,
            None,
            method,
        );
        self.symbols
            .get(&(declaring_module.to_vec(), Namespace::Value, method_name))
            .copied()
    }

    /// Whether an aspect name is visible from `current_module`.
    ///
    /// This follows the same type-position lookup as impl targets: unqualified names
    /// use the module's local/import/glob scope, while a qualified path must name the
    /// aspect's declaring module exactly. Keeping that rule in the registry prevents
    /// eager annotation validation from drifting away from later bound resolution.
    #[must_use]
    pub(crate) fn is_visible_aspect(&self, current_module: &[String], name: &str) -> bool {
        self.visible_decl_name(current_module, name, &self.aspects)
            .is_some()
    }

    #[must_use]
    pub fn aspect_method_defs(&self, name: &str) -> Option<&Vec<AspectMethod>> {
        self.aspect_entry(name).map(|e| &e.method_defs)
    }

    /// `aspect_method_defs` scoped to `current_module` (metel-core#989).
    #[must_use]
    pub(crate) fn aspect_method_defs_in(
        &self,
        current_module: &[String],
        name: &str,
    ) -> Option<&Vec<AspectMethod>> {
        self.aspect_entry_in(current_module, name)
            .map(|e| &e.method_defs)
    }

    /// Ordered method names the aspect declares — used to verify impl blocks are complete.
    #[must_use]
    pub fn aspect_method_names(&self, name: &str) -> Option<&Vec<String>> {
        self.aspect_entry(name).map(|e| &e.method_names)
    }

    /// Return the associated-type declarations for `aspect_name`, if any (unambiguous).
    #[must_use]
    pub fn aspect_assoc_type_decls(&self, aspect_name: &str) -> Option<&Vec<AssocTypeDecl>> {
        self.aspect_entry(aspect_name)
            .map(|e| &e.assoc_type_decls)
            .filter(|d| !d.is_empty())
    }

    /// `aspect_assoc_type_decls` scoped to `current_module` (metel-core#989).
    #[must_use]
    pub(crate) fn aspect_assoc_type_decls_in(
        &self,
        current_module: &[String],
        aspect_name: &str,
    ) -> Option<&Vec<AssocTypeDecl>> {
        self.aspect_entry_in(current_module, aspect_name)
            .map(|e| &e.assoc_type_decls)
            .filter(|d| !d.is_empty())
    }

    /// Register the concrete associated-type bindings for `impl Aspect for Target`
    /// (RFC-0082 §2). `target` is resolved from `current_module`'s scope — same
    /// convention as `register_aspect_impl`.
    pub fn register_impl_assoc_types(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        arguments: Vec<Type>,
        bindings: HashMap<String, Type>,
    ) {
        let Some(target_id) = self.resolve_type_key(current_module, target) else {
            return;
        };
        let at = self
            .impl_assoc_types_at
            .entry((target_id, aspect.to_string()))
            .or_default();
        if !at.iter().any(|(known, _)| *known == arguments) {
            at.push((arguments, bindings.clone()));
        }
        self.impl_assoc_types
            .entry((target_id, aspect.to_string()))
            .or_default()
            .extend(bindings);
    }

    /// Register a generic impl's associated types (metel-core#2376).
    pub fn register_generic_impl_assoc_types(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        template: GenericAssocTemplate,
    ) {
        let Some(target_id) = self.resolve_type_key(current_module, target) else {
            return;
        };
        self.generic_impl_assoc_types
            .entry((target_id, aspect.to_string()))
            .or_default()
            .push(template);
    }

    /// The associated type `assoc` of `ty`'s implementation of `aspect`, for a concrete `ty`: a
    /// concrete impl's binding, or a generic impl's instantiated at `ty`'s arguments, with each
    /// parameter that only an equality names taken from the projection it equals (`extend<C, F>
    /// W<F>: Step where F: Step<Out = C> { type Out := C; }` gives `W<Show>` `Show`'s `Out`,
    /// metel-core#2376).
    #[must_use]
    pub fn impl_assoc_type_of(
        &self,
        current_module: &[String],
        ty: &Type,
        aspect: &str,
        arguments: Option<&[Type]>,
        assoc: &str,
    ) -> Option<Type> {
        self.impl_assoc_type_at_depth(current_module, ty, aspect, arguments, assoc, 0)
    }

    fn impl_assoc_type_at_depth(
        &self,
        current_module: &[String],
        ty: &Type,
        aspect: &str,
        arguments: Option<&[Type]>,
        assoc: &str,
        depth: usize,
    ) -> Option<Type> {
        const MAX_DEPTH: usize = 16;
        let Type::Named(name, target_args, identity) = ty else {
            return None;
        };
        if let Some(found) =
            self.impl_assoc_type_through(current_module, name, identity, aspect, arguments, assoc)
        {
            return Some(found.clone());
        }
        if depth >= MAX_DEPTH {
            return None;
        }
        let target_id = identity
            .get()
            .or_else(|| self.resolve_type_key(current_module, name))?;
        let templates = self
            .generic_impl_assoc_types
            .get(&(target_id, aspect.to_string()))?;
        let span = Span::new(0, 0, "");
        let mut answers = templates.iter().filter_map(|template| {
            let binding = template.bindings.get(assoc)?;
            if template.target_args.len() != target_args.len() {
                return None;
            }
            let mut subst = Substitution::new();
            for (pattern, actual) in template.target_args.iter().zip(target_args) {
                let delta = unify(&subst.apply(pattern), &type_to_infer(actual)).ok()?;
                subst = subst.compose(&delta);
            }
            // An equality can fix the base of another: settle until nothing changes.
            for _ in 0..=template.equalities.len() {
                let mut changed = false;
                for (base, eq_aspect, eq_assoc, expected) in &template.equalities {
                    let Ok(base_ty) = super::conversions::infer_type_to_type(
                        &subst.apply(&InferType::Var(*base)),
                        &span,
                    ) else {
                        continue;
                    };
                    let Some(actual) = self.impl_assoc_type_at_depth(
                        current_module,
                        &base_ty,
                        eq_aspect,
                        None,
                        eq_assoc,
                        depth + 1,
                    ) else {
                        continue;
                    };
                    let expected = subst.apply(expected);
                    if !free_vars(&expected).is_empty() {
                        let delta = unify(&expected, &type_to_infer(&actual)).ok()?;
                        subst = subst.compose(&delta);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            super::conversions::infer_type_to_type(&subst.apply(binding), &span).ok()
        });
        let first = answers.next()?;
        answers.all(|other| other == first).then_some(first)
    }

    /// As [`impl_assoc_type_for`](Self::impl_assoc_type_for), in the impl of `aspect` at `arguments`
    /// when the projection's bound names them (RFC-0228 section 1.4). Without arguments, a type
    /// whose impls of the aspect bind `assoc` differently has no one answer: `None`.
    #[must_use]
    pub fn impl_assoc_type_through(
        &self,
        current_module: &[String],
        target: &str,
        identity: &crate::data::types::NominalId,
        aspect: &str,
        arguments: Option<&[Type]>,
        assoc_name: &str,
    ) -> Option<&Type> {
        let target_id = identity
            .get()
            .or_else(|| self.resolve_type_key(current_module, target))?;
        if let Some(impls) = self
            .impl_assoc_types_at
            .get(&(target_id, aspect.to_string()))
        {
            if let Some(arguments) = arguments {
                return impls
                    .iter()
                    .find(|(known, _)| known.as_slice() == arguments)
                    .and_then(|(_, bindings)| bindings.get(assoc_name));
            }
            let mut found = impls
                .iter()
                .filter_map(|(_, bindings)| bindings.get(assoc_name));
            let first = found.next()?;
            return found.all(|other| other == first).then_some(first);
        }
        self.impl_assoc_type_for(current_module, target, identity, aspect, assoc_name)
    }

    /// Remember how the impl of `aspect` for the nominal type `target` came to exist (RFC-0211 rule 7). The first
    /// one registered is kept; a second one for the same pair is a coherence error reported elsewhere.
    pub fn register_impl_origin(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        origin: ImplOrigin,
    ) {
        let Some(id) = self.resolve_type_key(current_module, target) else {
            return;
        };
        self.impl_origins
            .entry((id, aspect.to_string()))
            .or_insert(origin);
    }

    /// How the impl of `aspect` for the nominal type named `brand` came to exist, if one is registered.
    #[must_use]
    pub fn impl_origin(
        &self,
        current_module: &[String],
        brand: &str,
        aspect: &str,
    ) -> Option<&ImplOrigin> {
        let id = self.resolve_type_key_broad(current_module, brand)?;
        self.impl_origins.get(&(id, aspect.to_string()))
    }

    /// The aspect through which the nominal type named `brand` has a method called `method` (RFC-0211: a call of it on a
    /// residual is judged as the bound `T: aspect` is), preferring one that is written or derived for the type.
    #[must_use]
    pub fn aspect_providing_method(
        &self,
        current_module: &[String],
        brand: &str,
        method: &str,
    ) -> Option<String> {
        let id = self.resolve_type_key_broad(current_module, brand)?;
        let mut candidates: Vec<&String> = self
            .impl_origins
            .keys()
            .filter(|(owner, _)| *owner == id)
            .map(|(_, aspect)| aspect)
            .collect();
        candidates.sort();
        candidates
            .into_iter()
            .find(|aspect| {
                self.aspect_method_defs_in(current_module, aspect)
                    .is_some_and(|defs| defs.iter().any(|def| def.name == method))
            })
            .cloned()
    }

    /// The note that says why the residual of the nominal type `brand` does not satisfy `aspect` (RFC-0211 rule 7):
    /// a brand that grants no `Copy`, a written impl of the whole type (named, with where it is written), a
    /// derived impl whose template is not yet available. Empty when the brand has no impl of the aspect at all.
    #[must_use]
    pub fn residual_unsatisfied_note(
        &self,
        current_module: &[String],
        brand: &str,
        aspect: &str,
    ) -> String {
        if self.is_copy_aspect(current_module, aspect)
            || (aspect == "Clone" && self.brand_grants_copy(current_module, brand))
        {
            return if self.brand_grants_copy(current_module, brand) {
                format!(
                    "a field the residual still holds is not `{aspect}`, so a residual of `{brand}` is not"
                )
            } else {
                format!(
                    "`{brand}` does not grant `Copy`, and a residual is `Copy` only when its brand's declaration grants it"
                )
            };
        }
        match self.impl_origin(current_module, brand, aspect) {
            Some(ImplOrigin::Written(span)) => format!(
                "`{brand}` has a written impl of `{aspect}` at {}:{}:{}; an impl of the whole type does not apply to a residual, because its body may read a field the residual no longer has",
                span.filename, span.line, span.col
            ),
            Some(ImplOrigin::Derived) => format!(
                "`{brand}` derives `{aspect}`; the template that would extend a derived impl to a residual is not yet available"
            ),
            None => String::new(),
        }
    }

    /// Look up a concrete associated-type binding for a specific impl.
    /// Returns `Some(ty)` if `Target: Aspect` has `type AssocName = ty`.
    #[must_use]
    pub fn impl_assoc_type(
        &self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        assoc_name: &str,
    ) -> Option<&Type> {
        let target_id = self.resolve_type_key(current_module, target)?;
        self.impl_assoc_types
            .get(&(target_id, aspect.to_string()))?
            .get(assoc_name)
    }

    /// As [`impl_assoc_type`](Self::impl_assoc_type), for a type that carries its declaration's identity: a
    /// block-local type has no name the module can resolve, so the identity is asked first (metel-core#1979).
    #[must_use]
    pub fn impl_assoc_type_for(
        &self,
        current_module: &[String],
        target: &str,
        identity: &crate::data::types::NominalId,
        aspect: &str,
        assoc_name: &str,
    ) -> Option<&Type> {
        identity
            .get()
            .and_then(|id| {
                self.impl_assoc_types
                    .get(&(id, aspect.to_string()))?
                    .get(assoc_name)
            })
            .or_else(|| self.impl_assoc_type(current_module, target, aspect, assoc_name))
    }

    /// Registers `impl aspect for target` with `type_args`. `target` is resolved from
    /// `current_module`'s scope to its `SymbolId`; `aspect` stays a literal name (see
    /// `impl_aspect_env`'s doc). A no-op if `target` can't be resolved from that
    /// module's scope — matches this registry's existing graceful-degradation style
    /// elsewhere (e.g. `symbols` being absent entirely on the tolerated no-resolver
    /// path) rather than surfacing an error a caller has no good way to act on; a
    /// genuinely unresolvable target name is caught earlier, by the typechecker's own
    /// name resolution over the impl block itself.
    pub fn register_aspect_impl(
        &mut self,
        current_module: &[String],
        target: &str,
        aspect: &str,
        type_args: Vec<Type>,
    ) {
        let Some(target_id) = self.resolve_type_position_id(current_module, target) else {
            return;
        };
        self.register_aspect_impl_by_id(target_id, aspect, type_args);
    }

    /// Registers `impl aspect for target` with `target` already resolved to an id —
    /// for the handful of hand-registered builtin impls (`Range`/`RangeInclusive`'s
    /// `Iterable`) whose target is a fixed `SYM_TYPE_*` constant, not a name needing
    /// scope resolution.
    pub fn register_aspect_impl_by_id(
        &mut self,
        target: SymbolId,
        aspect: &str,
        type_args: Vec<Type>,
    ) {
        self.impl_aspect_env
            .entry((target, aspect.to_string()))
            .or_default()
            .push(type_args);
    }

    /// Checks `(target, "From")` for an impl with first type-arg matching `source`.
    /// `target` is resolved from `current_module`'s scope; `"From"` is matched
    /// literally — see `impl_aspect_env`'s doc for why the aspect half stays
    /// name-keyed (a module-local `aspect From<T>` must not shadow the builtin one for
    /// this specific bookkeeping).
    #[must_use]
    pub fn has_from_impl(&self, current_module: &[String], target: &str, source: &Type) -> bool {
        let Some(target_id) = self.resolve_type_position_id(current_module, target) else {
            return false;
        };
        self.impl_aspect_env
            .get(&(target_id, "From".to_string()))
            .is_some_and(|impls| impls.iter().any(|args| args.first() == Some(source)))
    }

    /// Returns the element type registered for `(target, "Iterable")`, if any. See
    /// `has_from_impl`'s doc for why the aspect half stays name-keyed.
    #[must_use]
    pub fn iterable_elem_type(&self, current_module: &[String], target: &str) -> Option<&Type> {
        let target_id = self.resolve_type_position_id(current_module, target)?;
        self.impl_aspect_env
            .get(&(target_id, "Iterable".to_string()))
            .and_then(|impls| impls.first())
            .and_then(|args| args.first())
    }

    pub(crate) fn raw_struct_env(&self) -> &HashMap<SymbolId, Vec<FieldEntry>> {
        &self.struct_env
    }

    pub(crate) fn raw_struct_type_params(&self) -> &HashMap<SymbolId, Vec<TypeVar>> {
        &self.struct_type_params
    }

    pub(crate) fn raw_method_env(&self) -> &HashMap<SymbolId, HashMap<String, InferType>> {
        &self.method_env
    }

    /// Copy all entries from `other` into `self`, without overwriting existing entries.
    /// Used by `check_impl` to seed a module's registry with type definitions from
    /// already-checked dependency modules. See ADR-0032.
    // One independent per-field merge block per registry field; splitting it up
    // would scatter one coherent operation across many small functions with no
    // real gain in clarity.
    #[allow(clippy::too_many_lines)]
    // arch-implements: ["arch.type-inference.requirement-2"]
    pub fn merge_from(&mut self, other: &TypeDefinitionRegistry) {
        // The entries below are id-keyed and merged without overwriting, so ids minted from now on
        // must not repeat any of `other`'s block-local ids (metel-core#1546).
        self.local_type_ids.advance_past(&other.local_type_ids);
        for (k, v) in &other.struct_env {
            self.struct_env.entry(*k).or_insert_with(|| v.clone());
        }
        // Record-vs-struct kind is needed for cross-module structural record
        // impl lookup just as the field table is. Imported nominal records must
        // remain eligible for record-target impls (including std::core's
        // field-wise Clone blanket impl).
        for (k, v) in &other.struct_decl_modules {
            self.struct_decl_modules
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.type_decl_names {
            self.type_decl_names.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.type_decl_ids {
            self.type_decl_ids.entry(k.clone()).or_insert(*v);
        }
        for (k, v) in &other.struct_visibility {
            self.struct_visibility
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.struct_type_params {
            self.struct_type_params
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.struct_generic_names {
            self.struct_generic_names
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.type_param_aspect_arguments {
            self.type_param_aspect_arguments
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.method_scheme_env {
            // Merge per-method, not per-type: a type may already have some method
            // schemes here (e.g. List's native methods registered into this
            // module's registry) while `other` carries that type's bodied methods
            // (List::map/filter/... checked in std::core). A type-level or_insert
            // would drop the latter entirely.
            let entry = self.method_scheme_env.entry(*k).or_default();
            for (method_name, scheme) in v {
                entry
                    .entry(method_name.clone())
                    .or_insert_with(|| scheme.clone());
            }
        }
        for (k, v) in &other.method_scheme_variants {
            // Concatenate variant lists (cross-module conditional impls for the
            // same method are legitimate).
            let entry = self.method_scheme_variants.entry(*k).or_default();
            for (method_name, variants) in v {
                entry
                    .entry(method_name.clone())
                    .or_default()
                    .extend(variants.iter().cloned());
            }
        }
        for (k, v) in &other.method_variant_spans {
            // Kept in lockstep with `method_scheme_variants` just above.
            let entry = self.method_variant_spans.entry(*k).or_default();
            for (method_name, spans) in v {
                entry
                    .entry(method_name.clone())
                    .or_default()
                    .extend(spans.iter().cloned());
            }
        }
        for (k, v) in &other.aspect_method_variants {
            let entry = self.aspect_method_variants.entry(*k).or_default();
            for (method_name, variants) in v {
                entry
                    .entry(method_name.clone())
                    .or_default()
                    .extend(variants.iter().cloned());
            }
        }
        for (method_name, scheme) in &other.array_method_scheme_env {
            self.array_method_scheme_env
                .entry(method_name.clone())
                .or_insert_with(|| scheme.clone());
        }
        for (method_name, variants) in &other.array_method_scheme_variants {
            self.array_method_scheme_variants
                .entry(method_name.clone())
                .or_default()
                .extend(variants.iter().cloned());
        }
        for (method_name, variants) in &other.record_method_scheme_variants {
            self.record_method_scheme_variants
                .entry(method_name.clone())
                .or_default()
                .extend(variants.iter().cloned());
        }
        for (method_name, receiver) in &other.record_method_receiver_env {
            self.record_method_receiver_env
                .entry(method_name.clone())
                .or_insert_with(|| receiver.clone());
        }
        for (span, receiver) in &other.method_receivers_by_span {
            self.method_receivers_by_span
                .entry(span.clone())
                .or_insert_with(|| receiver.clone());
        }
        for (span, aspect) in &other.method_aspects_by_span {
            self.method_aspects_by_span
                .entry(span.clone())
                .or_insert(*aspect);
        }
        for (span, arguments) in &other.record_method_aspect_arguments {
            self.record_method_aspect_arguments
                .entry(span.clone())
                .or_insert_with(|| arguments.clone());
        }
        for (method, spans) in &other.record_method_definition_spans {
            self.record_method_definition_spans
                .entry(method.clone())
                .or_default()
                .extend(spans.iter().cloned());
        }
        for (span, scheme) in &other.generic_method_schemes_by_span {
            self.generic_method_schemes_by_span
                .entry(span.clone())
                .or_insert_with(|| scheme.clone());
        }
        for (span, arguments) in &other.generic_method_aspect_arguments {
            self.generic_method_aspect_arguments
                .entry(span.clone())
                .or_insert_with(|| arguments.clone());
        }
        // Which of a struct's parameters are rows or records, for a use of an imported struct
        // (metel-core#2495): without them every parameter of it reads as an ordinary type.
        for (k, v) in &other.type_param_row_kinds {
            self.type_param_row_kinds
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.type_param_record_kinds {
            self.type_param_record_kinds
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.type_param_bounds {
            self.type_param_bounds
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.neg_type_param_bounds {
            self.neg_type_param_bounds
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.fun_bounds {
            self.fun_bounds
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.neg_fun_bounds {
            self.neg_fun_bounds
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.fun_assoc_eq_constraints {
            self.fun_assoc_eq_constraints
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        // The aspect arguments a function's bounds name, so a caller in another module compares them
        // (metel-core#1988). The keys are type variables, unique across modules, so a function of the same
        // name elsewhere cannot be confused with this one.
        for (k, v) in &other.fun_aspect_arguments {
            self.fun_aspect_arguments
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.method_env {
            // Merge per-method, not per-type (see `method_scheme_env` above): two
            // independent modules can each implement a different aspect for the
            // same foreign type (e.g. `impl Shower for Point` in one module and
            // `impl Debugger for Point` in another). A type-level or_insert would
            // silently drop whichever one is merged second.
            // An inherent method from `other` replaces an aspect's entry merged earlier
            // (metel-core#2479); otherwise the first module's entry stays.
            let entry = self.method_env.entry(*k).or_default();
            for (method_name, ty) in v {
                let key = (*k, method_name.clone());
                if other.inherent_methods.contains(&key) && !self.inherent_methods.contains(&key) {
                    entry.insert(method_name.clone(), ty.clone());
                } else {
                    entry
                        .entry(method_name.clone())
                        .or_insert_with(|| ty.clone());
                }
            }
        }
        for (k, v) in &other.method_receiver_env {
            let entry = self.method_receiver_env.entry(*k).or_default();
            for (method_name, receiver) in v {
                let key = (*k, method_name.clone());
                if other.inherent_methods.contains(&key) && !self.inherent_methods.contains(&key) {
                    entry.insert(method_name.clone(), receiver.clone());
                } else {
                    entry
                        .entry(method_name.clone())
                        .or_insert_with(|| receiver.clone());
                }
            }
        }
        self.inherent_methods
            .extend(other.inherent_methods.iter().cloned());
        for (method_name, ty) in &other.array_method_env {
            self.array_method_env
                .entry(method_name.clone())
                .or_insert_with(|| ty.clone());
        }
        for (method_name, receiver) in &other.array_method_receiver_env {
            self.array_method_receiver_env
                .entry(method_name.clone())
                .or_insert_with(|| receiver.clone());
        }
        for (k, v) in &other.enum_env {
            self.enum_env.entry(*k).or_insert_with(|| v.clone());
        }
        for (variant_name, enum_ids) in &other.variant_declaring_enums {
            let entry = self
                .variant_declaring_enums
                .entry(variant_name.clone())
                .or_default();
            for enum_id in enum_ids {
                if !entry.contains(enum_id) {
                    entry.push(*enum_id);
                }
            }
        }
        for (k, v) in &other.enum_decl_modules {
            self.enum_decl_modules
                .entry(*k)
                .or_insert_with(|| v.clone());
        }
        for (k, entries) in &other.aspects {
            let slot = self.aspects.entry(k.clone()).or_default();
            for entry in entries {
                if !slot
                    .iter()
                    .any(|e| e.declaring_module == entry.declaring_module)
                {
                    slot.push(entry.clone());
                }
            }
        }
        for (name, aspects) in &other.symbolic_named_aspects {
            self.symbolic_named_aspects
                .entry(name.clone())
                .or_insert_with(|| aspects.clone());
        }
        for (id, incoming) in &other.erased_impls {
            let entries = self.erased_impls.entry(*id).or_default();
            for entry in incoming {
                if !entries.iter().any(|existing| existing.span == entry.span) {
                    entries.push(entry.clone());
                }
            }
        }
        for (k, v) in &other.impl_aspect_env {
            self.impl_aspect_env
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        self.unconditional_ownership_impls
            .extend(other.unconditional_ownership_impls.iter().copied());
        self.uncertain_ownership_impls
            .extend(other.uncertain_ownership_impls.iter().copied());
        for (key, rules) in &other.ownership_rules {
            self.ownership_rules
                .entry(*key)
                .or_default()
                .extend(rules.iter().cloned());
        }
        for (k, v) in &other.conditional_impl_bounds {
            // Concatenate: multiple modules can each declare a conditional impl
            // for the same (target, aspect) pair.
            self.conditional_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.bare_impl_bounds {
            self.bare_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.record_impl_bounds {
            self.record_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.array_impl_bounds {
            self.array_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.neg_conditional_impl_bounds {
            self.neg_conditional_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.bare_neg_impl_bounds {
            self.bare_neg_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.array_neg_impl_bounds {
            self.array_neg_impl_bounds
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.neg_impl_env {
            self.neg_impl_env
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.impl_assoc_types {
            self.impl_assoc_types
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &other.generic_impl_assoc_types {
            self.generic_impl_assoc_types
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
    }

    /// Stamp every struct field and enum variant entry with its interned
    /// [`FieldId`] / [`VariantId`] from the whole-graph [`MemberTable`]
    /// (ADR-0054 / #1068). Run once after the module's registry is built and
    /// merged, so later phases (move-check field-type projection) select an
    /// entry by frozen id rather than by source spelling.
    ///
    /// Idempotent and merge-order independent: `members` is deterministic for
    /// one resolved graph and keyed by `(owner SymbolId, member name)`, so
    /// re-stamping a merged-in entry yields the same id. Block-local types
    /// (synthetic ids the name resolver never saw) stay `None`. A `None`
    /// `members` is required: every checking entry point carries an identity context.
    pub fn stamp_member_ids(&mut self, members: &MemberTable) {
        // (module-level types; see `stamp_local_member_ids` for block-local ones)
        for (&owner, fields) in &mut self.struct_env {
            for field in fields.iter_mut() {
                field.id = members.field(owner, &field.name);
            }
        }
        for (&owner, info) in &mut self.enum_env {
            for variant in &mut info.variants {
                variant.id = members.variant(owner, &variant.name);
                for field in &mut variant.fields {
                    // Variant fields are interned variant-qualified on the enum
                    // owner (see `identity::collect_members`).
                    field.id = members.field(owner, &format!("{}::{}", variant.name, field.name));
                }
            }
        }
    }
}

impl TypeDefinitionRegistry {
    /// Stamp the entries of the block-local type `owner` with the ids interned for the members of the
    /// declaration it was registered from (ADR-0068). `stamp_member_ids` cannot: a block-local type
    /// has no name-resolver symbol, and is registered after it has run.
    pub fn stamp_local_member_ids(
        &mut self,
        owner: SymbolId,
        members: &crate::identity::LocalMembers,
    ) {
        let Some(declaration) = self.local_type_decl_spans.get(&owner).cloned() else {
            return;
        };
        if let Some(fields) = self.struct_env.get_mut(&owner) {
            for field in fields.iter_mut() {
                field.id = members.field(&declaration, &field.name);
            }
        }
        if let Some(info) = self.enum_env.get_mut(&owner) {
            for variant in &mut info.variants {
                variant.id = members.variant(&declaration, &variant.name);
                for field in &mut variant.fields {
                    field.id =
                        members.field(&declaration, &format!("{}::{}", variant.name, field.name));
                }
            }
        }
    }
}

impl Default for TypeDefinitionRegistry {
    fn default() -> Self {
        Self::new()
    }
}

// ── Phase 7: Inference Context ────────────────────────────────────────────────

/// A method contract selected by definition-time inference. The call's span is
/// only a transient join key; consumers receive the frozen contract instead.
#[derive(Debug, Clone)]
pub(crate) struct DefinitionMethodFact {
    pub contract: InferType,
    pub receiver: crate::data::ast::ReceiverKind,
    pub origin: crate::data::abstract_body::AbstractMethodOrigin,
    /// The method's scheme instantiated with fresh variables for the impl's and the method's own type
    /// parameters, before the receiver's type arguments were pinned: the result is tied to the receiver and the
    /// arguments only through these variables (metel-core#2013). `None` where the contract has no such fresh
    /// instance (an aspect method, an array method, a method of a concrete impl).
    pub unsolved: Option<InferType>,
}

/// The selected declaration behind a non-lexical value path. Its solved type
/// is retained separately; ownership consumers never resolve the path again.
#[derive(Debug, Clone)]
pub(crate) enum DefinitionPathFact {
    StaticMember {
        owner: crate::identity::SymbolId,
        member: String,
    },
    UnitVariant(crate::identity::VariantId),
}

/// A closure written without a capture list must capture only provably `Copy`
/// locals (spec legality-6). The obligation is judged after solving, against the
/// bounds in force where the closure was written, not per instantiation.
#[derive(Debug, Clone)]
pub(crate) struct ImplicitCaptureCopyObligation {
    pub closure_span: Span,
    pub name: String,
    pub ty: InferType,
    pub assumptions: AspectAssumptions,
}

/// The legality-8 and legality-25 checks owed by a closure bound with no annotation, which has no
/// expected function type to take `once` or `var` from (metel-core#1684).
#[derive(Debug, Clone)]
pub(crate) struct DeferredClosureCheck {
    pub span: Span,
    /// A capture returned as the tail without `once`: `T0027` if its type is not `Copy`.
    pub once: Option<ImplicitCaptureCopyObligation>,
    /// A write to a capture without `var`: `T0028`.
    pub write: Option<super::closure_uses::CaptureWriteViolation>,
    /// The parameter type the closure is passed to, when it is a call argument. A function type
    /// there gives the closure its `once` and `var` (legality-18).
    pub expected: Option<InferType>,
}

#[derive(Debug, Clone)]
pub(crate) struct DefinitionImplicitCapture {
    pub name: String,
    pub span: Span,
    pub ty: InferType,
}

#[derive(Debug, Clone)]
pub(crate) enum DefinitionMatchPatternKind {
    Wildcard,
    Literal(crate::data::ast::Literal),
    Binding,
    Array,
    Record,
    Struct(crate::identity::symbols::SymbolId),
    Variant(crate::identity::VariantId),
}

#[derive(Debug, Clone)]
pub(crate) struct DefinitionMatchPattern {
    pub kind: DefinitionMatchPatternKind,
    pub bindings: Vec<(Option<FieldId>, String, Span, InferType)>,
    pub enum_variants: Vec<crate::identity::VariantId>,
}

/// State threaded through the entire AST walk during type inference.
///
/// Owns the variable generator, both environments, and the accumulated
/// constraint list. Call `solve()` after the walk to get the final substitution.
///
/// `mono_env` is a scope stack: call `push_scope`/`pop_scope` in matched pairs
/// when entering and leaving lexical scopes (function bodies, blocks).
/// `poly_env` is scoped like `mono_env`; each `push_scope`/`pop_scope` adds/removes a layer.
pub struct InferContext {
    var_gen: TypeVarGenerator,
    mono_env: Vec<HashMap<String, (InferType, bool)>>,
    poly_env: Vec<HashMap<String, TypeScheme>>,
    /// Per scope level, the names bound there by a hoisted local `fun`: items, not locals
    /// of the enclosing function (RFC-0195). Kept in step with `mono_env`/`poly_env`.
    local_fun_items: Vec<HashSet<String>>,
    /// The enclosing function bodies being inferred, innermost last, for diagnostics.
    enclosing_fun_names: Vec<String>,
    /// Private top-level functions for which RFC-0193's closure rewrite is safe to suggest.
    closure_rewrite_candidates: HashSet<String>,
    /// Functions with no return type, keyed by the span of their tail, with the closure rewrite to
    /// offer (RFC-0193).
    omitted_returns: HashMap<(String, usize, usize), (String, Option<String>)>,
    /// `let`-bound closures that stayed monomorphic (RFC-0196), by name.
    monomorphic_closures: HashMap<String, bool>,
    /// Arguments of calls to those closures, keyed by span, with the closure's name.
    monomorphic_closure_arguments: HashMap<(String, usize, usize), (String, bool)>,
    constraints: Vec<Constraint>,
    current_return_type: Option<InferType>,
    current_break_type: Option<InferType>,
    loop_depth: usize,
    registry: TypeDefinitionRegistry,
    /// Type-param name → `TypeVar` for the currently-being-inferred generic function.
    /// Empty when inferring a non-generic function or at top level.
    current_type_params: HashMap<String, TypeVar>,
    /// `TypeVar` → aspect names for the current generic function's bounded type params.
    /// Parallel to `current_type_params`; swapped in/out alongside it.
    current_type_param_bounds: HashMap<TypeVar, Vec<GenericBound>>,
    /// The type whose implementation is being checked, for an aspect-qualified `Self` path in a
    /// default body (RFC-0282): what `[Self, "..as A", f]` resolves against.
    current_self_type: Option<String>,
    /// Concrete or enclosing-generic arguments of the body's declared aspect bounds.
    current_aspect_type_arguments: AspectTypeArguments,
    /// Negative bounds for the current generic body, kept separate so a
    /// negative row condition is never mistaken for a positive row fact.
    current_negative_type_param_bounds: HashMap<TypeVar, Vec<GenericBound>>,
    /// Labels known to be absent from a row parameter in the current generic body.
    /// A decomposition `R = { token: String, ..Rest }` installs `token` here for
    /// `Rest`; unlike the call-time remainder backfill, this fact is available
    /// while the definition itself is inferred.
    current_row_exclusions: HashMap<TypeVar, Vec<String>>,
    /// RFC-0121/0178: typed decomposition facts from `where R = { fields, ..Rest }`
    /// that are available while checking a generic body.
    current_row_decompositions: RowDecompositions,
    /// RFC-0121 installment 2: `TypeVar` → (expected brand, row) for the current
    /// generic function's `Handle.{ fd, ..R }`-typed parameters. A deliberately
    /// separate, parallel table to `current_type_param_bounds` above -- see
    /// `fun_projection_tail_constraints`'s own doc comment for why this
    /// mechanism never folds into the ordinary bounds table. Swapped in/out
    /// alongside it (entry/exit of each function body).
    current_projection_tail_constraints: HashMap<TypeVar, (String, RowConstraint)>,
    /// Memo + accumulator for symbolic associated-type projections minted while inferring
    /// the CURRENT function/method body. Key: (`base_tv`, `aspect_name`, `assoc_name`) so the
    /// same projection requested twice gets the same placeholder. Reset (swapped, like
    /// `current_type_param_bounds`) on entry/exit of each function/method body.
    current_assoc_projections: AssocProjectionMemo,
    /// The projections a generic declaration's bounds fix (`T: Aspect<Item = X>`), keyed by the
    /// declared variable: the only projections of a declared parameter a body may take to be a
    /// particular type (metel-core#2375). Variables are unique, so the set is never scoped.
    declared_assoc_equalities: HashSet<(TypeVar, String, String)>,
    /// Flat log of everything minted above, in insertion order.
    recorded_assoc_projections: AssocProjectionLog,
    /// Memo for symbolic placeholders minted for an untyped row-bound field access
    /// (`{ name, .. }` — no declared type) while inferring the CURRENT function/method
    /// body. Key: (`base_tv`, field label) so two accesses to the same untyped field
    /// agree on a type. Reset (swapped, like `current_type_param_bounds`) on entry/exit
    /// of each function/method body. Unlike associated-type projections, nothing
    /// downstream needs a flat log of these, so there's no matching "recorded" vec.
    current_row_field_vars: HashMap<(TypeVar, String), TypeVar>,
    current_module_path: Vec<String>,
    /// Names that have same-tier glob conflicts deferred until use. (METEL-98)
    /// Maps name → list of source module paths that both export it.
    deferred_glob_conflicts: HashMap<String, Vec<Vec<String>>>,
    /// `TypeVars` introduced by unsuffixed integer literals (`42`, `1_000`).
    /// Any such var that is still free after constraint solving defaults to `i64`.
    integer_literal_vars: HashSet<TypeVar>,
    /// `TypeVars` introduced by unsuffixed float literals (`3.14`, `2.0`).
    /// Any such var that is still free after constraint solving defaults to `f64`.
    float_literal_vars: HashSet<TypeVar>,
    /// `TypeVars` for opaque return values (RFC-0037). These vars must NOT be bound
    /// to concrete types by the caller - they should remain abstract to enforce opacity.
    opaque_return_vars: HashSet<TypeVar>,
    /// `TypeVar` → the declared generic-parameter name it was minted for (#266),
    /// e.g. the fresh var standing in for `Wrap<T>`'s `T` at one particular
    /// construction site maps to `"T"` here. Consulted by `render_types` so a
    /// diagnostic can show the name the programmer wrote instead of an anonymous
    /// `?1`. Populated only where a fresh var is minted *for* a declared
    /// parameter (struct/enum literal construction so far — see
    /// `tag_declared_var_name`'s callers); an ordinary internal unification
    /// variable that never corresponded to anything in source is never in this
    /// map, and correctly falls back to the message-local placeholder instead.
    declared_var_names: HashMap<TypeVar, String>,
    /// Inferred return type for each closure expression, keyed by the closure span.
    /// Pass 2 reuses this so unannotated closures keep their solved return type.
    closure_return_types: HashMap<Span, InferType>,
    /// Solved type of each closure parameter written without an annotation, keyed by the
    /// parameter's span (metel-core#1624).
    closure_param_types: HashMap<Span, InferType>,
    /// Captured names a closure writes through a `&var self` method call on the receiver binding,
    /// keyed by the closure's span (metel-core#1676). Construction joins them with the writes it
    /// finds syntactically, so legality-25's `var` check sees every form.
    closure_capture_writes: HashMap<Span, std::collections::BTreeSet<String>>,
    /// The closure literals whose body consumes a non-`Copy` capture, so they are `once` without writing it
    /// (closures legality-8, metel-core#2389).
    closure_inferred_once: std::collections::HashSet<Span>,
    /// The held callable that a direct call `f(..)` is being checked as `f.call_mut(..)` for.
    implicit_callable_receiver: Option<String>,
    /// Why a closure literal was given `once` or `var` without either being written: the capture, and
    /// whether it is `once`.
    closure_capability_reasons: HashMap<Span, (String, bool)>,
    /// The `let` bindings initialized with a closure literal: the declaration's span, the name, the literal.
    let_literals: Vec<(Span, String, Span)>,
    /// The names passed as arguments of each call, by the call's span.
    call_ident_arguments: Vec<(Span, Span)>,
    /// Captures a closure consumes by calling a `once` function held in them. Syntax alone cannot
    /// tell such a call from a call of a reusable function.
    closure_capture_call_consumes: HashMap<Span, std::collections::BTreeSet<String>>,
    /// The captures each closure holds a `var` function in and calls (closures legality-30).
    closure_capture_call_mutates: HashMap<Span, std::collections::BTreeSet<String>>,
    /// The closure literals that are `var` from their body (closures legality-25, metel-core#2389).
    closure_inferred_var: std::collections::HashSet<Span>,
    /// What a closure takes from its captures as the receiver of a by-value method, with the type
    /// taken. Which methods take their receiver is known only once the call is resolved.
    closure_capture_receivers: HashMap<Span, Vec<(String, InferType)>>,
    /// The first write to a capture that legality-25 rejects in each closure, keyed by the closure's
    /// span (metel-core#1684). A closure in a position with an expected function type may take
    /// `var` from it, so only the binding that infers the closure with no expected type reports it.
    closure_write_violations: HashMap<Span, super::closure_uses::CaptureWriteViolation>,
    /// A by-value capture each closure returns as its tail without `once`, keyed by the closure's
    /// span: whether that consumes the environment depends on the capture's type (metel-core#1684).
    closure_once_obligations: HashMap<Span, ImplicitCaptureCopyObligation>,
    /// The parameter type each closure literal passed as a call argument is checked against,
    /// keyed by the closure's span. Solved at the end, it may supply `once` or `var` to the literal.
    closure_expected_types: HashMap<Span, InferType>,
    /// The checks owed by closures bound with no annotation, in source order, reported after the
    /// capture-classification checks so legality-19's stage order holds.
    deferred_closure_checks: Vec<DeferredClosureCheck>,
    /// The closures whose bodies are being inferred, innermost last: the closure's span, the index
    /// of its own scope in `mono_env`, and the names its capture list rebinds in that scope.
    closure_write_frames: Vec<(Span, usize, HashSet<String>)>,
    /// Transient provenance joined at handoff; durable abstract operations contain
    /// resolved types and binding identities, never this span-keyed solver table.
    definition_expression_types: HashMap<Span, InferType>,
    definition_call_types: HashMap<Span, InferType>,
    /// The callee's instantiated contract of a call to a named generic function, with its type variables
    /// unsolved (metel-core#2000): the result is related to the arguments only through these variables.
    definition_call_origins: HashMap<Span, InferType>,
    definition_paths: HashMap<Span, DefinitionPathFact>,
    definition_array_lengths: HashSet<Span>,
    /// Calls `e(args)` checked as the method call of a callable aspect, by span (metel-core#2136).
    definition_callable_calls: HashMap<Span, &'static str>,
    definition_nominal_fields: HashMap<Span, crate::identity::FieldId>,
    definition_method_facts: HashMap<Span, DefinitionMethodFact>,
    definition_capture_types: HashMap<Span, InferType>,
    definition_implicit_captures: HashMap<Span, Vec<DefinitionImplicitCapture>>,
    implicit_capture_obligations: Vec<ImplicitCaptureCopyObligation>,
    definition_binding_types: HashMap<Span, InferType>,
    definition_value_boundaries: HashMap<Span, Vec<(InferType, InferType)>>,
    definition_match_patterns: HashMap<Span, DefinitionMatchPattern>,
    definition_record_shapes: HashMap<Span, InferType>,
    definition_templates: HashMap<Span, (TypeScheme, Vec<crate::data::ast::GenericParam>)>,
    definition_snapshot_sites: HashSet<Span>,
    /// The members of the block-local types of the program, to stamp each as it is registered
    /// (ADR-0068).
    local_members: std::rc::Rc<crate::identity::LocalMembers>,
    /// Reference spans of this module that resolve to a function, with its declared parameter names
    /// (RFC-0223): how a keyword-argument call finds the names to bind against.
    callee_params: std::rc::Rc<HashMap<Span, std::rc::Rc<[String]>>>,
    /// As `callee_params`, which of those parameters declare a default (RFC-0248).
    callee_defaults: std::rc::Rc<HashMap<Span, std::rc::Rc<[bool]>>>,
    /// Every declared method's parameter names by method name, graph-wide (RFC-0223).
    method_params: std::rc::Rc<HashMap<String, Vec<crate::identity::MethodParams>>>,
    definition_snapshots: HashMap<Span, Box<super::handoff::ResolvedInferenceFacts>>,
    definition_break_targets: HashSet<TypeVar>,
    definition_diverging_loops: HashSet<Span>,
    definition_aspect_arguments: HashMap<Span, (AspectTypeArguments, AspectTypeArguments)>,
    cached_subst: Rc<Substitution>,
    solved_constraint_count: usize,
    /// RFC-0121 §2: `Rest` derivations waiting for their `R` to resolve to a closed
    /// record. Registered at instantiation, retried at the end of every `solve()`.
    pending_row_remainders: Vec<PendingRowRemainder>,
    pending_row_view_consumes: Vec<(TypeVar, Option<Span>)>,
    /// Row binders and anonymous open-row parameters use ordinary type variables
    /// during inference. Keep their row identity through the final body solve.
    anonymous_row_vars: HashSet<TypeVar>,
    /// Declared parameters whose constraint-induced substitutions need a
    /// definition-site diagnostic span (RFC-0173 D1).  This is independent of
    /// `current_type_params`: the latter is scope-swapped before the final
    /// solve, while provenance must survive until rigidity is checked.
    rigidity_tracked_vars: Vec<TypeVar>,
    /// The most recent constraint that changed a tracked parameter's resolved
    /// type.  A later constraint replaces an earlier variable-to-variable
    /// link, so `T -> U` followed by `U -> i64` correctly reports the latter.
    rigidity_origins: HashMap<TypeVar, Span>,
    solve_stats: SolveStats,
    /// RFC-0111 bare-variant deferrals: (span, variant name, the fresh var standing in
    /// for it). Pass 1 cannot resolve these — only pass 2 knows the expected type — so
    /// each is checked after the final solve. A deferral that never resolved means the
    /// name resolves to nothing at all, which pass 2 will never see because it only ever
    /// runs where an expected type exists. See `unresolved_variant_deferrals`.
    variant_deferrals: Vec<(Span, String, TypeVar)>,
    /// RFC-0137 slice 2 (metel-core#858): flow-sensitive moved-field tracking for
    /// the function/method body currently being inferred. A partial move of a
    /// non-`Copy` struct/`record` field narrows the base binding to an
    /// `InferType::Residual`; reassigning the field widens it back. Reset per body
    /// alongside the other body-local memos; see `typechecker/inference/narrowing.rs`.
    flow: crate::ownership::flow_state::FlowState,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct SolveStats {
    pub solve_calls: u64,
    pub constraints_processed: u64,
    pub solve_ns: u64,
}

impl InferContext {
    /// Create a new inference context with a pre-built registry, a generator
    /// that has already been advanced past all `TypeVars` allocated during registry
    /// construction (ensuring global `TypeVar` uniqueness), and the set of imported
    /// schemes to seed into the `poly_env`. See ADR-0022.
    #[must_use]
    pub fn new(
        registry: TypeDefinitionRegistry,
        type_var_gen: TypeVarGenerator,
        imported_schemes: &HashMap<String, TypeScheme>,
        current_module_path: Vec<String>,
    ) -> Self {
        let mut ctx = Self {
            var_gen: type_var_gen,
            mono_env: vec![HashMap::new()], // root scope pre-pushed
            poly_env: vec![HashMap::new()], // root scope pre-pushed
            local_fun_items: vec![HashSet::new()],
            enclosing_fun_names: Vec::new(),
            closure_rewrite_candidates: HashSet::new(),
            omitted_returns: HashMap::new(),
            monomorphic_closures: HashMap::new(),
            monomorphic_closure_arguments: HashMap::new(),
            constraints: Vec::new(),
            current_return_type: None,
            current_break_type: None,
            loop_depth: 0,
            registry,
            current_type_params: HashMap::new(),
            current_type_param_bounds: HashMap::new(),
            current_self_type: None,
            current_aspect_type_arguments: HashMap::new(),
            current_negative_type_param_bounds: HashMap::new(),
            current_row_exclusions: HashMap::new(),
            current_row_decompositions: HashMap::new(),
            current_projection_tail_constraints: HashMap::new(),
            current_assoc_projections: HashMap::new(),
            declared_assoc_equalities: HashSet::new(),
            recorded_assoc_projections: Vec::new(),
            current_row_field_vars: HashMap::new(),
            current_module_path,
            deferred_glob_conflicts: HashMap::new(),
            integer_literal_vars: HashSet::new(),
            float_literal_vars: HashSet::new(),
            declared_var_names: HashMap::new(),
            opaque_return_vars: HashSet::new(),
            closure_return_types: HashMap::new(),
            closure_param_types: HashMap::new(),
            closure_capture_writes: HashMap::new(),
            closure_inferred_once: std::collections::HashSet::new(),
            implicit_callable_receiver: None,
            closure_capability_reasons: HashMap::new(),
            let_literals: Vec::new(),
            call_ident_arguments: Vec::new(),
            closure_capture_call_consumes: HashMap::new(),
            closure_capture_call_mutates: HashMap::new(),
            closure_inferred_var: std::collections::HashSet::new(),
            closure_capture_receivers: HashMap::new(),
            closure_write_violations: HashMap::new(),
            closure_once_obligations: HashMap::new(),
            closure_expected_types: HashMap::new(),
            deferred_closure_checks: Vec::new(),
            closure_write_frames: Vec::new(),
            definition_expression_types: HashMap::new(),
            definition_call_types: HashMap::new(),
            definition_call_origins: HashMap::new(),
            definition_paths: HashMap::new(),
            definition_array_lengths: HashSet::new(),
            definition_callable_calls: HashMap::new(),
            definition_nominal_fields: HashMap::new(),
            definition_method_facts: HashMap::new(),
            definition_capture_types: HashMap::new(),
            definition_implicit_captures: HashMap::new(),
            implicit_capture_obligations: Vec::new(),
            definition_binding_types: HashMap::new(),
            definition_value_boundaries: HashMap::new(),
            definition_match_patterns: HashMap::new(),
            definition_record_shapes: HashMap::new(),
            definition_templates: HashMap::new(),
            definition_snapshot_sites: HashSet::new(),
            local_members: std::rc::Rc::default(),
            callee_params: std::rc::Rc::default(),
            callee_defaults: std::rc::Rc::default(),
            method_params: std::rc::Rc::default(),
            definition_snapshots: HashMap::new(),
            definition_break_targets: HashSet::new(),
            definition_diverging_loops: HashSet::new(),
            definition_aspect_arguments: HashMap::new(),
            cached_subst: Rc::new(Substitution::new()),
            solved_constraint_count: 0,
            pending_row_remainders: Vec::new(),
            pending_row_view_consumes: Vec::new(),
            anonymous_row_vars: HashSet::new(),
            rigidity_tracked_vars: Vec::new(),
            rigidity_origins: HashMap::new(),
            solve_stats: SolveStats::default(),
            variant_deferrals: Vec::new(),
            flow: crate::ownership::flow_state::FlowState::default(),
        };
        for (name, scheme) in imported_schemes {
            ctx.bind_poly(name, scheme.clone());
        }
        ctx
    }

    /// Register deferred same-tier glob conflicts. T0011 fires at the use site.
    pub fn seed_glob_conflicts(&mut self, conflicts: HashMap<String, Vec<Vec<String>>>) {
        self.deferred_glob_conflicts = conflicts;
    }

    /// If `name` has a deferred same-tier glob conflict, return T0011.
    /// Call this at every name use site before `lookup`.
    #[must_use]
    pub fn check_glob_conflict(
        &self,
        name: &str,
        span: &Span,
    ) -> Option<crate::data::error::MetelError> {
        self.deferred_glob_conflicts.get(name).map(|sources| {
            let m0 = sources.first().map(|m| m.join("::")).unwrap_or_default();
            let m1 = sources.get(1).map(|m| m.join("::")).unwrap_or_default();
            crate::data::error::MetelError::type_error(
                crate::data::error::TypeErrorCode::T0011,
                format!(
                    "import conflict: `{name}` is exported by both `{m0}` and `{m1}`; \
                     use an explicit import to disambiguate: \
                     `import {m0}::{name}` or `import {m1}::{name}`"
                ),
                span,
            )
        })
    }

    /// The error for a name that failed to resolve as a value although this module imported it in
    /// the value namespace: the source module has a function (or `let`) of that name that it does
    /// not export, so the name is private there, not absent (metel-core#1575). `None` when the
    /// module imported no such value.
    ///
    /// The import itself is not rejected, because the same `import` may legitimately bring in a
    /// public type of that name (`struct Foo` beside a private `fun Foo`); the error waits for a
    /// use that finds nothing, so a local of the same name still shadows it.
    #[must_use]
    pub fn private_import_error(
        &self,
        name: &str,
        span: &Span,
    ) -> Option<crate::data::error::MetelError> {
        let binding = self
            .registry
            .scopes
            .get(&self.current_module_path)?
            .explicit
            .get(&(Namespace::Value, name.to_string()))?;
        Some(crate::data::error::MetelError::type_error(
            crate::data::error::TypeErrorCode::T0009,
            format!(
                "visibility error: `{}` is not public in module `{}`",
                binding.source_name,
                binding.source_module.join("::")
            ),
            span,
        ))
    }

    /// Register a struct declared inside a block body (see `infer_block`'s
    /// hoist pass). These have no name-resolver symbol, so the registry mints a
    /// synthetic local id. A generic one gets the same type parameters, bounds and
    /// kinds a module-level generic struct does (metel-core#1556).
    pub fn register_local_struct(&mut self, sd: &StructDecl) {
        let (gen_map, type_params) =
            super::registry::fresh_generic_params(&mut self.var_gen, &sd.generics);
        let fields = sd
            .fields
            .iter()
            .map(|f| FieldEntry {
                name: f.name.clone(),
                ty: type_expr_to_infer_with_generics(&f.type_ann, &gen_map),
                span: f.span.clone(),
                visibility: f.visibility.clone(),
                id: None,
            })
            .collect();
        let owner = self.registry.register_local_struct_fields(
            sd.name.clone(),
            fields,
            self.current_module_path.clone(),
            sd.visibility.clone(),
            sd.span.clone(),
        );
        self.registry
            .stamp_local_member_ids(owner, &self.local_members);
        if !sd.generics.is_empty() {
            super::registry::register_struct_generic_metadata(
                &mut self.registry,
                owner,
                sd,
                &gen_map,
                type_params,
            );
        }
    }

    /// See [`TypeDefinitionRegistry::register_local_aspect_impl`].
    pub fn register_local_aspect_impl(&mut self, ib: &crate::data::ast::ImplBlock) {
        let module = self.current_module_path.clone();
        self.registry.register_local_aspect_impl(&module, ib);
    }

    #[must_use]
    pub fn get_struct_type_params(&self, name: &str) -> Option<&Vec<TypeVar>> {
        self.registry
            .struct_type_params_for(&self.current_module_path, name)
    }

    pub fn push_struct_scope(&mut self) {
        self.registry.push_struct_scope();
    }
    pub fn pop_struct_scope(&mut self) {
        self.registry.pop_struct_scope();
    }

    /// `type_name` is resolved from `current_module_path`'s own scope
    /// (falling back to the bare-name index) to the `SymbolId` the method
    /// tables are actually keyed by (metel-core#1124). A no-op if `type_name`
    /// isn't resolvable at all -- shouldn't happen for a legitimate `extend`
    /// whose target type-checked.
    /// Record a method of an impl that applies an aspect to type arguments (metel-core#1987), for an impl written
    /// where the module-level pass did not see it (a block body).
    pub fn register_aspect_method_variant_of(
        &mut self,
        type_name: &str,
        method: &crate::data::ast::FunDecl,
        aspect: &str,
        arguments: Vec<crate::data::types::Type>,
        fun_ty: &InferType,
    ) {
        let Some(owner) = self
            .registry
            .resolve_type_id(&self.current_module_path, type_name)
        else {
            return;
        };
        let Ok(ty) =
            crate::pipeline::type_checking::conversions::infer_type_to_type(fun_ty, &method.span)
        else {
            return;
        };
        self.registry.register_aspect_method_variant(
            owner,
            method.name.clone(),
            AspectMethodVariant {
                aspect: aspect.to_string(),
                arguments,
                ty,
                span: method.span.clone(),
            },
        );
    }

    /// `inherent`: see [`TypeDefinitionRegistry::register_method`].
    pub fn register_method(
        &mut self,
        type_name: &str,
        method_name: String,
        fun_ty: InferType,
        inherent: bool,
    ) {
        let Some(owner) = self
            .registry
            .resolve_type_id(&self.current_module_path, type_name)
        else {
            return;
        };
        self.registry
            .register_method(owner, method_name, fun_ty, inherent);
    }

    /// The receiver form of a method written in a block body for a type declared there (metel-core#1979):
    /// the module-level registration never saw it, and the abstract body of a generic function that calls the
    /// method needs it to retain the call's dispatch contract. `type_name` is resolved as in
    /// [`register_method`](Self::register_method).
    pub fn register_local_method_receiver(
        &mut self,
        type_name: &str,
        method_name: &str,
        method_span: &crate::data::ast::Span,
        receiver: crate::data::ast::ReceiverKind,
        inherent: bool,
    ) {
        self.registry
            .register_definition_receiver(method_span.clone(), receiver.clone());
        if let Some(owner) = self
            .registry
            .resolve_type_id(&self.current_module_path, type_name)
        {
            self.registry.register_method_receiver(
                owner,
                method_name.to_string(),
                receiver,
                inherent,
            );
        }
    }

    pub fn register_array_method(&mut self, method_name: String, fun_ty: InferType) {
        self.registry.register_array_method(method_name, fun_ty);
    }

    #[must_use]
    pub fn get_struct_fields(
        &self,
        name: &str,
    ) -> Option<&Vec<crate::pipeline::type_checking::type_engine::FieldEntry>> {
        self.registry.struct_fields(&self.current_module_path, name)
    }

    #[must_use]
    pub fn get_method_type(&self, type_name: &str, method_name: &str) -> Option<&InferType> {
        self.registry
            .method_type(&self.current_module_path, type_name, method_name)
    }

    #[must_use]
    pub fn get_array_method_type(&self, method_name: &str) -> Option<&InferType> {
        self.registry.array_method_type(method_name)
    }

    #[must_use]
    pub fn get_method_receiver_kind(
        &self,
        type_name: &str,
        method_name: &str,
    ) -> Option<&ReceiverKind> {
        self.registry
            .method_receiver_kind(&self.current_module_path, type_name, method_name)
    }

    #[must_use]
    pub fn get_array_method_receiver_kind(&self, method_name: &str) -> Option<&ReceiverKind> {
        self.registry.array_method_receiver_kind(method_name)
    }

    /// Register an enum declared inside a block body (see `infer_block`'s hoist
    /// pass). These have no name-resolver symbol, so the registry mints a
    /// synthetic local id. A generic one gets the same type parameters, bounds and
    /// kinds a module-level generic enum does (metel-core#1556).
    pub fn register_local_enum(&mut self, ed: &EnumDecl) {
        let (gen_map, type_params) =
            super::registry::fresh_generic_params(&mut self.var_gen, &ed.generics);
        let variants = ed
            .variants
            .iter()
            .map(|v| VariantInfo {
                name: v.name.clone(),
                fields: v
                    .fields
                    .iter()
                    .map(|f| FieldEntry {
                        name: f.name.clone(),
                        ty: type_expr_to_infer_with_generics(&f.type_ann, &gen_map),
                        span: f.span.clone(),
                        visibility: f.visibility.clone(),
                        id: None,
                    })
                    .collect(),
                id: None,
            })
            .collect();
        let owner = self.registry.register_local_enum(
            ed.name.clone(),
            EnumInfo {
                type_params,
                variants,
            },
            self.current_module_path.clone(),
            ed.span.clone(),
        );
        self.registry
            .stamp_local_member_ids(owner, &self.local_members);
        if !ed.generics.is_empty() {
            super::registry::register_enum_generic_metadata(
                &mut self.registry,
                owner,
                ed,
                &gen_map,
            );
        }
    }

    #[must_use]
    pub fn get_enum(&self, name: &str) -> Option<&EnumInfo> {
        self.registry.enum_info(&self.current_module_path, name)
    }

    #[must_use]
    pub fn aspect_method_defs(&self, name: &str) -> Option<&Vec<AspectMethod>> {
        self.registry
            .aspect_method_defs_in(&self.current_module_path, name)
    }

    /// `aspect_generics` scoped to the module being inferred (metel-core#989).
    #[must_use]
    pub fn aspect_generics(&self, name: &str) -> Option<&Vec<String>> {
        self.registry
            .aspect_generics_in(&self.current_module_path, name)
    }

    /// `aspect_declaring_module` scoped to the module being inferred (metel-core#989).
    #[must_use]
    pub fn aspect_declaring_module(&self, name: &str) -> Option<&Vec<String>> {
        self.registry
            .aspect_declaring_module_in(&self.current_module_path, name)
    }

    /// `aspect_assoc_type_decls` scoped to the module being inferred (metel-core#989).
    #[must_use]
    pub fn aspect_assoc_type_decls(&self, name: &str) -> Option<&Vec<AssocTypeDecl>> {
        self.registry
            .aspect_assoc_type_decls_in(&self.current_module_path, name)
    }

    #[must_use]
    pub fn has_from_impl(&self, target: &str, source: &Type) -> bool {
        self.registry
            .has_from_impl(&self.current_module_path, target, source)
    }

    #[must_use]
    pub fn iterable_elem_type(&self, target: &str) -> Option<&Type> {
        self.registry
            .iterable_elem_type(&self.current_module_path, target)
    }

    #[must_use]
    pub fn registry(&self) -> &TypeDefinitionRegistry {
        &self.registry
    }

    #[must_use]
    pub fn current_module_path(&self) -> &[String] {
        &self.current_module_path
    }

    /// Consume the context and return its registry. Used by `check_graph` to extract
    /// accumulated type definitions after a module is checked. See ADR-0032.
    #[must_use]
    pub fn into_registry(self) -> TypeDefinitionRegistry {
        self.registry
    }

    pub(crate) fn is_anonymous_row_var(&self, var: TypeVar) -> bool {
        is_anonymous_row_var(&self.anonymous_row_vars, &self.cached_subst, var)
    }

    pub(crate) fn track_anonymous_rows(&mut self, vars: impl IntoIterator<Item = TypeVar>) {
        self.anonymous_row_vars.extend(vars);
    }

    pub fn fresh_type_var_raw(&mut self) -> TypeVar {
        self.var_gen.fresh()
    }

    /// The declared name of the type parameter `tv`, when `tv` is one of the declared
    /// parameters of the generic definition being checked (RFC-0173).
    #[must_use]
    pub fn declared_type_param_name(&self, tv: TypeVar) -> Option<&str> {
        let resolved = self.cached_subst.apply(&InferType::Var(tv));
        self.current_type_params.iter().find_map(|(name, &var)| {
            (self.cached_subst.apply(&InferType::Var(var)) == resolved).then_some(name.as_str())
        })
    }

    /// Install a new type-param map for the duration of a generic function body.
    /// Returns the previous map so it can be restored with a second call.
    pub fn swap_type_params(&mut self, map: HashMap<String, TypeVar>) -> HashMap<String, TypeVar> {
        std::mem::replace(&mut self.current_type_params, map)
    }

    pub fn swap_type_param_bounds(
        &mut self,
        bounds: HashMap<TypeVar, Vec<GenericBound>>,
    ) -> HashMap<TypeVar, Vec<GenericBound>> {
        let bounds = bounds
            .into_iter()
            .map(|(tv, list)| {
                (
                    tv,
                    self.registry
                        .with_super_aspect_bounds(&self.current_module_path, &list),
                )
            })
            .collect();
        std::mem::replace(&mut self.current_type_param_bounds, bounds)
    }

    /// Install negative generic bounds for the duration of one body.
    pub fn swap_negative_type_param_bounds(
        &mut self,
        bounds: HashMap<TypeVar, Vec<GenericBound>>,
    ) -> HashMap<TypeVar, Vec<GenericBound>> {
        std::mem::replace(&mut self.current_negative_type_param_bounds, bounds)
    }

    /// Install row labels that a generic body's row parameters are known not to
    /// contain, returning the previous body-local table.
    pub fn swap_row_exclusions(
        &mut self,
        exclusions: HashMap<TypeVar, Vec<String>>,
    ) -> HashMap<TypeVar, Vec<String>> {
        std::mem::replace(&mut self.current_row_exclusions, exclusions)
    }

    pub fn swap_row_decompositions(
        &mut self,
        decompositions: RowDecompositions,
    ) -> RowDecompositions {
        std::mem::replace(&mut self.current_row_decompositions, decompositions)
    }

    #[must_use]
    pub fn row_decomposition_for_type_var(&self, tv: TypeVar) -> Option<RowDecomposition> {
        self.current_row_decompositions
            .get(&tv)
            .cloned()
            .or_else(|| {
                let resolved = self.cached_subst.apply(&InferType::Var(tv));
                self.current_row_decompositions
                    .iter()
                    .find_map(|(candidate, decomposition)| {
                        let aliases_own_tail = decomposition.1.is_some_and(|tail| {
                            self.cached_subst.apply(&InferType::Var(tail)) == resolved
                        });
                        (self.cached_subst.apply(&InferType::Var(*candidate)) == resolved
                            && !aliases_own_tail)
                            .then(|| decomposition.clone())
                    })
            })
    }

    /// Whether `field` is absent by a row-decomposition fact for `tv`.
    #[must_use]
    /// Whether `tv`'s row is known to carry no `field` *of any type*. Only a label-only
    /// exclusion (`!{ token }`) proves that; a typed one (`!{ token: String }`) only rules out
    /// one type, so the row may still hold the label at another type (metel-core#1456).
    pub fn row_excludes_field(&self, tv: TypeVar, field: &str) -> bool {
        let resolved = match self.cached_subst.apply(&InferType::Var(tv)) {
            InferType::Var(v) => v,
            _ => tv,
        };
        self.current_row_exclusions
            .iter()
            .any(|(candidate, labels)| {
                let candidate_resolved = match self.cached_subst.apply(&InferType::Var(*candidate))
                {
                    InferType::Var(v) => v,
                    _ => *candidate,
                };
                candidate_resolved == resolved && labels.iter().any(|label| label == field)
            }) || self.current_negative_type_param_bounds.iter().any(|(candidate, bounds)| {
                let candidate_resolved = match self.cached_subst.apply(&InferType::Var(*candidate)) {
                    InferType::Var(v) => v,
                    _ => *candidate,
                };
                candidate_resolved == resolved && bounds.iter().any(|bound| matches!(
                    bound,
                    GenericBound::Row(row) if row.fields.iter().any(|row_field| row_field.label == field && row_field.ty.is_none())
                ))
            })
    }

    /// RFC-0121 installment 2: install a new projection-tail-constraints map
    /// for the duration of a generic function body, mirroring
    /// `swap_type_param_bounds` -- see `current_projection_tail_constraints`'s
    /// own doc comment for why this is a separate table.
    pub fn swap_projection_tail_constraints(
        &mut self,
        constraints: HashMap<TypeVar, (String, RowConstraint)>,
    ) -> HashMap<TypeVar, (String, RowConstraint)> {
        std::mem::replace(&mut self.current_projection_tail_constraints, constraints)
    }

    /// RFC-0121 installment 2: the `Handle.{ fd, ..R }` constraint for a
    /// parameter `TypeVar`, if any -- the brand `..R`'s projection names, plus
    /// its field labels. Mirrors `bounds_for_type_var`'s representative
    /// resolution (post-unification, `tv` may no longer be the active
    /// representative) but not its cross-candidate merging, since a
    /// parameter desugars to at most one projection-tail constraint, never
    /// several to merge.
    #[must_use]
    pub fn projection_tail_constraint_for_type_var(
        &self,
        tv: TypeVar,
    ) -> Option<(String, RowConstraint)> {
        if let Some(found) = self.current_projection_tail_constraints.get(&tv) {
            return Some(found.clone());
        }
        let resolved = match self.cached_subst.apply(&InferType::Var(tv)) {
            InferType::Var(v) => v,
            _ => tv,
        };
        self.current_projection_tail_constraints
            .get(&resolved)
            .cloned()
    }

    #[must_use]
    pub fn type_params(&self) -> &HashMap<String, TypeVar> {
        &self.current_type_params
    }

    /// Set the type whose implementation is being checked; returns the previous one, to restore.
    pub fn swap_self_type(&mut self, target: Option<String>) -> Option<String> {
        std::mem::replace(&mut self.current_self_type, target)
    }

    #[must_use]
    pub fn current_self_type(&self) -> Option<&str> {
        self.current_self_type.as_deref()
    }

    pub fn enter_aspect_type_arguments(
        &mut self,
        arguments: AspectTypeArguments,
    ) -> AspectTypeArguments {
        let saved = self.current_aspect_type_arguments.clone();
        merge_aspect_arguments(&mut self.current_aspect_type_arguments, arguments);
        saved
    }

    pub fn restore_aspect_type_arguments(&mut self, saved: AspectTypeArguments) {
        self.current_aspect_type_arguments = saved;
    }

    pub(crate) fn record_definition_aspect_arguments(
        &mut self,
        span: Span,
        negative: AspectTypeArguments,
    ) {
        self.definition_aspect_arguments
            .insert(span, (self.current_aspect_type_arguments.clone(), negative));
    }

    pub(crate) fn definition_aspect_arguments(
        &self,
    ) -> &HashMap<Span, (AspectTypeArguments, AspectTypeArguments)> {
        &self.definition_aspect_arguments
    }

    /// The distinct argument lists the bounds of `aspect` on a parameter name.
    #[must_use]
    pub fn aspect_type_arguments_for(&self, tv: TypeVar, aspect: &str) -> Vec<Vec<InferType>> {
        let resolved = self.cached_subst.apply(&InferType::Var(tv));
        let mut found: Vec<Vec<InferType>> = Vec::new();
        for ((candidate, name), lists) in &self.current_aspect_type_arguments {
            if name != aspect || self.cached_subst.apply(&InferType::Var(*candidate)) != resolved {
                continue;
            }
            for list in lists.iter().filter(|list| !list.is_empty()) {
                let list: Vec<_> = list
                    .iter()
                    .map(|arg| self.cached_subst.apply(arg))
                    .collect();
                if !found.contains(&list) {
                    found.push(list);
                }
            }
        }
        found
    }

    /// Returns the aspect names required by a type-param `TypeVar` in the current
    /// function scope. Bounds are tracked out-of-band from the types themselves,
    /// so after unification the active representative may differ from the `TypeVar`
    /// the bounds were originally registered on. Merge bounds across the solved
    /// equivalence class rooted at the cached substitution's representative.
    #[must_use]
    pub fn bounds_for_type_var(&self, tv: TypeVar) -> Option<Vec<GenericBound>> {
        let resolved = match self.cached_subst.apply(&InferType::Var(tv)) {
            InferType::Var(v) => v,
            _ => tv,
        };
        let mut merged = self
            .current_type_param_bounds
            .get(&tv)
            .cloned()
            .unwrap_or_default();
        if resolved != tv
            && let Some(bounds) = self.current_type_param_bounds.get(&resolved)
        {
            for bound in bounds {
                if !merged.iter().any(|existing| match (existing, bound) {
                    (GenericBound::Aspect(left), GenericBound::Aspect(right)) => left == right,
                    _ => false,
                }) {
                    merged.push(bound.clone());
                }
            }
        }
        for (candidate, bounds) in &self.current_type_param_bounds {
            if *candidate == tv || *candidate == resolved {
                continue;
            }
            let candidate_resolved = match self.cached_subst.apply(&InferType::Var(*candidate)) {
                InferType::Var(v) => v,
                _ => *candidate,
            };
            if candidate_resolved != resolved {
                continue;
            }
            for bound in bounds {
                if !merged.iter().any(|existing| match (existing, bound) {
                    (GenericBound::Aspect(left), GenericBound::Aspect(right)) => left == right,
                    _ => false,
                }) {
                    merged.push(bound.clone());
                }
            }
        }
        if merged.is_empty() {
            None
        } else {
            Some(merged)
        }
    }

    /// Register an aspect bound for a type variable (for opaque return values).
    pub fn register_type_var_bound(&mut self, tv: TypeVar, aspect: String) {
        self.current_type_param_bounds
            .entry(tv)
            .or_default()
            .push(GenericBound::Aspect(aspect));
    }

    /// Mark a type variable as an opaque return that should not be bound to concrete types.
    pub fn mark_opaque_return_var(&mut self, tv: TypeVar) {
        self.opaque_return_vars.insert(tv);
    }

    /// Read-only view of all type-param bounds in the current scope (for debug assertions).
    #[must_use]
    #[allow(dead_code)]
    pub fn type_param_bounds(&self) -> &HashMap<TypeVar, Vec<GenericBound>> {
        &self.current_type_param_bounds
    }

    #[must_use]
    pub fn negative_type_param_bounds(&self) -> &HashMap<TypeVar, Vec<GenericBound>> {
        &self.current_negative_type_param_bounds
    }

    #[must_use]
    pub fn resolved_method_bounds(
        &self,
    ) -> (
        HashMap<TypeVar, Vec<GenericBound>>,
        HashMap<TypeVar, Vec<GenericBound>>,
    ) {
        let rekey = |facts: &HashMap<TypeVar, Vec<GenericBound>>| {
            let mut resolved: HashMap<TypeVar, Vec<GenericBound>> = HashMap::new();
            for (&tv, bounds) in facts {
                if let InferType::Var(representative) = self.cached_subst.apply(&InferType::Var(tv))
                {
                    resolved
                        .entry(representative)
                        .or_default()
                        .extend(bounds.iter().cloned());
                }
            }
            resolved
        };
        let positive = rekey(&self.current_type_param_bounds);
        let mut negative = rekey(&self.current_negative_type_param_bounds);
        for (&tv, labels) in &self.current_row_exclusions {
            if let InferType::Var(representative) = self.cached_subst.apply(&InferType::Var(tv)) {
                negative
                    .entry(representative)
                    .or_default()
                    .push(GenericBound::Row(RowConstraint {
                        fields: labels
                            .iter()
                            .map(|label| RowConstraintField {
                                label: label.clone(),
                                ty: None,
                            })
                            .collect(),
                        open: false,
                        anonymous: false,
                    }));
            }
        }
        (positive, negative)
    }

    /// The positive aspect assumptions available to the generic body currently
    /// being inferred.  Conditional-impl selection uses these rather than trying
    /// to resolve an opaque declared parameter as a concrete type.
    #[must_use]
    pub fn current_aspect_assumptions(&self) -> AspectAssumptions {
        let mut assumptions: AspectAssumptions = self
            .current_type_param_bounds
            .iter()
            .map(|(tv, bounds)| {
                let aspects = bounds
                    .iter()
                    .filter_map(GenericBound::aspect_name)
                    .map(str::to_owned)
                    .collect();
                (*tv, aspects)
            })
            .collect();
        for (tv, bounds) in self.resolved_method_bounds().0 {
            let entry = assumptions.entry(tv).or_default();
            for aspect in bounds.iter().filter_map(GenericBound::aspect_name) {
                entry.insert(aspect.to_string());
            }
        }
        assumptions
    }

    /// Swap in empty projection state for a new function/method body, returning the old state.
    pub fn swap_assoc_projections(&mut self) -> (AssocProjectionMemo, AssocProjectionLog) {
        let old_memo = std::mem::take(&mut self.current_assoc_projections);
        let old_log = std::mem::take(&mut self.recorded_assoc_projections);
        (old_memo, old_log)
    }

    /// Restore previously-saved projection state (call when leaving a function/method body).
    pub fn restore_assoc_projections(
        &mut self,
        memo: AssocProjectionMemo,
        log: AssocProjectionLog,
    ) {
        self.current_assoc_projections = memo;
        self.recorded_assoc_projections = log;
    }

    /// Mint a fresh `TypeVar` for the projection `T::AssocName` where `T` is `base_tv`
    /// and the method is declared in `aspect_name`. Reuses the same placeholder if the
    /// exact same projection was already minted in the current body (memoized).
    ///
    /// The associated type's own declared bound (`type AssocName: Bound;`, RFC-0082
    /// §1) is registered on the fresh placeholder so that a method call chained
    /// directly onto the projection result (e.g. `c.get().to_string()` where `fun
    /// get(&self) -> Item` and `type Item: Display;`) can resolve the receiver's
    /// bound the same way an ordinary bounded generic parameter's would.
    pub fn fresh_assoc_projection_var(
        &mut self,
        base_tv: TypeVar,
        aspect_name: &str,
        assoc_name: &str,
    ) -> TypeVar {
        let key = (base_tv, aspect_name.to_string(), assoc_name.to_string());
        if let Some(&existing) = self.current_assoc_projections.get(&key) {
            return existing;
        }
        let placeholder = self.var_gen.fresh();
        self.current_assoc_projections
            .insert(key.clone(), placeholder);
        self.recorded_assoc_projections
            .push((key.0, key.1, key.2, placeholder));

        let declared_bounds: Vec<String> = self
            .registry
            .aspect_assoc_type_decls_in(&self.current_module_path, aspect_name)
            .into_iter()
            .flatten()
            .filter(|decl| decl.name == assoc_name)
            .flat_map(|decl| &decl.bounds)
            .filter(|b| b.polarity == crate::data::ast::Polarity::Positive)
            .filter_map(|b| b.aspect_name().map(ToOwned::to_owned))
            .collect();
        for bound in declared_bounds {
            self.register_type_var_bound(placeholder, bound);
        }
        // A projection of a declared parameter is opaque like the parameter (RFC-0173 D1): track
        // which constraint fixes it, for the definition-site diagnostic (metel-core#2375).
        if self.declared_type_param_name(base_tv).is_some() {
            self.track_rigidity_parameters([placeholder]);
        }

        placeholder
    }

    /// Record that a declaration's bounds fix the projection `base::assoc` of `aspect`.
    pub fn declare_assoc_equality(&mut self, base: TypeVar, aspect: &str, assoc: &str) {
        self.declared_assoc_equalities
            .insert((base, aspect.to_string(), assoc.to_string()));
    }

    /// The declared variable whose bounds fix the projection `base::assoc` of `aspect`, where `base`
    /// is that variable as solved so far.
    #[must_use]
    pub fn declared_assoc_equality_base(
        &self,
        base: TypeVar,
        aspect: &str,
        assoc: &str,
    ) -> Option<TypeVar> {
        let resolved = self.cached_subst.apply(&InferType::Var(base));
        self.declared_assoc_equalities
            .iter()
            .find(|(declared, declared_aspect, declared_assoc)| {
                declared_aspect == aspect
                    && declared_assoc == assoc
                    && self.cached_subst.apply(&InferType::Var(*declared)) == resolved
            })
            .map(|(declared, _, _)| *declared)
    }

    /// The projections minted in the current body: `(base, aspect, assoc, placeholder)`.
    pub fn current_assoc_projection_entries(
        &self,
    ) -> impl Iterator<Item = (TypeVar, &str, &str, TypeVar)> {
        self.current_assoc_projections
            .iter()
            .map(|((base, aspect, assoc), &placeholder)| {
                (*base, aspect.as_str(), assoc.as_str(), placeholder)
            })
    }

    /// Drain the accumulated projection log. Call after `solve()` to build the scheme's
    /// `assoc_projections` mapping.
    pub fn take_recorded_assoc_projections(&mut self) -> AssocProjectionLog {
        std::mem::take(&mut self.recorded_assoc_projections)
    }

    /// Swap in an empty row-field-var memo for a new function/method body, returning
    /// the old state.
    pub fn swap_row_field_vars(&mut self) -> HashMap<(TypeVar, String), TypeVar> {
        std::mem::take(&mut self.current_row_field_vars)
    }

    /// Restore previously-saved row-field-var memo (call when leaving a function/method
    /// body).
    pub fn restore_row_field_vars(&mut self, memo: HashMap<(TypeVar, String), TypeVar>) {
        self.current_row_field_vars = memo;
    }

    /// Mint a fresh `TypeVar` standing in for an untyped row-bound field's type (the
    /// `{ name, .. }` form, which constrains the label but not the type). Reuses the
    /// same placeholder if `field` on `base_tv` was already accessed earlier in the
    /// current body, so repeated accesses agree on a type instead of each getting an
    /// unrelated fresh var.
    pub fn fresh_row_field_var(&mut self, base_tv: TypeVar, field: &str) -> TypeVar {
        let key = (base_tv, field.to_string());
        if let Some(&existing) = self.current_row_field_vars.get(&key) {
            return existing;
        }
        let placeholder = self.var_gen.fresh();
        self.current_row_field_vars.insert(key, placeholder);
        placeholder
    }

    /// Returns the aspect method defs from the registry, scoped to the module being
    /// inferred so two same-named aspects don't collide (metel-core#989).
    #[must_use]
    pub fn get_aspect_method_defs(
        &self,
        aspect: &str,
    ) -> Option<&Vec<crate::data::ast::AspectMethod>> {
        self.registry
            .aspect_method_defs_in(&self.current_module_path, aspect)
    }

    pub fn register_fun_bounds(
        &mut self,
        name: String,
        bounds: HashMap<TypeVar, Vec<GenericBound>>,
    ) {
        self.registry.register_fun_bounds(name, bounds);
    }

    pub fn register_fun_record_kinds(
        &mut self,
        name: String,
        record_kinds: HashMap<TypeVar, bool>,
    ) {
        self.registry.register_fun_record_kinds(name, record_kinds);
    }

    pub fn register_fun_projection_tail_constraints(
        &mut self,
        name: String,
        constraints: HashMap<TypeVar, (String, RowConstraint)>,
    ) {
        self.registry
            .register_fun_projection_tail_constraints(name, constraints);
    }

    pub fn register_fun_open_row_params(&mut self, name: String, vars: HashSet<TypeVar>) {
        self.registry.register_fun_open_row_params(name, vars);
    }

    pub fn register_neg_fun_bounds(
        &mut self,
        name: String,
        bounds: HashMap<TypeVar, Vec<GenericBound>>,
    ) {
        self.registry.register_neg_fun_bounds(name, bounds);
    }

    pub fn register_fun_assoc_eq_constraints(
        &mut self,
        name: String,
        constraints: AssocEqConstraints,
    ) {
        self.registry
            .register_fun_assoc_eq_constraints(name, constraints);
    }

    pub fn register_fun_aspect_arguments(&mut self, name: String, arguments: AspectTypeArguments) {
        self.registry.register_fun_aspect_arguments(name, arguments);
    }

    #[must_use]
    pub fn struct_generic_names_for(&self, name: &str) -> Option<&Vec<String>> {
        self.registry
            .struct_generic_names_for(&self.current_module_path, name)
    }

    #[must_use]
    pub fn get_type_param_bounds(&self, name: &str) -> Option<&Vec<Vec<GenericBound>>> {
        self.registry
            .type_param_bounds_for(&self.current_module_path, name)
    }

    #[must_use]
    pub fn get_type_param_record_kinds(&self, name: &str) -> Option<&Vec<bool>> {
        self.registry
            .type_param_record_kinds_for(&self.current_module_path, name)
    }

    /// `type_name` is resolved the same way as [`register_method`](Self::register_method)
    /// (metel-core#1124).
    pub fn register_method_scheme(
        &mut self,
        type_name: &str,
        method_name: String,
        scheme: TypeScheme,
        struct_tvars: Vec<TypeVar>,
    ) {
        let Some(owner) = self
            .registry
            .resolve_type_id(&self.current_module_path, type_name)
        else {
            return;
        };
        self.registry
            .register_method_scheme(owner, method_name, scheme, struct_tvars);
    }

    pub fn register_array_method_scheme(
        &mut self,
        method_name: String,
        scheme: TypeScheme,
        element_tvars: Vec<TypeVar>,
    ) {
        self.registry
            .register_array_method_scheme(method_name, scheme, element_tvars);
    }

    /// `type_name` is resolved the same way as [`register_method`](Self::register_method)
    /// (metel-core#1124).
    pub fn register_method_scheme_variant(
        &mut self,
        type_name: &str,
        method_name: String,
        scheme: TypeScheme,
        struct_tvars: Vec<TypeVar>,
        aspect_name: Option<String>,
        method_span: Span,
    ) {
        let Some(owner) = self
            .registry
            .resolve_type_id(&self.current_module_path, type_name)
        else {
            return;
        };
        self.registry.register_method_scheme_variant(
            owner,
            method_name,
            scheme,
            struct_tvars,
            aspect_name,
            method_span,
        );
    }

    pub fn register_array_method_scheme_variant(
        &mut self,
        method_name: String,
        scheme: TypeScheme,
        element_tvars: Vec<TypeVar>,
        aspect_name: Option<String>,
        method_span: Span,
    ) {
        self.registry.register_array_method_scheme_variant(
            method_name,
            scheme,
            element_tvars,
            aspect_name,
            method_span,
        );
    }

    #[must_use]
    pub fn method_scheme_for(
        &self,
        type_name: &str,
        method_name: &str,
    ) -> Option<&(TypeScheme, Vec<TypeVar>)> {
        self.registry
            .method_scheme_for(&self.current_module_path, type_name, method_name)
    }

    #[must_use]
    pub fn array_method_scheme_for(
        &self,
        method_name: &str,
    ) -> Option<&(TypeScheme, Vec<TypeVar>)> {
        self.registry.array_method_scheme_for(method_name)
    }

    /// Return a new generator whose counter starts immediately past all vars
    /// allocated by this context.  Use this to hand off to a subsequent phase
    /// (Pass 2, `register_builtin_poly_schemes`) so that every `TypeVar` ever
    /// produced during a type-check run is globally unique.
    #[must_use]
    pub fn split_gen(&self) -> TypeVarGenerator {
        self.var_gen.continuing()
    }

    /// Enter a new lexical scope (e.g. a function body or block).
    /// Must be matched with a call to `pop_scope`.
    pub fn push_scope(&mut self) {
        self.mono_env.push(HashMap::new());
        self.poly_env.push(HashMap::new());
        self.local_fun_items.push(HashSet::new());
        self.flow.push_scope();
    }

    /// Exit the current lexical scope, discarding all bindings introduced in it.
    ///
    /// # Panics
    /// Panics if called with no inner scope (i.e. at the root).
    pub fn pop_scope(&mut self) {
        assert!(self.mono_env.len() > 1, "pop_scope called at root scope");
        self.mono_env.pop();
        assert!(self.poly_env.len() > 1, "pop_scope called at root scope");
        self.poly_env.pop();
        self.local_fun_items.pop();
        // A partial move of an *outer* binding made in this scope survives the
        // pop (it is not in the scope's shadow list); an `if` / `match` join
        // reads it. Bindings introduced here leave move tracking.
        self.flow.pop_scope();
    }

    /// Generate a fresh type variable.
    pub fn fresh_var(&mut self) -> InferType {
        InferType::Var(self.var_gen.fresh())
    }

    /// Create a fresh `TypeVar` for an unsuffixed integer literal.
    /// If still free after constraint solving, it defaults to `i64`.
    pub fn fresh_integer_literal_var(&mut self) -> InferType {
        let ty = self.fresh_var();
        if let InferType::Var(tv) = ty {
            self.integer_literal_vars.insert(tv);
            InferType::Var(tv)
        } else {
            ty
        }
    }

    /// Create a fresh `TypeVar` for an unsuffixed float literal.
    /// If still free after constraint solving, it defaults to `f64`.
    pub fn fresh_float_literal_var(&mut self) -> InferType {
        let ty = self.fresh_var();
        if let InferType::Var(tv) = ty {
            self.float_literal_vars.insert(tv);
            InferType::Var(tv)
        } else {
            ty
        }
    }

    /// A view of `subst` extended so that any literal `TypeVar` still free
    /// (unbound to a concrete type) is defaulted: integer literal vars →
    /// `i64`, float literal vars → `f64`. Also propagates defaults through
    /// `TypeVar` chains: if a literal var resolves to another free `TypeVar`,
    /// both are bound to the default type. Call this immediately after each
    /// `ctx.solve()`, before applying the substitution.
    ///
    /// Returns a small overlay chained onto `subst`, not a merged copy: this
    /// runs once per function (the "inline solve-and-generalize" step), and
    /// `subst` is `InferContext`'s single substitution accumulated across the
    /// whole module, so a module of `n` functions calling `subst.clone()`
    /// here once each summed to `O(n^2)` in the module's own function count
    /// (metel-core#1232) even though the number of *new* literal vars to
    /// default is small and roughly constant per call. `DefaultedSubstitution
    /// ::apply` gets the identical result by applying `subst` first and this
    /// call's own (tiny) defaulting overlay second, without ever
    /// materializing their merge as one substitution.
    #[must_use]
    pub fn default_literal_vars<'a>(&self, subst: &'a Substitution) -> DefaultedSubstitution<'a> {
        let mut literal_defaults = Substitution::new();
        for &var in &self.integer_literal_vars {
            if let InferType::Var(final_var) = subst.apply(&InferType::Var(var)) {
                literal_defaults.bind(final_var, InferType::int());
                literal_defaults.bind(var, InferType::int());
            }
        }
        for &var in &self.float_literal_vars {
            if let InferType::Var(final_var) = subst.apply(&InferType::Var(var)) {
                literal_defaults.bind(final_var, InferType::float());
                literal_defaults.bind(var, InferType::float());
            }
        }
        DefaultedSubstitution {
            base: subst,
            literal_defaults,
        }
    }

    /// Record that `var` was minted for the declared generic parameter `name`
    /// (#266) — e.g. a fresh var standing in for `Wrap<T>`'s `T` at one
    /// particular struct-literal construction site. Overwrites any previous
    /// tag for `var`, matching `Substitution::bind`'s own last-write semantics;
    /// in practice each var is tagged at most once, right where it is minted.
    pub fn tag_declared_var_name(&mut self, var: TypeVar, name: String) {
        self.declared_var_names.insert(var, name);
    }

    /// Instantiate a scheme and retain the source-to-fresh variable mapping for
    /// callers that must subsequently pin or annotate a particular parameter.
    /// Declared, non-empty parameter names follow their fresh variables so
    /// diagnostics can render those variables using source-level names.
    pub fn instantiate_with_renaming(
        &mut self,
        scheme: &TypeScheme,
    ) -> (InferType, HashMap<TypeVar, TypeVar>) {
        let (instance, renaming) = instantiate_with_renaming(scheme, &mut self.var_gen);
        for (&original, name) in scheme.quantified_vars.iter().zip(&scheme.param_names) {
            if !name.is_empty()
                && let Some(&fresh) = renaming.get(&original)
            {
                self.tag_declared_var_name(fresh, name.clone());
            }
        }
        for (original, consumes) in scheme.quantified_vars.iter().zip(&scheme.row_view_consumes) {
            if *consumes && let Some(&fresh) = renaming.get(original) {
                self.pending_row_view_consumes.push((fresh, None));
            }
        }
        for (i, (r_pos, removed)) in scheme
            .row_remainders
            .iter()
            .enumerate()
            .flat_map(|(index, equations)| equations.iter().map(move |equation| (index, equation)))
        {
            if let (Some(rest), Some(r)) = (
                scheme.quantified_vars.get(i).and_then(|v| renaming.get(v)),
                scheme
                    .quantified_vars
                    .get(*r_pos)
                    .and_then(|v| renaming.get(v)),
            ) {
                self.pending_row_remainders.push(PendingRowRemainder {
                    r: *r,
                    removed: removed.clone(),
                    rest: *rest,
                    span: None,
                });
            }
        }
        (instance, renaming)
    }

    /// Attach `span` to the `Rest` derivations registered since the last stamp, so a
    /// mismatch is reported at the call that instantiated the scheme.
    pub fn stamp_row_remainders(&mut self, span: &Span) {
        for (_, origin) in &mut self.pending_row_view_consumes {
            if origin.is_none() {
                *origin = Some(span.clone());
            }
        }
        for pending in &mut self.pending_row_remainders {
            if pending.span.is_none() {
                pending.span = Some(span.clone());
            }
        }
    }

    /// Mark the current end of the symbolic row-decomposition facts.  A
    /// function body uses this before inference and later drains only facts
    /// introduced by calls in that body, leaving enclosing generic facts in
    /// place for nested bodies.
    #[must_use]
    pub fn row_remainder_checkpoint(&self) -> usize {
        self.pending_row_remainders.len()
    }

    pub(crate) fn row_view_consume_checkpoint(&self) -> usize {
        self.pending_row_view_consumes.len()
    }

    pub(crate) fn take_row_view_consumes_since(&mut self, checkpoint: usize) -> Vec<TypeVar> {
        self.pending_row_view_consumes
            .split_off(checkpoint.min(self.pending_row_view_consumes.len()))
            .into_iter()
            .map(|(var, _)| var)
            .collect()
    }

    /// Take unresolved row-decomposition facts added after `checkpoint`.
    /// Resolved facts have already been consumed by `solve`; retaining only
    /// this abstract remainder is exactly what a generalized scheme needs.
    pub(crate) fn take_row_remainder_facts_since(
        &mut self,
        checkpoint: usize,
    ) -> Vec<RowRemainderFact> {
        self.pending_row_remainders
            .split_off(checkpoint.min(self.pending_row_remainders.len()))
            .into_iter()
            .map(|pending| RowRemainderFact {
                source: pending.r,
                removed: pending.removed,
                remainder: pending.rest,
            })
            .collect()
    }

    /// Start tracking declared parameters for RFC-0173 rigidity diagnostics.
    /// Returns a checkpoint that restores an enclosing generic body's tracked
    /// parameters after a nested declaration has been checked.
    #[must_use]
    pub(crate) fn rigidity_tracking_checkpoint(&self) -> usize {
        self.rigidity_tracked_vars.len()
    }

    pub(crate) fn track_rigidity_parameters(&mut self, vars: impl IntoIterator<Item = TypeVar>) {
        for var in vars {
            if !self.rigidity_tracked_vars.contains(&var) {
                self.rigidity_tracked_vars.push(var);
            }
        }
    }

    #[must_use]
    pub(crate) fn rigidity_origin(&self, var: TypeVar) -> Option<&Span> {
        self.rigidity_origins.get(&var)
    }

    pub(crate) fn restore_rigidity_tracking(&mut self, checkpoint: usize) {
        for var in self.rigidity_tracked_vars.drain(checkpoint..) {
            self.rigidity_origins.remove(&var);
        }
    }

    /// Fire every pending `Rest` derivation whose `R` has resolved to a closed record,
    /// to a fixpoint (a derivation can resolve the `R` of another).
    fn resolve_pending_row_remainders(&mut self) -> Result<(), MetelError> {
        let current_module = self.current_module_path().to_vec();
        loop {
            let pending = std::mem::take(&mut self.pending_row_remainders);
            let mut progressed = false;
            for p in pending {
                let subst = Rc::make_mut(&mut self.cached_subst);
                let source = subst.apply(&InferType::Var(p.r));
                let Some(fields) = self.registry.row_condition_fields(&current_module, &source)
                else {
                    self.pending_row_remainders.push(p);
                    continue;
                };
                let remaining: Vec<(String, InferType)> = fields
                    .into_iter()
                    .filter(|(label, _)| !p.removed.contains(label))
                    .collect();
                let derived = InferType::Record(remaining);
                let span = p
                    .span
                    .clone()
                    .unwrap_or_else(|| Span::new(0, 0, "<record decomposition>"));
                let delta =
                    unify(&subst.apply(&InferType::Var(p.rest)), &derived).map_err(|_| {
                        MetelError::type_error(
                            crate::pipeline::type_checking::TypeErrorCode::T0001,
                            format!(
                                "row decomposition mismatch: the remainder after removing {} does \
                             not match the expected row (RFC-0121 §2)",
                                p.removed
                                    .iter()
                                    .map(|l| format!("`{l}`"))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                            &span,
                        )
                    })?;
                *subst = subst.compose(&delta);
                progressed = true;
            }
            if !progressed {
                return Ok(());
            }
        }
    }

    /// Instantiate a scheme when the caller has no need for its renaming map.
    pub fn instantiate(&mut self, scheme: &TypeScheme) -> InferType {
        self.instantiate_with_renaming(scheme).0
    }

    /// Bind a name to a monomorphic type in the current scope.
    /// `is_mutable` is `true` for `mut` bindings, `false` for `let` bindings and parameters.
    ///
    /// # Panics
    /// Panics if called with no scope pushed — cannot happen through normal use,
    /// since a fresh `InferContext` always starts with one scope.
    pub fn bind_mono(&mut self, name: impl Into<String>, ty: InferType, is_mutable: bool) {
        let name = name.into();
        // RFC-0137 slice 2: a fresh binding starts with clean move state; a
        // rebind of the same name resets it (shadow-aware, via `FlowState`).
        self.flow.bind(&name);
        let ty = self.prepare_residual_binding(&name, ty);
        self.mono_env
            .last_mut()
            .unwrap()
            .insert(name, (ty, is_mutable));
    }

    /// Rebind an owned capture to its original type. The closure enters with the
    /// enclosing binding's move state, so reads see the current row and restoration
    /// still has the original row to resolve field types against.
    pub(crate) fn bind_owned_capture(&mut self, name: &str, entry: InferType) {
        if let Some(original) = self.lookup_mono_raw(name) {
            self.mono_env
                .last_mut()
                .unwrap()
                .insert(name.to_string(), (original, true));
        } else {
            self.bind_mono(name, entry, true);
        }
    }

    /// The type a name was most recently bound to in the innermost monomorphic scope that holds it.
    pub(crate) fn lookup_local_type(&self, name: &str) -> Option<InferType> {
        self.mono_env
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .map(|(ty, _)| ty.clone())
    }

    /// Whether `name` is bound in a scope of a function body, not at module level: the root scope holds
    /// the module's own functions and values, which are resolved by name and are never captured
    /// (closures legality-7).
    pub(crate) fn is_bound_in_function_scope(&self, name: &str) -> bool {
        self.mono_env
            .iter()
            .skip(1)
            .any(|scope| scope.contains_key(name))
    }

    /// RFC-0137 slice 2 (metel-core#858): the flow-sensitive moved-field tracker
    /// for the body being inferred. Driven by `typechecker/inference/narrowing.rs`.
    pub(crate) fn flow_mut(&mut self) -> &mut crate::ownership::flow_state::FlowState {
        &mut self.flow
    }

    pub(crate) fn flow_ref(&self) -> &crate::ownership::flow_state::FlowState {
        &self.flow
    }

    /// Swap in an empty move-tracking state for a fresh function/method body,
    /// returning the caller's to be restored on exit.
    pub(crate) fn flow_enter_body(&mut self) -> crate::ownership::flow_state::FlowState {
        let saved = std::mem::take(&mut self.flow);
        self.flow.push_scope();
        saved
    }

    pub(crate) fn flow_exit_body(&mut self, saved: crate::ownership::flow_state::FlowState) {
        self.flow = saved;
    }

    /// Resolve `ty` against the substitution solved so far (`cached_subst`),
    /// without advancing the incremental solver. Used by row narrowing to test a
    /// record field's `Copy`-ness once enough constraints have been processed —
    /// an anonymous record's field types are inference variables until then.
    pub(crate) fn apply_cached_subst(&self, ty: &InferType) -> InferType {
        self.cached_subst.apply(ty)
    }

    /// Whether `tv` is an unsuffixed integer / float literal's type variable —
    /// one that will default to a `Copy` numeric primitive. Row narrowing treats
    /// such a field as `Copy` even before the default is applied.
    pub(crate) fn is_numeric_literal_var(&self, tv: TypeVar) -> bool {
        self.integer_literal_vars.contains(&tv) || self.float_literal_vars.contains(&tv)
    }

    /// Whether `tv` is an unsuffixed numeric literal's variable, or the variable one such literal was solved
    /// into (`Boxed { value = 1 }` unifies the literal's variable with the struct's `T`, and `T` can be the one
    /// left standing). Either defaults to a `Copy` numeric primitive.
    pub(crate) fn is_numeric_literal_representative(&self, tv: TypeVar) -> bool {
        self.is_numeric_literal_var(tv)
            || self
                .integer_literal_vars
                .iter()
                .chain(&self.float_literal_vars)
                .any(|&literal| {
                    self.cached_subst.apply(&InferType::Var(literal)) == InferType::Var(tv)
                })
    }

    /// Bind a name to a polymorphic type scheme in the current scope.
    ///
    /// # Panics
    /// Panics if called with no scope pushed — see [`InferContext::bind_mono`].
    pub fn bind_poly(&mut self, name: impl Into<String>, scheme: TypeScheme) {
        self.poly_env
            .last_mut()
            .unwrap()
            .insert(name.into(), scheme);
    }

    /// Bind a polymorphic scheme only if the current scope does not already
    /// contain that name. Used for lower-priority prelude names.
    ///
    /// # Panics
    /// Panics if called with no scope pushed — see [`InferContext::bind_mono`].
    pub fn bind_poly_if_absent(&mut self, name: impl Into<String>, scheme: TypeScheme) {
        self.poly_env
            .last_mut()
            .unwrap()
            .entry(name.into())
            .or_insert(scheme);
    }

    /// Record that `name`, bound in the current scope, is a hoisted local `fun`: an item, not a
    /// local value of the enclosing function (RFC-0195).
    pub fn mark_local_fun_item(&mut self, name: &str) {
        if let Some(items) = self.local_fun_items.last_mut() {
            items.insert(name.to_string());
        }
    }

    /// Whether `name` resolves, from the current scope, to a local *value* of an enclosing
    /// function: a parameter, a `let`/`var`, `self`, or a closure's capture. Module-level
    /// bindings and hoisted local functions are items and answer `false` (RFC-0195).
    #[must_use]
    pub fn is_enclosing_local_value(&self, name: &str) -> bool {
        let depth = self.poly_env.len().max(self.mono_env.len());
        for level in (1..depth).rev() {
            let bound = self
                .poly_env
                .get(level)
                .is_some_and(|s| s.contains_key(name))
                || self
                    .mono_env
                    .get(level)
                    .is_some_and(|s| s.contains_key(name));
            if bound {
                return !self
                    .local_fun_items
                    .get(level)
                    .is_some_and(|items| items.contains(name));
            }
        }
        false
    }

    /// Enter the body of the named function, for diagnostics that name the enclosing function.
    pub fn enter_enclosing_fun(&mut self, name: &str) {
        self.enclosing_fun_names.push(name.to_string());
    }

    /// Leave the function entered with [`InferContext::enter_enclosing_fun`].
    pub fn leave_enclosing_fun(&mut self) {
        self.enclosing_fun_names.pop();
    }

    /// The innermost enclosing function being inferred, if any.
    #[must_use]
    pub fn enclosing_fun_name(&self) -> Option<&str> {
        self.enclosing_fun_names.last().map(String::as_str)
    }

    /// The type parameters of the function body being inferred (RFC-0195: a local `fun` does
    /// not see these).
    #[must_use]
    pub fn enclosing_type_param_names(&self) -> HashSet<&str> {
        self.current_type_params
            .keys()
            .map(String::as_str)
            .collect()
    }

    /// Reserve the variable generator past `var`, so a fresh variable cannot collide with an imported
    /// declaration's variables (metel-core#1715).
    pub fn reserve_vars_past(&mut self, var: TypeVar) {
        self.var_gen.reserve_past(var);
    }

    /// Whether a generic function (or an `extend` with type parameters) is being inferred.
    #[must_use]
    pub fn in_generic_body(&self) -> bool {
        !self.current_type_params.is_empty()
    }

    /// Whether the context is at module level, outside any function body (RFC-0196).
    #[must_use]
    pub fn at_module_level(&self) -> bool {
        self.mono_env.len() <= 1
    }

    /// Record which private top-level functions may be offered the closure rewrite (RFC-0193).
    pub fn set_closure_rewrite_candidates(&mut self, names: HashSet<String>) {
        self.closure_rewrite_candidates = names;
    }

    /// Remember a `let`-bound closure that stayed monomorphic (RFC-0196), and whether it captures
    /// nothing (so a generic `fun` is a drop-in replacement).
    pub fn remember_monomorphic_closure(&mut self, name: &str, captures_nothing: bool) {
        self.monomorphic_closures
            .insert(name.to_string(), captures_nothing);
    }

    /// Forget a name that a later binding replaced.
    pub fn forget_monomorphic_closure(&mut self, name: &str) {
        self.monomorphic_closures.remove(name);
    }

    /// Whether `name` is a `let`-bound closure that stayed monomorphic.
    #[must_use]
    pub fn is_monomorphic_closure(&self, name: &str) -> bool {
        self.monomorphic_closures.contains_key(name)
    }

    /// Remember an argument of a call to the monomorphic closure `name`.
    pub fn note_monomorphic_closure_argument(&mut self, span: &Span, name: &str) {
        let captures_nothing = self
            .monomorphic_closures
            .get(name)
            .copied()
            .unwrap_or(false);
        self.monomorphic_closure_arguments.insert(
            (span.filename.clone(), span.start, span.end),
            (name.to_string(), captures_nothing),
        );
    }

    /// Remember a function with no return type, keyed by the span its tail is checked at.
    pub fn note_omitted_return(&mut self, span: &Span, name: &str, closure_help: Option<String>) {
        self.omitted_returns.insert(
            (span.filename.clone(), span.start, span.end),
            (name.to_string(), closure_help),
        );
    }

    /// RFC-0193: a function with no return type returns `()`. A `T0001` of the form `cannot unify X
    /// with ()` at the tail of such a function says so, instead of the bare mismatch, and offers the
    /// written type and, where the rewrite keeps the program's meaning, the closure.
    #[must_use]
    pub fn rewrite_omitted_return(&self, error: MetelError) -> MetelError {
        let error = self.rewrite_monomorphic_closure_use(error);
        let MetelError::TypeError {
            code: crate::data::error::TypeErrorCode::T0001,
            message,
            start,
            end,
            filename,
            line,
            col,
        } = &error
        else {
            return error;
        };
        let Some((name, closure_help)) =
            self.omitted_returns.get(&(filename.clone(), *start, *end))
        else {
            return error;
        };
        let Some(found) = message.strip_prefix("cannot unify ").and_then(|rest| {
            rest.strip_suffix(" with ()")
                .or_else(|| rest.strip_suffix(" with `()`"))
        }) else {
            return error;
        };
        let shown = if found.contains("literal") {
            found.to_string()
        } else {
            format!("`{found}`")
        };
        let mut lines = vec![format!(
            "`{name}` has no return type, so it returns `()`, but its body evaluates to {shown}"
        )];
        let determined = !found.contains("literal") && !found.contains('?');
        if determined {
            lines.push(format!("help: write `-> {found}`"));
            if let Some(closure) = closure_help {
                lines.push(format!(
                    "help: or, if it is only used here, bind a closure, which infers its types:\n               {closure}"
                ));
            }
        }
        let text = lines.join("\n       ");
        MetelError::TypeError {
            code: crate::data::error::TypeErrorCode::T0001,
            message: text,
            start: *start,
            end: *end,
            filename: filename.clone(),
            line: *line,
            col: *col,
        }
    }

    /// RFC-0196: a mismatch at an argument of a call to a monomorphic `let`-bound closure says that the
    /// closure has one type, fixed by its first use, and that a generic `fun` is what is used at several.
    fn rewrite_monomorphic_closure_use(&self, error: MetelError) -> MetelError {
        let MetelError::TypeError {
            code: crate::data::error::TypeErrorCode::T0001,
            message,
            start,
            end,
            filename,
            line,
            col,
        } = &error
        else {
            return error;
        };
        let Some((name, captures_nothing)) =
            self.monomorphic_closure_arguments
                .get(&(filename.clone(), *start, *end))
        else {
            return error;
        };
        let Some(types) = message.strip_prefix("cannot unify ") else {
            return error;
        };
        MetelError::TypeError {
            code: crate::data::error::TypeErrorCode::T0001,
            message: if *captures_nothing {
                format!(
                    "`{name}` has one type, fixed by its first use, so it cannot also be used here: cannot unify {types}\n       help: to use it at several types, write a generic function (`fun {name}<T>(..) -> .. {{ .. }}`)"
                )
            } else {
                format!(
                    "`{name}` has one type, fixed by its first use, so it cannot also be used here: cannot unify {types}"
                )
            },
            start: *start,
            end: *end,
            filename: filename.clone(),
            line: *line,
            col: *col,
        }
    }

    /// Whether the closure rewrite may be suggested for the named top-level function.
    #[must_use]
    pub fn is_closure_rewrite_candidate(&self, name: &str) -> bool {
        self.closure_rewrite_candidates.contains(name)
    }

    #[must_use]
    pub fn has_local_binding(&self, name: &str) -> bool {
        self.poly_env
            .iter()
            .skip(1)
            .any(|scope| scope.contains_key(name))
            || self
                .mono_env
                .iter()
                .skip(1)
                .any(|scope| scope.contains_key(name))
    }

    /// Look up a name, innermost scope first. Polymorphic bindings are automatically instantiated
    /// with fresh variables. Within one scope level the poly env takes precedence over the mono
    /// env; across levels the innermost binding wins whichever env holds it, so a local `let`
    /// shadows a module-level function of the same name (metel-core#1578).
    pub fn lookup(&mut self, name: &str) -> Option<InferType> {
        // `push_scope`/`pop_scope` keep the two stacks the same height, so a level index is
        // meaningful in both.
        for level in (0..self.poly_env.len().max(self.mono_env.len())).rev() {
            if let Some(scheme) = self.poly_env.get(level).and_then(|s| s.get(name)).cloned() {
                return Some(self.instantiate(&scheme));
            }
            if let Some((ty, _)) = self.mono_env.get(level).and_then(|s| s.get(name)) {
                return Some(ty.clone());
            }
        }
        None
    }

    /// Whether `name` is bound as a value at this point — a local, a parameter or a function —
    /// without instantiating it as [`lookup`](Self::lookup) would.
    #[must_use]
    pub fn binds_value(&self, name: &str) -> bool {
        self.poly_env.iter().any(|scope| scope.contains_key(name))
            || self.mono_env.iter().any(|scope| scope.contains_key(name))
    }

    /// Look up a polymorphic scheme by name without instantiation.
    /// Used for checking opaque return metadata without instantiating.
    #[must_use]
    pub fn poly_scheme(&self, name: &str) -> Option<TypeScheme> {
        // The innermost binding of the name decides, whichever environment holds it: a local
        // monomorphic `let` shadows an outer generic of the same name, as in `lookup` (#1578), and
        // a call to it must not be typed against the outer scheme.
        for level in (0..self.poly_env.len().max(self.mono_env.len())).rev() {
            if let Some(scheme) = self.poly_env.get(level).and_then(|scope| scope.get(name)) {
                return Some(scheme.clone());
            }
            if self
                .mono_env
                .get(level)
                .is_some_and(|scope| scope.contains_key(name))
            {
                return None;
            }
        }
        None
    }

    /// Look up a name's type regardless of its mutability, or `None` if it isn't bound.
    /// Used by RFC-0067a's write-through rule: a non-`mut` binding of type `&mut T` may
    /// still be written through (the exclusivity comes from the reference, not the
    /// binding), so `lookup_for_write`'s immutability check must be bypassed to inspect
    /// the raw type before deciding whether that applies. (RFC-0110 retired the
    /// write-through rule this was introduced for; kept for its other callers.)
    /// Record a bare identifier deferred by RFC-0111's gate, so an unresolvable one can
    /// be reported after solving rather than silently accepted.
    pub fn record_variant_deferral(&mut self, span: Span, name: String, var: TypeVar) {
        self.variant_deferrals.push((span, name, var));
    }

    pub(crate) fn variant_deferrals(&self) -> &[(Span, String, TypeVar)] {
        &self.variant_deferrals
    }

    /// Bare-variant deferrals that never resolved to a concrete enum. Reported after the
    /// final solve. A resolved deferral is one whose stand-in variable became a named
    /// type — pass 2 then resolves the variant against it. One that is still a variable,
    /// or became `!`, is a name that resolves to nothing: reachable only where no
    /// expected type ever arrived, which RFC-0111 §1.4 defines as an error.
    #[must_use]
    pub fn unresolved_variant_deferrals(&self, subst: &Substitution) -> Vec<(Span, String)> {
        self.variant_deferrals
            .iter()
            .filter(|(_, _, var)| {
                !matches!(
                    subst.apply(&InferType::Var(*var)),
                    InferType::Named(..) | InferType::Concrete(_)
                )
            })
            .map(|(span, name, _)| (span.clone(), name.clone()))
            .collect()
    }

    #[must_use]
    pub fn lookup_mono_raw(&self, name: &str) -> Option<InferType> {
        self.mono_env
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .map(|(ty, _)| ty.clone())
    }

    /// Look up a name for writing (assignment). Returns the binding's type on success.
    ///
    /// # Errors
    /// - T0003 if the name is not in scope
    /// - T0006 if the binding is immutable (`let` or parameter)
    pub fn lookup_for_write(&self, name: &str, span: &Span) -> Result<InferType, MetelError> {
        match self.mono_env.iter().rev().find_map(|scope| scope.get(name)) {
            None => Err(MetelError::type_error(
                crate::data::error::TypeErrorCode::T0003,
                format!("use of undeclared variable `{name}`"),
                span,
            )),
            Some((_, false)) => Err(MetelError::type_error(
                crate::data::error::TypeErrorCode::T0006,
                format!("cannot assign to immutable binding `{name}`"),
                span,
            )),
            Some((ty, true)) => Ok(ty.clone()),
        }
    }

    /// Collect all type variables that appear free across all current mono scopes.
    /// Pass this to `generalize()` to avoid capturing variables still being solved.
    #[must_use]
    pub fn env_free_vars(&self) -> HashSet<TypeVar> {
        let mut vars = HashSet::new();
        for scope in &self.mono_env {
            for (ty, _) in scope.values() {
                collect_free_vars(ty, &mut vars);
            }
        }
        vars
    }

    /// [`env_free_vars`](Self::env_free_vars) with `apply` (a substitution) applied to each type first.
    ///
    /// A variable the solver has since unified into another is free through that other variable.
    /// Generalizing against the unsubstituted set misses it: in
    /// `fun f<T>(x: T) { let g := || { x }; }` the closure's result variable is unified with
    /// `x`'s, but only `x`'s own variable is in the unsubstituted set, so the closure's would be
    /// quantified although it is the enclosing function's parameter (metel-core#1688).
    #[must_use]
    pub fn env_free_vars_under(&self, apply: impl Fn(&InferType) -> InferType) -> HashSet<TypeVar> {
        let mut vars = HashSet::new();
        for scope in &self.mono_env {
            for (ty, _) in scope.values() {
                collect_free_vars(&apply(ty), &mut vars);
            }
        }
        vars
    }

    /// Record that `lhs` and `rhs` must unify, tagged with its source location.
    pub fn add_constraint(&mut self, lhs: InferType, rhs: InferType, span: Span) {
        self.constraints.push(Constraint::new(lhs, rhs, span));
    }

    /// As `add_constraint`, for a value of type `found` flowing into a position that requires
    /// `expected`; the direction is kept for diagnostics (metel-core#1458).
    pub fn add_expected_constraint(&mut self, found: InferType, expected: InferType, span: Span) {
        self.constraints
            .push(Constraint::expecting(found, expected, span));
    }

    /// Record an operand-agreement constraint, tagged with the operator so a failure can
    /// say which one it was instead of only which two types disagreed.
    pub fn add_operand_constraint(
        &mut self,
        lhs: InferType,
        rhs: InferType,
        span: Span,
        op: &'static str,
    ) {
        self.constraints
            .push(Constraint::for_operator(lhs, rhs, span, op));
    }

    /// Solve all accumulated constraints and return the resulting substitution.
    ///
    /// Mutates `cached_subst` in place (via `Rc::make_mut`) rather than cloning
    /// it in and cloning it back out — the previous two full deep clones per
    /// call were a per-expression cost during inference. The return is an
    /// `Rc` handle: callers that just `.apply(...)` a result pay only a refcount
    /// bump. `Rc::make_mut` deep-copies only when a caller is still holding a
    /// handle from an earlier `solve()` (rare — most sites drop it immediately).
    ///
    /// A failed solve leaves `cached_subst` with the partial bindings from the
    /// constraints processed before the failure; `solved_constraint_count` is
    /// not advanced, so the next `solve()` reprocesses them. `apply_constraint*`
    /// is convergent under reprocessing (already-resolved sides produce an empty
    /// delta), so this is sound for `?`-propagating callers. The one speculative
    /// caller (`type_expr_to_infer` #774 assoc-projection probe) checkpoints and
    /// restores around its call.
    ///
    /// # Errors
    /// Returns an error if any accumulated constraint fails to unify.
    /// Solve the pending constraints. A mismatch the checker can say more about (a function with no
    /// return type, RFC-0193; a monomorphic closure used at a second type, RFC-0196) is reworded here, so
    /// every solve site reports it the same way.
    ///
    /// # Errors
    /// The first unsatisfiable constraint.
    pub fn solve(&mut self) -> Result<Rc<Substitution>, MetelError> {
        self.solve_constraints()
            .map_err(|error| self.rewrite_omitted_return(error))
    }

    fn solve_constraints(&mut self) -> Result<Rc<Substitution>, MetelError> {
        let started = Instant::now();
        self.solve_stats.solve_calls += 1;

        let new_count = self.constraints.len();
        let subst = Rc::make_mut(&mut self.cached_subst);
        for constraint in &self.constraints[self.solved_constraint_count..] {
            let mut constraint_vars = free_vars(&constraint.lhs);
            constraint_vars.extend(free_vars(&constraint.rhs));
            let before: Vec<(TypeVar, InferType)> = self
                .rigidity_tracked_vars
                .iter()
                .map(|&var| (var, subst.apply(&InferType::Var(var))))
                .collect();
            apply_constraint_with_coercion(
                subst,
                constraint,
                &self.integer_literal_vars,
                &self.float_literal_vars,
                &self.opaque_return_vars,
                &self.registry,
                &self.current_module_path,
                &self.declared_var_names,
                &self.anonymous_row_vars,
            )?;
            for (var, previous) in before {
                let touches_current_class = constraint_vars
                    .iter()
                    .any(|touched| subst.apply(&InferType::Var(*touched)) == previous);
                if previous != subst.apply(&InferType::Var(var)) {
                    self.rigidity_origins.insert(var, constraint.span.clone());
                } else if touches_current_class {
                    // Literal defaulting can happen after this constraint and
                    // therefore leave the tracked parameter structurally
                    // unchanged here. Keep the first such causal span; a later
                    // declaration-registration constraint must not replace the
                    // body expression that introduced the link.
                    self.rigidity_origins
                        .entry(var)
                        .or_insert_with(|| constraint.span.clone());
                }
            }
        }

        self.resolve_pending_row_remainders()?;

        let pending = std::mem::take(&mut self.pending_row_view_consumes);
        for (var, span) in pending {
            let ty = self.cached_subst.apply(&InferType::Var(var));
            if !free_vars(&ty).is_empty() {
                self.pending_row_view_consumes.push((var, span));
            } else if self.registry.infer_type_satisfies_aspect(
                &self.current_module_path,
                &ty,
                "Deinit",
                &AspectAssumptions::new(),
            ) {
                let span = span.unwrap_or_else(|| Span::new(0, 0, "<row conversion>"));
                return Err(MetelError::type_error(
                    crate::data::error::TypeErrorCode::T0036,
                    "cannot convert a record implementing `Deinit` to an anonymous row",
                    &span,
                ));
            }
        }

        self.solve_stats.constraints_processed += (new_count - self.solved_constraint_count) as u64;
        self.solve_stats.solve_ns += started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64;
        self.solved_constraint_count = new_count;

        Ok(Rc::clone(&self.cached_subst))
    }

    /// Snapshot `(cached_subst, solved_constraint_count)` for a speculative
    /// `solve()` that must not commit on failure. Both are cheap (`Rc` bump +
    /// `usize`).
    pub(crate) fn solve_checkpoint(&self) -> (Rc<Substitution>, usize) {
        (Rc::clone(&self.cached_subst), self.solved_constraint_count)
    }

    /// Restore a `solve_checkpoint`.
    pub(crate) fn solve_restore(&mut self, cp: (Rc<Substitution>, usize)) {
        self.cached_subst = cp.0;
        self.solved_constraint_count = cp.1;
    }

    #[must_use]
    pub fn solve_stats(&self) -> SolveStats {
        self.solve_stats
    }

    pub fn record_closure_return_type(&mut self, span: Span, ty: InferType) {
        self.closure_return_types.insert(span, ty);
    }

    pub fn record_closure_param_type(&mut self, span: Span, ty: InferType) {
        self.closure_param_types.insert(span, ty);
    }

    /// Start inferring the body of the closure at `span`, whose capture list rebinds
    /// `listed_captures` in the scope just pushed for it.
    pub fn enter_closure_writes(&mut self, span: Span, listed_captures: HashSet<String>) {
        let scope = self.mono_env.len() - 1;
        self.closure_write_frames
            .push((span, scope, listed_captures));
    }

    pub fn exit_closure_writes(&mut self) {
        self.closure_write_frames.pop();
    }

    pub(super) fn record_closure_write_violation(
        &mut self,
        span: Span,
        violation: super::closure_uses::CaptureWriteViolation,
    ) {
        self.closure_write_violations.insert(span, violation);
    }

    /// Record that the closure at `span` returns the by-value capture `name` as its tail without
    /// `once`. It consumes its environment if the capture's type `ty` is not `Copy`.
    pub(super) fn record_closure_once_obligation(
        &mut self,
        span: Span,
        name: String,
        ty: InferType,
    ) {
        let assumptions = self.current_aspect_assumptions();
        self.closure_once_obligations.insert(
            span.clone(),
            ImplicitCaptureCopyObligation {
                closure_span: span,
                name,
                ty,
                assumptions,
            },
        );
    }

    /// Queue the checks recorded for the closure at `span`, if any, to be made once the
    /// capture-classification checks have passed.
    pub(super) fn defer_closure_checks(&mut self, span: &Span) {
        let once = self.closure_once_obligations.remove(span);
        let write = self.closure_write_violations.remove(span);
        let expected = self.closure_expected_types.remove(span);
        if once.is_some() || write.is_some() {
            self.deferred_closure_checks.push(DeferredClosureCheck {
                span: span.clone(),
                once,
                write,
                expected,
            });
        }
    }

    /// Note that the closure literal at `span` is passed where `expected` is the parameter type.
    pub(super) fn record_closure_expected_type(&mut self, span: Span, expected: InferType) {
        self.closure_expected_types.insert(span, expected);
    }

    pub(super) fn deferred_closure_checks(&self) -> &[DeferredClosureCheck] {
        &self.deferred_closure_checks
    }

    /// `lookup_for_write` for the receiver of a `&var self` method call, which also records the
    /// call as a write to the binding for every enclosing closure that captures it (metel-core#1676).
    ///
    /// # Errors
    /// As `lookup_for_write`: the name is undeclared, or its binding is immutable.
    pub fn lookup_for_receiver_write(
        &mut self,
        name: &str,
        span: &Span,
    ) -> Result<InferType, MetelError> {
        let ty = self.lookup_for_write(name, span)?;
        self.record_capture_write(name);
        Ok(ty)
    }

    /// The closure literals being inferred for which `name`, as it resolves here, is a capture.
    fn closures_capturing(&self, name: &str) -> Vec<Span> {
        let Some(found_at) = self
            .mono_env
            .iter()
            .rposition(|scope| scope.contains_key(name))
        else {
            return Vec::new();
        };
        self.closure_write_frames
            .iter()
            .filter(|(_, scope, listed)| {
                found_at < *scope || (found_at == *scope && listed.contains(name))
            })
            .map(|(closure, ..)| closure.clone())
            .collect()
    }

    /// Record that `name` is written, for every enclosing closure that captures it.
    pub(super) fn record_capture_write(&mut self, name: &str) {
        if self.implicit_callable_receiver.as_deref() == Some(name) {
            self.record_capture_call_mutate(name);
            return;
        }
        for closure in self.closures_capturing(name) {
            self.closure_capture_writes
                .entry(closure)
                .or_default()
                .insert(name.to_string());
        }
    }

    /// Record that a call consumes `name`, for every enclosing closure that captures it.
    pub(super) fn record_capture_call_consume(&mut self, name: &str) {
        for closure in self.closures_capturing(name) {
            self.closure_capture_call_consumes
                .entry(closure)
                .or_default()
                .insert(name.to_string());
        }
    }

    /// Record that a call mutates the `var` function `name`, for every enclosing closure that captures it.
    pub(super) fn record_capture_call_mutate(&mut self, name: &str) {
        for closure in self.closures_capturing(name) {
            self.closure_capture_call_mutates
                .entry(closure)
                .or_default()
                .insert(name.to_string());
        }
    }

    pub(super) fn closure_capture_call_mutates(&self, closure: &Span) -> Vec<String> {
        self.closure_capture_call_mutates
            .get(closure)
            .into_iter()
            .flatten()
            .cloned()
            .collect()
    }

    /// A call of a `var` function held through a shared reference is a write through it.
    pub(super) fn note_capture_write_for(&mut self, closure: &Span, name: &str) {
        self.closure_capture_writes
            .entry(closure.clone())
            .or_default()
            .insert(name.to_string());
    }

    pub(super) fn record_closure_inferred_var(&mut self, span: Span) {
        self.closure_inferred_var.insert(span);
    }

    pub(super) fn closure_inferred_var(&self) -> &std::collections::HashSet<Span> {
        &self.closure_inferred_var
    }

    /// Record that a by-value method takes `ty` out of `name`, for every enclosing closure that
    /// captures it.
    pub(super) fn record_capture_receiver(&mut self, name: &str, ty: &InferType) {
        for closure in self.closures_capturing(name) {
            self.closure_capture_receivers
                .entry(closure)
                .or_default()
                .push((name.to_string(), ty.clone()));
        }
    }

    pub(super) fn closure_capture_receivers(&self, closure: &Span) -> &[(String, InferType)] {
        self.closure_capture_receivers
            .get(closure)
            .map_or(&[], Vec::as_slice)
    }

    pub(super) fn closure_capture_call_consumes(
        &self,
        closure: &Span,
    ) -> impl Iterator<Item = &String> {
        self.closure_capture_call_consumes
            .get(closure)
            .into_iter()
            .flatten()
    }

    pub(crate) fn record_definition_expression_type(&mut self, span: Span, ty: InferType) {
        self.definition_expression_types.insert(span, ty);
    }

    pub(crate) fn definition_expression_types(&self) -> &HashMap<Span, InferType> {
        &self.definition_expression_types
    }

    pub(crate) fn record_definition_call_type(&mut self, span: Span, ty: InferType) {
        if self.current_return_type.is_some() {
            self.definition_call_types.insert(span, ty);
        }
    }

    pub(crate) fn definition_call_types(&self) -> &HashMap<Span, InferType> {
        &self.definition_call_types
    }

    pub(crate) fn record_definition_call_origin(&mut self, span: Span, ty: InferType) {
        if self.current_return_type.is_some() {
            self.definition_call_origins.insert(span, ty);
        }
    }

    pub(crate) fn definition_call_origins(&self) -> &HashMap<Span, InferType> {
        &self.definition_call_origins
    }

    pub(crate) fn record_definition_path(&mut self, span: Span, fact: DefinitionPathFact) {
        self.definition_paths.insert(span, fact);
    }

    pub(crate) fn definition_paths(&self) -> &HashMap<Span, DefinitionPathFact> {
        &self.definition_paths
    }

    pub(crate) fn record_definition_array_length(&mut self, span: Span) {
        self.definition_array_lengths.insert(span);
    }

    pub(crate) fn definition_array_lengths(&self) -> &HashSet<Span> {
        &self.definition_array_lengths
    }

    /// Record that the call at `span` calls `method` of a callable aspect (metel-core#2136).
    pub(crate) fn record_definition_callable_call(&mut self, span: Span, method: &'static str) {
        self.definition_callable_calls.insert(span, method);
    }

    pub(crate) fn definition_callable_calls(&self) -> &HashMap<Span, &'static str> {
        &self.definition_callable_calls
    }

    /// What literal, if any, the still-unsolved `var` stands for under `solved`: `Some(true)` for an
    /// integer literal, `Some(false)` for a float literal, `None` for any other variable.
    #[must_use]
    pub(crate) fn unsolved_literal_kind(
        &self,
        solved: &Substitution,
        var: TypeVar,
    ) -> Option<bool> {
        let reaches =
            |literal: &TypeVar| solved.apply(&InferType::Var(*literal)) == InferType::Var(var);
        if self.integer_literal_vars.iter().any(reaches) {
            Some(true)
        } else if self.float_literal_vars.iter().any(reaches) {
            Some(false)
        } else {
            None
        }
    }

    pub(crate) fn record_definition_static_path(&mut self, span: &Span, owner: &str, member: &str) {
        // A block-local type in scope shadows a module-level one of the same name.
        if let Some(owner) = self.registry.scoped_local_type_id(owner).or_else(|| {
            self.registry
                .resolve_type_id(&self.current_module_path, owner)
        }) {
            self.record_definition_static_path_of(span, owner, member);
        }
    }

    /// Record a static member path whose owner is already known by identity, as for a type named
    /// through its module (`lib::Type::member`), which may not be in scope here by its own name.
    pub(crate) fn record_definition_static_path_of(
        &mut self,
        span: &Span,
        owner: crate::identity::symbols::SymbolId,
        member: &str,
    ) {
        self.record_definition_path(
            span.clone(),
            DefinitionPathFact::StaticMember {
                owner,
                member: member.to_string(),
            },
        );
    }

    pub(crate) fn record_definition_nominal_field(
        &mut self,
        span: Span,
        field: Option<crate::identity::FieldId>,
    ) {
        if self.current_return_type.is_some()
            && let Some(field) = field
        {
            self.definition_nominal_fields.insert(span, field);
        }
    }

    pub(crate) fn definition_nominal_fields(&self) -> &HashMap<Span, crate::identity::FieldId> {
        &self.definition_nominal_fields
    }

    pub(crate) fn record_definition_method_fact(&mut self, span: Span, fact: DefinitionMethodFact) {
        if self.current_return_type.is_some() {
            self.definition_method_facts.insert(span, fact);
        }
    }

    pub(crate) fn definition_method_facts(&self) -> &HashMap<Span, DefinitionMethodFact> {
        &self.definition_method_facts
    }

    pub(crate) fn record_definition_capture_type(&mut self, span: Span, ty: InferType) {
        if self.current_return_type.is_some() {
            self.definition_capture_types.insert(span, ty);
        }
    }

    pub(crate) fn definition_capture_types(&self) -> &HashMap<Span, InferType> {
        &self.definition_capture_types
    }

    pub(crate) fn record_definition_implicit_captures(
        &mut self,
        span: Span,
        captures: Vec<DefinitionImplicitCapture>,
    ) {
        if self.current_return_type.is_some() {
            self.definition_implicit_captures.insert(span, captures);
        }
    }

    pub(crate) fn record_implicit_capture_obligation(
        &mut self,
        closure_span: Span,
        name: String,
        ty: InferType,
    ) {
        let assumptions = self.current_aspect_assumptions();
        self.implicit_capture_obligations
            .push(ImplicitCaptureCopyObligation {
                closure_span,
                name,
                ty,
                assumptions,
            });
    }

    pub(crate) fn implicit_capture_obligations(&self) -> &[ImplicitCaptureCopyObligation] {
        &self.implicit_capture_obligations
    }

    pub(crate) fn definition_implicit_captures(
        &self,
    ) -> &HashMap<Span, Vec<DefinitionImplicitCapture>> {
        &self.definition_implicit_captures
    }

    pub(crate) fn record_definition_binding_type(&mut self, span: Span, ty: InferType) {
        if self.current_return_type.is_some() {
            self.definition_binding_types.insert(span, ty);
        }
    }

    pub(crate) fn definition_binding_types(&self) -> &HashMap<Span, InferType> {
        &self.definition_binding_types
    }

    pub(crate) fn record_definition_value_boundary(
        &mut self,
        span: Span,
        source: InferType,
        target: InferType,
    ) {
        if self.current_return_type.is_some() {
            // Nested ascriptions and the enclosing return can share a span.
            self.definition_value_boundaries
                .entry(span)
                .or_default()
                .push((source, target));
        }
    }

    pub(crate) fn definition_value_boundaries(
        &self,
    ) -> &HashMap<Span, Vec<(InferType, InferType)>> {
        &self.definition_value_boundaries
    }

    pub(crate) fn record_definition_match_pattern(
        &mut self,
        span: Span,
        fact: DefinitionMatchPattern,
    ) {
        if self.current_return_type.is_some() {
            self.definition_match_patterns.insert(span, fact);
        }
    }

    pub(crate) fn definition_match_patterns(&self) -> &HashMap<Span, DefinitionMatchPattern> {
        &self.definition_match_patterns
    }

    pub(crate) fn record_definition_record_shape(&mut self, span: Span, shape: InferType) {
        if self.current_return_type.is_some() {
            self.definition_record_shapes.insert(span, shape);
        }
    }

    pub(crate) fn definition_record_shapes(&self) -> &HashMap<Span, InferType> {
        &self.definition_record_shapes
    }

    pub(crate) fn record_definition_template(
        &mut self,
        span: Span,
        scheme: TypeScheme,
        generics: Vec<crate::data::ast::GenericParam>,
    ) {
        self.definition_templates.insert(span, (scheme, generics));
    }

    pub(crate) fn definition_templates(
        &self,
    ) -> &HashMap<Span, (TypeScheme, Vec<crate::data::ast::GenericParam>)> {
        &self.definition_templates
    }

    pub(super) fn set_definition_snapshot_sites(&mut self, sites: HashSet<Span>) {
        self.definition_snapshot_sites = sites;
    }

    /// The members of the program's block-local types, to stamp each as it is registered.
    pub(super) fn set_local_members(
        &mut self,
        members: std::rc::Rc<crate::identity::LocalMembers>,
    ) {
        self.local_members = members;
    }

    pub(super) fn set_method_params(
        &mut self,
        method_params: std::rc::Rc<HashMap<String, Vec<crate::identity::MethodParams>>>,
    ) {
        self.method_params = method_params;
    }

    /// Every declared method's parameter names by method name.
    pub(super) fn method_params(&self) -> &HashMap<String, Vec<crate::identity::MethodParams>> {
        &self.method_params
    }

    pub(super) fn set_callee_params(
        &mut self,
        callee_params: HashMap<Span, std::rc::Rc<[String]>>,
    ) {
        self.callee_params = std::rc::Rc::new(callee_params);
    }

    /// The declared parameter names of the function the reference written at `span` resolves to.
    pub(super) fn callee_params_at(&self, span: &Span) -> Option<std::rc::Rc<[String]>> {
        self.callee_params.get(span).cloned()
    }

    pub(super) fn set_callee_defaults(
        &mut self,
        callee_defaults: HashMap<Span, std::rc::Rc<[bool]>>,
    ) {
        self.callee_defaults = std::rc::Rc::new(callee_defaults);
    }

    /// Which parameters of the function the reference at `span` resolves to declare a default.
    pub(super) fn callee_defaults_at(&self, span: &Span) -> Option<std::rc::Rc<[bool]>> {
        self.callee_defaults.get(span).cloned()
    }

    pub(super) fn retain_definition_snapshot(&mut self, span: &Span) -> Result<(), MetelError> {
        if !self.definition_snapshot_sites.contains(span) {
            return Ok(());
        }
        // Expanded defaults share diagnostic spans, but not the facts selected
        // for each impl. Freeze before another copied body can overwrite them.
        let solved = self.solve()?;
        let subst = self.default_literal_vars(&solved).to_substitution();
        let facts = super::handoff::ResolvedInferenceFacts::resolve_current(self, &subst)?;
        self.definition_snapshots
            .insert(span.clone(), Box::new(facts));
        Ok(())
    }

    pub(super) fn definition_snapshots(
        &self,
    ) -> &HashMap<Span, Box<super::handoff::ResolvedInferenceFacts>> {
        &self.definition_snapshots
    }

    pub(crate) fn record_definition_break_target(&mut self) {
        if let Some(InferType::Var(var)) = self.current_break_type() {
            self.definition_break_targets.insert(*var);
        }
    }

    pub(crate) fn record_definition_loop(&mut self, span: Span, break_type: &InferType) {
        if let InferType::Var(var) = break_type
            && self.current_return_type.is_some()
            && !self.definition_break_targets.contains(var)
        {
            self.definition_diverging_loops.insert(span);
        }
    }

    pub(crate) fn definition_diverging_loops(&self) -> &HashSet<Span> {
        &self.definition_diverging_loops
    }

    #[must_use]
    pub fn closure_param_types(&self) -> &HashMap<Span, InferType> {
        &self.closure_param_types
    }

    /// Set the held callable whose `call_mut` receiver write counts as `var` evidence, returning the previous
    /// one.
    pub(super) fn set_implicit_callable_receiver(
        &mut self,
        name: Option<String>,
    ) -> Option<String> {
        std::mem::replace(&mut self.implicit_callable_receiver, name)
    }

    pub(super) fn record_closure_capability_reason(
        &mut self,
        span: Span,
        name: String,
        once: bool,
    ) {
        self.closure_capability_reasons.insert(span, (name, once));
    }

    pub(super) fn record_call_ident_argument(&mut self, call: Span, ident: Span) {
        self.call_ident_arguments.push((call, ident));
    }

    /// The names passed as arguments of the call at `call`.
    pub(super) fn call_ident_arguments_of<'a>(
        &'a self,
        call: &'a Span,
    ) -> impl Iterator<Item = &'a Span> {
        self.call_ident_arguments
            .iter()
            .filter(move |(at, _)| at == call)
            .map(|(_, ident)| ident)
    }

    pub(super) fn record_let_literal(&mut self, declaration: Span, name: String, literal: Span) {
        self.let_literals.push((declaration, name, literal));
    }

    /// The binding declared at `declaration` when it holds a literal whose capability was inferred: its
    /// name, the capture that decided it, and whether that is `once`.
    pub(super) fn inferred_capability_of_let(
        &self,
        declaration: &Span,
    ) -> Option<(&str, &str, bool)> {
        let (_, name, literal) = self
            .let_literals
            .iter()
            .find(|(span, ..)| span == declaration)?;
        let (capture, once) = self.closure_capability_reasons.get(literal)?;
        Some((name.as_str(), capture.as_str(), *once))
    }

    /// The capture that decided the capability of the closure literal at `literal`, and whether it is `once`.
    pub(super) fn capability_reason_of_literal(&self, literal: &Span) -> Option<(&str, bool)> {
        self.closure_capability_reasons
            .get(literal)
            .map(|(capture, once)| (capture.as_str(), *once))
    }

    pub(super) fn let_literal_declarations(&self) -> impl Iterator<Item = &Span> {
        self.let_literals.iter().map(|(span, ..)| span)
    }

    pub(super) fn record_closure_inferred_once(&mut self, span: Span) {
        self.closure_inferred_once.insert(span);
    }

    pub(super) fn closure_capability_reasons(&self) -> &HashMap<Span, (String, bool)> {
        &self.closure_capability_reasons
    }

    pub(super) fn closure_inferred_once(&self) -> &std::collections::HashSet<Span> {
        &self.closure_inferred_once
    }

    #[must_use]
    pub fn closure_capture_writes(&self) -> &HashMap<Span, std::collections::BTreeSet<String>> {
        &self.closure_capture_writes
    }

    #[must_use]
    pub fn closure_return_types(&self) -> &HashMap<Span, InferType> {
        &self.closure_return_types
    }

    /// Set the expected return type for the current function, returning the previous value.
    /// Call `pop_return_type` with the returned value to restore on function exit.
    pub fn push_return_type(&mut self, ty: InferType) -> Option<InferType> {
        self.current_return_type.replace(ty)
    }

    /// Restore the return type context after leaving a function body.
    pub fn pop_return_type(&mut self, prev: Option<InferType>) {
        self.current_return_type = prev;
    }

    /// The expected return type of the innermost enclosing function, if any.
    #[must_use]
    pub fn current_return_type(&self) -> Option<&InferType> {
        self.current_return_type.as_ref()
    }

    pub fn push_break_type(&mut self, ty: InferType) -> Option<InferType> {
        self.current_break_type.replace(ty)
    }

    pub fn pop_break_type(&mut self, prev: Option<InferType>) {
        self.current_break_type = prev;
    }

    #[must_use]
    pub fn current_break_type(&self) -> Option<&InferType> {
        self.current_break_type.as_ref()
    }

    pub fn enter_loop(&mut self) {
        self.loop_depth += 1;
    }

    pub fn exit_loop(&mut self) {
        debug_assert!(self.loop_depth > 0, "loop depth underflow");
        self.loop_depth -= 1;
    }

    #[must_use]
    pub fn push_loop_depth_reset(&mut self) -> usize {
        std::mem::replace(&mut self.loop_depth, 0)
    }

    pub fn pop_loop_depth(&mut self, prev: usize) {
        self.loop_depth = prev;
    }

    #[must_use]
    pub fn is_in_loop(&self) -> bool {
        self.loop_depth > 0
    }
}

impl Default for InferContext {
    fn default() -> Self {
        Self::new(
            TypeDefinitionRegistry::new(),
            TypeVarGenerator::new(),
            &HashMap::new(),
            vec![],
        )
    }
}

// ── TypeCtx ───────────────────────────────────────────────────────────────────

/// The name resolver's canonical `(module path, name) -> SymbolId` table
/// (metel-core#1125). Aliased purely to keep `TypeCtx::symbols`'s type
/// under clippy's `type_complexity` threshold once wrapped in `Option<Rc<_>>`.
pub type SymbolTable = crate::identity::symbols::SymbolMap;

/// Type context carried by generic closures to support construction-at-call-time.
///
/// When a generic function body (`FunBody::Generic`) is stored as `ClosureBody::Untyped`,
/// this context provides the data the typechecker's construction pass needs to produce
/// a `TypedBlock` at the point of the call, given concrete argument types.
#[derive(Debug, Clone)]
pub struct TypeCtx {
    /// The schemes of the module where the closure was defined, keyed by the declaration they
    /// belong to, which is how a reconstructed body's references (resolved to a binding by the
    /// identity pass) find them.
    pub scheme_ids: HashMap<crate::identity::BindingId, TypeScheme>,
    /// Accumulated type-definition registry (structs, enums, aspects, methods) visible
    /// from the module where the closure was defined.
    pub registry: TypeDefinitionRegistry,
    /// Program-wide frozen member identity (ADR-0054 / metel-core#1052),
    /// `Rc`-shared from the one table the ahead-of-time pipeline already built.
    /// `construct_generic_body`'s runtime reconstruction of a generic body stamps real member
    /// ids from it, the same as the ahead-of-time construction pass.
    pub members: Rc<MemberTable>,
    /// Program-wide frozen binding-span bridge (ADR-0054 / metel-core#1052),
    /// paired with `members` — see its doc. Spans carry their filename, so one
    /// shared, `Rc`-cloned table is safe across every module's `TypeCtx`.
    pub binding_spans: Rc<BindingSpans>,
    /// The module path of the generic declaration this `TypeCtx` was built
    /// for -- *not* the call site's module. `type_symbol_id` resolves a
    /// written type name relative to this module (its declaring-module
    /// index, then this module directly), the same way ordinary
    /// (non-generic) construction resolves relative to `current_module`.
    pub current_module: Vec<String>,
}

#[cfg(test)]
mod row_remainder_tests {
    use super::{
        InferType, TypeVar, TypeVarGenerator, generalize, instantiate_with_renaming, unify,
    };
    use std::collections::{HashMap, HashSet};

    #[test]
    fn empty_row_extension_unifies_with_its_own_tail() {
        let tail = InferType::Var(TypeVar(0));
        let row = InferType::RowExtend {
            fields: vec![],
            tail: Box::new(tail.clone()),
        };
        assert!(unify(&row, &tail).is_ok());
        assert!(unify(&tail, &row).is_ok());
    }

    #[test]
    fn equation_chain_quantifies_intermediate_sources() {
        let source = TypeVar(0);
        let middle = TypeVar(1);
        let rest = TypeVar(2);
        let ty = InferType::fun(vec![InferType::Var(source)], InferType::Var(rest));
        let equations = HashMap::from([
            (middle, vec![(source, vec!["token".to_string()])]),
            (rest, vec![(middle, vec!["user".to_string()])]),
        ]);
        let scheme = generalize(ty, &HashSet::new()).with_row_remainders(&equations);
        assert!(scheme.quantified_vars.contains(&middle));
        assert_eq!(scheme.row_remainders.iter().flatten().count(), 2);
    }

    #[test]
    fn imported_scheme_renaming_does_not_overlap_source_variables() {
        let ty = InferType::fun(
            vec![InferType::Var(TypeVar(22))],
            InferType::Var(TypeVar(21)),
        );
        let scheme = generalize(ty, &HashSet::new());
        let mut generator = TypeVarGenerator::starting_at(21);
        let (_, renaming) = instantiate_with_renaming(&scheme, &mut generator);
        assert!(renaming.values().all(|var| var.0 > 22));
    }
}

#[cfg(test)]
mod symbolic_narrowing_tests {
    use super::{Type, TypeDefinitionRegistry};
    use crate::data::types::NominalId;
    use std::collections::HashSet;

    #[test]
    fn unbounded_symbolic_fields_remain_abstract_through_wrappers() {
        let mut registry = TypeDefinitionRegistry::new();
        registry.register_symbolic_named_aspects("Witness".into(), HashSet::new());
        let witness = Type::Named("Witness".into(), vec![], NominalId::NONE);
        let types = [
            witness.clone(),
            Type::Named("Box".into(), vec![witness.clone()], NominalId::NONE),
            Type::Record(vec![("field".into(), witness.clone())]),
            Type::Reference(Box::new(Type::Array(Box::new(witness)))),
            Type::Residual {
                brand: "Witness".into(),
                args: vec![],
                fields: vec![],
            },
        ];
        for ty in types {
            assert!(registry.type_contains_symbolic_parameters(&ty));
        }
        assert!(!registry.type_contains_symbolic_parameters(&Type::Str));
        assert!(!registry.type_contains_symbolic_parameters(&Type::Record(vec![])));
    }
}

#[cfg(test)]
mod registry_identity_tests {
    //! metel-core#1060 / #1061: the struct- and enum-definition families are
    //! keyed by `SymbolId`, so two modules declaring a same-named struct or enum
    //! keep independent members and `merge_from` never collapses one into the
    //! other.

    use super::{
        EnumInfo, FieldEntry, InferType, Span, SymbolId, TypeDefinitionRegistry, VariantInfo,
        Visibility,
    };

    #[test]
    fn abstract_record_candidates_keep_identity_when_module_variables_collide() {
        let variable = super::TypeVar(0);
        let scheme = super::generalize(
            InferType::fun(vec![InferType::Var(variable)], InferType::unit()),
            &std::collections::HashSet::new(),
        );
        let mut local = TypeDefinitionRegistry::new();
        let mut imported = TypeDefinitionRegistry::new();
        let local_span = Span::new(0, 10, "local.mtl");
        let imported_span = Span::new(0, 10, "imported.mtl");
        local.register_record_method_scheme_variant(
            "ping".into(),
            scheme.clone(),
            vec![variable],
            None,
            local_span.clone(),
        );
        imported.register_record_method_scheme_variant(
            "ping".into(),
            scheme,
            vec![variable],
            None,
            imported_span.clone(),
        );
        local.merge_from(&imported);
        let candidates = local.record_method_scheme_variants_for("ping");
        assert_eq!(
            local.record_method_definition("ping", &candidates[0]),
            Some(&local_span)
        );
        assert_eq!(
            local.record_method_definition("ping", &candidates[1]),
            Some(&imported_span)
        );
    }

    fn field(name: &str) -> FieldEntry {
        FieldEntry {
            name: name.to_string(),
            ty: InferType::unit(),
            span: Span::new(0, 0, "test"),
            visibility: Visibility::Public,
            id: None,
        }
    }

    // arch-verifies: ["arch.type-inference.requirement-2"]
    #[test]
    fn same_named_structs_in_two_modules_keep_distinct_field_sets() {
        let alpha = SymbolId::declared_for_test(1000);
        let beta = SymbolId::declared_for_test(1001);
        let mut reg = TypeDefinitionRegistry::new();
        reg.register_struct_fields(
            alpha,
            "Config".to_string(),
            vec![field("retries")],
            vec!["alpha".to_string()],
            Visibility::Public,
        );
        reg.register_struct_fields(
            beta,
            "Config".to_string(),
            vec![field("timeout")],
            vec!["beta".to_string()],
            Visibility::Public,
        );

        let alpha_fields = reg.struct_fields_by_id(alpha).expect("alpha Config");
        let beta_fields = reg.struct_fields_by_id(beta).expect("beta Config");
        assert_eq!(alpha_fields.len(), 1);
        assert_eq!(alpha_fields[0].name, "retries");
        assert_eq!(beta_fields.len(), 1);
        assert_eq!(beta_fields[0].name, "timeout");
        assert_eq!(reg.declared_type_name(alpha), Some("Config"));
        assert_eq!(reg.declared_type_name(beta), Some("Config"));
    }

    fn at(n: usize) -> Span {
        Span::new(n, n + 1, "local.mtl")
    }

    /// Register a local struct or record declared at `decl_at`, with `fields` (all declared at
    /// positions of their own, so the field spans cannot stand in for the declaration's).
    fn register_local(
        reg: &mut TypeDefinitionRegistry,
        name: &str,
        decl_at: usize,
        fields: &[&str],
    ) {
        let fields = fields
            .iter()
            .enumerate()
            .map(|(i, f)| FieldEntry {
                span: at(decl_at + 1 + i),
                ..field(f)
            })
            .collect();
        reg.register_local_struct_fields(
            name.to_string(),
            fields,
            vec!["m".to_string()],
            Visibility::Public,
            at(decl_at),
        );
    }

    // metel-core#1553 / #1555: a block-local type is identified by where it was declared. Two local
    // types in one module can share a name and field names, or have no fields at all.
    #[test]
    fn an_archived_local_type_is_found_by_where_it_was_declared() {
        let mut reg = TypeDefinitionRegistry::new();
        register_local(&mut reg, "P", 10, &["x"]);
        register_local(&mut reg, "P", 20, &["x"]);
        let (first, second) = match reg.archived_local_type_ids("P") {
            [first, second] => (*first, *second),
            other => panic!("expected two archived types, got {other:?}"),
        };
        assert_eq!(
            reg.archived_local_type_id_declared_at("P", &at(10)),
            Some(first)
        );
        assert_eq!(
            reg.archived_local_type_id_declared_at("P", &at(20)),
            Some(second)
        );
        assert_eq!(
            reg.archived_local_type_id_declared_at("P", &at(30)),
            None,
            "nothing was declared there"
        );
        assert_eq!(
            reg.archived_local_type_id_declared_at("Q", &at(10)),
            None,
            "no such name"
        );
    }

    #[test]
    fn same_named_types_with_no_fields_are_told_apart_by_their_declarations() {
        // The case #1553's field-span lookup could not decide: nothing to compare but the type itself,
        // and a record with no fields is `Copy` while a struct with none is not.
        let mut reg = TypeDefinitionRegistry::new();
        register_local(&mut reg, "E", 10, &[]);
        register_local(&mut reg, "E", 20, &[]);
        let (record, strukt) = match reg.archived_local_type_ids("E") {
            [first, second] => (*first, *second),
            other => panic!("expected two archived types, got {other:?}"),
        };
        assert_eq!(
            reg.archived_local_type_id_declared_at("E", &at(10)),
            Some(record)
        );
        assert_eq!(
            reg.archived_local_type_id_declared_at("E", &at(20)),
            Some(strukt)
        );
        assert_ne!(record, strukt);
    }

    #[test]
    fn a_declaration_registered_twice_is_not_singled_out() {
        // The same declaration registered again (a second pass over a body) matches both entries, so
        // neither is chosen and construction falls back to name and field names.
        let mut reg = TypeDefinitionRegistry::new();
        register_local(&mut reg, "P", 10, &["x"]);
        register_local(&mut reg, "P", 10, &["x"]);
        assert_eq!(reg.archived_local_type_id_declared_at("P", &at(10)), None);
    }

    // metel-core#1561: closing a scope puts back the type an inner declaration shadowed.
    #[test]
    fn closing_a_scope_restores_the_type_it_shadowed() {
        let mut reg = TypeDefinitionRegistry::new();
        reg.push_struct_scope();
        register_local(&mut reg, "P", 10, &["x"]);
        let outer = reg.type_id_for_decl_name("P").unwrap();
        reg.push_struct_scope();
        register_local(&mut reg, "P", 20, &["y"]);
        let inner = reg.type_id_for_decl_name("P").unwrap();
        assert_ne!(inner, outer);
        reg.pop_struct_scope();
        assert_eq!(reg.type_id_for_decl_name("P"), Some(outer));
        reg.pop_struct_scope();
        assert_eq!(reg.type_id_for_decl_name("P"), None);
    }

    #[test]
    fn a_name_declared_twice_in_one_scope_unwinds_to_the_enclosing_scope() {
        let mut reg = TypeDefinitionRegistry::new();
        reg.push_struct_scope();
        register_local(&mut reg, "P", 10, &["x"]);
        let outer = reg.type_id_for_decl_name("P").unwrap();
        reg.push_struct_scope();
        register_local(&mut reg, "P", 20, &["y"]);
        register_local(&mut reg, "P", 30, &["z"]);
        reg.pop_struct_scope();
        assert_eq!(reg.type_id_for_decl_name("P"), Some(outer));
    }

    // metel-core#1546: block-local ids are minted per registry, and each module's registry absorbs
    // its dependencies' with `merge_from`. The allocator has to move past what the dependencies
    // handed out; otherwise the next module's first local type reuses the first one's id and
    // overwrites its definition (`BlockLocal(0)` twice, found by the ADR-0065 adversarial review).
    // arch-verifies: ["arch.type-inference.requirement-2"]
    #[test]
    fn merge_from_keeps_block_local_ids_unique_across_a_chain_of_modules() {
        fn first_local_id(reg: &TypeDefinitionRegistry, name: &str) -> SymbolId {
            reg.archived_local_type_ids(name)[0]
        }
        fn first_field<'a>(reg: &'a TypeDefinitionRegistry, id: SymbolId) -> Option<&'a str> {
            reg.struct_fields_by_id(id).map(|f| f[0].name.as_str())
        }

        // a <- b <- c, as `check_graph` builds them: each module's registry starts empty and
        // merges the previous module's finished registry.
        let mut a = TypeDefinitionRegistry::new();
        a.register_local_struct_fields(
            "Handle".to_string(),
            vec![field("pad"), field("fd")],
            vec!["a".to_string()],
            Visibility::Public,
            Span::new(0, 1, "decl.mtl"),
        );

        let mut b = TypeDefinitionRegistry::new();
        b.merge_from(&a);
        b.register_local_struct_fields(
            "Handle".to_string(),
            vec![field("name"), field("fd")],
            vec!["b".to_string()],
            Visibility::Public,
            Span::new(0, 1, "decl.mtl"),
        );

        let mut c = TypeDefinitionRegistry::new();
        c.merge_from(&b);
        c.register_local_struct_fields(
            "Handle".to_string(),
            vec![field("label"), field("fd")],
            vec!["c".to_string()],
            Visibility::Public,
            Span::new(0, 1, "decl.mtl"),
        );

        let (id_a, id_b, id_c) = (
            first_local_id(&a, "Handle"),
            first_local_id(&b, "Handle"),
            first_local_id(&c, "Handle"),
        );
        assert!(
            id_a != id_b && id_b != id_c && id_a != id_c,
            "block-local ids repeated across modules: {id_a:?} {id_b:?} {id_c:?}"
        );
        // Every module's definition survives in the registry that reaches the end of the graph.
        assert_eq!(first_field(&c, id_a), Some("pad"));
        assert_eq!(first_field(&c, id_b), Some("name"));
        assert_eq!(first_field(&c, id_c), Some("label"));
    }

    // arch-verifies: ["arch.type-inference.requirement-2"]
    #[test]
    fn merge_from_does_not_collapse_same_named_structs() {
        let alpha = SymbolId::declared_for_test(1000);
        let beta = SymbolId::declared_for_test(1001);

        let mut base = TypeDefinitionRegistry::new();
        base.register_struct_fields(
            alpha,
            "Config".to_string(),
            vec![field("retries")],
            vec!["alpha".to_string()],
            Visibility::Public,
        );

        let mut reg = TypeDefinitionRegistry::new();
        reg.register_struct_fields(
            beta,
            "Config".to_string(),
            vec![field("timeout")],
            vec!["beta".to_string()],
            Visibility::Public,
        );
        reg.merge_from(&base);

        assert_eq!(
            reg.struct_fields_by_id(alpha).map(|f| f[0].name.as_str()),
            Some("retries"),
        );
        assert_eq!(
            reg.struct_fields_by_id(beta).map(|f| f[0].name.as_str()),
            Some("timeout"),
        );
    }

    // arch-verifies: ["arch.type-inference.requirement-2"]
    #[test]
    fn block_local_type_id_is_disjoint_from_name_resolver_ids() {
        let mut reg = TypeDefinitionRegistry::new();
        reg.push_struct_scope();
        reg.register_local_struct_fields(
            "Local".to_string(),
            vec![field("x")],
            vec!["m".to_string()],
            Visibility::Private,
            Span::new(0, 1, "decl.mtl"),
        );
        // Reachable by bare name inside the scope, via the strict resolver.
        let fields = reg
            .struct_fields(&["m".to_string()], "Local")
            .expect("Local visible in scope");
        assert_eq!(fields[0].name, "x");
        reg.pop_struct_scope();
        assert!(reg.struct_fields(&["m".to_string()], "Local").is_none());
    }

    fn variant(name: &str) -> VariantInfo {
        VariantInfo {
            name: name.to_string(),
            fields: vec![],
            id: None,
        }
    }

    #[test]
    fn same_named_enums_in_two_modules_keep_distinct_variant_sets() {
        let alpha = SymbolId::declared_for_test(1000);
        let beta = SymbolId::declared_for_test(1001);
        let mut base = TypeDefinitionRegistry::new();
        base.register_enum(
            alpha,
            "Mode".to_string(),
            EnumInfo {
                type_params: vec![],
                variants: vec![variant("Fast"), variant("Slow")],
            },
            vec!["alpha".to_string()],
        );

        let mut reg = TypeDefinitionRegistry::new();
        reg.register_enum(
            beta,
            "Mode".to_string(),
            EnumInfo {
                type_params: vec![],
                variants: vec![variant("Sync"), variant("Async")],
            },
            vec!["beta".to_string()],
        );
        reg.merge_from(&base);

        let alpha_variants: Vec<&str> = reg
            .enum_info_by_id(alpha)
            .expect("alpha Mode")
            .variants
            .iter()
            .map(|v| v.name.as_str())
            .collect();
        let beta_variants: Vec<&str> = reg
            .enum_info_by_id(beta)
            .expect("beta Mode")
            .variants
            .iter()
            .map(|v| v.name.as_str())
            .collect();
        assert_eq!(alpha_variants, ["Fast", "Slow"]);
        assert_eq!(beta_variants, ["Sync", "Async"]);
        assert_eq!(reg.declared_type_name(alpha), Some("Mode"));
        assert_eq!(reg.declared_type_name(beta), Some("Mode"));
    }
}

thread_local! {
    /// RFC-0253: the private fields of other modules' structs, hidden from the module being
    /// checked; set by [`with_hidden_fields`].
    static HIDDEN_FIELDS: std::cell::RefCell<HashMap<String, std::collections::HashSet<String>>> =
        std::cell::RefCell::new(HashMap::new());
}

/// Run `f` (checking one module) with `hidden` elided from every residual a diagnostic prints:
/// a residual the checker inferred shows `Box<T>.{ .label, … }`, not another module's private
/// fields. A written residual never names one (that is `T0009`), so only inferred ones change.
pub(crate) fn with_hidden_fields<T>(
    hidden: HashMap<String, std::collections::HashSet<String>>,
    f: impl FnOnce() -> T,
) -> T {
    let previous = HIDDEN_FIELDS.with(|h| h.replace(hidden));
    let result = f();
    HIDDEN_FIELDS.with(|h| *h.borrow_mut() = previous);
    result
}

/// Whether `field` of `brand` is hidden from the module being checked.
pub(crate) fn field_hidden(brand: &str, field: &str) -> bool {
    HIDDEN_FIELDS.with(|h| {
        h.borrow()
            .get(brand)
            .is_some_and(|fields| fields.contains(field))
    })
}

/// `<A, B>` after a residual's brand (RFC-0253); nothing for a non-generic brand.
fn write_type_args<T: std::fmt::Display>(
    f: &mut std::fmt::Formatter<'_>,
    args: &[T],
) -> std::fmt::Result {
    if args.is_empty() {
        return Ok(());
    }
    write!(f, "<")?;
    for (i, arg) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{arg}")?;
    }
    write!(f, ">")
}

/// A residual's `.{ a: T, … }`, with the fields hidden from the module being checked elided.
fn write_residual_fields(
    f: &mut std::fmt::Formatter<'_>,
    brand: &str,
    fields: &[(String, InferType)],
) -> std::fmt::Result {
    write!(f, ".{{ ")?;
    let mut elided = false;
    let mut first = true;
    for (name, ty) in fields {
        if field_hidden(brand, name) {
            elided = true;
            continue;
        }
        if !first {
            write!(f, ", ")?;
        }
        first = false;
        write!(f, "{name}: {ty}")?;
    }
    if elided {
        write!(f, "{}…", if first { "" } else { ", " })?;
    }
    write!(f, " }}")
}
