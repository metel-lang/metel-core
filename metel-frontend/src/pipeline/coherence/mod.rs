//! Aspect implementation coherence: the orphan rule (`T0014`) and overlap
//! detection (`T0015`) for concrete impls (RFC-0060, issue #238).
//!
//! Runs after path normalization, before type-checking. It only needs to
//! resolve type and aspect *names* to their declaring module — exactly what
//! `ResolvedNames` already provides — so it works directly over each
//! module's `Decl::Impl` blocks rather than needing inferred types.
//!
//! Scope (ADR-0042 + RFC-0036): concrete impls AND conditional/blanket impls
//! with generic parameters are checked. `CanonicalType::TypeParam` represents
//! impl-scoped type variables during overlap detection. §3.1 (negation
//! disjointness) and §3.2 (unconditional vs. conditional conflict) are
//! handled via `provably_disjoint` checks on `scoped_type_param_bounds`.
//!
//! Also checked here, because it is a rule about which `extend` block may build a type: privileged
//! representation construction (`T0048`, RFC-0100 section 3) -- see [`construction`].

mod clauses;
mod construction;
mod properties;
mod supers;

use std::collections::HashMap;

use crate::data::ast::{
    Block, Decl, GenericParam, ImplBlock, Polarity, Span, TypeExpr, WhereClause,
};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::identity::symbols::{Namespace, SymbolId};
use crate::pipeline::name_resolution::name_resolver::{GlobTier, ResolvedNames};
use crate::pipeline::path_normalization::NormalizedModuleGraph;
use crate::pipeline::type_checking::type_engine::{
    GenericBound, RowConstraint, RowConstraintField,
};

/// Resolve a bare type- or aspect-position name to its declaring `SymbolId`,
/// from the perspective of `current_module`. Mirrors the precedence used by
/// `reference_resolver::resolve_name` and
/// `type_engine::TypeDefinitionRegistry::resolve_type_position_id` (explicit
/// import / local declaration -> glob, user tier before std; the two cannot share a name) — duplicated
/// here in miniature because coherence runs before `TypeDefinitionRegistry`
/// exists.
pub(crate) fn resolve_id(
    names: &ResolvedNames,
    current_module: &[String],
    name: &str,
) -> Option<SymbolId> {
    // An explicit import wins over a `symbols` entry for `(current_module, name)`:
    // importing `name` *through* a module that merely imports it (not a
    // declaration there) interns a placeholder under that module, and trusting it
    // would make a foreign aspect or type look local to the importing module.
    let scope = names.scopes.get(current_module);
    if let Some(binding) = scope.and_then(|s| s.explicit.get(&(Namespace::Type, name.to_string())))
    {
        return Some(binding.symbol_id);
    }
    if let Some(id) =
        names
            .symbols
            .get(&(current_module.to_vec(), Namespace::Type, name.to_string()))
    {
        return Some(*id);
    }
    let scope = scope?;
    let mut std_hit = None;
    for (tier, glob_module) in &scope.globs {
        if let Some(id) =
            names
                .symbols
                .get(&(glob_module.clone(), Namespace::Type, name.to_string()))
        {
            match tier {
                GlobTier::User => return Some(*id),
                GlobTier::Std => std_hit = std_hit.or(Some(*id)),
            }
        }
    }
    std_hit
}

/// The `SymbolId` of the declaration `name` in `module` itself, not through an import.
fn declared_symbol(names: &ResolvedNames, module: &[String], name: &str) -> Option<SymbolId> {
    names
        .symbols
        .get(&(module.to_vec(), Namespace::Type, name.to_string()))
        .copied()
}

/// `SymbolId -> declaring module`, inverted from `names.symbols`'
/// `(module, name) -> id` map. Every id has exactly one canonical declaring
/// entry: `SymbolTable::intern` dedups on the full `(module, name)` key, and
/// import bindings reuse the source declaration's id rather than minting a
/// second one under the importing module — so the inversion is unambiguous.
fn declaring_modules(names: &ResolvedNames) -> HashMap<SymbolId, Vec<String>> {
    names
        .symbols
        .iter()
        .map(|((module, _namespace, _name), id)| (*id, module.clone()))
        .collect()
}

/// A structurally comparable form of `TypeExpr`, with `Named` constructors
/// resolved to their declaring `SymbolId` so that two spellings of the same
/// type (a local name vs. an imported alias) compare equal for overlap
/// detection. Only concrete impls exist today (no generics on `ImplBlock`),
/// so canonicalization never needs to account for bound type variables.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonicalType {
    Resolved(SymbolId, Vec<CanonicalType>),
    Unresolved(String, Vec<CanonicalType>),
    Record(Vec<(String, CanonicalType)>),
    /// `{ x: T, ..R }` as an impl target (RFC-0121 §3): the named fields; the tail is
    /// the impl's own row variable, so it contributes nothing to the comparison.
    OpenRecord(Vec<(String, CanonicalType)>),
    Array(Box<CanonicalType>),
    SizedArray(Box<CanonicalType>, u64),
    Reference(Box<CanonicalType>),
    MutReference(Box<CanonicalType>),
    Fun(
        Vec<CanonicalType>,
        Option<Box<CanonicalType>>,
        crate::data::types::CallMultiplicity,
        crate::data::types::CallMutation,
    ),
    /// `impl Aspect` in parameter position — not expected in an impl's own
    /// target type, kept only so canonicalization stays total.
    Opaque,
    /// An impl-scoped type parameter (e.g. `T` in `impl<T: Copy> ... for Pair<T, T>`),
    /// keyed by its position in the target type's top-level arguments.
    /// Two conditional impls with different letters (`T` vs `U`) at the same
    /// position canonicalize identically — required for §3.1 overlap detection.
    TypeParam(usize),
}

fn canonicalize(names: &ResolvedNames, current_module: &[String], ty: &TypeExpr) -> CanonicalType {
    canonicalize_in(names, current_module, &HashMap::new(), ty)
}

/// `canonicalize` where the names in `scope` already stand for something: the parameters of an `extend`
/// block, or the arguments a super-aspect entry's declaring aspect was given.
fn canonicalize_in(
    names: &ResolvedNames,
    current_module: &[String],
    scope: &HashMap<&str, CanonicalType>,
    ty: &TypeExpr,
) -> CanonicalType {
    let go = |t: &TypeExpr| canonicalize_in(names, current_module, scope, t);
    match ty {
        TypeExpr::Named(name, args, _) if args.is_empty() && scope.contains_key(name.as_str()) => {
            scope[name.as_str()].clone()
        }
        // A row binder's bare name as an argument is the row itself.
        TypeExpr::OpenRecord(fields, tail)
            if fields.is_empty()
                && tail
                    .var
                    .as_deref()
                    .is_some_and(|var| scope.contains_key(var)) =>
        {
            scope[tail.var.as_deref().unwrap_or_default()].clone()
        }
        TypeExpr::Named(name, args, _) => {
            let cargs: Vec<_> = args.iter().map(go).collect();
            match resolve_id(names, current_module, name) {
                Some(id) => CanonicalType::Resolved(id, cargs),
                None => CanonicalType::Unresolved(name.clone(), cargs),
            }
        }
        TypeExpr::Record(fields) => CanonicalType::Record(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), go(ty)))
                .collect(),
        ),
        // RFC-0180: a literal row argument is canonicalized as the row it spells.
        TypeExpr::RowArgLiteral(inner) => go(inner),
        TypeExpr::Array(inner) => CanonicalType::Array(Box::new(go(inner))),
        TypeExpr::SizedArray(inner, n) => CanonicalType::SizedArray(Box::new(go(inner)), *n),
        TypeExpr::Reference(inner) => CanonicalType::Reference(Box::new(go(inner))),
        TypeExpr::MutReference(inner) => CanonicalType::MutReference(Box::new(go(inner))),
        TypeExpr::Fun {
            params,
            return_type: ret,
            call_multiplicity,
            call_mutation,
            ..
        } => CanonicalType::Fun(
            params.iter().map(go).collect(),
            ret.as_deref().map(go).map(Box::new),
            *call_multiplicity,
            *call_mutation,
        ),
        // `T::AssocType` (RFC-0082) isn't resolved to a concrete type at this pass
        // either — both stay opaque until issue #242 does that resolution for real.
        // `dyn Aspect` (RFC-0008) is existential, never a concrete impl target, so
        // it stays opaque here for the same reason.
        // RFC-0121 item 2 (metel-core#1310), representation-only slice:
        // `Session<..R>` stays opaque for the same reason as the others
        // here. Unlike `OpenRecord`/`OpenRecordProjection`, it's reachable
        // in *any* type-argument position, including an impl target's or
        // bound's own (`impl<R> Foo<..R>: Aspect`, parsed before
        // `projections::check` gets a chance to reject it) -- opaque
        // rather than panicking on ordinary (if not-yet-implemented) input.
        TypeExpr::ImplAspect { .. }
        | TypeExpr::Projection { .. }
        | TypeExpr::RecordProjection { .. }
        | TypeExpr::DynAspect { .. }
        | TypeExpr::RowArg(_) => CanonicalType::Opaque,
        // RFC-0121 §3: `{ x: f64, ..R }` as an impl's target type (the structural
        // form row-conditional impls are written against). A bound's type argument
        // cannot be one -- the grammar only admits it as a `fun_decl` parameter's
        // type or an `extend` target.
        TypeExpr::OpenRecord(fields, _tail) => CanonicalType::OpenRecord(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), go(ty)))
                .collect(),
        ),
        // RFC-0121 installment 2: same restriction as `OpenRecord` above --
        // reusable open-record type positions are canonicalized structurally.
        TypeExpr::OpenRecordProjection { .. } => {
            unreachable!(
                "OpenRecordProjection cannot appear as an impl target type or bound argument"
            )
        }
    }
}

/// Whether `required` is an instance of `pattern`, whose `TypeParam`s stand for any type, the same one
/// at each occurrence. A parameter in `required` is only itself.
fn canonical_instance(
    pattern: &CanonicalType,
    required: &CanonicalType,
    bound: &mut HashMap<usize, CanonicalType>,
) -> bool {
    use CanonicalType as C;
    let mut all = |patterns: &[CanonicalType], required: &[CanonicalType]| {
        patterns.len() == required.len()
            && patterns
                .iter()
                .zip(required)
                .all(|(pattern, required)| canonical_instance(pattern, required, bound))
    };
    match (pattern, required) {
        (C::TypeParam(index), _) => {
            bound.entry(*index).or_insert_with(|| required.clone()) == required
        }
        (C::Resolved(a, xs), C::Resolved(b, ys)) => a == b && all(xs, ys),
        (C::Unresolved(a, xs), C::Unresolved(b, ys)) => a == b && all(xs, ys),
        (C::Record(xs), C::Record(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|((a, x), (b, y))| a == b && canonical_instance(x, y, bound))
        }
        (C::OpenRecord(open), C::Record(fields) | C::OpenRecord(fields)) => {
            open.iter().all(|(label, x)| {
                fields
                    .iter()
                    .any(|(other, y)| label == other && canonical_instance(x, y, bound))
            })
        }
        (C::Array(x), C::Array(y))
        | (C::Reference(x), C::Reference(y))
        | (C::MutReference(x), C::MutReference(y)) => canonical_instance(x, y, bound),
        (C::SizedArray(x, m), C::SizedArray(y, n)) => m == n && canonical_instance(x, y, bound),
        (C::Fun(xs, x, once, var), C::Fun(ys, y, other_once, other_var)) => {
            once == other_once
                && var == other_var
                && all(xs, ys)
                && match (x, y) {
                    (Some(x), Some(y)) => canonical_instance(x, y, bound),
                    (None, None) => true,
                    _ => false,
                }
        }
        _ => false,
    }
}

/// RFC-0228 section 1.1: whether one instantiation of both impls' parameters gives them the same
/// aspect arguments and the same target. Each impl's parameters stand for one type each across its
/// arguments and target, so `extend<T> W<T>: Conv<T>` and `extend W<i64>: Conv<String>` do not unify.
fn identities_unify(names: &ResolvedNames, a: &CollectedImpl<'_>, b: &CollectedImpl<'_>) -> bool {
    const B_PARAMS: usize = 1 << 20;
    let identity = |imp: &CollectedImpl<'_>, offset: usize| {
        let scope: HashMap<&str, CanonicalType> = imp
            .generics
            .iter()
            .enumerate()
            .map(|(i, g)| (g.name.as_str(), CanonicalType::TypeParam(offset + i)))
            .collect();
        let mut all: Vec<CanonicalType> = imp
            .arguments
            .iter()
            .map(|arg| canonicalize_in(names, imp.module, &scope, arg))
            .collect();
        all.push(canonicalize_in(names, imp.module, &scope, &imp.target));
        all
    };
    let (xs, ys) = (identity(a, 0), identity(b, B_PARAMS));
    let mut bound = HashMap::new();
    xs.len() == ys.len()
        && xs
            .iter()
            .zip(&ys)
            .all(|(x, y)| canonical_unify(x, y, &mut bound))
}

/// Unify two canonical types whose `TypeParam`s are variables (one binding per index). Shapes this
/// check does not model (open records, `impl` types) are taken to unify, as `canonical_types_compatible`
/// takes them.
fn canonical_unify(
    x: &CanonicalType,
    y: &CanonicalType,
    bound: &mut HashMap<usize, CanonicalType>,
) -> bool {
    use CanonicalType as C;
    let resolve = |t: &CanonicalType, bound: &HashMap<usize, CanonicalType>| {
        let mut t = t.clone();
        while let C::TypeParam(i) = t {
            match bound.get(&i) {
                Some(next) => t = next.clone(),
                None => break,
            }
        }
        t
    };
    let (x, y) = (resolve(x, bound), resolve(y, bound));
    let all =
        |xs: &[CanonicalType], ys: &[CanonicalType], bound: &mut HashMap<usize, CanonicalType>| {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| canonical_unify(x, y, bound))
        };
    match (&x, &y) {
        (C::TypeParam(i), C::TypeParam(j)) if i == j => true,
        (C::TypeParam(i), other) | (other, C::TypeParam(i)) => {
            bound.insert(*i, other.clone());
            true
        }
        (C::Resolved(a, xs), C::Resolved(b, ys)) => a == b && all(xs, ys, bound),
        (C::Unresolved(a, xs), C::Unresolved(b, ys)) => a == b && all(xs, ys, bound),
        (C::Record(xs), C::Record(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|((a, x), (b, y))| a == b && canonical_unify(x, y, bound))
        }
        (C::Array(x), C::Array(y))
        | (C::Reference(x), C::Reference(y))
        | (C::MutReference(x), C::MutReference(y)) => canonical_unify(x, y, bound),
        (C::SizedArray(x, m), C::SizedArray(y, n)) => m == n && canonical_unify(x, y, bound),
        (C::Fun(xs, x, once, var), C::Fun(ys, y, other_once, other_var)) => {
            once == other_once
                && var == other_var
                && all(xs, ys, bound)
                && match (x, y) {
                    (Some(x), Some(y)) => canonical_unify(x, y, bound),
                    (None, None) => true,
                    _ => false,
                }
        }
        (C::OpenRecord(_) | C::Opaque, _) | (_, C::OpenRecord(_) | C::Opaque) => true,
        _ => false,
    }
}

/// Canonicalize an impl's target type for overlap detection: top-level unresolved
/// names (impl-scoped type parameters like `T` in `impl<T> ... for Pair<T, T>`)
/// are mapped to `CanonicalType::TypeParam(i)` by position, so `Pair<T, T>` and
/// `Pair<U, U>` canonicalize identically. The same substitution applies to
/// structural targets (`T[]`, tuples, `fun` types) at their own top-level
/// positions -- RFC-0061 §2 requires structural targets to follow the ordinary
/// overlap rules "without special cases," so `T[]` and `U[]` must canonicalize
/// identically just like `Pair<T, T>` and `Pair<U, U>` do. Non-top-level
/// positions and resolved names use the ordinary `canonicalize` path.
fn canonicalize_impl_target(
    names: &ResolvedNames,
    current_module: &[String],
    ib: &ImplBlock,
) -> CanonicalType {
    // Collect the set of impl-scoped type param names (from ib.generics)
    // so we can identify them in the target type's top-level arguments.
    let impl_param_names: std::collections::HashSet<&str> =
        ib.generics.iter().map(|g| g.name.as_str()).collect();

    let map_arg = |i: usize, arg: &TypeExpr| -> CanonicalType {
        if let TypeExpr::Named(n, inner_args, _) = arg
            && inner_args.is_empty()
            && impl_param_names.contains(n.as_str())
        {
            return CanonicalType::TypeParam(i);
        }
        canonicalize(names, current_module, arg)
    };

    match &ib.target_type {
        // A bare-parameter blanket (`extend<T> T: Aspect`): the target is the impl's own parameter, which any
        // type instantiates, so it overlaps every explicit impl of the aspect its bounds admit (metel-core#1992).
        TypeExpr::Named(target_name, args, _)
            if args.is_empty() && impl_param_names.contains(target_name.as_str()) =>
        {
            CanonicalType::TypeParam(0)
        }
        TypeExpr::Named(target_name, args, _) if !args.is_empty() => {
            // Top-level args: map each to TypeParam(i) if it's an impl param,
            // else canonicalize normally.
            let cargs: Vec<CanonicalType> = args
                .iter()
                .enumerate()
                .map(|(i, arg)| map_arg(i, arg))
                .collect();
            match resolve_id(names, current_module, target_name) {
                Some(id) => CanonicalType::Resolved(id, cargs),
                None => CanonicalType::Unresolved(target_name.clone(), cargs),
            }
        }
        TypeExpr::Array(inner) => CanonicalType::Array(Box::new(map_arg(0, inner))),
        TypeExpr::SizedArray(inner, n) => {
            CanonicalType::SizedArray(Box::new(map_arg(0, inner)), *n)
        }
        TypeExpr::Record(fields) => CanonicalType::Record(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), canonicalize(names, current_module, ty)))
                .collect(),
        ),
        TypeExpr::Fun {
            params,
            return_type: ret,
            call_multiplicity,
            call_mutation,
            ..
        } => CanonicalType::Fun(
            params
                .iter()
                .enumerate()
                .map(|(i, arg)| map_arg(i, arg))
                .collect(),
            ret.as_deref().map(|r| Box::new(map_arg(params.len(), r))),
            *call_multiplicity,
            *call_mutation,
        ),
        _ => canonicalize(names, current_module, &ib.target_type),
    }
}

/// If `arg` is a bare `Named` type referring to one of the impl's own generic
/// parameters, return its name. Used to identify which top-level positions of
/// a structural or nominal target are impl-scoped type variables.
fn name_at<'a>(
    arg: &'a TypeExpr,
    impl_param_names: &std::collections::HashSet<&str>,
) -> Option<&'a str> {
    if let TypeExpr::Named(n, _, _) = arg
        && impl_param_names.contains(n.as_str())
    {
        return Some(n.as_str());
    }
    // RFC-0121 item 5: a row splice of an impl generic (`Session<..R>`) names that
    // generic at this target position too, so its row bounds attach here.
    if let TypeExpr::RowArg(tail) = arg
        && let Some(n) = tail.var.as_deref()
        && impl_param_names.contains(n)
    {
        return Some(n);
    }
    None
}

/// Collect the scoped type-param bounds for an impl block, indexed by the
/// target type's top-level argument position. Returns `(pos_bounds, neg_bounds)`
/// where `pos_bounds[i]` is the list of positive aspect names required of the
/// type at position `i`, and `neg_bounds[i]` is the list of negative aspect
/// names. Both are empty vectors for unconditional impls, or for any impl-scoped
/// param that isn't a bare `Named` type in top-level position.
///
/// Structural targets (`T[]`, tuples, `fun` types) get the same positional
/// treatment as `Named` targets: an array's element type is position 0, a
/// tuple's elements are positions `0..n`, and a function type's parameters are
/// positions `0..n` with the return type at position `n`. This is required by
/// RFC-0061 §2's "no special cases" claim -- without it, `extend<T: Bound>
/// T[]: Aspect` and `extend<T: !Bound> T[]: Aspect` would never be recognized
/// as syntactically disjoint (RFC-0036 §3.1) and would incorrectly conflict.
fn scoped_type_param_bounds(ib: &ImplBlock) -> (Vec<Vec<GenericBound>>, Vec<Vec<GenericBound>>) {
    // Build the set of impl param names.
    let impl_param_names: std::collections::HashSet<&str> =
        ib.generics.iter().map(|g| g.name.as_str()).collect();

    // Build a name → target-position map depending on the target's shape. A
    // type param at `ib.generics` position 0 may appear at a different target
    // position (e.g. `impl<T, U> ... for Pair<U, T>`).
    let (arg_count, name_to_target_pos): (usize, HashMap<&str, usize>) = match &ib.target_type {
        // A bare-parameter target (`extend<T: B> T: A`): the parameter is the whole target, position 0.
        TypeExpr::Named(name, args, _)
            if args.is_empty() && impl_param_names.contains(name.as_str()) =>
        {
            (1, HashMap::from([(name.as_str(), 0)]))
        }
        TypeExpr::Named(_, args, _) => {
            let map = args
                .iter()
                .enumerate()
                .filter_map(|(i, arg)| name_at(arg, &impl_param_names).map(|n| (n, i)))
                .collect();
            (args.len(), map)
        }
        TypeExpr::Array(inner) | TypeExpr::SizedArray(inner, _) => {
            let map = name_at(inner, &impl_param_names)
                .map(|n| (n, 0))
                .into_iter()
                .collect();
            (1, map)
        }
        // `extend<R: { .. }> { ..R }: Aspect`: the whole receiver row is position 0,
        // so the tail variable's row bound attaches there.
        TypeExpr::OpenRecord(_, tail) => {
            let map = tail
                .var
                .as_deref()
                .filter(|n| impl_param_names.contains(n))
                .map(|n| (n, 0))
                .into_iter()
                .collect();
            (1, map)
        }
        // A closed record target is one row at position 0: its own exact row bound.
        TypeExpr::Record(_) => (1, HashMap::new()),
        TypeExpr::Fun {
            params,
            return_type: ret,
            ..
        } => {
            let mut map: HashMap<&str, usize> = params
                .iter()
                .enumerate()
                .filter_map(|(i, arg)| name_at(arg, &impl_param_names).map(|n| (n, i)))
                .collect();
            if let Some(n) = ret.as_deref().and_then(|r| name_at(r, &impl_param_names)) {
                map.insert(n, params.len());
            }
            (params.len() + usize::from(ret.is_some()), map)
        }
        _ => return (vec![], vec![]),
    };

    let mut pos_bounds: Vec<Vec<GenericBound>> = vec![vec![]; arg_count];
    let mut neg_bounds: Vec<Vec<GenericBound>> = vec![vec![]; arg_count];
    if let TypeExpr::Record(fields) = &ib.target_type {
        pos_bounds[0].push(GenericBound::Row(RowConstraint {
            fields: fields
                .iter()
                .map(|(label, ty)| RowConstraintField {
                    label: label.clone(),
                    ty: Some(ty.clone()),
                })
                .collect(),
            open: false,
            anonymous: false,
        }));
    }

    // From inline bounds: `impl<T: Copy> ...` → pos_bounds for T's target position
    for gp in &ib.generics {
        if let Some(&pos) = name_to_target_pos.get(gp.name.as_str()) {
            for bound in &gp.bounds {
                if bound.polarity == crate::data::ast::Polarity::Positive {
                    if let Some(aspect) = GenericBound::from_ast(bound) {
                        pos_bounds[pos].push(aspect);
                    }
                } else if let Some(aspect) = GenericBound::from_ast(bound) {
                    neg_bounds[pos].push(aspect);
                }
            }
        }
    }

    // From where clause: `where T: Copy` → same merge
    if let Some(wc) = &ib.where_clause {
        merge_where_clause_bounds(
            wc,
            &name_to_target_pos,
            &impl_param_names,
            &mut pos_bounds,
            &mut neg_bounds,
        );
    }

    (pos_bounds, neg_bounds)
}

/// Merge where-clause constraints into the pos/neg bound vectors.
fn merge_where_clause_bounds(
    wc: &WhereClause,
    name_to_pos: &HashMap<&str, usize>,
    impl_param_names: &std::collections::HashSet<&str>,
    pos_bounds: &mut [Vec<GenericBound>],
    neg_bounds: &mut [Vec<GenericBound>],
) {
    for constraint in &wc.constraints {
        if !impl_param_names.contains(constraint.name.as_str()) {
            continue;
        }
        if let Some(&pos) = name_to_pos.get(constraint.name.as_str()) {
            for bound in &constraint.bounds {
                if bound.polarity == crate::data::ast::Polarity::Positive {
                    if let Some(aspect) = GenericBound::from_ast(bound) {
                        pos_bounds[pos].push(aspect);
                    }
                } else if let Some(aspect) = GenericBound::from_ast(bound) {
                    neg_bounds[pos].push(aspect);
                }
            }
        }
    }
}

/// Two sets of conditional impl bounds are provably disjoint iff, at some
/// position `i`, one impl's positive bound set contains an aspect name present
/// in the other's negative bound set at the same position. This is §3.1's
/// disjointness criterion: `impl<T: Copy> ...` and `impl<T: !Copy> ...` have
/// `Copy` in pos[0] of the first and `Copy` in neg[0] of the second.
// arch-implements: ["arch.coherence.requirement-2"]
fn provably_disjoint(
    (a_pos, a_neg): &(Vec<Vec<GenericBound>>, Vec<Vec<GenericBound>>),
    (b_pos, b_neg): &(Vec<Vec<GenericBound>>, Vec<Vec<GenericBound>>),
) -> bool {
    let len = a_pos.len().max(b_pos.len());
    for i in 0..len {
        let a_p = a_pos.get(i).map_or(&[] as &[GenericBound], |v| v);
        let a_n = a_neg.get(i).map_or(&[] as &[GenericBound], |v| v);
        let b_p = b_pos.get(i).map_or(&[] as &[GenericBound], |v| v);
        let b_n = b_neg.get(i).map_or(&[] as &[GenericBound], |v| v);
        // a's positive intersects b's negative → disjoint
        if a_p.iter().filter_map(GenericBound::aspect_name).any(|a| {
            b_n.iter()
                .filter_map(GenericBound::aspect_name)
                .any(|b| a == b)
        }) {
            return true;
        }
        // b's positive intersects a's negative → disjoint
        if b_p.iter().filter_map(GenericBound::aspect_name).any(|b| {
            a_n.iter()
                .filter_map(GenericBound::aspect_name)
                .any(|a| b == a)
        }) {
            return true;
        }
        // RFC-0121 §3 (`spec.types.generics.row-conditional-impls.legality-3`): two
        // row conditions on this parameter are disjoint when some label both mention
        // is required present by one and absent by the other, or required present
        // by both with provably different types. Rows are open, so nothing else
        // can correlate them: any other pair overlaps.
        if rows_provably_disjoint(a_p, a_n, b_p, b_n) {
            return true;
        }
    }
    false
}

fn row_bounds(bounds: &[GenericBound]) -> impl Iterator<Item = &RowConstraint> {
    bounds.iter().filter_map(|bound| match bound {
        GenericBound::Row(row) => Some(row),
        GenericBound::Aspect(_) | GenericBound::AllFields { .. } => None,
    })
}

/// A written field type that is certainly a distinct primitive from `other`: the
/// only case where "statically non-unifiable" is knowable without resolving
/// generics. Anything else is treated as possibly unifiable, so the pair overlaps.
fn distinct_primitive_types(a: &TypeExpr, b: &TypeExpr) -> bool {
    const PRIMITIVES: &[&str] = &[
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "boolean", "String",
        "Char",
    ];
    match (a, b) {
        (TypeExpr::Named(x, xa, _), TypeExpr::Named(y, ya, _)) => {
            xa.is_empty()
                && ya.is_empty()
                && x != y
                && PRIMITIVES.contains(&x.as_str())
                && PRIMITIVES.contains(&y.as_str())
        }
        _ => false,
    }
}

fn rows_provably_disjoint(
    a_pos: &[GenericBound],
    a_neg: &[GenericBound],
    b_pos: &[GenericBound],
    b_neg: &[GenericBound],
) -> bool {
    // present-in-one vs forbidden-in-the-other, in both directions. An untyped
    // forbidden label (`!{ l }`) rules the label out whatever its type; a typed one
    // (`!{ l: T }`) only a field of that type, so it contradicts a required type
    // only when the two are the same primitive.
    let contradicts = |present: &[GenericBound], forbidden: &[GenericBound]| {
        row_bounds(present).any(|req| {
            req.fields.iter().any(|want| {
                row_bounds(forbidden).any(|forbid| {
                    forbid.fields.iter().any(|no| {
                        no.label == want.label
                            && match (&no.ty, &want.ty) {
                                (None, _) => true,
                                (Some(_), None) => false,
                                (Some(n), Some(w)) => {
                                    !distinct_primitive_types(n, w)
                                        && matches!((n, w), (TypeExpr::Named(x, _, _), TypeExpr::Named(y, _, _)) if x == y)
                                }
                            }
                    })
                })
            })
        })
    };
    if contradicts(a_pos, b_neg) || contradicts(b_pos, a_neg) {
        return true;
    }
    // a closed row names every label it has: it cannot satisfy the other side's
    // requirement of a label it lacks
    let lacks_required = |closed: &[GenericBound], required: &[GenericBound]| {
        row_bounds(closed).filter(|row| !row.open).any(|row| {
            row_bounds(required).any(|req| {
                req.fields
                    .iter()
                    .any(|want| !row.fields.iter().any(|have| have.label == want.label))
            })
        })
    };
    if lacks_required(a_pos, b_pos) || lacks_required(b_pos, a_pos) {
        return true;
    }
    // required present by both, with provably different types
    row_bounds(a_pos).any(|a| {
        a.fields.iter().any(|fa| {
            row_bounds(b_pos).any(|b| {
                b.fields.iter().any(|fb| {
                    fa.label == fb.label
                        && matches!((&fa.ty, &fb.ty), (Some(x), Some(y)) if distinct_primitive_types(x, y))
                })
            })
        })
    })
}

/// The declaring `SymbolId` of a type expression's own outermost constructor,
/// if it names one at all. Structural types (tuples, arrays, pointers,
/// function types) have no owning module, so they can never satisfy the
/// orphan rule's "local" half on their own — only `Named` types can.
///
/// `impl_generics` is the enclosing impl's own generic parameter list
/// (RFC-0097): when `ty` is a bare `Named(name, [])` matching one of those
/// parameters — `impl<T: Bound> Aspect for T` — the target is the impl's own
/// type parameter, not a declared struct or enum, and target-locality is
/// vacuously unsatisfiable for it (§2). That must be checked explicitly and
/// first, rather than left to `resolve_id` incidentally failing to find a
/// symbol named `T`: a generic parameter name is never registered in
/// `names.symbols` today, so the two cases happen to produce the same `None`
/// either way, but only this branch encodes that as a deliberate, specified
/// rule rather than a coincidence of how name resolution happens to fail.
fn outermost_id(
    names: &ResolvedNames,
    current_module: &[String],
    impl_generics: &[String],
    ty: &TypeExpr,
) -> Option<SymbolId> {
    match ty {
        TypeExpr::Named(name, args, _) if args.is_empty() && impl_generics.contains(name) => None,
        TypeExpr::Named(name, _, _) => resolve_id(names, current_module, name),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TargetLocality {
    BlockLocal,
    ModuleLocal,
    External,
}

struct CollectedImpl<'a> {
    module: &'a [String],
    aspect_name: &'a str,
    aspect_id: Option<SymbolId>,
    target_locality: TargetLocality,
    /// The aspect's own type arguments (e.g. `i64` in `impl From<i64> for f64`)
    /// plus the target type, canonicalized. `From<i64> for f64` and
    /// `From<u8> for f64` both target `f64` but are different impls of the
    /// aspect — overlap is about the *whole* instantiation, not the target
    /// type alone.
    canonical_key: (Vec<CanonicalType>, CanonicalType),
    /// Scoped type-param bounds for §3.1/§3.2 overlap checks.
    scoped_bounds: (Vec<Vec<GenericBound>>, Vec<Vec<GenericBound>>),
    /// RFC-0081/RFC-0060 §5: whether this is `impl !Aspect` or `impl Aspect`.
    polarity: Polarity,
    span: &'a Span,
    /// Method names this impl provides -- for the cross-aspect ambiguous-
    /// method check below (issue #272).
    method_names: Vec<&'a str>,
    /// The block's parameters, aspect arguments and target as written.
    generics: &'a [GenericParam],
    arguments: &'a [TypeExpr],
    target: TypeExpr,
    /// The target type's head name, for diagnostics — `Foo` for both
    /// `Foo` and `Foo<T>`. Empty for a structural target, which has no head
    /// to name.
    target_head: String,
    /// Whether this impl has its own generics or a structural target. The
    /// elaborator's `build_aspect_method_map` (post-construction) already
    /// catches two *concrete, nominal* impls of different aspects providing
    /// the same method name -- but it walks `TypedImplBlock.methods`, which is
    /// empty for a generic impl (bodies are deferred to call-time
    /// reconstruction), and its target-name extraction skips structural
    /// targets entirely. This flag scopes the check below to exactly the
    /// cases the elaborator's check cannot see, so the two checks stay
    /// additive instead of double-reporting (with possibly differently
    /// worded messages) the same concrete-nominal collision.
    is_structural_or_generic: bool,
    /// Written by a declaration clause rather than an `extend` (RFC-0207).
    from_clause: bool,
}

/// Whether two canonicalized targets could describe an overlapping concrete
/// instantiation — issue #244's shape-crossing overlap fix. Unlike plain
/// equality (the pre-#244 behavior, still correct for two identically-shaped
/// impls), `TypeParam` is treated as a wildcard that matches anything at that
/// position, so a blanket impl's target (`Resolved(Foo, [TypeParam(0)])`) is
/// compatible with a concrete impl's (`Resolved(Foo, [Resolved(i64, [])])`) —
/// the gap that let a blanket and a concrete impl of the same aspect silently
/// coexist without ever being compared.
fn canonical_types_compatible(a: &CanonicalType, b: &CanonicalType) -> bool {
    match (a, b) {
        (CanonicalType::TypeParam(_), _)
        | (_, CanonicalType::TypeParam(_))
        | (CanonicalType::Opaque, CanonicalType::Opaque)
        // two row-tailed record targets are both open: whether their row bounds rule
        // the pair out is `provably_disjoint`'s question
        | (CanonicalType::OpenRecord(_), CanonicalType::OpenRecord(_)) => true,
        (CanonicalType::Resolved(id_a, args_a), CanonicalType::Resolved(id_b, args_b)) => {
            id_a == id_b
                && args_a.len() == args_b.len()
                && args_a
                    .iter()
                    .zip(args_b)
                    .all(|(x, y)| canonical_types_compatible(x, y))
        }
        (CanonicalType::Unresolved(n_a, args_a), CanonicalType::Unresolved(n_b, args_b)) => {
            n_a == n_b
                && args_a.len() == args_b.len()
                && args_a
                    .iter()
                    .zip(args_b)
                    .all(|(x, y)| canonical_types_compatible(x, y))
        }
        // Record targets (RFC-0121 §3). Two closed rows are compatible only when they
        // name the same labels; a row-tailed target is open, so it is compatible with
        // any other record target whose labels carry its own named ones. Whether the
        // row bounds then rule the pair out is `provably_disjoint`'s question.
        (CanonicalType::Record(xs), CanonicalType::Record(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|((nx, tx), (ny, ty))| nx == ny && canonical_types_compatible(tx, ty))
        }
        (CanonicalType::OpenRecord(open), CanonicalType::Record(closed))
        | (CanonicalType::Record(closed), CanonicalType::OpenRecord(open)) => {
            open.iter().all(|(label, ty)| {
                closed
                    .iter()
                    .any(|(l, t)| l == label && canonical_types_compatible(ty, t))
            })
        }
        (CanonicalType::Array(x), CanonicalType::Array(y)) => canonical_types_compatible(x, y),
        (CanonicalType::SizedArray(x, n1), CanonicalType::SizedArray(y, n2)) => {
            n1 == n2 && canonical_types_compatible(x, y)
        }
        (CanonicalType::Reference(x), CanonicalType::Reference(y))
        | (CanonicalType::MutReference(x), CanonicalType::MutReference(y)) => {
            canonical_types_compatible(x, y)
        }
        (CanonicalType::Fun(ps1, r1, c1, m1), CanonicalType::Fun(ps2, r2, c2, m2)) => {
            ps1.len() == ps2.len()
                && c1 == c2
                && m1 == m2
                && ps1
                    .iter()
                    .zip(ps2)
                    .all(|(x, y)| canonical_types_compatible(x, y))
                && match (r1, r2) {
                    (Some(a), Some(b)) => canonical_types_compatible(a, b),
                    (None, None) => true,
                    _ => false,
                }
        }
        _ => false,
    }
}

/// Whether a canonicalized target contains a `TypeParam` anywhere — i.e.
/// whether the impl it came from is a blanket/conditional impl rather than a
/// fully concrete one. Used to distinguish RFC-0060 §5's two polarity-mismatch
/// cases: a negative impl vs. a *blanket* positive impl for an overlapping
/// instantiation is permitted (the negative impl wins), but a negative impl
/// vs. a *concrete* positive impl for the exact same type is still a `T0015`
/// coherence error (RFC-0081 §2.2/issue #264) — polarity alone doesn't decide
/// it, blanket-ness does.
fn contains_type_param(ct: &CanonicalType) -> bool {
    match ct {
        // The row tail of an open record target is the impl's own variable, so such a
        // target is a blanket too.
        CanonicalType::TypeParam(_) | CanonicalType::OpenRecord(_) => true,
        CanonicalType::Resolved(_, args) | CanonicalType::Unresolved(_, args) => {
            args.iter().any(contains_type_param)
        }
        CanonicalType::Record(fields) => fields.iter().any(|(_, ty)| contains_type_param(ty)),
        CanonicalType::Array(inner)
        | CanonicalType::SizedArray(inner, _)
        | CanonicalType::Reference(inner)
        | CanonicalType::MutReference(inner) => contains_type_param(inner),
        CanonicalType::Fun(params, ret, _, _) => {
            params.iter().any(contains_type_param)
                || ret.as_deref().is_some_and(contains_type_param)
        }
        CanonicalType::Opaque => false,
    }
}

fn is_local(
    declaring: &HashMap<SymbolId, Vec<String>>,
    id: Option<SymbolId>,
    module: &[String],
) -> bool {
    id.and_then(|id| declaring.get(&id))
        .is_some_and(|m| m.as_slice() == module)
}

/// Whether `concrete` (a fully-resolved `CanonicalType`, no `TypeParam`)
/// satisfies every required positive aspect and none of the required negative
/// aspects, per the OTHER impls collected in this same coherence pass. A
/// simple presence lookup (unconditional impls only) — this pass runs before
/// type-checking, so the typechecker's own `type_satisfies_aspect` (which
/// recurses into conditional impls) isn't available yet. Sufficient for this
/// issue's actual scope: a blanket impl with no bounds (the common case)
/// always overlaps a compatible concrete impl regardless of this check; this
/// only matters when the blanket carries real bound requirements.
fn concrete_satisfies_bounds(
    impls: &[CollectedImpl],
    concrete: &CanonicalType,
    pos_required: &[GenericBound],
    neg_required: &[GenericBound],
) -> bool {
    let has_direct_impl = |aspect: &str| {
        impls.iter().any(|imp| {
            imp.polarity == Polarity::Positive
                && imp.aspect_name == aspect
                && &imp.canonical_key.1 == concrete
        })
    };
    pos_required
        .iter()
        .filter_map(GenericBound::aspect_name)
        .all(has_direct_impl)
        && !neg_required
            .iter()
            .filter_map(GenericBound::aspect_name)
            .any(has_direct_impl)
}

/// Whether two shape-compatible impls of the same aspect actually overlap —
/// i.e. some concrete instantiation could satisfy both — given their
/// per-position bound requirements. Blanket-vs-blanket reduces to the
/// existing `provably_disjoint` bound-list comparison; blanket-vs-concrete
/// additionally requires the concrete side's argument to actually satisfy the
/// blanket's bound requirements at each differing position.
fn impls_actually_overlap(impls: &[CollectedImpl], a: &CollectedImpl, b: &CollectedImpl) -> bool {
    if provably_disjoint(&a.scoped_bounds, &b.scoped_bounds) {
        return false;
    }
    // A bare-parameter blanket against an explicit impl: the explicit target must satisfy the blanket's bounds
    // for the pair to overlap (`extend<T: Copy> T: A` does not cover a type that is not `Copy`).
    for (blanket, explicit) in [(a, b), (b, a)] {
        if matches!(blanket.canonical_key.1, CanonicalType::TypeParam(_))
            && !matches!(explicit.canonical_key.1, CanonicalType::TypeParam(_))
        {
            let pos = blanket
                .scoped_bounds
                .0
                .first()
                .map_or(&[] as &[GenericBound], |v| v);
            let neg = blanket
                .scoped_bounds
                .1
                .first()
                .map_or(&[] as &[GenericBound], |v| v);
            if !concrete_satisfies_bounds(impls, &explicit.canonical_key.1, pos, neg) {
                return false;
            }
        }
    }
    let (CanonicalType::Resolved(_, a_args) | CanonicalType::Unresolved(_, a_args)) =
        &a.canonical_key.1
    else {
        return true; // no per-position args to cross-check further
    };
    let (CanonicalType::Resolved(_, b_args) | CanonicalType::Unresolved(_, b_args)) =
        &b.canonical_key.1
    else {
        return true;
    };
    for i in 0..a_args.len().min(b_args.len()) {
        let a_pos = &a_args[i];
        let b_pos = &b_args[i];
        if matches!(a_pos, CanonicalType::TypeParam(_))
            && !matches!(b_pos, CanonicalType::TypeParam(_))
        {
            let pos = a
                .scoped_bounds
                .0
                .get(i)
                .map_or(&[] as &[GenericBound], |v| v);
            let neg = a
                .scoped_bounds
                .1
                .get(i)
                .map_or(&[] as &[GenericBound], |v| v);
            if !concrete_satisfies_bounds(impls, b_pos, pos, neg) {
                return false;
            }
        }
        if matches!(b_pos, CanonicalType::TypeParam(_))
            && !matches!(a_pos, CanonicalType::TypeParam(_))
        {
            let pos = b
                .scoped_bounds
                .0
                .get(i)
                .map_or(&[] as &[GenericBound], |v| v);
            let neg = b
                .scoped_bounds
                .1
                .get(i)
                .map_or(&[] as &[GenericBound], |v| v);
            if !concrete_satisfies_bounds(impls, a_pos, pos, neg) {
                return false;
            }
        }
    }
    true
}

/// An inherent (aspect-less) impl, for the duplicate-method check: the same shape
/// `CollectedImpl` gives an aspect impl, so `impls_actually_overlap` can decide whether
/// two blocks can both apply to one receiver, plus each method's name and span.
struct InherentImpl<'a> {
    shape: CollectedImpl<'a>,
    methods: Vec<(&'a str, &'a Span)>,
}

/// T0034 (metel-core#1322, #1229): a method name defined twice where both definitions can apply
/// to one receiver -- twice in one `extend` block (inherent or aspect impl) or `aspect`
/// declaration, or in two inherent blocks of one type whose coverage overlaps. Before this check the later definition silently replaced the
/// earlier one at dispatch.
///
/// Two blocks whose coverage is provably disjoint (`extend W<i64>` / `extend W<String>`,
/// or row bounds that contradict on a shared label) may reuse a name; that is the same
/// overlap test T0015 applies to aspect impls, run over inherent impls. `aspect_impls`
/// is passed through only so a blanket impl's bounds can be evaluated against them.
fn check_inherent_method_duplicates(
    graph: &NormalizedModuleGraph,
    aspect_impls: &[CollectedImpl],
) -> Result<(), MetelError> {
    let names = &graph.names;
    let mut inherent: Vec<InherentImpl> = Vec::new();
    for module in graph.modules() {
        for decl in &module.program.decls {
            if let Decl::Aspect(ad) = decl {
                let mut seen: HashMap<&str, &Span> = HashMap::new();
                for method in &ad.methods {
                    if let Some(first) = seen.insert(method.name.as_str(), &method.span) {
                        return Err(duplicate_method_error(
                            &method.name,
                            &method.span,
                            first,
                            "in this `aspect` declaration",
                        ));
                    }
                }
                continue;
            }
            let Decl::Impl(ib) = decl else { continue };
            // A name twice in one block is a duplicate whatever the block implements; only the
            // cross-block check below is limited to inherent blocks (two aspect impls that
            // can both apply to one type are T0015's).
            let mut seen: HashMap<&str, &Span> = HashMap::new();
            for method in &ib.methods {
                if let Some(first) = seen.insert(method.name.as_str(), &method.span) {
                    return Err(duplicate_method_error(
                        &method.name,
                        &method.span,
                        first,
                        "in this `extend` block",
                    ));
                }
            }
            if ib.aspect_name.is_some() || ib.polarity != Polarity::Positive {
                continue;
            }
            let canonical_target = canonicalize_impl_target(names, &module.module_path, ib);
            inherent.push(InherentImpl {
                shape: CollectedImpl {
                    module: &module.module_path,
                    aspect_name: "",
                    aspect_id: None,
                    target_locality: TargetLocality::ModuleLocal,
                    canonical_key: (vec![], canonical_target),
                    scoped_bounds: scoped_type_param_bounds(ib),
                    polarity: ib.polarity,
                    span: &ib.span,
                    method_names: vec![],
                    generics: &ib.generics,
                    arguments: &[],
                    target: ib.target_type.clone(),
                    target_head: String::new(),
                    is_structural_or_generic: false,
                    from_clause: false,
                },
                methods: ib
                    .methods
                    .iter()
                    .map(|m| (m.name.as_str(), &m.span))
                    .collect(),
            });
        }
    }
    for i in 0..inherent.len() {
        for j in (i + 1)..inherent.len() {
            let (a, b) = (&inherent[i], &inherent[j]);
            let shared = b.methods.iter().find_map(|(name, span_b)| {
                a.methods
                    .iter()
                    .find(|(other, _)| other == name)
                    .map(|(_, span_a)| (*name, *span_b, *span_a))
            });
            let Some((name, span_b, span_a)) = shared else {
                continue;
            };
            if !canonical_types_compatible(&a.shape.canonical_key.1, &b.shape.canonical_key.1)
                || !impls_actually_overlap(aspect_impls, &a.shape, &b.shape)
            {
                continue;
            }
            return Err(duplicate_method_error(
                name,
                span_b,
                span_a,
                "in another `extend` block that can apply to the same type",
            ));
        }
    }
    Ok(())
}

fn duplicate_method_error(name: &str, span: &Span, first: &Span, where_: &str) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0034,
        format!(
            "duplicate definition of method `{name}`: already defined {where_}, at {}:{}:{}",
            first.filename, first.line, first.col
        ),
        span,
    )
}

/// The impls written in the blocks of `body` (a function or method body, at any depth), collected as the module's
/// own: coherence applies to every `extend`, not only the top-level ones (metel-core#1993). A type declared in a block
/// is named by an identity string no other declaration shares, so two blocks that each declare an `L` are two types
/// and only impls of the same local type, or a module-level impl that covers it, can conflict. The target of an impl
/// is the type of that name declared in the innermost block that encloses the impl and declares one, so an impl in
/// a nested block finds a type of an enclosing block, and an inner `L` shadows an outer one (metel-core#1997).
fn collect_block_local_impls<'a>(
    blocks: &[&'a Block],
    module_path: &'a [String],
    names: &ResolvedNames,
    declaring: &HashMap<SymbolId, Vec<String>>,
    impls: &mut Vec<CollectedImpl<'a>>,
) {
    let declared = |block: &'a Block, name: &str| -> Option<&'a Span> {
        block.stmts.iter().find_map(|statement| match statement {
            Decl::Struct(declaration) if declaration.name == name => Some(&declaration.span),
            Decl::Enum(declaration) if declaration.name == name => Some(&declaration.span),
            _ => None,
        })
    };
    let encloses = |outer: &Span, inner: &Span| {
        outer.filename == inner.filename && outer.start <= inner.start && inner.end <= outer.end
    };
    for block in blocks {
        for statement in &block.stmts {
            let Decl::Impl(ib) = statement else { continue };
            let mut local_types: HashMap<String, String> = HashMap::new();
            if let TypeExpr::Named(name, _, _) = &ib.target_type
                && let Some((_, span)) = blocks
                    .iter()
                    .filter(|candidate| encloses(&candidate.span, &ib.span))
                    .filter_map(|candidate| {
                        declared(candidate, name).map(|span| (candidate.span.start, span))
                    })
                    .max_by_key(|(start, _)| *start)
            {
                local_types.insert(
                    name.clone(),
                    format!("{name}#{}:{}", span.filename, span.start),
                );
            }
            impls.extend(collect_impl(
                ib,
                module_path,
                names,
                declaring,
                &local_types,
            ));
        }
    }
}

/// One impl as coherence sees it, or `None` for an inherent impl. `local_types` maps the name of a type declared in
/// the impl's own block to its identity string.
fn collect_impl<'a>(
    ib: &'a ImplBlock,
    module_path: &'a [String],
    names: &ResolvedNames,
    declaring: &HashMap<SymbolId, Vec<String>>,
    local_types: &HashMap<String, String>,
) -> Option<CollectedImpl<'a>> {
    let aspect_name = ib.aspect_name.as_deref()?; // an inherent impl has nothing to check
    let aspect_id = resolve_id(names, module_path, aspect_name);
    let local_target = match &ib.target_type {
        TypeExpr::Named(name, _, _) => local_types.get(name),
        _ => None,
    };
    let mut renamed;
    let shape: &ImplBlock = match (&ib.target_type, local_target) {
        (TypeExpr::Named(_, args, span), Some(identity)) => {
            renamed = ib.clone();
            renamed.target_type = TypeExpr::Named(identity.clone(), args.clone(), span.clone());
            &renamed
        }
        _ => ib,
    };
    let impl_generic_names: Vec<String> = ib.generics.iter().map(|g| g.name.clone()).collect();
    // A type declared in the module (a block-local one included) is local to it.
    let target_locality = if local_target.is_some() {
        TargetLocality::BlockLocal
    } else if is_local(
        declaring,
        outermost_id(names, module_path, &impl_generic_names, &ib.target_type),
        module_path,
    ) {
        TargetLocality::ModuleLocal
    } else {
        TargetLocality::External
    };
    let canonical_args = ib
        .aspect_type_args
        .iter()
        .map(|a| canonicalize(names, module_path, a))
        .collect();
    // Use canonicalize_impl_target so TypeParam(i) is produced for
    // impl-scoped type variables, required for 3.1/3.2 overlap detection.
    let canonical_target = canonicalize_impl_target(names, module_path, shape);
    let scoped_bounds = scoped_type_param_bounds(ib);
    let is_structural_or_generic = !ib.generics.is_empty()
        || matches!(
            ib.target_type,
            TypeExpr::Array(_) | TypeExpr::SizedArray(_, _) | TypeExpr::Fun { .. }
        );
    let target_head = match &ib.target_type {
        TypeExpr::Named(name, _, _) => name.rsplit("::").next().unwrap_or(name).to_string(),
        _ => String::new(),
    };
    Some(CollectedImpl {
        module: module_path,
        aspect_name,
        aspect_id,
        target_locality,
        canonical_key: (canonical_args, canonical_target),
        scoped_bounds,
        polarity: ib.polarity,
        span: &ib.span,
        method_names: ib.methods.iter().map(|m| m.name.as_str()).collect(),
        generics: &ib.generics,
        arguments: &ib.aspect_type_args,
        target: shape.target_type.clone(),
        target_head,
        is_structural_or_generic,
        from_clause: ib.from_clause,
    })
}

/// Check the orphan rule (T0014) and overlap detection (T0015) for every
/// concrete `impl Aspect for Type` block in the program. See RFC-0060 / the
/// "Aspect Implementation Coherence" section of `declarations.md`.
///
/// # Errors
/// Returns an error if any `impl` violates the orphan rule (T0014) or overlaps
/// with another `impl` of the same aspect/type instantiation (T0015).
#[allow(clippy::too_many_lines)]
// arch-implements: ["arch.coherence.requirement-1"]
pub fn check(graph: &NormalizedModuleGraph) -> Result<(), MetelError> {
    construction::check(graph)?;
    let names = &graph.names;
    let declaring = declaring_modules(names);

    let mut impls: Vec<CollectedImpl> = Vec::new();
    let mut local_blocks = Vec::new();
    let no_local_types = HashMap::new();
    for module in graph.modules() {
        let module_path = module.module_path.as_slice();
        for decl in &module.program.decls {
            if let Decl::Impl(ib) = decl {
                impls.extend(collect_impl(
                    ib,
                    module_path,
                    names,
                    &declaring,
                    &no_local_types,
                ));
            }
            let mut blocks = Vec::new();
            crate::data::decl_walk::for_each_block_in_declaration(decl, &mut |block| {
                blocks.push(block);
            });
            collect_block_local_impls(&blocks, module_path, names, &declaring, &mut impls);
            local_blocks.extend(blocks.into_iter().map(|block| (module_path, block)));
        }
    }

    // Orphan rule (T0014). Skipped when the aspect name itself doesn't
    // resolve — an undefined aspect is a more fundamental error the
    // typechecker will report on its own (T0003), and layering a coherence
    // error on top of it would only obscure the real problem.
    for imp in &impls {
        if imp.aspect_name == "Deinit" && matches!(imp.canonical_key.1, CanonicalType::Record(_)) {
            return Err(MetelError::type_error(
                TypeErrorCode::T0001,
                "anonymous records cannot implement `Deinit`; teardown logic requires a nominal type",
                imp.span,
            ));
        }
        let Some(aspect_id) = imp.aspect_id else {
            continue;
        };
        let aspect_local = is_local(&declaring, Some(aspect_id), imp.module);
        if !aspect_local && imp.target_locality == TargetLocality::External {
            return Err(MetelError::type_error(
                TypeErrorCode::T0014,
                format!(
                    "orphan implementation: neither `{}` nor the target type is local to this module",
                    imp.aspect_name
                ),
                imp.span,
            ));
        }
    }

    // Super-aspects (RFC-0213): the declared lists, then the impls against them.
    clauses::check(graph, &local_blocks)?;
    properties::check(graph, &impls)?;
    supers::SuperTable::build(graph)?.check_impls(&graph.names, &impls)?;

    // Overlap detection (T0015): two impls of the same resolved aspect
    // conflict when some concrete instantiation could satisfy both. Checked
    // via a pairwise scan across ALL impls of a given aspect (issue #244),
    // not exact-key grouping — the pre-#244 grouping only ever compared
    // identically-shaped targets, so a blanket impl (`Resolved(Foo,
    // [TypeParam(0)])`) and a concrete impl (`Resolved(Foo, [Resolved(i64,
    // [])])`) were never even placed in the same group, silently missing a
    // real conflict. `canonical_types_compatible` treats `TypeParam` as a
    // wildcard so shape-crossing pairs are now compared too.
    let mut by_aspect: HashMap<SymbolId, Vec<&CollectedImpl>> = HashMap::new();
    for imp in &impls {
        let Some(aspect_id) = imp.aspect_id else {
            continue;
        };
        by_aspect.entry(aspect_id).or_default().push(imp);
    }

    for group in by_aspect.values() {
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                let a = group[i];
                let b = group[j];
                // Different aspect type-args (e.g. `From<i64>` vs `From<u8>`) overlap only
                // when one instantiation gives both impls the same arguments and target
                // (RFC-0228 section 1.1: `extend<T> L: Conv<T>` covers `L: Conv<i64>`).
                if a.canonical_key.0 != b.canonical_key.0 && !identities_unify(names, a, b) {
                    continue;
                }
                if !canonical_types_compatible(&a.canonical_key.1, &b.canonical_key.1) {
                    continue;
                }
                // RFC-0060 §5: an explicit negative impl and a *blanket*
                // positive impl for an overlapping instantiation is permitted
                // — the negative impl wins, a priority question rather than a
                // coherence conflict. But a negative impl and a *concrete*
                // positive impl for the exact same type is still a T0015
                // conflict (RFC-0081 §2.2/issue #264) — polarity mismatch only
                // excuses the pair when the positive side is a blanket.
                if a.polarity != b.polarity {
                    let positive = if a.polarity == Polarity::Positive {
                        a
                    } else {
                        b
                    };
                    if contains_type_param(&positive.canonical_key.1) {
                        continue;
                    }
                }
                if !impls_actually_overlap(&impls, a, b) {
                    continue;
                }
                return Err(MetelError::type_error(
                    TypeErrorCode::T0015,
                    format!(
                        "conflicting implementation: `{}` is already implemented for this type at {}:{}:{}",
                        a.aspect_name, a.span.filename, a.span.line, a.span.col
                    ),
                    b.span,
                ));
            }
        }
    }

    check_inherent_method_duplicates(graph, &impls)?;

    // RFC-0071 §4 (no type is both `Copy` and `Deinit`) is the exclusion `aspect Copy: !Drop` declares in
    // `std::core`; `supers::SuperTable::check_impls` enforces it, with the same overlap test
    // (`impls_actually_overlap`) as the other conflicts (RFC-0213 section 3, metel-core#1804).

    // Ambiguous method across two DIFFERENT aspects (T0013), generalizing
    // `elaborator::build_aspect_method_map` to conditional/generic impls and
    // structural targets (issue #272): if aspect A and aspect B both provide a
    // method of the same name, and some concrete instantiation could satisfy
    // both impls at once (the same "could this pair ever actually collide"
    // question T0015 asks of same-aspect overlaps, via `impls_actually_overlap`
    // /`provably_disjoint`), that's a genuine dispatch ambiguity -- reject it
    // up front rather than let dispatch silently pick whichever candidate's
    // bounds happen to be tried first. Skipped entirely for a pair that's both
    // concrete-nominal, since `build_aspect_method_map` already covers that
    // combination (see `is_structural_or_generic`'s doc).
    for i in 0..impls.len() {
        for j in (i + 1)..impls.len() {
            let a = &impls[i];
            let b = &impls[j];
            if a.aspect_id.is_none() || b.aspect_id.is_none() || a.aspect_id == b.aspect_id {
                continue;
            }
            if !a.is_structural_or_generic && !b.is_structural_or_generic {
                continue;
            }
            let Some(&shared_method) = a.method_names.iter().find(|m| b.method_names.contains(m))
            else {
                continue;
            };
            if !canonical_types_compatible(&a.canonical_key.1, &b.canonical_key.1) {
                continue;
            }
            if !impls_actually_overlap(&impls, a, b) {
                continue;
            }
            return Err(MetelError::type_error(
                TypeErrorCode::T0013,
                format!(
                    "ambiguous aspect method `{shared_method}`: both `{}` and `{}` provide this \
                     method for overlapping target types; use distinct method names or disjoint bounds",
                    a.aspect_name, b.aspect_name,
                ),
                b.span,
            ));
        }
    }

    Ok(())
}
