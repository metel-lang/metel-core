//! The callable aspects the written function types implement (RFC-0161 section 3).

use super::{
    AspectAssumptions, GenericBound, InferContext, InferType, Substitution, SymbolId,
    TypeDefinitionRegistry, type_to_infer,
};
use crate::data::error::MetelError;
use crate::data::types::{CallMultiplicity, CallMutation, Type, UseMultiplicity};
use crate::identity::symbols::Builtin;
use crate::identity::symbols::is_callable_aspect;

/// A callable aspect, weakest first: each requires the ones before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CallLevel {
    Once,
    Mut,
    Shared,
}

fn aspect_level(aspect: SymbolId) -> Option<CallLevel> {
    [
        (Builtin::CallOnce, CallLevel::Once),
        (Builtin::CallMut, CallLevel::Mut),
        (Builtin::Call, CallLevel::Shared),
    ]
    .into_iter()
    .find_map(|(builtin, level)| (builtin.id() == aspect).then_some(level))
}

impl CallLevel {
    /// The method of this level's aspect, which a call `e(args)` through it calls.
    fn method(self) -> &'static str {
        match self {
            Self::Once => "call_once",
            Self::Mut => "call_mut",
            Self::Shared => "call",
        }
    }
}

/// The callable aspects, strongest first, with the name each is declared under in `std::core`.
const LEVELS: [(Builtin, CallLevel, &str); 3] = [
    (Builtin::Call, CallLevel::Shared, "Call"),
    (Builtin::CallMut, CallLevel::Mut, "CallMut"),
    (Builtin::CallOnce, CallLevel::Once, "CallOnce"),
];

/// The strongest aspect a function type's qualifiers leave it.
fn strongest_level(multiplicity: CallMultiplicity, mutation: CallMutation) -> CallLevel {
    match (multiplicity, mutation) {
        (CallMultiplicity::Once, _) => CallLevel::Once,
        (CallMultiplicity::Many, CallMutation::Mutating) => CallLevel::Mut,
        (CallMultiplicity::Many, CallMutation::Reading) => CallLevel::Shared,
    }
}

/// The arguments at which a function type implements `aspect`: the row of its parameters under integer
/// labels, and its result. `None` when it does not implement it.
pub(super) fn function_instance(source: &InferType, aspect: SymbolId) -> Option<[InferType; 2]> {
    let InferType::Fun(params, ret, multiplicity, _, mutation) = source else {
        return None;
    };
    if aspect_level(aspect)? > strongest_level(*multiplicity, *mutation) {
        return None;
    }
    let row = params
        .iter()
        .enumerate()
        .map(|(position, param)| (position.to_string(), param.clone()))
        .collect();
    Some([InferType::Record(row), ret.as_ref().clone()])
}

impl TypeDefinitionRegistry {
    /// Whether a blanket impl with these conditions would reach `source` through a callable aspect that
    /// only the compiler implements for it. It does not: nothing dispatches its methods on a function
    /// value yet (metel-core#2331).
    pub(super) fn blanket_misses_function(
        &self,
        module: &[String],
        source: &InferType,
        conditions: &[Vec<GenericBound>],
    ) -> bool {
        matches!(source, InferType::Fun(..))
            && conditions
                .iter()
                .flatten()
                .filter_map(GenericBound::aspect_name)
                .any(|aspect| {
                    self.resolve_type_id(module, aspect)
                        .is_some_and(is_callable_aspect)
                })
    }

    /// The arguments of the instance of `aspect` a function type implements.
    pub(in crate::pipeline::type_checking) fn function_aspect_instance(
        &self,
        current_module: &[String],
        concrete: &Type,
        aspect: &str,
    ) -> Option<Vec<Type>> {
        let id = self.resolve_type_id(current_module, aspect)?;
        let Type::Fun(params, ret, ..) = concrete else {
            return None;
        };
        function_instance(&type_to_infer(concrete), id)?;
        let row = params
            .iter()
            .enumerate()
            .map(|(position, param)| (position.to_string(), param.clone()))
            .collect();
        Some(vec![Type::Record(row), ret.as_ref().clone()])
    }

    pub(super) fn function_type_is_callable(
        &self,
        current_module: &[String],
        source: &InferType,
        aspect: &str,
    ) -> bool {
        self.resolve_type_id(current_module, aspect)
            .is_some_and(|id| function_instance(source, id).is_some())
    }
}

impl TypeDefinitionRegistry {
    /// RFC-0161 (metel-core#2136): the method a call `e(args)` calls on a value of `ty`, a type that is
    /// neither a function type nor undetermined: that of the strongest callable aspect `ty` implements.
    /// `None` when it implements none, or when the names of the aspects in scope are not the builtins.
    #[must_use]
    pub fn callable_method(
        &self,
        current_module: &[String],
        ty: &InferType,
    ) -> Option<&'static str> {
        if matches!(ty, InferType::Fun(..) | InferType::Var(_)) {
            return None;
        }
        LEVELS
            .iter()
            .find(|(builtin, _, name)| {
                self.resolve_type_id(current_module, name) == Some(builtin.id())
                    && self.infer_type_satisfies_aspect(
                        current_module,
                        ty,
                        name,
                        &AspectAssumptions::new(),
                    )
            })
            .map(|(_, level, _)| level.method())
    }
}

impl InferContext {
    /// RFC-0161 (metel-core#2136): the method a call `e(args)` calls on a value of `ty`. For a type
    /// parameter, the strongest callable aspect among its bounds and the aspects they require; for a
    /// concrete type, see [`TypeDefinitionRegistry::callable_method`]. `None` for a function type, which
    /// is called directly.
    #[must_use]
    pub fn callable_method(&self, ty: &InferType) -> Option<&'static str> {
        let module = self.current_module_path().to_vec();
        let InferType::Var(var) = ty else {
            return self.registry().callable_method(&module, ty);
        };
        let registry = self.registry();
        self.bounds_for_type_var(*var)?
            .iter()
            .filter_map(GenericBound::aspect_name)
            .flat_map(|aspect| {
                let mut named = vec![aspect.to_string()];
                named.extend(registry.aspect_super_closure(&module, aspect));
                named
            })
            .filter_map(|aspect| {
                let head = aspect.split('<').next().unwrap_or(&aspect).trim();
                registry.resolve_type_id(&module, head)
            })
            .filter_map(aspect_level)
            .max()
            .map(CallLevel::method)
    }
}

/// RFC-0232 rule 1: the object a written function type is, `dyn A<.{ .0: P₀, … }, R>` for the strongest
/// callable aspect `A` its qualifiers leave it, with the aspect's builtin identity. `copy` is not part of the
/// object: it stays the function type's own use axis. `None` for any other type.
#[must_use]
pub fn function_object(fun: &Type) -> Option<Type> {
    let Type::Fun(params, ret, multiplicity, _, mutation) = fun else {
        return None;
    };
    let level = strongest_level(*multiplicity, *mutation);
    let (builtin, _, name) = LEVELS.iter().find(|(_, of, _)| *of == level)?;
    let row = params
        .iter()
        .enumerate()
        .map(|(position, param)| (position.to_string(), param.clone()))
        .collect();
    Some(Type::Dyn {
        aspect: (*name).to_owned(),
        aspect_id: Some(builtin.id()),
        type_args: vec![Type::Record(row), ret.as_ref().clone()],
        copy: false,
    })
}

/// RFC-0232 rule 1, read the other way: `dyn Call<.{ .0: P₀, … }, R>` written out is the function type
/// `fun(P₀, …): R`, `dyn CallMut` its `var` form and `dyn CallOnce` its `once` form; `+ Copy` is `copy`.
/// `None` when `aspect` is not a callable aspect, or its row is not a closed row of positions `0..n`.
#[must_use]
pub fn object_function_type(
    aspect: SymbolId,
    type_args: &[InferType],
    copy: bool,
) -> Option<InferType> {
    let level = aspect_level(aspect)?;
    let [InferType::Record(row), ret] = type_args else {
        return None;
    };
    let mut params = row
        .iter()
        .map(|(label, ty)| Some((label.parse::<usize>().ok()?, ty.clone())))
        .collect::<Option<Vec<_>>>()?;
    params.sort_by_key(|(position, _)| *position);
    if params
        .iter()
        .enumerate()
        .any(|(expected, (position, _))| expected != *position)
    {
        return None;
    }
    let (multiplicity, mutation) = match level {
        CallLevel::Once => (CallMultiplicity::Once, CallMutation::Reading),
        CallLevel::Mut => (CallMultiplicity::Many, CallMutation::Mutating),
        CallLevel::Shared => (CallMultiplicity::Many, CallMutation::Reading),
    };
    let use_multiplicity = if copy {
        UseMultiplicity::Copy
    } else {
        UseMultiplicity::Move
    };
    Some(InferType::Fun(
        params.into_iter().map(|(_, ty)| ty).collect(),
        Box::new(ret.clone()),
        multiplicity,
        use_multiplicity,
        mutation,
    ))
}

impl TypeDefinitionRegistry {
    /// RFC-0232 rule 5: a value of a type other than a function type is stored in a slot of a written
    /// function type, owned or behind `&`, when the type implements the slot's callable aspect. The slot's
    /// arguments, and `Copy` for a `copy` slot, are checked where the value is coerced. An exclusive borrow
    /// never coerces (rule 10). `None` when `expected` is no such slot or `found` no such value.
    pub(in crate::pipeline::type_checking) fn callable_object_boundary(
        &self,
        module: &[String],
        found: &InferType,
        expected: &InferType,
    ) -> Option<Result<Substitution, MetelError>> {
        let (source, slot) = match (found, expected) {
            (
                InferType::Reference(source) | InferType::MutReference(source),
                InferType::Reference(slot),
            ) => (source.as_ref(), slot.as_ref()),
            (source, slot) => (source, slot),
        };
        let InferType::Fun(_, _, multiplicity, _, mutation) = slot else {
            return None;
        };
        if matches!(
            source,
            InferType::Fun(..)
                | InferType::Var(_)
                | InferType::Never
                | InferType::Dyn { .. }
                | InferType::Reference(_)
                | InferType::MutReference(_)
        ) {
            return None;
        }
        let required = strongest_level(*multiplicity, *mutation);
        let level = LEVELS.iter().find_map(|(builtin, level, name)| {
            (self.resolve_type_id(module, name) == Some(builtin.id())
                && self.infer_type_satisfies_aspect(
                    module,
                    source,
                    name,
                    &AspectAssumptions::new(),
                ))
            .then_some(*level)
        })?;
        (level >= required).then(|| Ok(Substitution::new()))
    }
}

/// RFC-0232 rule 3: a function type met against a callable object (`dyn CallMut<Args, Ret>`), in either
/// order: the pairs to unify (the function's parameters as a row against the object's row, and the results),
/// and how the function's strongest aspect compares with the object's. `None` for any other pair.
pub(super) fn function_against_object(
    a: &InferType,
    b: &InferType,
) -> Option<(std::cmp::Ordering, [(InferType, InferType); 2])> {
    let ((InferType::Fun(params, ret, multiplicity, _, mutation), object)
    | (object, InferType::Fun(params, ret, multiplicity, _, mutation))) = (a, b)
    else {
        return None;
    };
    let InferType::Dyn {
        aspect_id: Some(aspect),
        type_args,
        ..
    } = object
    else {
        return None;
    };
    let level = aspect_level(*aspect)?;
    let [row, result] = type_args.as_slice() else {
        return None;
    };
    let params = params
        .iter()
        .enumerate()
        .map(|(position, param)| (position.to_string(), param.clone()))
        .collect();
    Some((
        strongest_level(*multiplicity, *mutation).cmp(&level),
        [
            (InferType::Record(params), row.clone()),
            (ret.as_ref().clone(), result.clone()),
        ],
    ))
}

/// Whether `ty` is a callable object, `dyn Call`, `dyn CallMut` or `dyn CallOnce` (one over a written row
/// is the written function type instead, so this is one over a row parameter).
pub(super) fn is_callable_object(ty: &InferType) -> bool {
    matches!(ty, InferType::Dyn { aspect_id: Some(aspect), .. } if aspect_level(*aspect).is_some())
}

impl TypeDefinitionRegistry {
    /// RFC-0008: a value of a nominal type erased to an aspect object whose arguments are not all known yet,
    /// such as `dyn CallMut<Args, Ret>` over a row parameter (RFC-0232 rule 3), takes them from the type's
    /// one unconditional impl of that aspect. `None` when the arguments are already known, when the impl
    /// is not unique, or when `found` is no such value, so the ordinary boundary decides.
    pub(in crate::pipeline::type_checking) fn dyn_arguments_from_impl(
        &self,
        module: &[String],
        found: &InferType,
        expected: &InferType,
    ) -> Option<Result<Substitution, MetelError>> {
        let (source, target) = match (found, expected) {
            (
                InferType::Reference(source) | InferType::MutReference(source),
                InferType::Reference(target),
            )
            | (InferType::MutReference(source), InferType::MutReference(target)) => {
                (source.as_ref(), target.as_ref())
            }
            (source, target) => (source, target),
        };
        let InferType::Dyn {
            aspect, type_args, ..
        } = target
        else {
            return None;
        };
        let InferType::Named(name, _, identity) = source else {
            return None;
        };
        if type_args.iter().all(|arg| super::free_vars(arg).is_empty()) {
            return None;
        }
        let lists = self.unconditional_aspect_impl_arguments(
            module,
            &Type::Named(name.clone(), Vec::new(), identity.clone()),
            aspect,
        )?;
        let [arguments] = lists.as_slice() else {
            return None;
        };
        if arguments.len() != type_args.len() {
            return None;
        }
        let mut subst = Substitution::new();
        for (argument, slot) in arguments.iter().zip(type_args) {
            match super::unify(&subst.apply(&type_to_infer(argument)), &subst.apply(slot)) {
                Ok(solved) => subst.compose_in_place(&solved),
                Err(error) => return Some(Err(error)),
            }
        }
        Some(Ok(subst))
    }
}
