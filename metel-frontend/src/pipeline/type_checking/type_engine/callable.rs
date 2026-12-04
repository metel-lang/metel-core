//! The callable aspects the written function types implement (RFC-0161 section 3).

use super::{GenericBound, InferType, SymbolId, TypeDefinitionRegistry, type_to_infer};
use crate::data::types::{CallMultiplicity, CallMutation, Type};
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
