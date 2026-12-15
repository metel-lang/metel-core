//! Impl selection and interface construction for aspect objects.

use super::callable::function_instance;
use super::{
    AspectAssumptions, AspectEntry, AspectMethod, AspectTypeArguments, GenericBound, InferType,
    Span, Substitution, SymbolId, Type, TypeDefinitionRegistry, TypeVar, TypeVarGenerator,
    contains_type_var, dyn_heads_match, nested_fun_axes_match_at, type_to_infer, unify,
};
use crate::identity::symbols::is_callable_aspect;

/// How deep a chain of conditional impls is followed before it is left undecided.
const CONDITION_DEPTH: usize = 16;

/// What the declared impls of an aspect say about one instance of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::pipeline::type_checking) enum InstanceSupply {
    Supplied,
    /// The type has impls of the aspect, and none of them gives this instance.
    Refused,
    /// No declared impl settles it.
    Untracked,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HeaderMatch {
    Applies,
    OtherType,
    Refuses,
    Undecided,
}

#[derive(Debug, Clone)]
pub(super) struct ErasedImpl {
    target: InferType,
    arguments: Vec<InferType>,
    variables: Vec<TypeVar>,
    positive: Vec<Vec<GenericBound>>,
    negative: Vec<Vec<GenericBound>>,
    /// The aspect arguments the header's positive bounds name (`where F: Op<A>`), which `positive`
    /// does not carry.
    conditions: AspectTypeArguments,
    module: Vec<String>,
    pub(super) span: Span,
}

/// Impl matching uses exact types. Ordinary unification permits conversions such as owning arrays to
/// array views.
fn matches_exactly(substitution: &Substitution, pattern: &InferType, actual: &InferType) -> bool {
    let resolved = substitution.apply(pattern);
    resolved == *actual && nested_fun_axes_match_at(&resolved, actual, 1)
}

/// A function type has one instance of each callable aspect it implements, and no impl to find it in.
fn function_supply(
    source: &InferType,
    aspect: SymbolId,
    arguments: &[InferType],
) -> InstanceSupply {
    let supplied = function_instance(source, aspect).is_some_and(|instance| {
        instance.len() == arguments.len()
            && instance.iter().zip(arguments).all(|(given, wanted)| {
                given == wanted && nested_fun_axes_match_at(given, wanted, 1)
            })
    });
    if supplied {
        InstanceSupply::Supplied
    } else {
        InstanceSupply::Refused
    }
}

impl ErasedImpl {
    /// The substitution under which the impl's target is `source`.
    fn target_match(&self, source: &InferType) -> Option<Substitution> {
        let substitution = unify(&self.target, source).ok()?;
        matches_exactly(&substitution, &self.target, source).then_some(substitution)
    }

    fn names_condition_arguments(&self) -> bool {
        self.conditions
            .values()
            .flatten()
            .any(|expected| !expected.is_empty())
    }
}

impl TypeDefinitionRegistry {
    pub(in crate::pipeline::type_checking) fn register_erased_impl(
        &mut self,
        module: &[String],
        implementation: &crate::data::ast::ImplBlock,
    ) {
        use super::super::registry::{
            collect_negative_type_param_bounds, collect_type_param_bounds,
            type_expr_to_infer_for_registry,
        };
        use crate::data::ast::Polarity;

        let Some(aspect_id) = implementation
            .aspect_name
            .as_ref()
            .and_then(|name| self.resolve_type_id(module, name))
        else {
            return;
        };
        let negated_identity = implementation.polarity == Polarity::Negative
            && !implementation.aspect_type_args.is_empty();
        if implementation.polarity != Polarity::Positive && !negated_identity {
            return;
        }
        let mut generator = TypeVarGenerator::new();
        let variables: Vec<_> = implementation
            .generics
            .iter()
            .map(|_| generator.fresh())
            .collect();
        let scope = implementation
            .generics
            .iter()
            .zip(&variables)
            .map(|(param, var)| (param.name.clone(), *var))
            .collect();
        let lower = |ty| type_expr_to_infer_for_registry(ty, &scope, self, module);
        let target = lower(&implementation.target_type);
        let arguments = implementation.aspect_type_args.iter().map(lower).collect();
        let positive = collect_type_param_bounds(
            &implementation.generics,
            implementation.where_clause.as_ref(),
        );
        let negative = collect_negative_type_param_bounds(
            &implementation.generics,
            implementation.where_clause.as_ref(),
        );
        let conditions = crate::pipeline::type_checking::inference::collect_aspect_type_arguments(
            implementation.generics.iter(),
            implementation.where_clause.iter(),
            &scope,
        );
        let table = if negated_identity {
            &mut self.erased_negatives
        } else {
            &mut self.erased_impls
        };
        let candidates = table.entry(aspect_id).or_default();
        if !candidates
            .iter()
            .any(|entry| entry.span == implementation.span)
        {
            candidates.push(ErasedImpl {
                target,
                arguments,
                variables,
                positive,
                negative,
                conditions,
                module: module.to_vec(),
                span: implementation.span.clone(),
            });
        }
    }

    /// Resolve the exact erased impl against the complete instantiated header.
    pub(in crate::pipeline::type_checking) fn erased_impl_site(
        &self,
        source: &InferType,
        aspect_id: SymbolId,
        arguments: &[InferType],
    ) -> Option<&Span> {
        self.erased_impls
            .get(&aspect_id)?
            .iter()
            .find(|candidate| {
                self.match_impl_header(candidate, source, arguments, 0) == HeaderMatch::Applies
            })
            .map(|candidate| &candidate.span)
    }

    /// Whether the declared impls of an aspect give `source` the instance at `arguments`, the arguments
    /// their own conditions name included (metel-core#2309).
    pub(in crate::pipeline::type_checking) fn aspect_instance_supply(
        &self,
        source: &InferType,
        aspect_id: SymbolId,
        arguments: &[InferType],
    ) -> InstanceSupply {
        self.instance_supply(source, aspect_id, arguments, 0)
    }

    /// Whether every conditional impl that could give `source` the aspect is ruled out, at least one of
    /// them by the aspect arguments its `where` clause names (metel-core#2320). A condition on a type or
    /// at arguments the header does not fix is left to the instantiation that fixes them.
    pub(super) fn condition_arguments_refuse(
        &self,
        current_module: &[String],
        source: &InferType,
        aspect: &str,
    ) -> bool {
        let Some(candidates) = self
            .resolve_type_id(current_module, aspect)
            .and_then(|id| self.erased_impls.get(&id))
        else {
            return false;
        };
        if !candidates.iter().any(ErasedImpl::names_condition_arguments) {
            return false;
        }
        let mut refused = false;
        for candidate in candidates {
            let Some(substitution) = candidate.target_match(source) else {
                continue;
            };
            if self.condition_refused(candidate, &substitution, 0) {
                refused = true;
            } else if self.determined_bounds_hold(candidate, &substitution) {
                return false;
            }
        }
        refused
    }

    /// Whether a condition of `candidate` names aspect arguments the type it bounds does not implement.
    fn condition_refused(
        &self,
        candidate: &ErasedImpl,
        substitution: &Substitution,
        depth: usize,
    ) -> bool {
        candidate
            .conditions
            .iter()
            .flat_map(|(bound, lists)| lists.iter().map(move |expected| (bound, expected)))
            .filter(|(_, expected)| !expected.is_empty())
            .any(|((var, aspect), expected)| {
                let Some(aspect_id) = self.resolve_type_id(&candidate.module, aspect) else {
                    return false;
                };
                let bounded = substitution.apply(&InferType::Var(*var));
                let expected: Vec<_> = expected.iter().map(|ty| substitution.apply(ty)).collect();
                depth < CONDITION_DEPTH
                    && !contains_type_var(&bounded)
                    && !expected.iter().any(contains_type_var)
                    && self.instance_supply(&bounded, aspect_id, &expected, depth + 1)
                        == InstanceSupply::Refused
            })
    }

    /// Whether the bounds on the parameters the target fixes hold.
    fn determined_bounds_hold(&self, candidate: &ErasedImpl, substitution: &Substitution) -> bool {
        candidate.variables.iter().enumerate().all(|(index, var)| {
            let bounded = substitution.apply(&InferType::Var(*var));
            contains_type_var(&bounded)
                || self.check_conditional_entry(
                    &candidate.module,
                    std::slice::from_ref(&bounded),
                    candidate.positive.get(index..=index).unwrap_or_default(),
                    candidate.negative.get(index..=index).unwrap_or_default(),
                    &AspectAssumptions::new(),
                )
        })
    }

    fn instance_supply(
        &self,
        source: &InferType,
        aspect_id: SymbolId,
        arguments: &[InferType],
        depth: usize,
    ) -> InstanceSupply {
        if matches!(source, InferType::Fun(..)) && is_callable_aspect(aspect_id) {
            return function_supply(source, aspect_id, arguments);
        }
        if self.identity_negated(source, aspect_id, arguments, depth) {
            return InstanceSupply::Refused;
        }
        let mut found = InstanceSupply::Untracked;
        let mut undecided = false;
        for candidate in self.erased_impls.get(&aspect_id).into_iter().flatten() {
            match self.match_impl_header(candidate, source, arguments, depth) {
                HeaderMatch::Applies => return InstanceSupply::Supplied,
                HeaderMatch::OtherType => {}
                HeaderMatch::Refuses => found = InstanceSupply::Refused,
                HeaderMatch::Undecided => undecided = true,
            }
        }
        if undecided {
            InstanceSupply::Untracked
        } else {
            found
        }
    }

    /// Whether a negative impl removes the identity `source: aspect<arguments>` (RFC-0228 section 1.3).
    fn identity_negated(
        &self,
        source: &InferType,
        aspect_id: SymbolId,
        arguments: &[InferType],
        depth: usize,
    ) -> bool {
        self.erased_negatives
            .get(&aspect_id)
            .into_iter()
            .flatten()
            .any(|negative| {
                self.match_impl_header(negative, source, arguments, depth) == HeaderMatch::Applies
            })
    }

    fn match_impl_header(
        &self,
        candidate: &ErasedImpl,
        source: &InferType,
        arguments: &[InferType],
        depth: usize,
    ) -> HeaderMatch {
        let Some(mut substitution) = candidate.target_match(source) else {
            return HeaderMatch::OtherType;
        };
        if matches!(candidate.target, InferType::Var(_))
            && self.blanket_misses_function(&candidate.module, source, &candidate.positive)
        {
            return HeaderMatch::OtherType;
        }
        if arguments.len() != candidate.arguments.len() {
            return HeaderMatch::Refuses;
        }
        for (pattern, actual) in candidate.arguments.iter().zip(arguments) {
            let Ok(step) = unify(&substitution.apply(pattern), actual) else {
                return HeaderMatch::Refuses;
            };
            substitution = substitution.compose(&step);
        }
        if !candidate
            .arguments
            .iter()
            .zip(arguments)
            .all(|(pattern, actual)| matches_exactly(&substitution, pattern, actual))
        {
            return HeaderMatch::Refuses;
        }
        let resolved: Vec<_> = candidate
            .variables
            .iter()
            .map(|var| substitution.apply(&InferType::Var(*var)))
            .collect();
        // A parameter only the bounds mention is not determined by the header.
        if resolved.iter().any(contains_type_var) {
            return HeaderMatch::Undecided;
        }
        if !self.check_conditional_entry(
            &candidate.module,
            &resolved,
            &candidate.positive,
            &candidate.negative,
            &AspectAssumptions::new(),
        ) {
            return HeaderMatch::Refuses;
        }
        if self.condition_refused(candidate, &substitution, depth) {
            return HeaderMatch::Refuses;
        }
        HeaderMatch::Applies
    }

    pub(in crate::pipeline::type_checking) fn erased_method_evidence(
        &self,
        module: &[String],
        actual: &Type,
        aspect: &str,
        aspect_id: SymbolId,
        type_args: &[Type],
    ) -> Option<Vec<crate::data::typed_ast::ErasedMethod>> {
        let interface = self.erased_aspect_interface(module, aspect, Some(aspect_id));
        if interface.is_empty() {
            return None;
        }
        let source = type_to_infer(actual);
        let arguments: Vec<_> = type_args.iter().map(type_to_infer).collect();
        let mut methods = Vec::new();
        for (name, id, entry) in interface {
            let id = id?;
            let super_arguments;
            let arguments = if id == aspect_id {
                arguments.as_slice()
            } else {
                super_arguments = self.erased_super_arguments(
                    module,
                    aspect,
                    Some(aspect_id),
                    &arguments,
                    Some(id),
                )?;
                super_arguments.as_slice()
            };
            let site = self.erased_impl_site(&source, id, arguments);
            if site.is_none()
                && (!arguments.is_empty()
                    || self
                        .aspects
                        .get(&name)
                        .is_some_and(|entries| entries.len() > 1)
                    || !self.type_satisfies_aspect(&entry.declaring_module, actual, &name))
            {
                return None;
            }
            methods.extend(
                entry
                    .method_defs
                    .iter()
                    .filter(|method| method.generics.is_empty())
                    .map(|method| crate::data::typed_ast::ErasedMethod {
                        aspect_id: id,
                        name: method.name.clone(),
                        impl_site: site.cloned(),
                    }),
            );
        }
        Some(methods)
    }

    pub(crate) fn erased_aspect_interface(
        &self,
        module: &[String],
        name: &str,
        identity: Option<SymbolId>,
    ) -> Vec<(String, Option<SymbolId>, &AspectEntry)> {
        let mut interface: Vec<(String, Option<SymbolId>, &AspectEntry)> = Vec::new();
        let mut pending = Vec::new();
        if let Some((name, id, entry)) = self.erased_aspect_entry(module, name, identity) {
            pending.push((name, id, entry));
        }
        while let Some((name, id, entry)) = pending.pop() {
            if interface
                .iter()
                .any(|(n, i, _)| dyn_heads_match(n, *i, &name, id))
            {
                continue;
            }
            interface.push((name, id, entry));
            for parent in entry.supers.iter().rev() {
                if let Some(parent) =
                    self.erased_aspect_entry(&entry.declaring_module, parent, None)
                {
                    pending.push(parent);
                }
            }
        }
        interface
    }

    /// How a method called on a `dyn aspect` value takes its receiver, looked up through the
    /// object's erased interface, super-aspects included (RFC-0285: a by-value method consumes the
    /// object, and through a reference it moves out of one).
    #[must_use]
    pub fn dyn_method_receiver_kind(
        &self,
        module: &[String],
        aspect: &str,
        identity: Option<SymbolId>,
        method: &str,
    ) -> Option<crate::data::ast::ReceiverKind> {
        self.erased_aspect_interface(module, aspect, identity)
            .into_iter()
            .find_map(|(_, _, entry)| entry.method_defs.iter().find(|def| def.name == method))
            .and_then(|def| def.params.first()?.receiver.clone())
    }

    fn erased_aspect_entry(
        &self,
        module: &[String],
        name: &str,
        identity: Option<SymbolId>,
    ) -> Option<(String, Option<SymbolId>, &AspectEntry)> {
        let identity = identity.or_else(|| self.resolve_type_id(module, name));
        let canonical = identity
            .and_then(|id| self.declared_type_name_for_id(id))
            .or_else(|| self.canonicalize_type_name(module, name))
            .unwrap_or_else(|| name.to_owned());
        let entry = if let Some(id) = identity {
            self.aspects.get(&canonical)?.iter().find(|entry| {
                self.resolve_type_id(&entry.declaring_module, &canonical) == Some(id)
            })?
        } else {
            self.aspect_entry_in(module, &canonical)?
        };
        Some((canonical, identity, entry))
    }

    pub(crate) fn erased_aspect_supports_bound(
        &self,
        module: &[String],
        principal: &str,
        identity: Option<SymbolId>,
        bound: &str,
    ) -> bool {
        let Some((bound, required, entry)) = self.erased_aspect_entry(module, bound, None) else {
            return false;
        };
        self.erased_aspect_interface(module, principal, identity)
            .iter()
            .any(|(name, id, _)| dyn_heads_match(name, *id, &bound, required))
            && self
                .erased_aspect_interface(&entry.declaring_module, &bound, required)
                .iter()
                .all(|(_, _, entry)| {
                    entry
                        .method_defs
                        .iter()
                        .all(|method| method.generics.is_empty())
                })
    }

    /// The arguments `dyn principal<arguments>` proves the super-aspect `required` at: empty when the
    /// entries name none, `None` when they prove two lists (metel-core#2136). `Self` in an entry makes
    /// the aspect object-unsafe, so it is never read here.
    pub(crate) fn erased_super_arguments(
        &self,
        module: &[String],
        principal: &str,
        identity: Option<SymbolId>,
        arguments: &[InferType],
        required: Option<SymbolId>,
    ) -> Option<Vec<InferType>> {
        let mut found: Vec<Vec<InferType>> = Vec::new();
        for proven in crate::pipeline::type_checking::inference::proven_aspects(
            self,
            module,
            principal,
            arguments.to_vec(),
            &InferType::unit(),
        ) {
            let id = self
                .erased_aspect_entry(&proven.module, &proven.name, None)
                .and_then(|(_, id, _)| id)
                .or(identity.filter(|_| proven.name == principal));
            if id == required && !proven.arguments.is_empty() && !found.contains(&proven.arguments)
            {
                found.push(proven.arguments);
            }
        }
        (found.len() < 2).then(|| found.pop().unwrap_or_default())
    }

    pub(crate) fn erased_aspect_method(
        &self,
        module: &[String],
        name: &str,
        identity: Option<SymbolId>,
        method: &str,
    ) -> Option<(Option<SymbolId>, &AspectEntry, &AspectMethod)> {
        let mut matches = self
            .erased_aspect_interface(module, name, identity)
            .into_iter()
            .filter_map(|(_, id, entry)| {
                Some((
                    id,
                    entry,
                    entry.method_defs.iter().find(|m| m.name == method)?,
                ))
            });
        let first = matches.next()?;
        if first.0 == identity.or_else(|| self.resolve_type_id(module, name))
            || matches.next().is_none()
        {
            Some(first)
        } else {
            None
        }
    }
}

/// What the declared impls determine about `source: Aspect<pattern>` when the pattern still holds the
/// variables of a call (metel-core#2327).
#[derive(Debug, Clone)]
pub(in crate::pipeline::type_checking) enum InstanceSolution {
    /// Exactly one impl gives the instance; the substitution binds the pattern's variables it fixes.
    Solved(Substitution),
    /// The type has impls of the aspect, and none of them gives an instance of this shape.
    Refused,
    /// Nothing decides it here: no impl for the type, several that could apply, or a condition left open.
    Undecided,
}

impl TypeDefinitionRegistry {
    /// Solve `source: aspect<pattern>` through the declared impls, conditional and generic ones included:
    /// match an impl's target and arguments, then solve the aspect arguments its conditions name, so a
    /// `L<F>: CallOnce<A, R>` that requires `F: Call<A, R>` takes `A` and `R` from `F`'s instance. The
    /// pattern's own variables are bound only to types without the query's renamed variables.
    pub(in crate::pipeline::type_checking) fn solve_instance(
        &self,
        source: &InferType,
        aspect_id: SymbolId,
        pattern: &[InferType],
    ) -> InstanceSolution {
        let mut fresh = TypeVarGenerator::in_range(super::type_var_space::INSTANCE);
        match self.solve_instance_at(source, aspect_id, pattern, &mut fresh, 0) {
            InstanceSolution::Solved(found) => {
                let mut fixed = Substitution::new();
                for var in pattern.iter().flat_map(super::free_vars) {
                    let value = found.apply(&InferType::Var(var));
                    if value != InferType::Var(var)
                        && !super::free_vars(&value)
                            .iter()
                            .any(|free| super::type_var_space::INSTANCE.contains(free.0))
                    {
                        fixed.bind(var, value);
                    }
                }
                InstanceSolution::Solved(fixed)
            }
            other => other,
        }
    }

    fn solve_instance_at(
        &self,
        source: &InferType,
        aspect_id: SymbolId,
        pattern: &[InferType],
        fresh: &mut TypeVarGenerator,
        depth: usize,
    ) -> InstanceSolution {
        if depth > CONDITION_DEPTH || contains_type_var(source) {
            return InstanceSolution::Undecided;
        }
        if matches!(source, InferType::Fun(..)) && is_callable_aspect(aspect_id) {
            return match function_instance(source, aspect_id) {
                Some(instance) => solve_against(&instance, pattern, Substitution::new()),
                None => InstanceSolution::Refused,
            };
        }
        if let InferType::Dyn {
            aspect_id: Some(object_aspect),
            type_args,
            ..
        } = source
        {
            return if *object_aspect == aspect_id {
                solve_against(type_args, pattern, Substitution::new())
            } else {
                InstanceSolution::Undecided
            };
        }
        let mut solutions = Vec::new();
        let mut matched = false;
        let mut undecided = false;
        for candidate in self.erased_impls.get(&aspect_id).into_iter().flatten() {
            let mut renaming = Substitution::new();
            for var in &candidate.variables {
                renaming.bind(*var, InferType::Var(fresh.fresh()));
            }
            let target = renaming.apply(&candidate.target);
            let Some(matched_target) = unify(&target, source)
                .ok()
                .filter(|substitution| matches_exactly(substitution, &target, source))
            else {
                continue;
            };
            if matches!(candidate.target, InferType::Var(_))
                && self.blanket_misses_function(&candidate.module, source, &candidate.positive)
            {
                continue;
            }
            matched = true;
            let arguments: Vec<_> = candidate
                .arguments
                .iter()
                .map(|argument| renaming.apply(argument))
                .collect();
            let InstanceSolution::Solved(mut substitution) =
                solve_against(&arguments, pattern, matched_target)
            else {
                continue;
            };
            match self.solve_conditions(candidate, &renaming, &mut substitution, fresh, depth) {
                InstanceSolution::Solved(_) => {
                    let instance: Vec<_> =
                        arguments.iter().map(|ty| substitution.apply(ty)).collect();
                    if !self.identity_negated(source, aspect_id, &instance, depth) {
                        solutions.push(substitution);
                    }
                }
                InstanceSolution::Refused => {}
                InstanceSolution::Undecided => undecided = true,
            }
        }
        if !matched {
            return InstanceSolution::Undecided;
        }
        match (solutions.len(), undecided) {
            (1, false) => InstanceSolution::Solved(solutions.remove(0)),
            (0, false) => InstanceSolution::Refused,
            _ => InstanceSolution::Undecided,
        }
    }

    /// Solve the conditions of a matched impl under `substitution`, extending it with what they fix:
    /// first the aspect arguments its `where` clause names, then its plain bounds once its parameters are
    /// known. The returned substitution is unused; `Solved` means every condition holds.
    fn solve_conditions(
        &self,
        candidate: &ErasedImpl,
        renaming: &Substitution,
        substitution: &mut Substitution,
        fresh: &mut TypeVarGenerator,
        depth: usize,
    ) -> InstanceSolution {
        let mut undecided = false;
        for ((var, aspect), lists) in &candidate.conditions {
            for expected in lists.iter().filter(|expected| !expected.is_empty()) {
                let Some(condition_aspect) = self.resolve_type_id(&candidate.module, aspect) else {
                    undecided = true;
                    continue;
                };
                let bounded = substitution.apply(&renaming.apply(&InferType::Var(*var)));
                let expected: Vec<_> = expected
                    .iter()
                    .map(|ty| substitution.apply(&renaming.apply(ty)))
                    .collect();
                match self.solve_instance_at(
                    &bounded,
                    condition_aspect,
                    &expected,
                    fresh,
                    depth + 1,
                ) {
                    InstanceSolution::Solved(step) => *substitution = substitution.compose(&step),
                    InstanceSolution::Refused => return InstanceSolution::Refused,
                    InstanceSolution::Undecided => undecided = true,
                }
            }
        }
        let resolved: Vec<_> = candidate
            .variables
            .iter()
            .map(|var| substitution.apply(&renaming.apply(&InferType::Var(*var))))
            .collect();
        if !resolved.iter().any(contains_type_var)
            && !self.check_conditional_entry(
                &candidate.module,
                &resolved,
                &candidate.positive,
                &candidate.negative,
                &AspectAssumptions::new(),
            )
        {
            return InstanceSolution::Refused;
        }
        if undecided || resolved.iter().any(contains_type_var) {
            InstanceSolution::Undecided
        } else {
            InstanceSolution::Solved(Substitution::new())
        }
    }
}

/// Unify an instance's arguments with a pattern, exactly (no conversion), on top of `substitution`.
fn solve_against(
    given: &[InferType],
    pattern: &[InferType],
    mut substitution: Substitution,
) -> InstanceSolution {
    if given.len() != pattern.len() {
        return InstanceSolution::Refused;
    }
    for (given, wanted) in given.iter().zip(pattern) {
        let Ok(step) = unify(&substitution.apply(given), &substitution.apply(wanted)) else {
            return InstanceSolution::Refused;
        };
        substitution = substitution.compose(&step);
    }
    let exact = given.iter().zip(pattern).all(|(given, wanted)| {
        let (given, wanted) = (substitution.apply(given), substitution.apply(wanted));
        given == wanted && nested_fun_axes_match_at(&given, &wanted, 1)
    });
    if exact {
        InstanceSolution::Solved(substitution)
    } else {
        InstanceSolution::Refused
    }
}
