//! Super-aspects (RFC-0213, metel-core#1801): the declared relation `aspect A requires B, derived C, !D` and
//! what it demands of impls.
//!
//! - Every entry names an aspect (`T0003` otherwise); a cycle, a self-exclusion and a `derived` mark
//!   on a user aspect are `T0044`. Only std aspects may carry the mark in v0.16.0.
//! - An impl of `A` for a type needs a coherent positive impl of every direct and transitive positive
//!   super-aspect for that type (`T0012`, naming the missing one) and may not sit beside a negative
//!   impl of one (`T0015`).
//! - A negative entry is a grant-time exclusion: granting both `A` and the excluded aspect to one
//!   type is `T0015`, naming both. It is evidence for nothing else (RFC-0213 section 3).

use std::collections::{HashMap, HashSet};

use super::{
    CanonicalType, CollectedImpl, canonical_instance, canonical_types_compatible, canonicalize_in,
    resolve_id,
};
use crate::data::ast::{AspectDecl, Decl, Polarity, Span, SuperAspect, TypeExpr};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::identity::symbols::{Namespace, SymbolId};
use crate::pipeline::name_resolution::name_resolver::ResolvedNames;
use crate::pipeline::path_normalization::NormalizedModuleGraph;

/// One resolved entry of an aspect's super-aspect list.
pub(super) struct Super {
    pub id: SymbolId,
    /// The arguments the entry names, over the declaring aspect's parameters.
    pub args: Vec<TypeExpr>,
    pub negative: bool,
    pub name: String,
}

/// The resolved super-aspect lists of every aspect in the program, keyed by the aspect's identity.
pub(super) struct SuperTable {
    direct: HashMap<SymbolId, Vec<Super>>,
    names: HashMap<SymbolId, String>,
    /// Each aspect's declaring module and parameter names.
    parameters: HashMap<SymbolId, (Vec<String>, Vec<String>)>,
    spans: HashMap<SymbolId, Span>,
    /// `(aspect, super)` pairs whose super the compiler provides with the aspect: the `derived` entry of an
    /// `implicit` aspect (`Copy requires derived Clone`, RFC-0206 section 2, RFC-0234). Its obligation is met without an impl.
    provided: std::collections::HashSet<(SymbolId, SymbolId)>,
}

impl SuperTable {
    /// Resolve and validate every aspect's list (`T0003`, `T0044`).
    pub(super) fn build(graph: &NormalizedModuleGraph) -> Result<Self, MetelError> {
        let names = &graph.names;
        let mut aspects: HashMap<SymbolId, String> = HashMap::new();
        let mut spans: HashMap<SymbolId, Span> = HashMap::new();
        let mut declarations: HashMap<SymbolId, &AspectDecl> = HashMap::new();
        let mut modules: HashMap<SymbolId, Vec<String>> = HashMap::new();
        for module in graph.modules() {
            for decl in &module.program.decls {
                if let Decl::Aspect(ad) = decl
                    && let Some(id) = declared_id(names, &module.module_path, &ad.name)
                {
                    aspects.insert(id, ad.name.clone());
                    spans.insert(id, ad.span.clone());
                    declarations.insert(id, ad);
                    modules.insert(id, module.module_path.clone());
                }
            }
        }
        let mut direct: HashMap<SymbolId, Vec<Super>> = HashMap::new();
        let mut provided = std::collections::HashSet::new();
        for module in graph.modules() {
            for decl in &module.program.decls {
                let Decl::Aspect(ad) = decl else { continue };
                let Some(id) = declared_id(names, &module.module_path, &ad.name) else {
                    continue;
                };
                let in_std = module.module_path.first().is_some_and(|m| m == "std");
                let mut entries = Vec::new();
                for entry in &ad.supers {
                    if entry.derived && !in_std {
                        return Err(error(
                            TypeErrorCode::T0044,
                            format!(
                                "`derived` marks a super-aspect of a std aspect only; `{}` is a user aspect, so `{}` is an obligation its impls write by hand",
                                ad.name, entry.name
                            ),
                            &entry.span,
                        ));
                    }
                    let Some(super_id) = resolve_id(names, &module.module_path, &entry.name) else {
                        return Err(error(
                            TypeErrorCode::T0003,
                            format!(
                                "unknown aspect `{}` in the super-aspect list of `{}`",
                                entry.name, ad.name
                            ),
                            &entry.span,
                        ));
                    };
                    if !aspects.contains_key(&super_id) {
                        return Err(error(
                            TypeErrorCode::T0003,
                            format!(
                                "`{}` is not an aspect, so it cannot be a super-aspect of `{}`",
                                entry.name, ad.name
                            ),
                            &entry.span,
                        ));
                    }
                    if entry.negative && super_id == id {
                        return Err(error(
                            TypeErrorCode::T0044,
                            format!("aspect `{}` cannot exclude itself", ad.name),
                            &entry.span,
                        ));
                    }
                    if entry.derived
                        && !entry.negative
                        && ad
                            .properties
                            .iter()
                            .any(|(p, _)| *p == crate::data::ast::AspectProperty::Implicit)
                    {
                        provided.insert((id, super_id));
                    }
                    if !entry.args.is_empty() {
                        check_entry_arguments(ad, entry, declarations[&super_id])?;
                    }
                    entries.push(Super {
                        id: super_id,
                        args: entry.args.clone(),
                        negative: entry.negative,
                        name: entry.name.clone(),
                    });
                }
                direct.insert(id, entries);
            }
        }
        let table = Self {
            direct,
            names: aspects,
            parameters: declarations
                .iter()
                .map(|(id, ad)| (*id, (modules[id].clone(), ad.generics.clone())))
                .collect(),
            spans,
            provided,
        };
        table.reject_cycles()?;
        Ok(table)
    }

    /// The aspects in source order, so the first error reported does not depend on hash order.
    fn in_source_order(&self) -> Vec<SymbolId> {
        let mut ids: Vec<SymbolId> = self.direct.keys().copied().collect();
        ids.sort_by_key(|id| {
            self.spans
                .get(id)
                .map(|span| (span.filename.clone(), span.line, span.col))
        });
        ids
    }

    fn reject_cycles(&self) -> Result<(), MetelError> {
        for start in self.in_source_order() {
            let mut seen = HashSet::new();
            let mut stack: Vec<SymbolId> = self.positive_supers(start);
            while let Some(next) = stack.pop() {
                if next == start {
                    let Some(span) = self.spans.get(&start) else {
                        continue;
                    };
                    return Err(error(
                        TypeErrorCode::T0044,
                        format!(
                            "aspect `{}` is its own super-aspect, directly or through another",
                            self.name(start)
                        ),
                        span,
                    ));
                }
                if seen.insert(next) {
                    stack.extend(self.positive_supers(next));
                }
            }
        }
        Ok(())
    }

    fn name(&self, id: SymbolId) -> &str {
        self.names.get(&id).map_or("?", String::as_str)
    }

    fn positive_supers(&self, id: SymbolId) -> Vec<SymbolId> {
        self.direct
            .get(&id)
            .map(|entries| {
                entries
                    .iter()
                    .filter(|entry| !entry.negative)
                    .map(|entry| entry.id)
                    .collect()
            })
            .unwrap_or_default()
    }

    /// The supers an impl of `id` must have written: the positive closure minus the supers the compiler
    /// provides with an `implicit` aspect.
    fn obligation_closure(&self, id: SymbolId) -> Vec<SymbolId> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let mut stack: Vec<SymbolId> = self
            .positive_supers(id)
            .into_iter()
            .filter(|sup| !self.provided.contains(&(id, *sup)))
            .collect();
        while let Some(next) = stack.pop() {
            if seen.insert(next) {
                out.push(next);
                stack.extend(
                    self.positive_supers(next)
                        .into_iter()
                        .filter(|sup| !self.provided.contains(&(next, *sup))),
                );
            }
        }
        out
    }

    /// A super-aspect entry that names arguments demands the impl at those arguments (metel-core#2136).
    /// Only direct entries are followed: the impl that meets one is checked against its own.
    fn check_super_arguments(
        &self,
        resolved: &ResolvedNames,
        impls: &[CollectedImpl],
        imp: &CollectedImpl,
        aspect: SymbolId,
    ) -> Result<(), MetelError> {
        let Some((module, parameters)) = self.parameters.get(&aspect) else {
            return Ok(());
        };
        let block: HashMap<&str, CanonicalType> = imp
            .generics
            .iter()
            .enumerate()
            .map(|(index, generic)| (generic.name.as_str(), CanonicalType::TypeParam(index)))
            .collect();
        let lower = |ty: &TypeExpr| canonicalize_in(resolved, imp.module, &block, ty);
        let target = lower(&imp.target);
        let mut scope: HashMap<&str, CanonicalType> = parameters
            .iter()
            .map(String::as_str)
            .zip(imp.arguments.iter().map(lower))
            .collect();
        scope.insert("Self", target.clone());
        for entry in self.direct.get(&aspect).into_iter().flatten() {
            if entry.negative || entry.args.is_empty() {
                continue;
            }
            // A parameter the impl gave no argument stays unmatched, so the demand cannot be met.
            let required: Vec<_> = entry
                .args
                .iter()
                .map(|argument| canonicalize_in(resolved, module, &scope, argument))
                .collect();
            let at_required = |polarity: Polarity| {
                impls.iter().any(|other| {
                    if other.polarity != polarity || other.aspect_id != Some(entry.id) {
                        return false;
                    }
                    let block: HashMap<&str, CanonicalType> = other
                        .generics
                        .iter()
                        .enumerate()
                        .map(|(index, generic)| {
                            (generic.name.as_str(), CanonicalType::TypeParam(index))
                        })
                        .collect();
                    let lower = |ty: &TypeExpr| canonicalize_in(resolved, other.module, &block, ty);
                    let mut bound = HashMap::new();
                    other.arguments.len() == required.len()
                        && canonical_instance(&lower(&other.target), &target, &mut bound)
                        && other
                            .arguments
                            .iter()
                            .zip(&required)
                            .all(|(pattern, wanted)| {
                                canonical_instance(&lower(pattern), wanted, &mut bound)
                            })
                })
            };
            // A negative impl removes only the identity it names (negative-impls legality-7): it conflicts
            // with the entry only at the arguments the entry demands (metel-core#2531).
            if at_required(Polarity::Negative) {
                return Err(error(
                    TypeErrorCode::T0015,
                    format!(
                        "`{}` requires `{}` at the arguments its super-aspect entry names, but this type has a negative impl of `{}` at them",
                        imp.aspect_name, entry.name, entry.name
                    ),
                    imp.span,
                ));
            }
            if !at_required(Polarity::Positive) {
                return Err(error(
                    TypeErrorCode::T0012,
                    format!(
                        "`{}` requires `{}` at the arguments its super-aspect entry names, and this type has no impl of `{}` at them",
                        imp.aspect_name, entry.name, entry.name
                    ),
                    imp.span,
                ));
            }
        }
        Ok(())
    }

    /// Check the impls against the relation: obligations (`T0012`, `T0015`) and exclusions (`T0015`).
    pub(super) fn check_impls(
        &self,
        resolved: &ResolvedNames,
        impls: &[CollectedImpl],
    ) -> Result<(), MetelError> {
        let positive = |id: SymbolId| {
            impls
                .iter()
                .filter(move |imp| imp.polarity == Polarity::Positive && imp.aspect_id == Some(id))
        };
        for imp in impls {
            let (Polarity::Positive, Some(aspect)) = (imp.polarity, imp.aspect_id) else {
                continue;
            };
            for required in self.obligation_closure(aspect) {
                // A negative impl that names arguments is checked against the arguments an entry demands, by
                // `check_super_arguments` (metel-core#2531).
                let has = |polarity: Polarity| {
                    impls.iter().any(|other| {
                        other.polarity == polarity
                            && other.aspect_id == Some(required)
                            && (polarity == Polarity::Positive || other.arguments.is_empty())
                            && canonical_types_compatible(
                                &other.canonical_key.1,
                                &imp.canonical_key.1,
                            )
                    })
                };
                if has(Polarity::Negative) {
                    return Err(error(
                        TypeErrorCode::T0015,
                        format!(
                            "`{}` requires `{}`, but this type has a negative impl of `{}`",
                            imp.aspect_name,
                            self.name(required),
                            self.name(required)
                        ),
                        imp.span,
                    ));
                }
                if !has(Polarity::Positive) {
                    return Err(error(
                        TypeErrorCode::T0012,
                        format!(
                            "`{}` is a super-aspect of `{}` and has no impl for this type; write `extend ...: {}` first",
                            self.name(required),
                            imp.aspect_name,
                            self.name(required)
                        ),
                        imp.span,
                    ));
                }
            }
        }
        for imp in impls {
            if let (Polarity::Positive, Some(aspect)) = (imp.polarity, imp.aspect_id) {
                self.check_super_arguments(resolved, impls, imp, aspect)?;
            }
        }
        for aspect in self.in_source_order() {
            let Some(entries) = self.direct.get(&aspect) else {
                continue;
            };
            for excluded in entries.iter().filter(|entry| entry.negative) {
                for granted in positive(aspect) {
                    for other in positive(excluded.id) {
                        if !canonical_types_compatible(
                            &granted.canonical_key.1,
                            &other.canonical_key.1,
                        ) || !super::impls_actually_overlap(impls, granted, other)
                        {
                            // Disjoint conditional impls (`T: Copy` against `T: !Copy`) are not a grant
                            // of both to one type.
                            continue;
                        }
                        let later = if (granted.span.line, granted.span.col)
                            > (other.span.line, other.span.col)
                        {
                            granted
                        } else {
                            other
                        };
                        return Err(error(
                            TypeErrorCode::T0015,
                            format!(
                                "`{}` and `{}` cannot both be granted to one type: `aspect {}: !{}` excludes the pair",
                                self.name(aspect),
                                excluded.name,
                                self.name(aspect),
                                excluded.name
                            ),
                            later.span,
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}

/// What a super-aspect entry may give each parameter of the aspect it names: the right number of
/// arguments, a record for a row parameter, and a row binder only to a row parameter.
fn check_entry_arguments(
    declaring: &AspectDecl,
    entry: &SuperAspect,
    required: &AspectDecl,
) -> Result<(), MetelError> {
    let refuse = |message: String| Err(error(TypeErrorCode::T0044, message, &entry.span));
    if entry.negative {
        return refuse(format!(
            "an exclusion names an aspect without arguments: write `!{}`",
            entry.name
        ));
    }
    if entry.args.len() != required.generics.len() {
        return refuse(format!(
            "`{}` takes {} aspect argument(s), and the super-aspect entry gives {}",
            entry.name,
            required.generics.len(),
            entry.args.len()
        ));
    }
    for (parameter, argument) in required.generics.iter().zip(&entry.args) {
        let binder = matches!(argument, TypeExpr::Named(name, args, _)
            if args.is_empty() && declaring.row_binders.contains(name));
        if required.row_binders.contains(parameter) {
            let record =
                binder || matches!(argument, TypeExpr::Record(_) | TypeExpr::OpenRecord(..));
            if !record {
                return refuse(format!(
                    "`{}`'s parameter `{parameter}` is a row; its argument must be a record, such as `.{{ .0: i64 }}`, or a row binder",
                    entry.name
                ));
            }
        } else if binder {
            return refuse(format!(
                "a row binder cannot stand for `{}`'s type parameter `{parameter}`",
                entry.name
            ));
        }
    }
    Ok(())
}

fn declared_id(names: &ResolvedNames, module: &[String], name: &str) -> Option<SymbolId> {
    names
        .symbols
        .get(&(module.to_vec(), Namespace::Type, name.to_string()))
        .copied()
}

fn error(code: TypeErrorCode, message: String, span: &Span) -> MetelError {
    MetelError::type_error(code, message, span)
}
