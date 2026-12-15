//! Binding of a call's arguments to the callee's parameters (RFC-0223 section 2, metel-core#1858).
//!
//! One function, [`bind_arguments`], is the only place that decides which written argument fills which
//! parameter, so the inference and construction passes cannot disagree. It is pure: it takes the written
//! argument shapes and the callee's declared parameters and returns, for each parameter in declaration
//! order, the index of the written argument that fills it.
//!
//! The rules (`spec.functions.keyword-arguments.legality-1`):
//! - positional arguments bind the leading parameters in order, and every positional argument precedes
//!   the first keyword argument (T0040 otherwise);
//! - a keyword binds the parameter of that name, which must exist and be free (T0039 otherwise);
//! - every parameter is bound exactly once, and a missing or extra argument is an arity error (T0004).

use crate::data::ast::{Expr, Span};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::identity::{MethodOwner, MethodParams};

/// One declared parameter of the callee, in declaration order, excluding the receiver.
#[derive(Debug, Clone, Copy)]
pub(super) struct ParamSlot<'a> {
    pub name: &'a str,
    /// Whether the parameter declares a default a final `..` may apply (RFC-0248).
    pub has_default: bool,
}

/// For each parameter in declaration order, the index into the written argument list that fills it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Binding {
    /// For each parameter, the written argument bound to it, or `None` when a final `..` leaves it to
    /// its default (RFC-0248).
    pub arg_for_param: Vec<Option<usize>>,
}

impl Binding {
    /// Whether the written order already is the declaration order, so no reordering is needed.
    pub(super) fn is_identity(&self) -> bool {
        let written: Vec<usize> = self.arg_for_param.iter().flatten().copied().collect();
        written.iter().enumerate().all(|(i, &a)| i == a)
    }

    /// When the reorder is observable (dynamics-1: arguments evaluate strictly as written), for each
    /// written argument the declaration position it fills; `None` when the call is already in
    /// declaration order or at most one argument is not a literal.
    pub(super) fn written_to_param(&self, args: &[Expr]) -> Option<Vec<usize>> {
        let non_literal = args
            .iter()
            .filter(|arg| !matches!(unwrap_keyword(arg), Expr::Literal(..)))
            .count();
        (!self.is_identity() && non_literal > 1).then(|| {
            let mut order = vec![0; args.len()];
            for (param, written) in self.arg_for_param.iter().enumerate() {
                if let Some(written) = written {
                    order[*written] = param;
                }
            }
            order
        })
    }
}

/// Bind `args` to `params`. `callee` names the function in messages.
///
/// # Errors
/// T0040 for a positional argument after a keyword, T0039 for a keyword that names no free parameter,
/// T0004 when a parameter is left unbound or there are more positional arguments than parameters.
pub(super) fn bind_arguments(
    callee: &str,
    params: &[ParamSlot<'_>],
    args: &[Expr],
    call_span: &Span,
) -> Result<Binding, MetelError> {
    // RFC-0248: a final `..` applies the declared defaults; the grammar admits it only last.
    let (args, use_defaults) = match args {
        [written @ .., Expr::UseDefaults(_)] => (written, true),
        _ => (args, false),
    };
    let mut slot_arg: Vec<Option<usize>> = vec![None; params.len()];
    let mut seen_keyword: Option<&str> = None;
    let mut next_positional = 0usize;
    for (index, arg) in args.iter().enumerate() {
        match arg {
            Expr::NamedArg { name, span, .. } => {
                seen_keyword = Some(name);
                let Some(position) = params.iter().position(|p| p.name == name) else {
                    return Err(unknown_keyword(callee, name, params, span));
                };
                if slot_arg[position].is_some() {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0039,
                        format!(
                            "`{callee}` parameter `{name}` is already bound; a keyword argument \
                             may bind only a parameter no earlier argument bound"
                        ),
                        span,
                    ));
                }
                slot_arg[position] = Some(index);
            }
            positional => {
                if let Some(keyword) = seen_keyword {
                    return Err(MetelError::type_error(
                        TypeErrorCode::T0040,
                        format!(
                            "a positional argument cannot follow the keyword argument `{keyword}`; \
                             write every positional argument before the first keyword argument"
                        ),
                        positional.span(),
                    ));
                }
                if next_positional >= params.len() {
                    return Err(arity(callee, params.len(), args.len(), &[], call_span, ""));
                }
                slot_arg[next_positional] = Some(index);
                next_positional += 1;
            }
        }
    }
    let unbound: Vec<&ParamSlot<'_>> = params
        .iter()
        .zip(&slot_arg)
        .filter(|(_, slot)| slot.is_none())
        .map(|(p, _)| p)
        .collect();
    let undefaulted: Vec<&str> = unbound
        .iter()
        .filter(|p| !(use_defaults && p.has_default))
        .map(|p| p.name)
        .collect();
    if !undefaulted.is_empty() {
        let hint = if !use_defaults && unbound.iter().all(|p| p.has_default) {
            "; each declares a default: end the call with `..` to apply them"
        } else {
            ""
        };
        return Err(arity(
            callee,
            params.len(),
            args.len(),
            &undefaulted,
            call_span,
            hint,
        ));
    }
    Ok(Binding {
        arg_for_param: slot_arg,
    })
}

/// The field names a construction call's positional arguments bind to.
pub(super) enum ConstructionFields<'a> {
    /// The struct's or variant's declared fields, in declaration order.
    Declared(&'a [String]),
    /// The call names no variant the enum has: the equivalent brace literal reports that, so a
    /// positional argument only needs a placeholder name.
    Unknown,
    /// An unqualified variant, whose enum is known only once the expected type is: there is no
    /// declaration order yet, so every argument must name its field.
    Unqualified,
}

/// A construction call's arguments as the brace literal they are equivalent to (RFC-0100): each
/// written argument paired with the field it names, keyword wrapper removed, in *written* order —
/// a brace literal evaluates its fields as written, which is the order construction arguments must
/// evaluate in (`spec.declarations.structs.call-syntax-construction.dynamics-1`).
///
/// Positional arguments take the leading declared fields; a keyword argument keeps the name it was
/// written with, known or not. Whether every field is supplied exactly once is left to the brace
/// literal, which reports an unknown, missing or duplicate field exactly as it would for the brace
/// form, so the two forms cannot disagree about them.
///
/// # Errors
/// T0040 for a positional argument after a keyword, T0004 for more positional arguments than
/// fields, and T0002 for a positional argument to an unqualified variant.
pub(super) fn construction_fields(
    callee: &str,
    fields: &ConstructionFields<'_>,
    args: &[Expr],
    call_span: &Span,
) -> Result<Vec<(String, Expr)>, MetelError> {
    let mut seen_keyword: Option<&str> = None;
    let mut bound = Vec::with_capacity(args.len());
    for (index, arg) in args.iter().enumerate() {
        if let Expr::NamedArg { name, value, .. } = arg {
            seen_keyword = Some(name);
            bound.push((name.clone(), (**value).clone()));
            continue;
        }
        if let Expr::UseDefaults(span) = arg {
            return Err(MetelError::type_error(
                TypeErrorCode::T0004,
                format!(
                    "`{callee}` builds a value, whose fields declare no defaults; a final `..` \
                     applies a function's parameter defaults"
                ),
                span,
            ));
        }
        if let Some(keyword) = seen_keyword {
            return Err(MetelError::type_error(
                TypeErrorCode::T0040,
                format!(
                    "a positional argument cannot follow the keyword argument `{keyword}`; \
                     write every positional argument before the first keyword argument"
                ),
                arg.span(),
            ));
        }
        let name = match fields {
            ConstructionFields::Declared(names) => names
                .get(index)
                .ok_or_else(|| arity(callee, names.len(), args.len(), &[], call_span, ""))?
                .clone(),
            ConstructionFields::Unknown => index.to_string(),
            ConstructionFields::Unqualified => {
                return Err(MetelError::type_error(
                    TypeErrorCode::T0002,
                    format!(
                        "an unqualified variant call names each field (`{callee}(field = ...)`); \
                         to pass fields by position, qualify the variant (`Enum::{callee}(...)`)"
                    ),
                    arg.span(),
                ));
            }
        };
        bound.push((name, arg.clone()));
    }
    Ok(bound)
}

/// What a keyword-argument call's callee tells the binder.
pub(super) enum CalleeNames<'a> {
    /// A declared function: its value-parameter names, receiver excluded, and which of them declare
    /// a default (RFC-0248; empty when none is recorded).
    Declared(&'a [String], &'a [bool]),
    /// No declared names are known: a closure or other function value, whose type carries none.
    Value,
}

/// Whether the call needs binding against the callee's declared parameters: some written argument
/// is a keyword argument (RFC-0223), or the call ends with `..` (RFC-0248).
pub(super) fn has_keyword(args: &[Expr]) -> bool {
    args.iter()
        .any(|arg| matches!(arg, Expr::NamedArg { .. } | Expr::UseDefaults(_)))
}

/// A keyword call rewritten to the positional call it is equivalent to.
pub(super) struct Positional {
    /// The argument expressions in the callee's declaration order.
    pub args: Vec<Expr>,
    /// When reordering changes evaluation order (dynamics-1: arguments evaluate strictly as written),
    /// for each *written* argument the declaration position it fills; construction then evaluates each
    /// into a temporary in written order. `None` when the written order is unobservable: the call is
    /// already in declaration order, or at most one argument is not a literal.
    pub written_to_param: Option<Vec<usize>>,
    /// RFC-0248: when the callee is an aspect method and the call leaves a parameter to its default,
    /// the hidden method to call instead, which applies the aspect's defaults
    /// ([`crate::data::ast::defaults_companion`]).
    pub companion: Option<String>,
}

/// Rewrite the arguments of a call that names some of them into the positional argument list of the
/// callee's declaration order, so the rest of each pass types and constructs an ordinary call.
///
/// # Errors
/// T0041 for a callee with no declared names, and the binder's errors otherwise.
pub(super) fn to_positional(
    callee: &str,
    names: &CalleeNames<'_>,
    args: &[Expr],
    call_span: &Span,
) -> Result<Positional, MetelError> {
    let CalleeNames::Declared(names, defaults) = names else {
        let (keyword, what) = args
            .iter()
            .find_map(|arg| match arg {
                Expr::NamedArg { span, .. } => Some((span, "parameter names")),
                Expr::UseDefaults(span) => Some((span, "parameter defaults")),
                _ => None,
            })
            .map_or((call_span, "parameter names"), |found| found);
        return Err(MetelError::type_error(
            TypeErrorCode::T0041,
            format!(
                "`{callee}` is called through a function value, which takes positional arguments \
                 only because a function type carries no {what}"
            ),
            keyword,
        ));
    };
    let params: Vec<ParamSlot<'_>> = names
        .iter()
        .enumerate()
        .map(|(i, name)| ParamSlot {
            name,
            has_default: defaults.get(i).copied().unwrap_or(false),
        })
        .collect();
    let binding = bind_arguments(callee, &params, args, call_span)?;
    let written: &[Expr] = match args {
        [written @ .., Expr::UseDefaults(_)] => written,
        _ => args,
    };
    let written_to_param = binding.written_to_param(written);
    let use_defaults = args.last().map_or(call_span, Expr::span);
    Ok(Positional {
        args: binding
            .arg_for_param
            .iter()
            .map(|index| match index {
                Some(index) => unwrap_keyword(&written[*index]).clone(),
                // RFC-0248: the argument a final `..` leaves to the callee's default. Not
                // `Expr::UseDefaults`, so the rewritten call is not bound a second time.
                None => Expr::UnaryOp(
                    crate::data::ast::UnaryOp::Omitted,
                    Box::new(Expr::Literal(
                        crate::data::ast::Literal::Unit,
                        use_defaults.clone(),
                    )),
                    use_defaults.clone(),
                ),
            })
            .collect(),
        written_to_param,
        companion: None,
    })
}

/// `callee`, calling `companion` in place of the method its path names (RFC-0248 legality-5).
pub(super) fn callee_calling(callee: &Expr, companion: Option<&str>) -> Expr {
    match (callee, companion) {
        (Expr::Path(segments, segment_spans, span), Some(companion)) => {
            let mut segments = segments.clone();
            if let Some(last) = segments.last_mut() {
                *last = companion.to_string();
            }
            Expr::Path(segments, segment_spans.clone(), span.clone())
        }
        _ => callee.clone(),
    }
}

/// Whether a method call without `..` or keywords leaves out parameters that declare defaults
/// (RFC-0248): every method of that name has more parameters than the call passes, and the ones it
/// leaves out of the first all declare a default. Such a call goes through binding, whose arity error
/// suggests `..`; binding never succeeds for it, so it is not bound twice.
pub(super) fn method_omits_defaults(
    method: &str,
    args: &[Expr],
    methods: &std::collections::HashMap<String, Vec<MethodParams>>,
) -> bool {
    let candidates = methods.get(method).map_or(&[][..], Vec::as_slice);
    !candidates.is_empty()
        && candidates.iter().all(|c| {
            let defaults = effective_defaults(c, candidates);
            args.len() < c.names.len()
                && defaults
                    .get(args.len()..)
                    .is_some_and(|rest| rest.iter().all(|d| *d))
        })
}

/// Whether binding left some parameter to its default.
fn uses_a_default(positional: &Positional) -> bool {
    positional
        .args
        .iter()
        .any(|arg| matches!(arg, Expr::UnaryOp(crate::data::ast::UnaryOp::Omitted, _, _)))
}

/// `positional` calling the defaults companion of `method` when its defaults are an aspect's and the call
/// leaves a parameter to one (RFC-0248 legality-5).
fn with_companion(mut positional: Positional, method: &str, aspect_defaults: bool) -> Positional {
    if aspect_defaults && uses_a_default(&positional) {
        positional.companion = Some(crate::data::ast::defaults_companion(method));
    }
    positional
}

/// The defaults a method candidate binds with: an aspect implementation's are its aspect's (RFC-0248
/// legality-5), so an implementation, which declares none, agrees with the aspect it implements.
fn effective_defaults<'a>(
    candidate: &'a MethodParams,
    candidates: &'a [MethodParams],
) -> &'a [bool] {
    if let MethodOwner::Impl {
        aspect: Some(aspect),
        ..
    } = &candidate.owner
        && let Some(declared) = candidates
            .iter()
            .find(|c| matches!(&c.owner, MethodOwner::Aspect(a) if a == aspect))
    {
        return &declared.defaults;
    }
    &candidate.defaults
}

/// Whether `candidate` is an aspect method or an implementation of one.
fn is_aspect_method(candidate: &MethodParams) -> bool {
    matches!(
        candidate.owner,
        MethodOwner::Aspect(_)
            | MethodOwner::Impl {
                aspect: Some(_),
                ..
            }
    )
}

/// The method names a keyword call binds against, found by the method's name.
///
/// A method call resolves its receiver only while checking, so the names are looked up by method name
/// across every declared aspect and impl method. They are usable when every candidate declares the
/// same names, which RFC-0223 legality-4 guarantees for an aspect method and which conventional
/// inherent methods share; differing candidates need receiver-directed binding (metel-core#1858).
fn method_names<'a>(
    method: &str,
    candidates: &'a [MethodParams],
    head: Option<&str>,
) -> Result<(&'a [String], &'a [bool], bool), MetelError> {
    let narrowed: Vec<&MethodParams> = match head {
        Some(head) => candidates
            .iter()
            .filter(|c| matches!(&c.owner, MethodOwner::Impl { target: Some(t), .. } if t == head))
            .collect(),
        None => Vec::new(),
    };
    // RFC-0282: a default body's `Self::f` (`..as A`) and a path through a type parameter, which no
    // `extend` block targets, both call an aspect's function; its declaration's names and defaults
    // apply, not an inherent function's of the same name.
    let through_aspect =
        head.is_some_and(|head| head.starts_with(crate::data::ast::ASPECT_QUALIFIER_PREFIX));
    let aspect_only: Vec<&MethodParams> =
        candidates.iter().filter(|c| is_aspect_method(c)).collect();
    let pool: Vec<&MethodParams> = if !narrowed.is_empty() && !through_aspect {
        narrowed
    } else if (through_aspect || head.is_some()) && !aspect_only.is_empty() {
        aspect_only
    } else {
        candidates.iter().collect()
    };
    let Some(first) = pool.first() else {
        return Err(MetelError::not_implemented(format!(
            "keyword arguments on `{method}`, whose declaration has no recorded parameter names \
             (RFC-0223, metel-core#1858)"
        )));
    };
    let defaults = effective_defaults(first, candidates);
    if pool
        .iter()
        .all(|c| c.names == first.names && effective_defaults(c, candidates) == defaults)
    {
        // RFC-0248: an aspect's defaults are applied by its companion, another method's by its own
        // prologue; candidates that mix the two need binding by receiver type.
        let aspect = pool.iter().any(|c| is_aspect_method(c));
        if aspect && defaults.contains(&true) && pool.iter().any(|c| !is_aspect_method(c)) {
            return Err(MetelError::not_implemented(format!(
                "`..` on `{method}`, which names both an aspect method with defaults and another \
                 method, until binding by receiver type (RFC-0248, metel-core#1858)"
            )));
        }
        Ok((&first.names, defaults, aspect))
    } else {
        Err(MetelError::not_implemented(format!(
            "keyword arguments on `{method}`: methods of that name declare different parameter \
             names, and binding by receiver type is pending (RFC-0223, metel-core#1858)"
        )))
    }
}

/// The positional argument list a keyword-argument call is equivalent to, shared by the inference and
/// construction passes so they bind identically.
///
/// `names` are the declared parameter names of the function the callee resolves to, when it resolves
/// to one; `methods` are every declared method of the callee's name, for a path callee `Type::name`
/// (an associated function). Anything else, a constructor or a variant, is not yet
/// bound (metel-core#1858).
///
/// # Errors
/// As [`to_positional`], plus `not_implemented` for a callee not yet bound.
pub(super) fn positional_for_call(
    callee: &Expr,
    args: &[Expr],
    span: &Span,
    names: Option<&[String]>,
    defaults: Option<&[bool]>,
    methods: &std::collections::HashMap<String, Vec<MethodParams>>,
) -> Result<Positional, MetelError> {
    if let Expr::Path(segments, _, _) = callee
        && let [.., owner, name] = segments.as_slice()
    {
        let candidates = methods.get(name).map_or(&[][..], Vec::as_slice);
        let (names, defaults, aspect) = method_names(name, candidates, Some(owner))?;
        let positional = to_positional(
            &format!("{owner}::{name}"),
            &CalleeNames::Declared(names, defaults),
            args,
            span,
        )?;
        return Ok(with_companion(positional, name, aspect));
    }
    let Some(name) = callee_name(callee) else {
        return Err(MetelError::not_implemented(
            "keyword arguments on a call whose callee is not a plain function name or a path \
             (RFC-0223, metel-core#1858)",
        ));
    };
    match names {
        Some(names) => to_positional(
            name,
            &CalleeNames::Declared(names, defaults.unwrap_or(&[])),
            args,
            span,
        ),
        None => to_positional(name, &CalleeNames::Value, args, span),
    }
}

/// If `callee` is a bare name reference (`Ident` or a normalized `ResolvedPath`), that name.
pub(super) fn callee_name(callee: &Expr) -> Option<&str> {
    match callee {
        Expr::Ident(name, _) => Some(name.as_str()),
        Expr::ResolvedPath { resolved, .. } => Some(resolved.as_str()),
        _ => None,
    }
}

/// Whether the methods named `method` declare different parameter names, so binding a keyword call
/// needs the receiver's type to choose among them.
pub(super) fn method_needs_receiver(
    method: &str,
    methods: &std::collections::HashMap<String, Vec<MethodParams>>,
) -> bool {
    let candidates = methods.get(method).map_or(&[][..], Vec::as_slice);
    candidates
        .first()
        .is_some_and(|first| candidates.iter().any(|c| c.names != first.names))
}

/// The head type name of a receiver type, for narrowing a method's candidates: a named type's name, or
/// a primitive's spelling. `None` for any other shape (an array, a tuple, a function), which no
/// nominal impl target names.
pub(super) fn receiver_head(named: Option<&str>, spelling: &str) -> Option<String> {
    named.map(str::to_string).or_else(|| {
        spelling
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_')
            .then(|| spelling.to_string())
    })
}

/// The positional argument list a keyword method call `receiver.method(..)` is equivalent to.
///
/// # Errors
/// As [`to_positional`], plus `not_implemented` when the method's names are not unambiguous.
pub(super) fn positional_for_method(
    method: &str,
    args: &[Expr],
    span: &Span,
    methods: &std::collections::HashMap<String, Vec<MethodParams>>,
    receiver_head: Option<&str>,
) -> Result<Positional, MetelError> {
    let candidates = methods.get(method).map_or(&[][..], Vec::as_slice);
    let (names, defaults, aspect) = method_names(method, candidates, receiver_head)?;
    let positional = to_positional(method, &CalleeNames::Declared(names, defaults), args, span)?;
    Ok(with_companion(positional, method, aspect))
}

fn unwrap_keyword(arg: &Expr) -> &Expr {
    match arg {
        Expr::NamedArg { value, .. } => value,
        other => other,
    }
}

fn unknown_keyword(callee: &str, name: &str, params: &[ParamSlot<'_>], span: &Span) -> MetelError {
    let names: Vec<String> = params.iter().map(|p| format!("`{}`", p.name)).collect();
    let listing = if names.is_empty() {
        "it takes no parameters".to_string()
    } else {
        format!("its parameters are {}", names.join(", "))
    };
    MetelError::type_error(
        TypeErrorCode::T0039,
        format!("`{callee}` has no parameter named `{name}`; {listing}"),
        span,
    )
}

fn arity(
    callee: &str,
    expected: usize,
    got: usize,
    unbound: &[&str],
    span: &Span,
    hint: &str,
) -> MetelError {
    let detail = if unbound.is_empty() {
        String::new()
    } else {
        let names: Vec<String> = unbound.iter().map(|n| format!("`{n}`")).collect();
        format!("; unbound: {}", names.join(", "))
    };
    MetelError::type_error(
        TypeErrorCode::T0004,
        format!("`{callee}` takes {expected} argument(s), got {got}{detail}{hint}"),
        span,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::data::ast::Literal;

    fn span() -> Span {
        Span::new(0, 0, "t.mtl")
    }

    fn pos() -> Expr {
        Expr::Literal(Literal::Int(1), span())
    }

    fn kw(name: &str) -> Expr {
        Expr::NamedArg {
            name: name.to_string(),
            value: Box::new(pos()),
            span: span(),
        }
    }

    fn slots<'a>(names: &[&'a str]) -> Vec<ParamSlot<'a>> {
        names
            .iter()
            .map(|&name| ParamSlot {
                name,
                has_default: false,
            })
            .collect()
    }

    fn code(err: &MetelError) -> TypeErrorCode {
        match err {
            MetelError::TypeError { code, .. } => *code,
            other => panic!("expected a type error, found {other:?}"),
        }
    }

    fn bind(params: &[&str], args: &[Expr]) -> Result<Binding, MetelError> {
        bind_arguments("f", &slots(params), args, &span())
    }

    #[test]
    fn a_final_use_defaults_leaves_defaulted_parameters_unbound() {
        let params = [
            ParamSlot {
                name: "text",
                has_default: false,
            },
            ParamSlot {
                name: "width",
                has_default: true,
            },
            ParamSlot {
                name: "fill",
                has_default: true,
            },
        ];
        let b = bind_arguments(
            "pad",
            &params,
            &[pos(), kw("fill"), Expr::UseDefaults(span())],
            &span(),
        )
        .unwrap();
        assert_eq!(b.arg_for_param, vec![Some(0), None, Some(1)]);
        assert!(b.is_identity());
    }

    #[test]
    fn use_defaults_cannot_fill_a_parameter_without_a_default() {
        let params = [
            ParamSlot {
                name: "text",
                has_default: false,
            },
            ParamSlot {
                name: "width",
                has_default: true,
            },
        ];
        let err =
            bind_arguments("pad", &params, &[Expr::UseDefaults(span())], &span()).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0004);
        assert!(err.to_string().contains("`text`"), "{err}");
    }

    #[test]
    fn omitting_defaulted_parameters_without_use_defaults_suggests_it() {
        let params = [ParamSlot {
            name: "width",
            has_default: true,
        }];
        let err = bind_arguments("pad", &params, &[], &span()).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0004);
        assert!(err.to_string().contains("end the call with `..`"), "{err}");
    }

    #[test]
    fn a_purely_positional_call_binds_in_order() {
        let b = bind(&["a", "b"], &[pos(), pos()]).unwrap();
        assert_eq!(b.arg_for_param, vec![Some(0), Some(1)]);
        assert!(b.is_identity());
    }

    #[test]
    fn keywords_bind_the_remaining_parameters_by_name() {
        let b = bind(
            &["host", "port", "timeout"],
            &[pos(), kw("timeout"), kw("port")],
        )
        .unwrap();
        assert_eq!(b.arg_for_param, vec![Some(0), Some(2), Some(1)]);
        assert!(!b.is_identity());
    }

    #[test]
    fn keywords_in_declaration_order_are_the_identity() {
        let b = bind(&["a", "b"], &[kw("a"), kw("b")]).unwrap();
        assert!(b.is_identity());
    }

    #[test]
    fn an_unknown_keyword_is_t0039_and_lists_the_parameters() {
        let err = bind(&["a", "b"], &[pos(), kw("c")]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0039);
        assert!(err.to_string().contains("`a`, `b`"), "{err}");
    }

    #[test]
    fn a_keyword_naming_a_positionally_bound_parameter_is_t0039() {
        let err = bind(&["a", "b"], &[pos(), kw("a")]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0039);
    }

    #[test]
    fn a_repeated_keyword_is_t0039() {
        let err = bind(&["a", "b"], &[kw("a"), kw("a")]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0039);
    }

    #[test]
    fn a_positional_argument_after_a_keyword_is_t0040() {
        let err = bind(&["a", "b"], &[kw("a"), pos()]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0040);
    }

    #[test]
    fn a_missing_argument_is_t0004_naming_the_unbound_parameter() {
        let err = bind(&["a", "b", "c"], &[pos(), kw("c")]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0004);
        assert!(err.to_string().contains("`b`"), "{err}");
    }

    #[test]
    fn an_extra_positional_argument_is_t0004() {
        let err = bind(&["a"], &[pos(), pos()]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0004);
    }

    #[test]
    fn a_call_with_no_parameters_and_a_keyword_is_t0039() {
        let err = bind(&[], &[kw("a")]).unwrap_err();
        assert_eq!(code(&err), TypeErrorCode::T0039);
        assert!(err.to_string().contains("takes no parameters"), "{err}");
    }
}
