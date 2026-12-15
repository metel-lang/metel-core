use std::cell::RefCell;
use std::rc::Rc;

use crate::data::ast::Span;
use crate::data::error::{InternalErrorCode, MetelError, RuntimeErrorCode};

use super::{
    ClosureBody, ClosureValue, Environment, RuntimeCallable, RuntimeRegistry, Signal, Value,
    attach_stack, eval_block, pop_frame, profiler_enter, profiler_exit, push_frame, read_path,
    type_of,
};

fn construct_generic_closure_body(
    scheme: &crate::pipeline::type_checking::type_engine::TypeScheme,
    params: &[crate::data::ast::Param],
    arg_types: &[crate::data::types::Type],
    body: &crate::data::ast::Block,
    span: &crate::data::ast::Span,
    type_ctx: &crate::pipeline::type_checking::type_engine::TypeCtx,
    options: crate::pipeline::type_checking::GenericBodyOptions<'_>,
) -> Result<crate::data::typed_ast::TypedBlock, MetelError> {
    crate::pipeline::type_checking::construct_generic_body(
        scheme, params, arg_types, body, span, type_ctx, options,
    )
}

fn static_argument_types(
    args: &[Value],
    static_arg_tys: Option<&[crate::data::types::Type]>,
    type_ctx: &crate::pipeline::type_checking::type_engine::TypeCtx,
    span: &Span,
) -> Vec<crate::data::types::Type> {
    args.iter()
        .enumerate()
        .map(|(i, value)| {
            let runtime_ty = type_of::value_to_type(value, &type_ctx.registry, span);
            static_arg_tys
                .and_then(|types| types.get(i))
                .map_or(runtime_ty.clone(), |static_ty| {
                    type_of::refine_with_static(&runtime_ty, static_ty)
                })
        })
        .collect()
}

fn static_method_argument_types(
    receiver_type: &crate::data::types::Type,
    args: &[Value],
    static_receiver_ty: Option<&crate::data::types::Type>,
    static_arg_tys: Option<&[crate::data::types::Type]>,
    type_ctx: &crate::pipeline::type_checking::type_engine::TypeCtx,
    span: &Span,
) -> Vec<crate::data::types::Type> {
    let mut arg_types = vec![static_receiver_ty.map_or_else(
        || receiver_type.clone(),
        |static_ty| type_of::refine_with_static(receiver_type, static_ty),
    )];
    arg_types.extend(static_argument_types(args, static_arg_tys, type_ctx, span));
    arg_types
}

/// A generic body has already passed its definition-time check.  If its
/// construction-time re-check nevertheless produces a type error, that is a
/// checker disagreement, not an error in the caller's program (RFC-0173 D4).
pub(super) fn generic_definition_disagrees(name: &str, error: MetelError) -> MetelError {
    if matches!(error, MetelError::TypeError { .. }) {
        MetelError::internal_with_code(
            InternalErrorCode::I0010,
            format!(
                "generic definition `{name}` and construction disagree; the definition was \
                 accepted but reconstruction rejected its body: {error}"
            ),
        )
    } else {
        error
    }
}

/// Bind a method call's receiver and positional arguments into `call_env`,
/// keyed additionally by each parameter's [`LocalId`] in the id-indexed frame
/// when identity allocation stamped one (metel-core#1052b).
// arch-implements: ["arch.evaluation.requirement-4"]
fn bind_method_params(
    call_env: &mut Environment,
    closure: &ClosureValue,
    receiver: ReceiverBinding,
    args: &[Value],
) {
    if !closure.params.is_empty() {
        let id = closure.param_ids.first().copied().flatten();
        match receiver {
            ReceiverBinding::Value(value) => call_env.define_binding(id, value),
            ReceiverBinding::Shared(cell) => call_env.define_binding_rc(id, cell),
        }
    }
    for (i, val) in args.iter().enumerate() {
        let id = closure.param_ids.get(i + 1).copied().flatten();
        call_env.define_binding(id, val.clone());
    }
}

/// How the receiver is bound into the callee's environment.
/// `Value` → cloned (value/&self receivers); `Shared` → Rc shared (mut self / &mut self).
/// See ADR-0036 for the dispatch design.
pub(super) enum ReceiverBinding {
    Value(Value),
    Shared(Rc<RefCell<Value>>),
}

/// Extract the named-type key for a receiver's runtime type, peeling pointer
/// layers (a `&self` / `&mut self` receiver arrives as a pointer to the value).
/// Used to look up a generic method's scheme in the registry's method env.
/// The registered scheme of method `name` on a receiver of runtime type
/// `receiver_type`: an array impl's, a record-target impl's whose row condition the
/// receiver satisfies (RFC-0121 §3), or the nominal type's own -- falling back, for a
/// nominal record, to a record-target impl.
/// The scheme a generic method closure is reconstructed against. A generic method is registered
/// in the registry's method env under (receiver type, method name); the closure's own binding in
/// the module's schemes covers the rare case a free generic closure reaches the method path.
fn closure_method_scheme<'a>(
    closure: &'a ClosureValue,
    receiver_type: &crate::data::types::Type,
) -> Option<(
    &'a crate::pipeline::type_checking::type_engine::TypeScheme,
    &'a std::rc::Rc<crate::pipeline::type_checking::type_engine::TypeCtx>,
)> {
    closure
        .generic_method_scheme
        .as_ref()
        .zip(closure.type_ctx.as_ref())
        .or_else(|| {
            closure
                .name
                .as_deref()
                .zip(closure.type_ctx.as_ref())
                .and_then(|(name, type_ctx)| {
                    method_scheme_for_receiver(type_ctx, name, receiver_type)
                        .or_else(|| {
                            closure
                                .scheme_id
                                .and_then(|id| type_ctx.scheme_ids.get(&id))
                        })
                        .map(|scheme| (scheme, type_ctx))
                })
        })
}

fn method_scheme_for_receiver<'a>(
    type_ctx: &'a crate::pipeline::type_checking::type_engine::TypeCtx,
    name: &str,
    receiver_type: &crate::data::types::Type,
) -> Option<&'a crate::pipeline::type_checking::type_engine::TypeScheme> {
    use crate::data::types::Type;
    let registry = &type_ctx.registry;
    let module = &type_ctx.current_module;
    match receiver_type {
        Type::Array(_) => registry.array_method_scheme_for(name).map(|(s, _)| s),
        Type::Record(_) | Type::Residual { .. } => {
            registry.record_method_scheme_for_receiver(module, name, receiver_type)
        }
        _ => receiver_type_name(receiver_type)
            .and_then(|tn| registry.method_scheme_for(module, tn, name).map(|(s, _)| s))
            .or_else(|| registry.record_method_scheme_for_receiver(module, name, receiver_type)),
    }
}

fn receiver_type_name(ty: &crate::data::types::Type) -> Option<&str> {
    use crate::data::types::Type;
    match ty {
        Type::Named(name, ..) => Some(name.as_str()),
        Type::Reference(inner) | Type::MutReference(inner) => receiver_type_name(inner),
        _ => None,
    }
}

// arch-implements: ["arch.evaluation.requirement-7"]
fn call_runtime_callable(
    callable: RuntimeCallable,
    args: &[Value],
    static_arg_tys: Option<&[crate::data::types::Type]>,
    expected_ret: Option<&crate::data::types::Type>,
    type_arguments: &[crate::data::types::Type],
    span: &Span,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    match callable {
        RuntimeCallable::Intrinsic { label, fun } => {
            profiler_enter(&label);
            // the record `Display` built-in needs the runtime to call each field's own impl
            let result = if label == super::record_display::RECORD_TO_STRING {
                super::record_display::record_to_string(args, span, runtime)
            } else if label == super::record_clone::RECORD_CLONE {
                super::record_clone::record_clone(args, span, runtime)
            } else {
                fun(args, span)
            }
            .map(Signal::Value)
            .map_err(attach_stack);
            profiler_exit();
            result
        }
        RuntimeCallable::Closure(rc) => {
            let is_mutating = rc.call_mutation == crate::data::types::CallMutation::Mutating;
            if is_mutating && rc.in_call.replace(true) {
                return Err(attach_stack(MetelError::panic(
                    RuntimeErrorCode::R0015,
                    "re-entrant call to a mutating closure",
                    span,
                )));
            }
            let closure = rc.as_ref();
            let fn_name = closure
                .name
                .clone()
                .unwrap_or_else(|| "<closure>".to_string());
            push_frame(fn_name, span.clone());
            let mut call_env = closure.captured.clone();
            call_env.push_scope();
            for (i, val) in args.iter().enumerate() {
                let id = closure.param_ids.get(i).copied().flatten();
                call_env.define_binding(id, val.clone());
            }
            let result = match &closure.body {
                ClosureBody::Typed(b) => eval_block(b, &mut call_env, runtime),
                ClosureBody::Untyped(b) => {
                    // A function is found by its scheme id; an associated function of an impl, called
                    // through its type path (`Box::wrap(5)`), has no scheme id and carries the scheme the
                    // registry holds for its declaration, as a method does.
                    let scheme_and_ctx = closure
                        .scheme_id
                        .zip(closure.type_ctx.as_ref())
                        .and_then(|(id, type_ctx)| {
                            type_ctx.scheme_ids.get(&id).map(|s| (s, type_ctx))
                        })
                        .or_else(|| {
                            closure
                                .generic_method_scheme
                                .as_ref()
                                .zip(closure.type_ctx.as_ref())
                        });
                    match scheme_and_ctx {
                        Some((scheme, type_ctx)) => {
                            // metel-core#286: prefer the argument types recorded at the
                            // call site. Re-deriving them from runtime values loses
                            // whatever the value cannot carry -- an empty array has no
                            // element to sample, so `value_to_type` yields
                            // `Array(Never)`, and `Never` coerces without ever *pinning*
                            // a type variable, leaving a nested generic call in this body
                            // unresolvable. The static types were known during
                            // construction and are exact.
                            let arg_types =
                                static_argument_types(args, static_arg_tys, type_ctx, span);
                            let tb = construct_generic_closure_body(
                                scheme,
                                &closure.params,
                                &arg_types,
                                b,
                                span,
                                type_ctx,
                                crate::pipeline::type_checking::GenericBodyOptions {
                                    expected_ret,
                                    capture_types: &closure.capture_types,
                                    type_arguments,
                                },
                            )
                            .map_err(|error| {
                                generic_definition_disagrees(
                                    closure.name.as_deref().unwrap_or("<anonymous>"),
                                    error,
                                )
                            })?;
                            eval_block(&tb, &mut call_env, runtime)
                        }
                        None => Err(MetelError::internal_with_code(
                            InternalErrorCode::I0009,
                            format!(
                                "generic closure `{}` has no type context — construction-at-call-time unavailable",
                                closure.name.as_deref().unwrap_or("<anonymous>")
                            ),
                        )),
                    }
                }
            };
            let result = result.map_err(attach_stack);
            pop_frame();
            if is_mutating {
                rc.in_call.set(false);
            }
            let sig = result?;
            Ok(match sig {
                Signal::Return(v) => Signal::Value(v),
                other => other,
            })
        }
    }
}

/// Dispatch a function call to a callable runtime value.
/// Converts `Signal::Return` at the function boundary.
pub(super) fn call_function(
    func: Value,
    args: &[Value],
    static_arg_tys: Option<&[crate::data::types::Type]>,
    expected_ret: Option<&crate::data::types::Type>,
    type_arguments: &[crate::data::types::Type],
    span: &Span,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    // Auto-deref: calling through a function pointer transparently unwraps one pointer layer.
    let func = match func {
        Value::Reference(rc) | Value::MutReference(rc) => rc.borrow().clone(),
        Value::FieldReference { root, path } | Value::MutFieldReference { root, path } => {
            read_path(&root.borrow(), &path, span)?
        }
        other => other,
    };
    match func {
        Value::Callable(callable) => call_runtime_callable(
            callable,
            args,
            static_arg_tys,
            expected_ret,
            type_arguments,
            span,
            runtime,
        ),

        Value::Record {
            fields,
            type_id: None,
        } if fields.is_empty() => Err(MetelError::internal_with_code(
            InternalErrorCode::I0007,
            "call: target is Unit, not a function",
        )),

        other => Err(MetelError::internal_with_code(
            InternalErrorCode::I0007,
            format!(
                "call: expected a closure or builtin, got {:?}",
                std::mem::discriminant(&other)
            ),
        )),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn call_method_function(
    func: RuntimeCallable,
    receiver: ReceiverBinding,
    mut args: Vec<Value>,
    static_arg_tys: Option<&[crate::data::types::Type]>,
    static_receiver_ty: Option<&crate::data::types::Type>,
    expected_ret: Option<&crate::data::types::Type>,
    type_arguments: &[crate::data::types::Type],
    span: &Span,
    runtime: &RuntimeRegistry,
) -> Result<Signal, MetelError> {
    match func {
        RuntimeCallable::Closure(rc) => {
            let closure = (*rc).clone();
            let fn_name = closure
                .name
                .clone()
                .unwrap_or_else(|| "<closure>".to_string());
            push_frame(fn_name, span.clone());
            // Capture the receiver's runtime type before it is moved into the
            // call environment. Generic method bodies are constructed at call
            // time (ClosureBody::Untyped), and the method's TypeScheme lives in
            // the registry's method env keyed by the receiver's type name — so
            // we need that name plus the receiver type as the first arg type
            // (the scheme's signature includes `self`).
            // `receiver` is moved a few lines below (into `call_env`), so its type must be
            // captured now, before `closure.body` is even matched on — meaning a real
            // registry isn't always available yet here (only `ClosureBody::Untyped` with a
            // present `type_ctx` has one; `Typed` bodies never consult `receiver_type` at
            // all, so an empty fallback registry is harmless for them).
            let default_registry =
                crate::pipeline::type_checking::type_engine::TypeDefinitionRegistry::new();
            let registry_ref = closure
                .type_ctx
                .as_deref()
                .map_or(&default_registry, |tc| &tc.registry);
            let receiver_type = match &receiver {
                ReceiverBinding::Value(value) => type_of::value_to_type(value, registry_ref, span),
                ReceiverBinding::Shared(cell) => {
                    type_of::value_to_type(&cell.borrow(), registry_ref, span)
                }
            };
            let mut call_env = closure.captured.clone();
            call_env.push_scope();
            bind_method_params(&mut call_env, &closure, receiver, &args);
            let result = match &closure.body {
                ClosureBody::Typed(b) => eval_block(b, &mut call_env, runtime),
                ClosureBody::Untyped(b) => {
                    let resolved = closure_method_scheme(&closure, &receiver_type);
                    match resolved {
                        Some((scheme, type_ctx)) => {
                            // The scheme's signature includes `self`, so the arg
                            // types must lead with the receiver type to stay
                            // positionally aligned with `closure.params`.
                            // metel-core#286, as above. The receiver stays
                            // runtime-derived: dynamic dispatch depends on the runtime
                            // type being at least as precise as the static one, which is
                            // a separate question from the arguments.
                            let arg_types = static_method_argument_types(
                                &receiver_type,
                                &args,
                                static_receiver_ty,
                                static_arg_tys,
                                type_ctx,
                                span,
                            );
                            let tb = construct_generic_closure_body(
                                scheme,
                                &closure.params,
                                &arg_types,
                                b,
                                span,
                                type_ctx,
                                crate::pipeline::type_checking::GenericBodyOptions {
                                    expected_ret,
                                    capture_types: &closure.capture_types,
                                    type_arguments,
                                },
                            )
                            .map_err(|error| {
                                generic_definition_disagrees(
                                    closure.name.as_deref().unwrap_or("<anonymous>"),
                                    error,
                                )
                            })?;
                            eval_block(&tb, &mut call_env, runtime)
                        }
                        None => Err(MetelError::internal_with_code(
                            InternalErrorCode::I0009,
                            format!(
                                "generic method `{}` has no type context — construction-at-call-time unavailable",
                                closure.name.as_deref().unwrap_or("<anonymous>")
                            ),
                        )),
                    }
                }
            };
            let result = result.map_err(attach_stack);
            pop_frame();
            let sig = result?;
            Ok(match sig {
                Signal::Return(v) => Signal::Value(v),
                other => other,
            })
        }
        callable @ RuntimeCallable::Intrinsic { .. } => {
            let receiver_value = match receiver {
                ReceiverBinding::Value(value) => value,
                ReceiverBinding::Shared(cell) => cell.borrow().clone(),
            };
            // A native method takes the value itself: a borrow of an indexed or field place
            // (`&xs[0]`, `&b.items[1]`, or one a function returned) reaches here as a field
            // reference, which a user method reads through `self` but a native one cannot
            // (metel-core#2448).
            let receiver_value =
                super::deref_value(&receiver_value, span)?.unwrap_or(receiver_value);
            args.insert(0, receiver_value);
            call_runtime_callable(
                callable,
                &args,
                static_arg_tys,
                expected_ret,
                &[],
                span,
                runtime,
            )
        }
    }
}
