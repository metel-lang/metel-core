//! A call `e(args)` on a value whose type is not a function type but implements the callable aspects
//! (RFC-0161 section 3, `spec.functions.callable-types.legality-13`, metel-core#2136).
//!
//! Such a call is the method call of the strongest callable aspect known for `e`, with the arguments as
//! the row under integer labels: `e(a, b)` is `e.call(.{ .0 = a, .1 = b })`, or `call_mut` or
//! `call_once` when only those are known. Both passes rewrite the call the same way, so the method call's
//! rules decide the rest: borrowing `e` shared, exclusively or by move, checking each argument against
//! the row, and `T0013` when more than one signature is known.

use crate::data::ast::{Expr, Span};

/// `callee(args)` as the call of `method` on `callee`, with `args` as one row argument.
///
/// The row literal covers the text `(args)`, from the end of the callee to the end of the call, at
/// column 0, which no parsed node has (columns count from 1): the passes key the types they record by
/// span, and the parser already records the parenthesized argument list at the same offsets.
pub(super) fn as_method_call(callee: &Expr, args: &[Expr], span: &Span, method: &str) -> Expr {
    Expr::MethodCall {
        receiver: Box::new(callee.clone()),
        input_first: false,
        method: method.to_string(),
        type_args: Vec::new(),
        args: vec![row(callee, args, span)],
        span: span.clone(),
    }
}

/// The row argument of [`as_method_call`]: `args` under integer labels.
pub(super) fn row(callee: &Expr, args: &[Expr], span: &Span) -> Expr {
    let callee_span = callee.span();
    let row_span = Span {
        start: callee_span.end,
        end: span.end,
        col: 0,
        ..span.clone()
    };
    let fields = args
        .iter()
        .enumerate()
        .map(|(position, arg)| (position.to_string(), arg.clone()))
        .collect();
    Expr::RecordLiteral {
        fields,
        spread: None,
        span: row_span,
    }
}
