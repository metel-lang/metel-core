//! Lower a `>->` chain to the closure it means (RFC-0258 section 1, `spec.expressions.composition`).
//!
//! `f >-> g?  >-> h` is the closure literal `[<local operands>] |p0, ..| { h(g(f(p0, ..))?) }`: it takes the
//! parameters of the first operand's function type and passes each result to the next stage, and a `?` on a
//! stage returns from that closure. The chain has no typing rules of its own; every rule, diagnostic and
//! capability is the closure's.
//!
//! This runs after name resolution, because telling a function (resolved by name, never captured) from a local
//! (captured by value) and finding the first operand's parameter count both need it, and before identity
//! allocation, so the closure's parameters become bindings like any written ones.
//!
//! Implemented: every operand is a name, and the first is a function declared in a module. Any other operand
//! is rejected with an error that says so (metel-core#2346): the operand would have to be evaluated once when
//! the chain is built, which a closure cannot express until capture initializers exist (RFC-0273).

use std::collections::HashMap;

use crate::data::ast::{
    AssignTarget, Block, COMPOSE_MARKER, CaptureSpec, Decl, Expr, ForInit, Param, Span, Stmt,
};
use crate::data::error::{MetelError, ParseErrorCode};
use crate::data::types::{CallMultiplicity, CallMutation};
use crate::identity::symbols::{Namespace, SymbolId};
use crate::pipeline::name_resolution::name_resolver::ResolvedNames;
use crate::pipeline::parsing::module_loader::ModuleGraph;

/// Rewrite every `>->` chain in `graph` to the closure it means.
///
/// # Errors
/// `P0001` at an operand this implementation cannot lower yet.
pub(super) fn lower(graph: &mut ModuleGraph, names: &ResolvedNames) -> Result<(), MetelError> {
    let mut arities = HashMap::new();
    for module in &graph.modules {
        for decl in &module.program.decls {
            if let Decl::Fun(fun) = decl
                && let Some(id) = names.symbols.get(&(
                    module.module_path.clone(),
                    Namespace::Value,
                    fun.name.clone(),
                ))
            {
                arities.insert(*id, fun.params.len());
            }
        }
    }
    let walk = Lowering {
        names,
        arities: &arities,
    };
    for module in &mut graph.modules {
        for decl in &mut module.program.decls {
            walk.decl(decl)?;
        }
    }
    Ok(())
}

struct Lowering<'a> {
    names: &'a ResolvedNames,
    arities: &'a HashMap<SymbolId, usize>,
}

/// A span for a node the chain adds, distinct from every written node and from the other added ones: spans key
/// the facts about a node, so two nodes must not share one. `slot` is the node's place among those added at
/// `base`. Only the end moves, so a diagnostic still points at the operand.
fn added(base: &Span, slot: usize) -> Span {
    let mut span = base.clone();
    span.end += slot;
    span
}

const CALL: usize = 1;
const PROPAGATE: usize = 2;
const CAPTURE: usize = 3;
const BLOCK: usize = 4;
const PARAM: usize = 10;
const PARAM_USE: usize = 1000;

impl Lowering<'_> {
    fn decl(&self, decl: &mut Decl) -> Result<(), MetelError> {
        match decl {
            Decl::Fun(fun) => self.block(&mut fun.body),
            Decl::Impl(implementation) => {
                for method in &mut implementation.methods {
                    self.block(&mut method.body)?;
                }
                Ok(())
            }
            Decl::Aspect(aspect) => {
                for body in aspect
                    .methods
                    .iter_mut()
                    .filter_map(|m| m.default_body.as_mut())
                {
                    self.block(body)?;
                }
                Ok(())
            }
            Decl::Let(binding) => self.expr(&mut binding.value),
            Decl::LetPattern(binding) => self.expr(&mut binding.value),
            Decl::Mut(binding) => self.expr(&mut binding.value),
            Decl::Stmt(stmt) => self.stmt(stmt),
            Decl::Struct(_) | Decl::Enum(_) | Decl::TypeAlias(_) => Ok(()),
        }
    }

    fn block(&self, block: &mut Block) -> Result<(), MetelError> {
        for decl in &mut block.stmts {
            self.decl(decl)?;
        }
        if let Some(tail) = &mut block.tail {
            self.expr(tail)?;
        }
        Ok(())
    }

    fn stmt(&self, stmt: &mut Stmt) -> Result<(), MetelError> {
        match stmt {
            Stmt::Expr(expr) => self.expr(expr),
            Stmt::While(loop_stmt) => {
                self.expr(&mut loop_stmt.condition)?;
                self.block(&mut loop_stmt.body)
            }
            Stmt::For(loop_stmt) => {
                match &mut loop_stmt.init {
                    Some(ForInit::Let(binding)) => self.expr(&mut binding.value)?,
                    Some(ForInit::Mut(binding)) => self.expr(&mut binding.value)?,
                    Some(ForInit::Expr(expr)) => self.expr(expr)?,
                    None => {}
                }
                if let Some(condition) = &mut loop_stmt.condition {
                    self.expr(condition)?;
                }
                if let Some(step) = &mut loop_stmt.step {
                    self.expr(step)?;
                }
                self.block(&mut loop_stmt.body)
            }
            Stmt::ForIn(loop_stmt) => {
                self.expr(&mut loop_stmt.iterable)?;
                self.block(&mut loop_stmt.body)
            }
        }
    }

    fn exprs<'e>(
        &self,
        expressions: impl IntoIterator<Item = &'e mut Expr>,
    ) -> Result<(), MetelError> {
        for expr in expressions {
            self.expr(expr)?;
        }
        Ok(())
    }

    fn expr(&self, expr: &mut Expr) -> Result<(), MetelError> {
        match expr {
            Expr::Literal(..)
            | Expr::UseDefaults(..)
            | Expr::Ident(..)
            | Expr::Path(..)
            | Expr::ResolvedPath { .. }
            | Expr::Continue(..)
            | Expr::RecordProjection { .. } => {}
            Expr::Array(items, _) => self.exprs(items)?,
            Expr::RecordLiteral { fields, spread, .. } => {
                self.exprs(fields.iter_mut().map(|(_, value)| value))?;
                if let Some((value, _, _)) = spread {
                    self.expr(value)?;
                }
            }
            Expr::StructLiteral { fields, .. } => {
                self.exprs(fields.iter_mut().map(|(_, value)| value))?;
            }
            Expr::RepeatArray(value, _, _)
            | Expr::UnaryOp(_, value, _)
            | Expr::NamedArg { value, .. }
            | Expr::ParamAbsent { operand: value, .. }
            | Expr::Cast { expr: value, .. }
            | Expr::Ascribe { expr: value, .. }
            | Expr::PropagateError { expr: value, .. }
            | Expr::FieldAccess { object: value, .. } => self.expr(value)?,
            Expr::BinOp(left, _, right, _)
            | Expr::Index {
                object: left,
                index: right,
                ..
            } => {
                self.expr(left)?;
                self.expr(right)?;
            }
            Expr::Assign { target, value, .. } => {
                match target {
                    AssignTarget::Ident(..) => {}
                    AssignTarget::FieldAccess { object, .. }
                    | AssignTarget::Deref { object, .. } => self.expr(object)?,
                    AssignTarget::Index { object, index, .. } => {
                        self.expr(object)?;
                        self.expr(index)?;
                    }
                }
                self.expr(value)?;
            }
            Expr::Call { callee, args, .. } => {
                if matches!(&**callee, Expr::Ident(name, _) if name == COMPOSE_MARKER) {
                    let span = expr.span().clone();
                    let Expr::Call { args, .. } =
                        std::mem::replace(expr, Expr::UseDefaults(span.clone()))
                    else {
                        return Ok(());
                    };
                    *expr = self.chain(args, &span)?;
                    return Ok(());
                }
                self.expr(callee)?;
                self.exprs(args)?;
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.expr(receiver)?;
                self.exprs(args)?;
            }
            Expr::Match(matched) => {
                self.expr(&mut matched.scrutinee)?;
                for arm in &mut matched.arms {
                    self.exprs(arm.guard.iter_mut())?;
                    self.block(&mut arm.body)?;
                }
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.expr(condition)?;
                self.block(then_branch)?;
                if let Some(branch) = else_branch {
                    self.block(branch)?;
                }
            }
            Expr::Loop { body, .. } | Expr::Closure { body, .. } => self.block(body)?,
            Expr::Return(returned) => self.exprs(returned.value.as_deref_mut())?,
            Expr::Break(broken) => self.exprs(broken.value.as_deref_mut())?,
        }
        Ok(())
    }

    /// The closure a chain means. `operands` are the chain's operands in order; one that ends in `?` is a
    /// [`Expr::NamedArg`] named `?`.
    fn chain(&self, operands: Vec<Expr>, span: &Span) -> Result<Expr, MetelError> {
        let mut stages = Vec::with_capacity(operands.len());
        for operand in operands {
            let (propagates, operand) = match operand {
                Expr::NamedArg { name, value, .. } if name == "?" => (true, *value),
                other => (false, other),
            };
            // The operands of a chain may themselves hold chains: `(a >-> b) >-> c`.
            let mut operand = operand;
            self.expr(&mut operand)?;
            let Expr::Ident(name, operand_span) = &operand else {
                return Err(unsupported(
                    operand.span(),
                    "this operand is not a name: bind it to a name first, as in `let step := make();`",
                ));
            };
            stages.push(Stage {
                local: !self.names.references.contains_key(operand_span),
                name: name.clone(),
                propagates,
                operand,
            });
        }
        let arity = self.first_arity(&stages[0])?;

        let params = (0..arity)
            .map(|index| Param {
                mutable: false,
                receiver: None,
                name: parameter_name(index),
                type_ann: None,
                default: None,
                span: added(span, PARAM + index),
            })
            .collect::<Vec<_>>();
        let mut captures: Vec<CaptureSpec> = Vec::new();
        let mut body: Option<Expr> = None;
        for stage in stages {
            let operand_span = stage.operand.span().clone();
            if stage.local && !captures.iter().any(|c| capture_name(c) == stage.name) {
                captures.push(CaptureSpec::Owned {
                    name: stage.name.clone(),
                    span: added(&operand_span, CAPTURE),
                });
            }
            let arguments = match body.take() {
                None => (0..arity)
                    .map(|index| Expr::Ident(parameter_name(index), added(span, PARAM_USE + index)))
                    .collect(),
                Some(previous) => vec![previous],
            };
            let call = Expr::Call {
                callee: Box::new(stage.operand),
                input_first: false,
                type_args: Vec::new(),
                args: arguments,
                span: added(&operand_span, CALL),
            };
            let propagate_here = stage.propagates;
            body = Some(if propagate_here {
                Expr::PropagateError {
                    expr: Box::new(call),
                    span: added(&operand_span, PROPAGATE),
                }
            } else {
                call
            });
        }
        let tail = body.ok_or_else(|| MetelError::internal("a chain has no operand"))?;
        Ok(Expr::Closure {
            captures,
            call_multiplicity: CallMultiplicity::Many,
            call_mutation: CallMutation::Reading,
            asserts_copy: false,
            params,
            return_type: None,
            body: Block {
                stmts: Vec::new(),
                tail: Some(Box::new(tail)),
                span: added(span, BLOCK),
            },
            span: span.clone(),
        })
    }

    /// The parameter count of the chain's first operand: a function declared in a module.
    fn first_arity(&self, first: &Stage) -> Result<usize, MetelError> {
        let span = first.operand.span();
        self.names
            .references
            .get(span)
            .and_then(|symbol| self.arities.get(symbol))
            .copied()
            .ok_or_else(|| {
                unsupported(
                    span,
                    &format!(
                        "the first operand `{}` is not a function declared in a module, so its parameter \
                         count is not known here",
                        first.name
                    ),
                )
            })
    }
}

struct Stage {
    name: String,
    /// A local binding, captured by value, as opposed to a function resolved by name.
    local: bool,
    /// The operand ended in an unparenthesized `?`.
    propagates: bool,
    operand: Expr,
}

fn parameter_name(index: usize) -> String {
    format!("compose${index}")
}

fn capture_name(capture: &CaptureSpec) -> &str {
    match capture {
        CaptureSpec::Owned { name, .. }
        | CaptureSpec::SharedRef { name, .. }
        | CaptureSpec::MutRef { name, .. }
        | CaptureSpec::Init { name, .. }
        | CaptureSpec::Clone { name, .. } => name,
    }
}

fn unsupported(span: &Span, reason: &str) -> MetelError {
    MetelError::parse(
        ParseErrorCode::P0001,
        format!("`>->` does not support this operand yet (metel-core#2346): {reason}"),
        span,
    )
}
