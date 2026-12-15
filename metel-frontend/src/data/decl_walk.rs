//! Every declaration written inside a body (ADR-0068): the nested functions, structs and enums of a
//! block, at any depth, through blocks, closures and the bodies of other nested functions.
//!
//! The walk over `Expr` is exhaustive on purpose. An expression form added later that holds a block
//! must be handled here, or a declaration inside it would silently go unseen.

use crate::data::ast::{AssignTarget, Block, Decl, Expr, ForInit, Stmt};

/// Call `visit` on every declaration written inside `block`, outermost first: a function's own
/// declaration before the declarations inside its body.
pub fn for_each_declaration<'a>(block: &'a Block, visit: &mut impl FnMut(&'a Decl)) {
    in_block(block, &mut Declarations(visit));
}

/// Call `visit` on every block written inside `block`, `block` itself first and outer blocks before the
/// blocks inside them: a function's body, a branch, a loop body, a closure body, a match arm.
pub fn for_each_block<'a>(block: &'a Block, visit: &mut impl FnMut(&'a Block)) {
    in_block(
        block,
        &mut Blocks {
            visit,
            members: false,
        },
    );
}

/// Visit all blocks under a declaration, including method bodies and aspect defaults.
pub fn for_each_block_in_declaration<'a>(decl: &'a Decl, visit: &mut impl FnMut(&'a Block)) {
    in_declaration(
        decl,
        &mut Blocks {
            visit,
            members: true,
        },
    );
}

/// Call `visit` on every expression written inside `block`, outer before inner -- through nested
/// blocks, closures and nested functions, but not into the methods of an `extend` block declared
/// inside it, which are not part of the enclosing body.
pub fn for_each_expression<'a>(block: &'a Block, visit: &mut impl FnMut(&'a Expr)) {
    in_block(block, &mut Expressions(visit));
}

/// As [`for_each_expression`], for `expr` and the expressions inside it.
pub fn for_each_expression_in_expr<'a>(expr: &'a Expr, visit: &mut impl FnMut(&'a Expr)) {
    in_expr(expr, &mut Expressions(visit));
}

/// As [`for_each_declaration`], for the declarations inside an expression.
pub fn for_each_declaration_in_expr<'a>(expr: &'a Expr, visit: &mut impl FnMut(&'a Decl)) {
    in_expr(expr, &mut Declarations(visit));
}

trait Visitor<'a> {
    fn include_members(&self) -> bool {
        false
    }
    fn declaration(&mut self, _declaration: &'a Decl) {}
    fn block(&mut self, _block: &'a Block) {}
    fn expression(&mut self, _expression: &'a Expr) {}
}

struct Expressions<'f, F>(&'f mut F);

impl<'a, F: FnMut(&'a Expr)> Visitor<'a> for Expressions<'_, F> {
    fn expression(&mut self, expression: &'a Expr) {
        (self.0)(expression);
    }
}

struct Declarations<'f, F>(&'f mut F);

impl<'a, F: FnMut(&'a Decl)> Visitor<'a> for Declarations<'_, F> {
    fn declaration(&mut self, declaration: &'a Decl) {
        (self.0)(declaration);
    }
}

struct Blocks<'f, F> {
    visit: &'f mut F,
    members: bool,
}

impl<'a, F: FnMut(&'a Block)> Visitor<'a> for Blocks<'_, F> {
    fn include_members(&self) -> bool {
        self.members
    }

    fn block(&mut self, block: &'a Block) {
        (self.visit)(block);
    }
}

fn in_block<'a>(block: &'a Block, found: &mut impl Visitor<'a>) {
    found.block(block);
    for declaration in &block.stmts {
        in_declaration(declaration, found);
    }
    if let Some(tail) = &block.tail {
        in_expr(tail, found);
    }
}

fn in_declaration<'a>(declaration: &'a Decl, found: &mut impl Visitor<'a>) {
    found.declaration(declaration);
    match declaration {
        Decl::Fun(function) => in_block(&function.body, found),
        Decl::Let(binding) => in_expr(&binding.value, found),
        Decl::Mut(binding) => in_expr(&binding.value, found),
        Decl::LetPattern(binding) => in_expr(&binding.value, found),
        Decl::Stmt(statement) => in_statement(statement, found),
        Decl::Impl(implementation) if found.include_members() => {
            for method in &implementation.methods {
                in_block(&method.body, found);
            }
        }
        Decl::Aspect(aspect) if found.include_members() => {
            for body in aspect
                .methods
                .iter()
                .filter_map(|m| m.default_body.as_ref())
            {
                in_block(body, found);
            }
        }
        // A type, an `extend` block or an aspect inside a body is itself visited above; its members
        // are not statements of the enclosing body.
        Decl::Struct(_) | Decl::Enum(_) | Decl::Impl(_) | Decl::Aspect(_) | Decl::TypeAlias(_) => {}
    }
}

fn in_statement<'a>(statement: &'a Stmt, found: &mut impl Visitor<'a>) {
    match statement {
        Stmt::Expr(expression) => in_expr(expression, found),
        Stmt::While(loop_stmt) => {
            in_expr(&loop_stmt.condition, found);
            in_block(&loop_stmt.body, found);
        }
        Stmt::For(loop_stmt) => {
            match &loop_stmt.init {
                Some(ForInit::Let(binding)) => in_expr(&binding.value, found),
                Some(ForInit::Mut(binding)) => in_expr(&binding.value, found),
                Some(ForInit::Expr(expression)) => in_expr(expression, found),
                None => {}
            }
            if let Some(condition) = &loop_stmt.condition {
                in_expr(condition, found);
            }
            if let Some(step) = &loop_stmt.step {
                in_expr(step, found);
            }
            in_block(&loop_stmt.body, found);
        }
        Stmt::ForIn(loop_stmt) => {
            in_expr(&loop_stmt.iterable, found);
            in_block(&loop_stmt.body, found);
        }
    }
}

// Exhaustive on purpose: an expression form added later that holds a block must be handled here, or
// a nested function inside it would silently go unanalysed.
fn in_expr<'a>(expression: &'a Expr, found: &mut impl Visitor<'a>) {
    found.expression(expression);
    match expression {
        Expr::Literal(..)
        | Expr::UseDefaults(..)
        | Expr::Ident(..)
        | Expr::Path(..)
        | Expr::ResolvedPath { .. }
        | Expr::Continue(..)
        | Expr::RecordProjection { .. } => {}
        Expr::Array(items, _) => {
            for item in items {
                in_expr(item, found);
            }
        }
        Expr::RecordLiteral { fields, spread, .. } => {
            for (_, value) in fields {
                in_expr(value, found);
            }
            if let Some((value, _, _)) = spread {
                in_expr(value, found);
            }
        }
        Expr::StructLiteral { fields, .. } => {
            for (_, value) in fields {
                in_expr(value, found);
            }
        }
        Expr::RepeatArray(value, _, _)
        | Expr::UnaryOp(_, value, _)
        | Expr::NamedArg { value, .. }
        | Expr::ParamAbsent { operand: value, .. }
        | Expr::Cast { expr: value, .. }
        | Expr::Ascribe { expr: value, .. }
        | Expr::PropagateError { expr: value, .. }
        | Expr::FieldAccess { object: value, .. } => in_expr(value, found),
        Expr::BinOp(left, _, right, _)
        | Expr::Index {
            object: left,
            index: right,
            ..
        } => {
            in_expr(left, found);
            in_expr(right, found);
        }
        Expr::Assign { target, value, .. } => {
            in_target(target, found);
            in_expr(value, found);
        }
        Expr::Call { callee, args, .. } => {
            in_expr(callee, found);
            for argument in args {
                in_expr(argument, found);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            in_expr(receiver, found);
            for argument in args {
                in_expr(argument, found);
            }
        }
        Expr::Match(matched) => {
            in_expr(&matched.scrutinee, found);
            for arm in &matched.arms {
                if let Some(guard) = &arm.guard {
                    in_expr(guard, found);
                }
                in_block(&arm.body, found);
            }
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            in_expr(condition, found);
            in_block(then_branch, found);
            if let Some(else_branch) = else_branch {
                in_block(else_branch, found);
            }
        }
        Expr::Loop { body, .. } | Expr::Closure { body, .. } => in_block(body, found),
        Expr::Return(returned) => {
            if let Some(value) = &returned.value {
                in_expr(value, found);
            }
        }
        Expr::Break(broken) => {
            if let Some(value) = &broken.value {
                in_expr(value, found);
            }
        }
    }
}

fn in_target<'a>(target: &'a AssignTarget, found: &mut impl Visitor<'a>) {
    match target {
        AssignTarget::Ident(..) => {}
        AssignTarget::FieldAccess { object, .. } | AssignTarget::Deref { object, .. } => {
            in_expr(object, found);
        }
        AssignTarget::Index { object, index, .. } => {
            in_expr(object, found);
            in_expr(index, found);
        }
    }
}
