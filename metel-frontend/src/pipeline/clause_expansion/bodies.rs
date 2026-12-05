//! Expand clauses in nested blocks while their enclosing derivation flows are in scope.

use super::{Ctx, Table, expand_decls, flows};
use crate::data::ast::{AssignTarget, Block, Decl, Expr, ForInit, Stmt};
use crate::data::error::MetelError;

pub(super) fn expand_nested_bodies(
    decl: &mut Decl,
    module: &[String],
    ctx: &Ctx<'_>,
    tables: &[&Table],
) -> Result<(), MetelError> {
    let walk = BodyWalk {
        module,
        ctx,
        tables,
    };
    match decl {
        Decl::Fun(fun) => walk.block(&mut fun.body)?,
        Decl::Impl(implementation) => {
            for method in &mut implementation.methods {
                walk.block(&mut method.body)?;
            }
        }
        Decl::Aspect(aspect) => {
            for body in aspect
                .methods
                .iter_mut()
                .filter_map(|m| m.default_body.as_mut())
            {
                walk.block(body)?;
            }
        }
        Decl::Let(binding) => walk.expr(&mut binding.value)?,
        Decl::LetPattern(binding) => walk.expr(&mut binding.value)?,
        Decl::Mut(binding) => walk.expr(&mut binding.value)?,
        Decl::Stmt(stmt) => walk.stmt(stmt)?,
        Decl::Struct(_) | Decl::Enum(_) | Decl::TypeAlias(_) => {}
    }
    Ok(())
}

struct BodyWalk<'a> {
    module: &'a [String],
    ctx: &'a Ctx<'a>,
    tables: &'a [&'a Table],
}

impl BodyWalk<'_> {
    fn block(&self, block: &mut Block) -> Result<(), MetelError> {
        let local = flows::local_table(
            &block.stmts,
            self.module,
            self.tables,
            self.ctx.names,
            &self.ctx.flow_aspects,
        );
        let mut tables = self.tables.to_vec();
        tables.push(&local);
        expand_decls(&mut block.stmts, self.module, self.ctx, &tables)?;
        if let Some(tail) = &mut block.tail {
            BodyWalk {
                module: self.module,
                ctx: self.ctx,
                tables: &tables,
            }
            .expr(tail)?;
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
            Expr::Call { callee, args, .. }
            | Expr::MethodCall {
                receiver: callee,
                args,
                ..
            } => {
                self.expr(callee)?;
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

    fn exprs<'a>(
        &self,
        expressions: impl IntoIterator<Item = &'a mut Expr>,
    ) -> Result<(), MetelError> {
        for expr in expressions {
            self.expr(expr)?;
        }
        Ok(())
    }
}
