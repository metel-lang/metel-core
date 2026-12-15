//! Position-based queries over frontend analysis artifacts.
//!
//! These helpers are deliberately small and borrow their results from the
//! typed graph and name-resolution tables. Editor clients own byte/UTF-16
//! conversion; the frontend owns the meaning of a source position.

use crate::data::ast::Span;
use crate::data::typed_ast::{
    FunBody, TypedBlock, TypedDecl, TypedExpr, TypedForInit, TypedModuleGraph, TypedPlace,
    TypedStmt,
};
use crate::identity::symbols::SymbolId;
use crate::identity::{
    BindingId, ModuleId, ModuleTable, PositionHit, PositionIndex, ResolutionMap,
};
use crate::pipeline::name_resolution::name_resolver::ResolvedNames;

/// A resolved declaration location for a reference at a source position.
#[derive(Debug, Clone, Copy)]
pub struct Definition<'a> {
    pub symbol_id: SymbolId,
    pub span: &'a Span,
}

/// What a go-to-definition query landed on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefinitionTarget {
    /// A value binding — a lexical local (`LocalId`) or a global declaration
    /// (`SymbolId`).
    Binding(BindingId),
    /// A module namespace named by a path segment (metel-core#1070). A module
    /// is not a value binding; its `DefinitionSite::span` locates the module
    /// source.
    Module(ModuleId),
}

/// A go-to-definition target — the identity-based successor to [`Definition`],
/// covering locals, module-qualified globals (metel-core#1050), and
/// module-path segments (metel-core#1070).
#[derive(Debug, Clone, Copy)]
pub struct DefinitionSite<'a> {
    /// What the position resolves to.
    pub target: DefinitionTarget,
    /// Its declaration / source span.
    pub span: &'a Span,
}

impl DefinitionSite<'_> {
    /// The value binding this site resolves to, if it is one (not a module).
    #[must_use]
    pub fn binding(&self) -> Option<BindingId> {
        match self.target {
            DefinitionTarget::Binding(b) => Some(b),
            DefinitionTarget::Module(_) => None,
        }
    }
}

/// The binding the identifier/path at `byte_offset` refers to, from the
/// identity resolution map — a lexical `LocalId` or a global `SymbolId`.
/// `None` for whitespace, comments, unresolved names, and module-path segments
/// (those are not value bindings — see [`definition`]).
#[must_use]
pub fn binding_at(
    resolution: &ResolutionMap,
    positions: &PositionIndex,
    filename: &str,
    byte_offset: usize,
) -> Option<BindingId> {
    match positions.resolve(filename, byte_offset)? {
        PositionHit::Definition(binding) => Some(binding),
        PositionHit::Reference(rid) => resolution.references.get(&rid)?.binding(),
        PositionHit::ModuleSegment(_) => None,
    }
}

/// Resolve the identifier/path at `byte_offset` to where it is defined.
///
/// Covers lexical locals (via `LocalId`), module-qualified / imported globals
/// (via `SymbolId`), and module-path segments (via `ModuleId`, metel-core#1070)
/// uniformly, using the identity map rather than a text match.
#[must_use]
pub fn definition<'a>(
    resolution: &'a ResolutionMap,
    positions: &PositionIndex,
    names: &'a ResolvedNames,
    modules: &'a ModuleTable,
    filename: &str,
    byte_offset: usize,
) -> Option<DefinitionSite<'a>> {
    match positions.resolve(filename, byte_offset)? {
        PositionHit::ModuleSegment(id) => {
            let span = modules.get(id)?.decl_span.as_ref()?;
            Some(DefinitionSite {
                target: DefinitionTarget::Module(id),
                span,
            })
        }
        hit => {
            let binding = match hit {
                PositionHit::Definition(b) => b,
                PositionHit::Reference(rid) => resolution.references.get(&rid)?.binding()?,
                PositionHit::ModuleSegment(_) => unreachable!("handled above"),
            };
            let span = match binding {
                BindingId::Local(_) => &resolution.definitions.get(&binding)?.span,
                BindingId::Global(sym) => names.definitions.get(&sym)?,
            };
            Some(DefinitionSite {
                target: DefinitionTarget::Binding(binding),
                span,
            })
        }
    }
}

/// Every use site of the binding at `byte_offset` (find-references). Includes
/// uses only; the definition site is available from [`definition`]. Empty when
/// the position is not on a resolved binding.
#[must_use]
pub fn references<'a>(
    resolution: &ResolutionMap,
    positions: &'a PositionIndex,
    filename: &str,
    byte_offset: usize,
) -> Vec<&'a Span> {
    let Some(binding) = binding_at(resolution, positions, filename, byte_offset) else {
        return Vec::new();
    };
    let mut spans: Vec<&Span> = resolution
        .references_to(binding)
        .filter_map(|rid| positions.span_of(PositionHit::Reference(rid)))
        .collect();
    spans.sort_by_key(|s| (s.filename.clone(), s.start));
    spans
}

/// Return the innermost typed expression containing `byte_offset` in `filename`.
///
/// Offsets use the same UTF-8 byte coordinates stored by [`Span`]. Returns
/// `None` for whitespace, comments, declarations without typed bodies, and
/// generic function/closure bodies which deliberately remain untyped until
/// instantiation.
#[must_use]
pub fn expr_at<'a>(
    graph: &'a TypedModuleGraph,
    filename: &str,
    byte_offset: usize,
) -> Option<&'a TypedExpr> {
    graph.modules.iter().find_map(|module| {
        module
            .decls
            .iter()
            .find_map(|decl| decl_expr_at(decl, filename, byte_offset))
    })
}

/// Resolve a bare top-level / imported identifier reference at `byte_offset` to
/// its declaration, using the name resolver's span-keyed reference table.
///
/// This is the pre-#1050 query: it sees only bare global references. For
/// locals, module-qualified paths, and find-references, use [`definition`] /
/// [`references`], which consume the identity [`ResolutionMap`]
/// (metel-core#1050).
#[must_use]
pub fn definition_at<'a>(
    names: &'a ResolvedNames,
    filename: &str,
    byte_offset: usize,
) -> Option<Definition<'a>> {
    let (_, symbol_id) = names
        .references
        .iter()
        .filter(|(span, _)| contains(span, filename, byte_offset))
        .min_by_key(|(span, _)| span.end - span.start)?;
    let span = names.definitions.get(symbol_id)?;
    Some(Definition {
        symbol_id: *symbol_id,
        span,
    })
}

fn decl_expr_at<'a>(
    decl: &'a TypedDecl,
    filename: &str,
    byte_offset: usize,
) -> Option<&'a TypedExpr> {
    match decl {
        TypedDecl::Let(decl) => expr_at_expr(&decl.value, filename, byte_offset),
        TypedDecl::LetPattern { value, .. } => expr_at_expr(value, filename, byte_offset),
        TypedDecl::Mut(decl) => expr_at_expr(&decl.value, filename, byte_offset),
        TypedDecl::Fun(decl) => match &decl.body {
            FunBody::Typed(body) => block_expr_at(body, filename, byte_offset),
            FunBody::Generic(_) | FunBody::Native(_) => None,
        },
        TypedDecl::Impl(block) => block.methods.iter().find_map(|method| match &method.body {
            FunBody::Typed(body) => block_expr_at(body, filename, byte_offset),
            FunBody::Generic(_) | FunBody::Native(_) => None,
        }),
        TypedDecl::Stmt(stmt) => stmt_expr_at(stmt, filename, byte_offset),
        TypedDecl::Struct(_) | TypedDecl::Enum(_) | TypedDecl::Aspect(_) => None,
    }
}

fn block_expr_at<'a>(
    block: &'a TypedBlock,
    filename: &str,
    byte_offset: usize,
) -> Option<&'a TypedExpr> {
    block
        .stmts
        .iter()
        .find_map(|decl| decl_expr_at(decl, filename, byte_offset))
        .or_else(|| {
            block
                .tail
                .as_deref()
                .and_then(|expr| expr_at_expr(expr, filename, byte_offset))
        })
}

fn stmt_expr_at<'a>(
    stmt: &'a TypedStmt,
    filename: &str,
    byte_offset: usize,
) -> Option<&'a TypedExpr> {
    match stmt {
        TypedStmt::Expr(expr) => expr_at_expr(expr, filename, byte_offset),
        TypedStmt::While(stmt) => expr_at_expr(&stmt.condition, filename, byte_offset)
            .or_else(|| block_expr_at(&stmt.body, filename, byte_offset)),
        TypedStmt::For(stmt) => stmt
            .init
            .as_ref()
            .and_then(|init| match init {
                TypedForInit::Let(decl) => expr_at_expr(&decl.value, filename, byte_offset),
                TypedForInit::Mut(decl) => expr_at_expr(&decl.value, filename, byte_offset),
                TypedForInit::Expr(expr) => expr_at_expr(expr, filename, byte_offset),
            })
            .or_else(|| {
                stmt.condition
                    .as_ref()
                    .and_then(|expr| expr_at_expr(expr, filename, byte_offset))
            })
            .or_else(|| {
                stmt.step
                    .as_ref()
                    .and_then(|expr| expr_at_expr(expr, filename, byte_offset))
            })
            .or_else(|| block_expr_at(&stmt.body, filename, byte_offset)),
        TypedStmt::ForIn(stmt) => expr_at_expr(&stmt.iterable, filename, byte_offset)
            .or_else(|| block_expr_at(&stmt.body, filename, byte_offset)),
    }
}

fn expr_at_expr<'a>(
    expr: &'a TypedExpr,
    filename: &str,
    byte_offset: usize,
) -> Option<&'a TypedExpr> {
    let child = match expr {
        TypedExpr::Array(items, ..) => items
            .iter()
            .find_map(|item| expr_at_expr(item, filename, byte_offset)),
        TypedExpr::RecordLiteral { fields, spread, .. } => fields
            .iter()
            .find_map(|(_, value)| expr_at_expr(value, filename, byte_offset))
            .or_else(|| {
                spread
                    .as_ref()
                    .and_then(|(value, _)| expr_at_expr(value, filename, byte_offset))
            }),
        TypedExpr::StructLiteral { fields, .. } => fields
            .iter()
            .find_map(|(_, value)| expr_at_expr(value, filename, byte_offset)),
        TypedExpr::RepeatArray(value, ..)
        | TypedExpr::UnaryOp(_, value, ..)
        | TypedExpr::RefTemp { init: value, .. }
        | TypedExpr::FieldAccess { object: value, .. }
        | TypedExpr::Cast { expr: value, .. }
        | TypedExpr::SingletonCoerce { inner: value, .. }
        | TypedExpr::RowCoerce { inner: value, .. }
        | TypedExpr::DynCoerce { inner: value, .. } => expr_at_expr(value, filename, byte_offset),
        TypedExpr::BinOp(left, _, right, ..) => expr_at_expr(left, filename, byte_offset)
            .or_else(|| expr_at_expr(right, filename, byte_offset)),
        TypedExpr::Assign { target, value, .. } => place_expr_at(target, filename, byte_offset)
            .or_else(|| expr_at_expr(value, filename, byte_offset)),
        TypedExpr::Call { callee, args, .. } => expr_at_expr(callee, filename, byte_offset)
            .or_else(|| {
                args.iter()
                    .find_map(|arg| expr_at_expr(arg, filename, byte_offset))
            }),
        TypedExpr::MethodCall { receiver, args, .. } => {
            expr_at_expr(receiver, filename, byte_offset).or_else(|| {
                args.iter()
                    .find_map(|arg| expr_at_expr(arg, filename, byte_offset))
            })
        }
        TypedExpr::Index { object, index, .. } => expr_at_expr(object, filename, byte_offset)
            .or_else(|| expr_at_expr(index, filename, byte_offset)),
        TypedExpr::Match(match_expr) => expr_at_expr(&match_expr.scrutinee, filename, byte_offset)
            .or_else(|| {
                match_expr.arms.iter().find_map(|arm| {
                    arm.guard
                        .as_ref()
                        .and_then(|guard| expr_at_expr(guard, filename, byte_offset))
                        .or_else(|| block_expr_at(&arm.body, filename, byte_offset))
                })
            }),
        TypedExpr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => expr_at_expr(condition, filename, byte_offset)
            .or_else(|| block_expr_at(then_branch, filename, byte_offset))
            .or_else(|| {
                else_branch
                    .as_ref()
                    .and_then(|branch| block_expr_at(branch, filename, byte_offset))
            }),
        TypedExpr::Loop { body, .. } => block_expr_at(body, filename, byte_offset),
        TypedExpr::Closure {
            body,
            capture_inits,
            ..
        } => capture_inits
            .iter()
            .flatten()
            .find_map(|init| expr_at_expr(init, filename, byte_offset))
            .or_else(|| block_expr_at(body, filename, byte_offset)),
        TypedExpr::Return(return_expr) => return_expr
            .value
            .as_deref()
            .and_then(|value| expr_at_expr(value, filename, byte_offset)),
        TypedExpr::Break(break_expr) => break_expr
            .value
            .as_deref()
            .and_then(|value| expr_at_expr(value, filename, byte_offset)),
        TypedExpr::GenericClosure { capture_inits, .. } => capture_inits
            .iter()
            .flatten()
            .find_map(|init| expr_at_expr(init, filename, byte_offset)),
        TypedExpr::Literal(..)
        | TypedExpr::Ident(..)
        | TypedExpr::Path { .. }
        | TypedExpr::Continue(_) => None,
    };

    child.or_else(|| contains(expr.span(), filename, byte_offset).then_some(expr))
}

fn place_expr_at<'a>(
    place: &'a TypedPlace,
    filename: &str,
    byte_offset: usize,
) -> Option<&'a TypedExpr> {
    match place {
        TypedPlace::Deref { object, .. } => expr_at_expr(object, filename, byte_offset),
        TypedPlace::Field { object, .. } => place_expr_at(object, filename, byte_offset),
        TypedPlace::Index { object, index, .. } => place_expr_at(object, filename, byte_offset)
            .or_else(|| expr_at_expr(index, filename, byte_offset)),
        TypedPlace::Ident(_, _, _) => None,
    }
}

fn contains(span: &Span, filename: &str, byte_offset: usize) -> bool {
    span.filename == filename && span.start <= byte_offset && byte_offset < span.end
}

#[cfg(test)]
mod tests;
