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
//! Each operand is lowered by what it is (RFC-0273 section 4): a function declared in a module is called by name,
//! a local is captured by value (`[a]`), and anything else, a call, a closure literal or a module-level `let` or
//! `var`, becomes a capture initializer `[compose$opN = operand]`, evaluated once when the chain is built.
//!
//! The parameter count of the first operand has to be known from syntax, because it is needed before types are: a
//! function declared in a module, a closure literal, an operand ascribed a function type (`(a: fun(i64): i64)`), or a
//! local whose declaration shows it: a parameter or `let` written with a function type, a `let` of a closure literal,
//! a function or another such local, an earlier chain, or a parameter whose type is a type parameter with a callable
//! bound (`f: F` with `F: Call<.{ .0: i64 }, i64>`, whose argument row gives the count). Another first operand, a local
//! whose type is only inferred or a call, is rejected with an error that says how to give it one (metel-core#2401).
//!
//! Where that declaration also writes the parameter types, the chain's closure is written with them, so a chain in a
//! generic body needs no annotation of its own (metel-core#2507).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::data::ast::{
    AssignTarget, Block, Bound, BoundHead, COMPOSE_MARKER, CaptureSpec, Decl, Expr, ForInit,
    GenericParam, Param, Pattern, Span, Stmt, TypeExpr, WhereClause,
};
use crate::data::error::MetelError;
use crate::data::types::{CallMultiplicity, CallMutation};
use crate::identity::symbols::{Namespace, SymbolId};
use crate::pipeline::name_resolution::name_resolver::ResolvedNames;
use crate::pipeline::parsing::module_loader::ModuleGraph;

/// Rewrite every `>->` chain in `graph` to the closure it means.
///
/// A chain whose first operand's parameter count is neither written in its declaration nor in `known` (the counts
/// inference found for the chains at those spans) is left as the call of the chain marker, and its span is returned.
///
/// # Errors
/// An error in a nested position that stops the walk; none is raised for a chain left unlowered.
pub(super) fn lower(
    graph: &mut ModuleGraph,
    names: &ResolvedNames,
    known: &HashMap<Span, usize>,
) -> Result<Vec<Span>, MetelError> {
    let mut arities: HashMap<SymbolId, Signature> = HashMap::new();
    let mut values = HashSet::new();
    for module in &graph.modules {
        for decl in &module.program.decls {
            let symbol = |name: &str| {
                names.symbols.get(&(
                    module.module_path.clone(),
                    Namespace::Value,
                    name.to_string(),
                ))
            };
            match decl {
                Decl::Fun(fun) => {
                    if let Some(id) = symbol(&fun.name) {
                        let mut signature = function_signature(&fun.generics, &fun.params);
                        signature.home = Some(module.module_path.clone());
                        arities.insert(*id, signature);
                    }
                }
                // A module-level value is read when the chain is built, not by name when it is called.
                Decl::Let(binding) => {
                    values.extend(symbol(&binding.name).copied());
                    // A module-level `let` of a closure literal, or written with a function type, has its count.
                    if let (Some(id), Some(mut signature)) = (
                        symbol(&binding.name),
                        written_signature(binding.type_ann.as_ref(), Some(&binding.value)),
                    ) {
                        signature.home = Some(module.module_path.clone());
                        arities.insert(*id, signature);
                    }
                }
                Decl::Mut(binding) => values.extend(symbol(&binding.name).copied()),
                _ => {}
            }
        }
    }
    let std_core = vec!["std".to_string(), "core".to_string()];
    let callable = ["Call", "CallMut", "CallOnce"]
        .iter()
        .filter_map(|name| {
            names
                .symbols
                .get(&(std_core.clone(), Namespace::Type, (*name).to_string()))
                .copied()
        })
        .collect();
    let walk = Lowering {
        names,
        arities: &arities,
        values: &values,
        known,
        callable,
        module: RefCell::new(Vec::new()),
        generics: RefCell::new(Vec::new()),
        pending: RefCell::new(Vec::new()),
        scopes: RefCell::new(vec![HashMap::new()]),
    };
    for module in &mut graph.modules {
        walk.module.replace(module.module_path.clone());
        for decl in &mut module.program.decls {
            walk.decl(decl)?;
        }
    }
    Ok(walk.pending.into_inner())
}

/// What the chain needs to know about its first operand before types exist: its parameter count, and its parameter
/// types when the declaration writes them. The types are written on the chain's closure, which a generic body needs
/// (a closure parameter there must be annotated, metel-core#2507).
#[derive(Clone)]
struct Signature {
    count: usize,
    params: Option<Vec<TypeExpr>>,
    /// The module a module-level declaration is in: its written types name things in that module's scope, so they
    /// are used only by a chain in the same module.
    home: Option<Vec<String>>,
}

impl Signature {
    fn count(count: usize) -> Self {
        Self {
            count,
            params: None,
            home: None,
        }
    }

    fn written(params: &[TypeExpr]) -> Self {
        Self {
            count: params.len(),
            params: Some(params.to_vec()),
            home: None,
        }
    }
}

/// A function's signature: its written parameter types, unless it is generic (they would name its own parameters).
fn function_signature(generics: &[GenericParam], params: &[Param]) -> Signature {
    let types: Option<Vec<TypeExpr>> = params.iter().map(|p| p.type_ann.clone()).collect();
    Signature {
        count: params.len(),
        params: types.filter(|_| generics.is_empty()),
        home: None,
    }
}

/// The type parameters one declaration introduces, each with its inline and `where` bounds.
type GenericLevel = Vec<(String, Vec<Bound>)>;

struct Lowering<'a> {
    names: &'a ResolvedNames,
    arities: &'a HashMap<SymbolId, Signature>,
    /// The module-level `let` and `var` bindings.
    values: &'a HashSet<SymbolId>,
    /// The parameter counts inference found for chains the declarations did not count, by the chain's span.
    known: &'a HashMap<Span, usize>,
    /// The standard library's callable aspects, `Call`, `CallMut` and `CallOnce`.
    callable: HashSet<SymbolId>,
    /// The module being lowered.
    module: RefCell<Vec<String>>,
    /// The type parameters in scope with their bounds, innermost declaration last.
    generics: RefCell<Vec<GenericLevel>>,
    /// The chains left unlowered, in the order they were met.
    pending: RefCell<Vec<Span>>,
    /// The locals in scope, innermost last, each with the parameter count its declaration shows, if it shows one. A
    /// name bound without a count still has an entry, so it hides a count from an outer binding of the same name.
    scopes: RefCell<Vec<HashMap<String, Option<Signature>>>>,
}

/// The signature a declaration shows: a written function type, else a closure literal (with its parameter types when
/// every one is written).
fn written_signature(annotation: Option<&TypeExpr>, value: Option<&Expr>) -> Option<Signature> {
    if let Some(TypeExpr::Fun { params, .. }) = annotation {
        return Some(Signature::written(params));
    }
    match value {
        Some(Expr::Closure { params, .. }) => Some(function_signature(&[], params)),
        Some(Expr::Ascribe {
            ann: TypeExpr::Fun { params, .. },
            ..
        }) => Some(Signature::written(params)),
        _ => None,
    }
}

/// The names a pattern binds.
fn pattern_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Binding(name, _) => out.push(name.clone()),
        Pattern::EnumVariant { fields, .. } | Pattern::Struct { fields, .. } => {
            out.extend(fields.iter().cloned());
        }
        Pattern::Record {
            fields,
            nested,
            rest_binding,
            ..
        } => {
            out.extend(fields.iter().cloned());
            for (_, inner) in nested {
                pattern_names(inner, out);
            }
            out.extend(rest_binding.iter().map(|(name, _)| name.clone()));
        }
        Pattern::Array { elems, rest, .. } => {
            for element in elems {
                pattern_names(element, out);
            }
            out.extend(rest.iter().map(|(name, _)| name.clone()));
        }
        Pattern::Wildcard(_) | Pattern::Literal(..) => {}
    }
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
const HELD_USE: usize = 5;
const PARAM: usize = 10;
const PARAM_USE: usize = 1000;

impl Lowering<'_> {
    fn push(&self) {
        self.scopes.borrow_mut().push(HashMap::new());
    }

    fn pop(&self) {
        self.scopes.borrow_mut().pop();
    }

    fn bind(&self, name: &str, signature: Option<Signature>) {
        if let Some(scope) = self.scopes.borrow_mut().last_mut() {
            scope.insert(name.to_string(), signature);
        }
    }

    fn bind_pattern(&self, pattern: &Pattern) {
        let mut names = Vec::new();
        pattern_names(pattern, &mut names);
        for name in names {
            self.bind(&name, None);
        }
    }

    fn bind_params(&self, params: &[Param]) {
        for param in params {
            let signature = written_signature(param.type_ann.as_ref(), None).or_else(|| {
                param
                    .type_ann
                    .as_ref()
                    .and_then(|ty| self.bound_signature(ty))
            });
            self.bind(&param.name, signature);
        }
    }

    /// The signature of a value whose type is a type parameter with a callable bound (`F: Call<.{ .0: i64 }, i64>`):
    /// the bound's argument row (RFC-0258 section 1, closures legality-3).
    fn bound_signature(&self, ty: &TypeExpr) -> Option<Signature> {
        let TypeExpr::Named(name, arguments, _) = ty else {
            return None;
        };
        if !arguments.is_empty() {
            return None;
        }
        let generics = self.generics.borrow();
        let bounds = generics
            .iter()
            .rev()
            .flat_map(|level| level.iter().rev())
            .find(|(parameter, _)| parameter == name)
            .map(|(_, bounds)| bounds)?;
        bounds.iter().find_map(|bound| {
            let BoundHead::Aspect(TypeExpr::Named(aspect, arguments, _)) = &bound.head else {
                return None;
            };
            if !self.is_callable_aspect(aspect) {
                return None;
            }
            let TypeExpr::Record(row) = arguments.first()? else {
                return None;
            };
            let types: Vec<TypeExpr> = row.iter().map(|(_, ty)| ty.clone()).collect();
            Some(Signature::written(&types))
        })
    }

    /// Whether `name`, as written in the module being lowered, is one of the standard callable aspects: the module's
    /// own declaration of that name, an explicit import, or else the prelude's.
    fn is_callable_aspect(&self, name: &str) -> bool {
        let module = self.module.borrow();
        let key = (module.clone(), Namespace::Type, name.to_string());
        if let Some(own) = self.names.symbols.get(&key) {
            return self.callable.contains(own);
        }
        if let Some(binding) = self
            .names
            .scopes
            .get(&*module)
            .and_then(|scope| scope.explicit.get(&(Namespace::Type, name.to_string())))
        {
            return self.callable.contains(&binding.symbol_id);
        }
        let std_core = vec!["std".to_string(), "core".to_string()];
        self.names
            .symbols
            .get(&(std_core, Namespace::Type, name.to_string()))
            .is_some_and(|symbol| self.callable.contains(symbol))
    }

    /// The signature of the local `name` in scope, if its declaration shows one.
    fn local_signature(&self, name: &str) -> Option<Signature> {
        self.scopes
            .borrow()
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .cloned()
            .flatten()
    }

    /// The signature of a module-level declaration, its written types only in its own module.
    fn module_signature(&self, symbol: SymbolId) -> Option<Signature> {
        let mut signature = self.arities.get(&symbol)?.clone();
        if signature
            .home
            .as_ref()
            .is_some_and(|home| *home != *self.module.borrow())
        {
            signature.params = None;
        }
        Some(signature)
    }

    /// The signature a `let` of `value` shows, once `value` has been lowered.
    fn value_signature(&self, annotation: Option<&TypeExpr>, value: &Expr) -> Option<Signature> {
        if let Some(signature) = written_signature(annotation, Some(value)) {
            return Some(signature);
        }
        let Expr::Ident(name, span) = value else {
            return None;
        };
        match self.names.references.get(span) {
            Some(symbol) => self.module_signature(*symbol),
            None => self.local_signature(name),
        }
    }

    /// A function body: its type parameters and parameters are in scope, then the block.
    fn function_body(&self, params: &[Param], body: &mut Block) -> Result<(), MetelError> {
        self.push();
        self.bind_params(params);
        let result = self.block(body);
        self.pop();
        result
    }

    /// A generic declaration's type parameters, with their inline and `where` bounds, in scope for `inner`.
    fn with_generics<T>(
        &self,
        generics: &[GenericParam],
        where_clause: Option<&WhereClause>,
        inner: impl FnOnce() -> T,
    ) -> T {
        let level = generics
            .iter()
            .map(|parameter| {
                let mut bounds = parameter.bounds.clone();
                if let Some(constraint) =
                    where_clause.and_then(|clause| clause.constraint_for(&parameter.name))
                {
                    bounds.extend(constraint.bounds.iter().cloned());
                }
                (parameter.name.clone(), bounds)
            })
            .collect();
        self.generics.borrow_mut().push(level);
        let result = inner();
        self.generics.borrow_mut().pop();
        result
    }

    fn decl(&self, decl: &mut Decl) -> Result<(), MetelError> {
        match decl {
            Decl::Fun(fun) => self.with_generics(&fun.generics, fun.where_clause.as_ref(), || {
                self.function_body(&fun.params, &mut fun.body)
            }),
            Decl::Impl(implementation) => self.with_generics(
                &implementation.generics,
                implementation.where_clause.as_ref(),
                || {
                    for method in &mut implementation.methods {
                        self.with_generics(&method.generics, method.where_clause.as_ref(), || {
                            self.function_body(&method.params, &mut method.body)
                        })?;
                    }
                    Ok(())
                },
            ),
            Decl::Aspect(aspect) => {
                for method in &mut aspect.methods {
                    if let Some(body) = method.default_body.as_mut() {
                        self.with_generics(&method.generics, None, || {
                            self.function_body(&method.params, body)
                        })?;
                    }
                }
                Ok(())
            }
            Decl::Let(binding) => {
                self.expr(&mut binding.value)?;
                let signature = self.value_signature(binding.type_ann.as_ref(), &binding.value);
                self.bind(&binding.name, signature);
                Ok(())
            }
            Decl::LetPattern(binding) => {
                self.expr(&mut binding.value)?;
                self.bind_pattern(&binding.pattern);
                Ok(())
            }
            Decl::Mut(binding) => {
                self.expr(&mut binding.value)?;
                let signature = self.value_signature(binding.type_ann.as_ref(), &binding.value);
                self.bind(&binding.name, signature);
                Ok(())
            }
            Decl::Stmt(stmt) => self.stmt(stmt),
            Decl::Struct(_) | Decl::Enum(_) | Decl::TypeAlias(_) => Ok(()),
        }
    }

    fn block(&self, block: &mut Block) -> Result<(), MetelError> {
        self.push();
        // A function declared in a block is in scope throughout it (RFC-0195).
        for decl in &block.stmts {
            if let Decl::Fun(fun) = decl {
                self.bind(
                    &fun.name,
                    Some(function_signature(&fun.generics, &fun.params)),
                );
            }
        }
        let result = self.block_items(block);
        self.pop();
        result
    }

    fn block_items(&self, block: &mut Block) -> Result<(), MetelError> {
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
                self.push();
                let result = self.for_loop(loop_stmt);
                self.pop();
                result
            }
            Stmt::ForIn(loop_stmt) => {
                self.expr(&mut loop_stmt.iterable)?;
                self.push();
                self.bind(&loop_stmt.binding, None);
                let result = self.block(&mut loop_stmt.body);
                self.pop();
                result
            }
        }
    }

    fn for_loop(&self, loop_stmt: &mut crate::data::ast::ForStmt) -> Result<(), MetelError> {
        match &mut loop_stmt.init {
            Some(ForInit::Let(binding)) => {
                self.expr(&mut binding.value)?;
                self.bind(&binding.name, None);
            }
            Some(ForInit::Mut(binding)) => {
                self.expr(&mut binding.value)?;
                self.bind(&binding.name, None);
            }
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
                    return self.chain_call(expr);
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
                    self.push();
                    self.bind_pattern(&arm.pattern);
                    let result = self
                        .exprs(arm.guard.iter_mut())
                        .and_then(|()| self.block(&mut arm.body));
                    self.pop();
                    result?;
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
            Expr::Loop { body, .. } => self.block(body)?,
            Expr::Closure { params, body, .. } => self.function_body(params, body)?,
            Expr::Return(returned) => self.exprs(returned.value.as_deref_mut())?,
            Expr::Break(broken) => self.exprs(broken.value.as_deref_mut())?,
        }
        Ok(())
    }

    /// A call of the chain marker: lower it to its closure, or leave it for the type check to count when the first
    /// operand's parameter count is not known yet.
    fn chain_call(&self, expr: &mut Expr) -> Result<(), MetelError> {
        let span = expr.span().clone();
        let Expr::Call { args, .. } = expr else {
            return Ok(());
        };
        // The operands of a chain may themselves hold chains: `(a >-> b) >-> c`.
        self.exprs(args.iter_mut())?;
        let Some(signature) = self.first_signature(&args[0], &span) else {
            self.pending.borrow_mut().push(span);
            return Ok(());
        };
        let Expr::Call { args, .. } = std::mem::replace(expr, Expr::UseDefaults(span.clone()))
        else {
            return Ok(());
        };
        *expr = self.chain(args, &span, &signature)?;
        Ok(())
    }

    /// One operand of a chain: what it is and how it reaches the closure. One that ends in `?` is a
    /// [`Expr::NamedArg`] named `?`.
    fn stage(&self, index: usize, operand: Expr) -> Stage {
        let (propagates, operand) = match operand {
            Expr::NamedArg { name, value, .. } if name == "?" => (true, *value),
            other => (false, other),
        };
        let how = match &operand {
            Expr::Ident(_, operand_span) => match self.names.references.get(operand_span) {
                None => Operand::Local,
                Some(symbol) if self.values.contains(symbol) => Operand::Evaluated,
                Some(_) => Operand::ByName,
            },
            _ => Operand::Evaluated,
        };
        let name = match &operand {
            Expr::Ident(name, _) => name.clone(),
            _ => format!("operand {}", index + 1),
        };
        Stage {
            name,
            how,
            index,
            propagates,
            operand,
        }
    }

    /// The closure a chain means. `operands` are the chain's operands in order.
    fn chain(
        &self,
        operands: Vec<Expr>,
        span: &Span,
        signature: &Signature,
    ) -> Result<Expr, MetelError> {
        let arity = signature.count;
        let stages = operands
            .into_iter()
            .enumerate()
            .map(|(index, operand)| self.stage(index, operand))
            .collect::<Vec<_>>();

        let params = (0..arity)
            .map(|index| Param {
                mutable: false,
                receiver: None,
                name: parameter_name(index),
                type_ann: signature
                    .params
                    .as_ref()
                    .and_then(|types| types.get(index).cloned()),
                default: None,
                span: added(span, PARAM + index),
            })
            .collect::<Vec<_>>();
        let mut captures: Vec<CaptureSpec> = Vec::new();
        let mut body: Option<Expr> = None;
        for stage in stages {
            let operand_span = stage.operand.span().clone();
            // A local used a second time is read again where the chain is built, so a value that is not `Copy`
            // is the ordinary use-after-move (RFC-0258 section 1) instead of one capture called twice.
            let how = if matches!(stage.how, Operand::Local)
                && captures.iter().any(|c| capture_name(c) == stage.name)
            {
                Operand::Evaluated
            } else {
                stage.how
            };
            let callee = match how {
                Operand::Local => {
                    captures.push(CaptureSpec::Owned {
                        name: stage.name.clone(),
                        span: added(&operand_span, CAPTURE),
                    });
                    stage.operand
                }
                Operand::ByName => stage.operand,
                Operand::Evaluated => {
                    // Evaluated once, when the chain is built, and called by the name no program can write.
                    let held = operand_name(stage.index);
                    captures.push(CaptureSpec::Init {
                        name: held.clone(),
                        value: Box::new(stage.operand),
                        span: added(&operand_span, CAPTURE),
                    });
                    Expr::Ident(held, added(&operand_span, HELD_USE))
                }
            };
            let arguments = match body.take() {
                None => (0..arity)
                    .map(|index| Expr::Ident(parameter_name(index), added(span, PARAM_USE + index)))
                    .collect(),
                Some(previous) => vec![previous],
            };
            let call = Expr::Call {
                callee: Box::new(callee),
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

    /// The parameter count of the chain's first operand: from its declaration (a function declared in a module, a
    /// closure literal, an ascription of a function type, or a local whose declaration shows one), else the count
    /// inference found for the chain at `span`.
    fn first_signature(&self, first: &Expr, span: &Span) -> Option<Signature> {
        let first = match first {
            Expr::NamedArg { name, value, .. } if name == "?" => value.as_ref(),
            other => other,
        };
        let written = match first {
            Expr::Closure { params, .. } => Some(function_signature(&[], params)),
            Expr::Ascribe {
                ann: TypeExpr::Fun { params, .. },
                ..
            } => Some(Signature::written(params)),
            Expr::Ident(name, operand_span) => match self.names.references.get(operand_span) {
                Some(symbol) => self.module_signature(*symbol),
                None => self.local_signature(name),
            },
            _ => None,
        };
        written.or_else(|| self.known.get(span).copied().map(Signature::count))
    }
}

/// How an operand reaches the closure the chain becomes.
#[derive(Clone, Copy)]
enum Operand {
    /// A local binding, captured by value.
    Local,
    /// A function resolved by name, never captured.
    ByName,
    /// Anything else: evaluated once when the chain is built, as a capture initializer.
    Evaluated,
}

struct Stage {
    name: String,
    how: Operand,
    /// The operand's place in the chain.
    index: usize,
    /// The operand ended in an unparenthesized `?`.
    propagates: bool,
    operand: Expr,
}

fn operand_name(index: usize) -> String {
    format!("compose$op{index}")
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
