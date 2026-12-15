//! RFC-0208: the row binder `<..R>`, lowered onto the row-parameter machinery right after a
//! declaration is parsed.
//!
//! A row binder is a row parameter (`GenericParam::is_row`) whose bare name stands for the row.
//! Two of its spellings parse straight into the existing forms: a bare tail (`.{ .x: f64, R }`,
//! `Handle.{ .fd, R }`, `..{ .x: f64, R }`) is a `RowTail` marked `bare`. The rest need to know
//! which names the declaration binds, which the grammar does not, so this pass rewrites them:
//!
//! - `Packet<R>`, a binder written as a generic argument, becomes the row argument `Packet<..R>`;
//! - an aspect bound on a binder, inline (`<..R: Display>`) or in a `where` clause
//!   (`where R: Display`), becomes the field-wise constraint `where ..R: Display`;
//! - a row-shape bound on a binder in a `where` clause moves onto the binder itself.
//!
//! It also reports the spellings that do not match the binder (row-binders legality-5): a binder
//! written where a type is expected (`v: R`), `..R` naming a binder, and a bare tail naming a
//! declared parameter that is not a binder. The pass is idempotent, so an `extend` block can run it
//! again over its methods with its own binders in scope.

use std::cell::RefCell;
use std::collections::HashSet;

use crate::data::ast::{
    Bound, BoundHead, FieldDef, FieldWiseConstraint, GenericParam, Param, RowTail, Span, TypeExpr,
    WhereClause,
};
use crate::data::error::{MetelError, ParseErrorCode};

/// The generic names in scope for one declaration: the row binders, and every declared name.
#[derive(Debug, Clone, Default)]
pub struct Scope {
    binders: HashSet<String>,
    declared: HashSet<String>,
    /// The binders an aspect declares, in its method signatures and default bodies: there `.{ Args }`
    /// is the aspect's argument itself, and no other spelling of the row is supported.
    aspect_rows: HashSet<String>,
    /// A method is lowered before its `extend` block's binders are known; an undeclared bare tail
    /// there may be one of them, so the block's own pass reports it instead.
    lenient: bool,
}

impl Scope {
    #[must_use]
    pub fn of(generics: &[GenericParam]) -> Self {
        Scope::default().with(generics)
    }

    /// The scope of a method's own generics, before its `extend` block's are known.
    #[must_use]
    pub fn of_method(generics: &[GenericParam]) -> Self {
        Scope {
            lenient: true,
            ..Scope::of(generics)
        }
    }

    /// The scope of an aspect method: the aspect's own parameters, then the method's.
    #[must_use]
    pub fn of_aspect_method(aspect: &[GenericParam], method: &[GenericParam]) -> Self {
        let mut outer = Scope::of(aspect);
        outer.aspect_rows.clone_from(&outer.binders);
        outer.with(method)
    }

    #[must_use]
    pub fn with(&self, generics: &[GenericParam]) -> Self {
        let mut scope = self.clone();
        for g in generics {
            scope.declared.insert(g.name.clone());
            scope.aspect_rows.remove(&g.name);
            if g.row_binder {
                scope.binders.insert(g.name.clone());
            } else {
                scope.binders.remove(&g.name);
            }
        }
        scope
    }
}

/// Lower an argument of a super-aspect entry, in the declaring aspect's scope. A row binder's bare
/// name passes the aspect's own record argument on, as `.{ Args }` does in its methods.
///
/// # Errors
///
/// A `P0001` parse error for a row-binder spelling that does not match its binder.
pub fn lower_super_argument(
    aspect: &[GenericParam],
    argument: &mut TypeExpr,
) -> Result<(), MetelError> {
    let scope = Scope::of_aspect_method(aspect, &[]);
    if matches!(argument, TypeExpr::Named(name, args, _) if args.is_empty() && scope.aspect_rows.contains(name))
    {
        return Ok(());
    }
    lower_type(&scope, argument, false)
}

/// Lower a declaration's own generic list and `where` clause: aspect bounds on a binder become
/// field-wise constraints, and a row-shape bound written in `where` moves onto the binder.
///
/// # Errors
///
/// A `P0001` parse error for a row-binder spelling that does not match its binder (row-binders
/// legality-5).
pub fn lower_generics_and_where(
    scope: &Scope,
    generics: &mut [GenericParam],
    where_clause: &mut Option<WhereClause>,
) -> Result<(), MetelError> {
    let mut field_wise = vec![];
    for g in generics.iter_mut().filter(|g| g.row_binder) {
        let (aspects, rows): (Vec<Bound>, Vec<Bound>) = std::mem::take(&mut g.bounds)
            .into_iter()
            .partition(|b| matches!(b.head, BoundHead::Aspect(_)));
        g.bounds = rows;
        if let Some(span) = aspects.first().map(|b| b.span.clone()) {
            field_wise.push(FieldWiseConstraint {
                var: g.name.clone(),
                bounds: aspects,
                span,
            });
        }
    }
    if let Some(wc) = where_clause.as_mut() {
        let mut kept = vec![];
        for mut c in std::mem::take(&mut wc.constraints) {
            if !scope.binders.contains(&c.name) {
                // RFC-0254: a row bound in `where` on a plain parameter makes it record-kinded,
                // as `where T: …` did.
                if c.bounds.iter().any(|b| b.row_bound().is_some()) {
                    c.is_record = true;
                    if let Some(g) = generics.iter_mut().find(|g| g.name == c.name && !g.is_row) {
                        g.is_record = true;
                    }
                }
                kept.push(c);
                continue;
            }
            let (aspects, rows): (Vec<Bound>, Vec<Bound>) = c
                .bounds
                .into_iter()
                .partition(|b| matches!(b.head, BoundHead::Aspect(_)));
            if let Some(span) = aspects.first().map(|b| b.span.clone()) {
                field_wise.push(FieldWiseConstraint {
                    var: c.name.clone(),
                    bounds: aspects,
                    span,
                });
            }
            if !rows.is_empty() {
                if let Some(g) = generics.iter_mut().find(|g| g.name == c.name) {
                    g.bounds.extend(rows);
                } else {
                    kept.push(crate::data::ast::WhereConstraint {
                        name: c.name,
                        is_record: false,
                        bounds: rows,
                    });
                }
            }
        }
        wc.constraints = kept;
        for eq in &mut wc.row_equations {
            for (_, ty) in &mut eq.fields {
                lower_type(scope, ty, false)?;
            }
        }
    }
    if !field_wise.is_empty() {
        where_clause
            .get_or_insert_with(|| WhereClause {
                constraints: vec![],
                row_equations: vec![],
                field_wise: vec![],
            })
            .field_wise
            .extend(field_wise);
    }
    Ok(())
}

/// Lower every type in a function's signature.
///
/// # Errors
///
/// A `P0001` parse error for a row-binder spelling that does not match its binder (row-binders
/// legality-5).
pub fn lower_signature(
    scope: &Scope,
    params: &mut [Param],
    return_type: &mut Option<TypeExpr>,
) -> Result<(), MetelError> {
    for p in params {
        if let Some(t) = p.type_ann.as_mut() {
            lower_type(scope, t, false)?;
        }
    }
    if let Some(t) = return_type.as_mut() {
        lower_type(scope, t, false)?;
    }
    Ok(())
}

/// Lower the types of a struct's or a variant's fields.
///
/// # Errors
///
/// A `P0001` parse error for a row-binder spelling that does not match its binder (row-binders
/// legality-5).
pub fn lower_fields(scope: &Scope, fields: &mut [FieldDef]) -> Result<(), MetelError> {
    for f in fields {
        lower_type(scope, &mut f.type_ann, false)?;
    }
    Ok(())
}

/// Lower one type. `in_arg` is set inside a nominal type's argument list, the one position where a
/// binder's bare name is its row.
///
/// # Errors
///
/// A `P0001` parse error for a row-binder spelling that does not match its binder (row-binders
/// legality-5).
pub fn lower_type(scope: &Scope, t: &mut TypeExpr, in_arg: bool) -> Result<(), MetelError> {
    match t {
        TypeExpr::Named(name, args, name_span) => {
            if args.is_empty() && scope.binders.contains(name.as_str()) {
                if in_arg {
                    if scope.aspect_rows.contains(name.as_str()) {
                        return Err(unsupported_aspect_row(name, &name_span.0));
                    }
                    let tail = RowTail {
                        var: Some(name.clone()),
                        span: name_span.0.clone(),
                        bare: true,
                    };
                    *t = TypeExpr::RowArg(tail);
                    return Ok(());
                }
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    format!(
                        "`{name}` is a row, not a type; write `.{{ {name} }}` for the record of that row"
                    ),
                    &name_span.0,
                ));
            }
            for a in args {
                lower_type(scope, a, true)?;
            }
        }
        TypeExpr::Record(fields) => {
            for (_, ty) in fields {
                lower_type(scope, ty, false)?;
            }
        }
        TypeExpr::OpenRecord(fields, tail) => {
            for (_, ty) in fields.iter_mut() {
                lower_type(scope, ty, false)?;
            }
            check_tail(scope, tail)?;
            if let Some(var) = tail.var.as_ref()
                && scope.aspect_rows.contains(var)
            {
                if !fields.is_empty() {
                    return Err(unsupported_aspect_row(var, &tail.span));
                }
                *t = TypeExpr::Named(var.clone(), vec![], tail.span.clone().into());
            }
        }
        TypeExpr::OpenRecordProjection { tail, .. } => {
            check_tail(scope, tail)?;
            if let Some(var) = tail.var.as_ref()
                && scope.aspect_rows.contains(var)
            {
                return Err(unsupported_aspect_row(var, &tail.span));
            }
        }
        TypeExpr::RowArg(tail) => {
            if let Some(var) = &tail.var
                && !tail.bare
                && scope.binders.contains(var.as_str())
            {
                return Err(dotted_binder(var, &tail.span));
            }
        }
        TypeExpr::RowArgLiteral(inner)
        | TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner) => lower_type(scope, inner, false)?,
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            for p in params {
                lower_type(scope, p, false)?;
            }
            if let Some(r) = return_type.as_mut() {
                lower_type(scope, r, false)?;
            }
        }
        TypeExpr::ImplAspect { bound, .. } | TypeExpr::DynAspect { bound, .. } => {
            lower_type(scope, bound, false)?;
        }
        TypeExpr::Projection { .. } | TypeExpr::RecordProjection { .. } => {}
    }
    Ok(())
}

fn check_tail(scope: &Scope, tail: &RowTail) -> Result<(), MetelError> {
    let Some(var) = &tail.var else {
        return Ok(());
    };
    if tail.bare {
        if !scope.declared.contains(var.as_str()) {
            if scope.lenient {
                return Ok(());
            }
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                format!(
                    "a label is dotted: write `.{var}`; a bare name here is a row binder, and `{var}` is not declared `<..{var}>`"
                ),
                &tail.span,
            ));
        }
        if !scope.binders.contains(var.as_str()) {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                format!(
                    "`{var}` is not a row binder; declare it `<..{var}>` to use its bare name as a row"
                ),
                &tail.span,
            ));
        }
    } else if scope.binders.contains(var.as_str()) {
        return Err(dotted_binder(var, &tail.span));
    }
    Ok(())
}

fn unsupported_aspect_row(var: &str, span: &Span) -> MetelError {
    MetelError::parse(
        ParseErrorCode::P0001,
        format!(
            "in an aspect, the row `{var}` is supported only as the whole record `.{{ {var} }}`"
        ),
        span,
    )
}

fn dotted_binder(var: &str, span: &Span) -> MetelError {
    MetelError::parse(
        ParseErrorCode::P0001,
        format!("`{var}` is already a row; write `{var}`, not `..{var}`"),
        span,
    )
}

/// RFC-0254 (row-extraction legality-3): a type parameter whose only uses are under `..` can never
/// be determined, since many types share one row. In a function, `types` are its value-parameter
/// types; in an `extend` block, its target and its aspect's arguments. A parameter a row
/// equation defines (`where R = .{ … }`) is determined by it.
///
/// # Errors
///
/// A `P0001` parse error naming the first such parameter, suggesting the row binder `<..R>`.
pub fn check_row_only_params(
    generics: &[GenericParam],
    where_clause: Option<&WhereClause>,
    types: &[&TypeExpr],
    span: &Span,
) -> Result<(), MetelError> {
    let defined = |name: &str| where_clause.is_some_and(|w| w.row_equation_for(name).is_some());
    for g in generics
        .iter()
        .filter(|g| g.is_row && !g.row_binder && !defined(&g.name))
    {
        if !types.iter().any(|t| mentions_as_type(t, &g.name)) {
            let name = &g.name;
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                format!(
                    "`{name}` is used only as a row (`..{name}`), so no argument can determine it; \
                     declare it a row binder, `<..{name}>`, and write its row `{name}`"
                ),
                span,
            ));
        }
    }
    Ok(())
}

/// Whether `name` occurs in `t` as a type (not only under `..`).
#[must_use]
pub fn mentions_as_type(t: &TypeExpr, name: &str) -> bool {
    match t {
        TypeExpr::Named(n, args, _) => n == name || args.iter().any(|a| mentions_as_type(a, name)),
        TypeExpr::Record(fields) | TypeExpr::OpenRecord(fields, _) => {
            fields.iter().any(|(_, ty)| mentions_as_type(ty, name))
        }
        TypeExpr::RowArgLiteral(inner)
        | TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner) => mentions_as_type(inner, name),
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            params.iter().any(|p| mentions_as_type(p, name))
                || return_type
                    .as_ref()
                    .is_some_and(|r| mentions_as_type(r, name))
        }
        TypeExpr::ImplAspect { bound, .. } | TypeExpr::DynAspect { bound, .. } => {
            mentions_as_type(bound, name)
        }
        TypeExpr::Projection { base, .. } => mentions_as_type(base, name),
        TypeExpr::RecordProjection { .. }
        | TypeExpr::OpenRecordProjection { .. }
        | TypeExpr::RowArg(_) => false,
    }
}

thread_local! {
    /// RFC-0253: the `extend` block's target while its methods are parsed, as the path and
    /// arguments `Self.{ … }` stands for (`Box<T>.{ .value }` in `extend<T> Box<T>`).
    static SELF_TARGET: RefCell<Option<(Vec<String>, Vec<TypeExpr>)>> = const { RefCell::new(None) };
    /// The binders of the declarations whose bodies are being parsed, innermost last.
    static BODY_SCOPES: RefCell<Vec<Scope>> = const { RefCell::new(Vec::new()) };
}

/// Parse a body with `generics` (added to the enclosing body's scope, an `extend` block's for a
/// method) in scope, so type annotations inside it lower their row binders.
///
/// # Errors
///
/// Whatever `parse` returns.
pub fn with_body_scope<T>(
    generics: &[GenericParam],
    parse: impl FnOnce() -> Result<T, MetelError>,
) -> Result<T, MetelError> {
    let scope = BODY_SCOPES.with(|s| {
        s.borrow().last().map_or_else(
            || Scope {
                lenient: true,
                ..Scope::of(generics)
            },
            |outer| outer.with(generics),
        )
    });
    with_scope(scope, parse)
}

/// Parse a body with exactly `scope` in force.
///
/// # Errors
///
/// Whatever `parse` returns.
pub fn with_scope<T>(
    scope: Scope,
    parse: impl FnOnce() -> Result<T, MetelError>,
) -> Result<T, MetelError> {
    BODY_SCOPES.with(|s| s.borrow_mut().push(scope));
    let result = parse();
    BODY_SCOPES.with(|s| s.borrow_mut().pop());
    result
}

/// Lower a type annotation written in a body against the enclosing declarations' binders.
///
/// # Errors
///
/// As [`lower_type`].
pub fn lower_body_type(ty: &mut TypeExpr) -> Result<(), MetelError> {
    let scope = BODY_SCOPES.with(|s| s.borrow().last().cloned());
    match scope {
        Some(scope) if !scope.binders.is_empty() => lower_type(&scope, ty, false),
        _ => Ok(()),
    }
}

/// Parse an `extend` block's members with `Self.{ … }` spelled as its nominal target (RFC-0253):
/// the residual keeps the target's type arguments.
///
/// # Errors
///
/// Whatever `parse` returns.
pub fn with_self_target<T>(
    target: Option<&TypeExpr>,
    parse: impl FnOnce() -> Result<T, MetelError>,
) -> Result<T, MetelError> {
    let named = match target {
        Some(TypeExpr::Named(name, args, _)) => {
            Some((name.split("::").map(str::to_string).collect(), args.clone()))
        }
        _ => None,
    };
    let previous = SELF_TARGET.with(|s| s.replace(named));
    let result = parse();
    SELF_TARGET.with(|s| *s.borrow_mut() = previous);
    result
}

/// `Self` as a projection base inside a nominal `extend` block: its target's path and arguments.
#[must_use]
pub fn self_projection_base() -> Option<(Vec<String>, Vec<TypeExpr>)> {
    SELF_TARGET.with(|s| s.borrow().clone())
}
