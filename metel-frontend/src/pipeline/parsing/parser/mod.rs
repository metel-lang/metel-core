use pest::Parser;
use pest::iterators::Pairs;
use pest_derive::Parser;

use crate::data::ast::{
    AspectDecl, AspectMethod, AssignOp, AssignTarget, AssocTypeDecl, AssocTypeDef, BinOp, Block,
    Bound, BoundHead, BreakExpr, CaptureSpec, ClauseEntry, Decl, DeclClauses, DeriveMark, EnumDecl,
    ExportDecl, Expr, FieldDef, FieldWiseConstraint, FlowParam, ForInStmt, ForInit, ForStmt,
    FunDecl, GenericParam, ImplBlock, ImportDecl, ImportPath, ImportTree, LetDecl, LetPatternDecl,
    Literal, MatchArm, MatchExpr, MutDecl, NativeBinding, Param, PathRoot, Pattern, Polarity,
    Program, ReceiverKind, ReturnExpr, RowBound, RowBoundField, RowEquation, RowTail, Span, Stmt,
    StructDecl, TypeExpr, UnaryOp, VariantDef, Visibility, WhereClause, WhereConstraint, WhileStmt,
};
use crate::data::error::{MetelError, ParseErrorCode};
use crate::data::types::{CallMultiplicity, CallMutation, UseMultiplicity};
use crate::pipeline::parsing::row_binders;

#[derive(Parser)]
#[grammar = "grammar.pest"]
/// The pest grammar entry point. `pub` so migration/lint tooling can walk the
/// concrete parse tree (with token spans) that the AST throws away — e.g. the
/// RFC-0136 `=` → `:=` rewriter in `examples/`.
pub struct MetelParser;

/// Parse a Metel source string into an untyped AST.
///
/// # Errors
/// Returns an error if `source` does not conform to the Metel grammar.
// arch-implements: ["arch.parsing.requirement-3"]
pub fn parse(source: &str, filename: &str) -> Result<Program, MetelError> {
    // metel-core#1232: every `Span::of` call below resolves its line/column
    // through this precomputed index instead of `pest::Position::line_col`'s
    // own from-the-start-of-the-file scan -- see `with_line_index`'s doc.
    crate::data::ast::with_line_index(source, || parse_inner(source, filename))
}

fn parse_inner(source: &str, filename: &str) -> Result<Program, MetelError> {
    let mut pairs = MetelParser::parse(Rule::program, source).map_err(|e| {
        let (start, end) = match e.location {
            pest::error::InputLocation::Pos(p) => (p, p),
            pest::error::InputLocation::Span((s, e)) => (s, e),
        };
        let (line, col) = match &e.line_col {
            pest::error::LineColLocation::Pos((l, c))
            | pest::error::LineColLocation::Span((l, c), _) => (*l as u32, *c as u32),
        };
        MetelError::ParseError {
            code: ParseErrorCode::P0001,
            message: removed_field_wise_keyword(source, start).map_or_else(
                || {
                    public_binding_keyword(source, start).map_or_else(
                        || {
                            legacy_record_brace(source, start).map_or_else(
                                || e.variant.to_string(),
                                ToString::to_string,
                            )
                        },
                        |keyword| {
                            format!(
                                "`pub` is not valid on `{keyword}`: top-level bindings are private; to export a function, write `pub fun` with its parameter and return types"
                            )
                        },
                    )
                },
                |keyword| format!("`{keyword}` was removed; write `where ..R: A`"),
            ),
            start,
            end,
            filename: filename.to_string(),
            line,
            col,
            source_line: Some(e.line().to_string()),
        }
    })?;

    parse_program(&mut pairs, filename)
}

/// RFC-0225: an anonymous record opens with `.{`. Where the grammar fails at a bare `{` that is followed by
/// a dotted label (`{ .x = 1 }`, `{ .x: i64 }`, `{ ..R }`, `{ !.token }`), no block could continue there, so the
/// old record form is named with its fix. A bare `{}` is not diagnosed: it is a valid block, and a missed
/// empty-record site cannot be told from one.
fn legacy_record_brace(source: &str, offset: usize) -> Option<&'static str> {
    let rest = source.get(offset..)?.strip_prefix('{')?;
    // The introducers `!{` and `..{` are contiguous: name the gap, not a missing dot (a dot would make `!.{`).
    let before = source.get(..offset)?.trim_end();
    if before.ends_with('!') {
        return Some(
            "a whole-row negative bound is written `!{ ... }` with no space between `!` and `{` (RFC-0225)",
        );
    }
    if before.ends_with("..") && !before.ends_with("...") {
        return Some(
            "a literal-row argument is written `..{ ... }` with no space between `..` and `{` (RFC-0225)",
        );
    }
    let rest = rest.trim_start();
    let dotted = rest.starts_with("..") || rest.starts_with("!.") || {
        let mut chars = rest.chars();
        chars.next() == Some('.')
            && chars
                .next()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
    };
    dotted.then_some(
        "an anonymous record is written `.{ ... }`: insert a `.` before this `{` (RFC-0225)",
    )
}

/// RFC-0193 §3: `pub` is valid on `struct`, `enum`, `fun` and `aspect` only. At the grammar's
/// error site, `pub let` / `pub var` is named for what it is, with the fix, instead of the
/// bare list of tokens the grammar expected.
fn public_binding_keyword(source: &str, offset: usize) -> Option<&'static str> {
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    // The failure sits either at the `pub` token (nothing after it could continue the declaration)
    // or just after it; either way the binding keyword is the next word.
    let rest = source.get(offset..)?;
    let after_pub = if let Some(after) = rest.strip_prefix("pub")
        && !after.starts_with(is_word)
    {
        after
    } else {
        let before = source.get(..offset)?.trim_end();
        let word_start = before.rfind(|ch: char| !is_word(ch));
        if &before[word_start.map_or(0, |i| i + 1)..] != "pub" {
            return None;
        }
        rest
    };
    let rest = after_pub.trim_start();
    for keyword in ["let", "var"] {
        if let Some(after) = rest.strip_prefix(keyword)
            && !after.starts_with(is_word)
        {
            return Some(keyword);
        }
    }
    None
}

/// Classify the two removed bound spellings only at the grammar's error site.
/// They are absent from the grammar, so valid identifiers named `all` or `each`
/// retain their ordinary meaning in other positions.
fn removed_field_wise_keyword(source: &str, offset: usize) -> Option<&'static str> {
    let mut rest = source.get(offset..)?.trim_start();
    if let Some(after) = rest.strip_prefix("where") {
        rest = after.trim_start();
    } else if let Some(after) = rest.strip_prefix(',') {
        rest = after.trim_start();
    }
    let (keyword, after) = if let Some(after) = rest.strip_prefix("all") {
        ("all", after)
    } else {
        let after = rest.strip_prefix("each")?;
        ("each", after)
    };
    if after.starts_with(|ch: char| ch.is_alphanumeric() || ch == '_') {
        return None;
    }
    let rest = after
        .trim_start()
        .strip_prefix("..")
        .unwrap_or(after.trim_start());
    let rest = rest.trim_start();
    let name_len = rest
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    if name_len == 0 || !rest.as_bytes()[0].is_ascii_alphabetic() && rest.as_bytes()[0] != b'_' {
        return None;
    }
    rest.get(name_len..)?
        .trim_start()
        .starts_with(':')
        .then_some(keyword)
}

fn parse_program(pairs: &mut Pairs<Rule>, filename: &str) -> Result<Program, MetelError> {
    let program_pair = pairs
        .next()
        .ok_or_else(|| MetelError::internal("parse_program: no program rule from pest"))?;
    if program_pair.as_rule() != Rule::program {
        return Err(MetelError::internal(
            "parse_program: first rule is not program",
        ));
    }
    let mut imports = Vec::new();
    let mut exports = Vec::new();
    let mut decls = Vec::new();
    for pair in program_pair.into_inner() {
        match pair.as_rule() {
            Rule::import_decl => imports.push(parse_import_decl(pair, filename)?),
            Rule::export_decl => exports.push(parse_export_decl(pair, filename)?),
            Rule::decl => decls.extend(parse_decl(pair, filename)?),
            _ => {}
        }
    }
    Ok(Program {
        imports,
        exports,
        decls,
    })
}

fn parse_import_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<ImportDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let path_pair = pair
        .into_inner()
        .next()
        .ok_or_else(|| MetelError::internal("import_decl: expected import path"))?;
    Ok(ImportDecl {
        path: parse_import_path(path_pair)?,
        span,
    })
}

fn parse_export_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<ExportDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let path_pair = pair
        .into_inner()
        .next()
        .ok_or_else(|| MetelError::internal("export_decl: expected import path"))?;
    Ok(ExportDecl {
        path: parse_import_path(path_pair)?,
        span,
    })
}

fn parse_import_path(pair: pest::iterators::Pair<Rule>) -> Result<ImportPath, MetelError> {
    let mut inner = pair.into_inner();
    let root_pair = inner
        .next()
        .ok_or_else(|| MetelError::internal("import_path: expected path root"))?;
    let tree_pair = inner
        .next()
        .ok_or_else(|| MetelError::internal("import_path: expected import tree"))?;
    Ok(ImportPath {
        root: parse_path_root(root_pair)?,
        tree: parse_import_tree(tree_pair)?,
    })
}

fn parse_path_root(pair: pest::iterators::Pair<Rule>) -> Result<PathRoot, MetelError> {
    match pair.as_rule() {
        Rule::path_root => {
            let inner = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("path_root: expected inner root"))?;
            parse_path_root(inner)
        }
        Rule::root_kw => Ok(PathRoot::Root),
        Rule::std_kw => Ok(PathRoot::Std),
        Rule::self_kw => Ok(PathRoot::Self_),
        Rule::super_kw => Ok(PathRoot::Super),
        Rule::ident => Ok(PathRoot::Name(pair.as_str().to_string())),
        r => Err(MetelError::internal(format!(
            "path_root: unexpected rule {r:?}"
        ))),
    }
}

fn parse_import_tree(pair: pest::iterators::Pair<Rule>) -> Result<ImportTree, MetelError> {
    if pair.as_str().trim() == "*" {
        return Ok(ImportTree::Glob);
    }
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("import_tree: expected import item"))?;
    match first.as_rule() {
        Rule::ident => {
            let name = first.as_str().to_string();
            match inner.next() {
                Some(second) if second.as_rule() == Rule::ident => Ok(ImportTree::Name {
                    name,
                    alias: Some(second.as_str().to_string()),
                }),
                Some(second) if second.as_rule() == Rule::import_tree => Ok(ImportTree::Path {
                    name,
                    tree: Box::new(parse_import_tree(second)?),
                }),
                Some(second) => Err(MetelError::internal(format!(
                    "import_tree: unexpected rule after name {:?}",
                    second.as_rule()
                ))),
                None => Ok(ImportTree::Name { name, alias: None }),
            }
        }
        Rule::import_item => {
            // Group opening item — collect all import_items as a Group
            let first_tree = parse_import_item(first)?;
            let mut trees = vec![first_tree];
            for p in inner {
                if p.as_rule() == Rule::import_item {
                    trees.push(parse_import_item(p)?);
                }
            }
            Ok(ImportTree::Group(trees))
        }
        r => Err(MetelError::internal(format!(
            "import_tree: unexpected rule {r:?}"
        ))),
    }
}

fn parse_import_item(pair: pest::iterators::Pair<Rule>) -> Result<ImportTree, MetelError> {
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("import_item: expected name"))?
        .as_str()
        .to_string();
    let alias = inner.next().map(|p| p.as_str().to_string());
    Ok(ImportTree::Name { name, alias })
}

fn parse_decl(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Vec<Decl>, MetelError> {
    // `decl` has exactly one child
    let inner = pair
        .into_inner()
        .next()
        .ok_or_else(|| MetelError::internal("decl: missing inner rule"))?;
    if inner.as_rule() == Rule::impl_block {
        return Ok(parse_impl_block(inner, filename)?
            .into_iter()
            .map(Decl::Impl)
            .collect());
    }
    // The impls a declaration's clauses stand for are written after name resolution, which can read the
    // aspect declarations (`pipeline::clause_expansion`, RFC-0207).
    Ok(vec![parse_single_decl(inner, filename)?])
}

fn parse_single_decl(
    inner: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Decl, MetelError> {
    match inner.as_rule() {
        Rule::let_decl => Ok(Decl::Let(parse_let_decl(inner, filename)?)),
        Rule::let_mut_decl => Ok(Decl::Mut(parse_mut_decl(inner, filename)?)),
        Rule::fun_decl => Ok(Decl::Fun(parse_fun_decl(inner, filename, false)?)),
        Rule::struct_decl => Ok(Decl::Struct(parse_struct_decl(inner, filename)?)),
        Rule::record_decl => Err(retired_record_declaration(inner, filename)),
        Rule::enum_decl => Ok(Decl::Enum(parse_enum_decl(inner, filename)?)),
        Rule::aspect_decl => Ok(Decl::Aspect(parse_aspect_decl(inner, filename)?)),
        Rule::type_alias => Ok(Decl::TypeAlias(parse_type_alias(inner, filename)?)),
        Rule::stmt => Ok(Decl::Stmt(Box::new(parse_stmt(inner, filename)?))),
        r => Err(MetelError::internal(format!("decl: unexpected rule {r:?}"))),
    }
}

fn parse_let_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<LetDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("let_decl: expected identifier"))?
        .as_str()
        .to_string();
    let (type_ann, value) = parse_opt_type_then_expr(&mut inner, filename)?;
    Ok(LetDecl {
        name,
        type_ann,
        value,
        span,
    })
}

fn parse_mut_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<MutDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("mut_decl: expected identifier"))?;
    let name = if first.as_rule() == Rule::mut_kw {
        inner
            .next()
            .ok_or_else(|| MetelError::internal("mut_decl: expected identifier after var"))?
            .as_str()
            .to_string()
    } else {
        first.as_str().to_string()
    };
    let (type_ann, value) = parse_opt_type_then_expr(&mut inner, filename)?;
    Ok(MutDecl {
        name,
        type_ann,
        value,
        span,
    })
}

/// Shared helper: parse `(":" type_expr)? expr` from a pair iterator.
fn parse_opt_type_then_expr(
    inner: &mut pest::iterators::Pairs<Rule>,
    filename: &str,
) -> Result<(Option<TypeExpr>, Expr), MetelError> {
    let next = inner
        .next()
        .ok_or_else(|| MetelError::internal("expected type annotation or expression"))?;
    match next.as_rule() {
        Rule::type_expr => {
            let mut ty = parse_type_expr(next, filename)?;
            row_binders::lower_body_type(&mut ty)?;
            let type_ann = Some(ty);
            let expr_pair = inner
                .next()
                .ok_or_else(|| MetelError::internal("expected expression after type annotation"))?;
            let value = parse_expr(expr_pair, filename)?;
            Ok((type_ann, value))
        }
        Rule::expr => Ok((None, parse_expr(next, filename)?)),
        r => Err(MetelError::internal(format!(
            "expected type_expr or expr, got {r:?}"
        ))),
    }
}

/// RFC-0121: an open-row-tailed parameter is grammar-legal in a method's or a
/// native function's param list too (`fun_decl_param`, reached from
/// `extend_impl_braced` and `native_attr?` alike). Free and native functions,
/// plus instance methods, support the record-tail form (`.{ .x: f64, ..R }`):
/// its row bound and record kind travel on their schemes, checked at the call
/// site by `check_scheme_bounds`. Everything else is rejected explicitly here
/// rather than silently mishandled downstream (LIMIT-TYPES-001):
/// - a static method (no receiver): static methods register under a joined,
///   name-keyed path that carries none of the scheme's bound data;
/// - the residual-projection form (`Handle.{ fd, ..R }`) on any method: its
///   constraint lives in a name-keyed side table methods don't have.
fn reject_open_record_param_outside_free_fun(
    params: &[Param],
    is_method: bool,
    span: &Span,
) -> Result<(), MetelError> {
    if !is_method {
        return Ok(());
    }
    let has_receiver = params.first().is_some_and(|p| p.receiver.is_some());
    let unsupported = |t: &TypeExpr| match t {
        TypeExpr::OpenRecord(..) => is_method && !has_receiver,
        TypeExpr::OpenRecordProjection { .. } => true,
        _ => false,
    };
    let Some(open_record_param) = params
        .iter()
        .find(|p| p.type_ann.as_ref().is_some_and(unsupported))
    else {
        return Ok(());
    };
    let row_var = open_record_param
        .type_ann
        .as_ref()
        .and_then(|t| match t {
            TypeExpr::OpenRecord(_, tail) | TypeExpr::OpenRecordProjection { tail, .. } => {
                tail.var.as_deref()
            }
            _ => None,
        })
        .unwrap_or("");
    let (kind, hint) = if has_receiver {
        (
            "a method's",
            "a method only supports the record-tail form (`.{ .x, ..R }`), not `Handle.{ .fd, ..R }`",
        )
    } else {
        (
            "a static method's",
            "only a plain free function's or an instance method's parameters support it today",
        )
    };
    Err(MetelError::parse(
        ParseErrorCode::P0001,
        format!(
            "an open row tail (`..{row_var}`) is not yet supported on {kind} parameter \
             `{}` -- {hint}",
            open_record_param.name
        ),
        span,
    ))
}

fn parse_fun_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
    is_method: bool,
) -> Result<FunDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner().peekable();

    // Optional `native(@…)` host-binding attribute.
    let mut native = None;
    if inner.peek().map(pest::iterators::Pair::as_rule) == Some(Rule::native_attr) {
        let attr = inner.next().unwrap();
        let attr_span = Span::of(&attr, filename);
        let path_pair = attr
            .into_inner()
            .find(|p| p.as_rule() == Rule::native_path)
            .ok_or_else(|| MetelError::internal("native_attr: expected native_path"))?;
        let key_path = path_pair.as_str().split('.').map(str::to_string).collect();
        native = Some(NativeBinding {
            key_path,
            span: attr_span,
        });
    }

    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("fun_decl: expected function name"))?;
    let (visibility, name) = if first.as_rule() == Rule::pub_kw {
        let n = inner
            .next()
            .ok_or_else(|| MetelError::internal("fun_decl: expected name after pub"))?
            .as_str()
            .to_string();
        (Visibility::Public, n)
    } else {
        (Visibility::Private, first.as_str().to_string())
    };
    let mut generics = vec![];
    let mut where_clause = None;
    let mut params = vec![];
    let mut return_type = None;
    let mut body = None;
    let row_uses = row_uses_of(inner.clone());
    for p in inner {
        match p.as_rule() {
            Rule::generic_params => generics = parse_generic_params(p, filename, &row_uses)?,
            Rule::where_clause => where_clause = Some(parse_where_clause(p, filename)?),
            Rule::fun_decl_param_list => params = parse_param_list(p, filename)?,
            Rule::type_expr => return_type = Some(parse_type_expr(p, filename)?),
            Rule::block => {
                body = Some(row_binders::with_body_scope(&generics, || {
                    parse_block(p, filename)
                })?);
            }
            _ => {}
        }
    }

    reject_open_record_param_outside_free_fun(&params, is_method, &span)?;

    // A native function has no block body (`;`); other functions require one.
    let body = match (native.is_some(), body) {
        (true, Some(_)) => {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                "a `native` function must not have a body block",
                &span,
            ));
        }
        (true, None) => empty_block(&span),
        (false, Some(b)) => b,
        (false, None) => {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                "function requires a body block",
                &span,
            ));
        }
    };

    let scope = if is_method {
        row_binders::Scope::of_method(&generics)
    } else {
        row_binders::Scope::of(&generics)
    };
    row_binders::lower_generics_and_where(&scope, &mut generics, &mut where_clause)?;
    row_binders::lower_signature(&scope, &mut params, &mut return_type)?;
    let signature: Vec<&TypeExpr> = params.iter().filter_map(|p| p.type_ann.as_ref()).collect();
    row_binders::check_row_only_params(&generics, where_clause.as_ref(), &signature, &span)?;
    if native.is_some() && params.iter().any(|p| p.default.is_some()) {
        return Err(MetelError::not_implemented(
            "a default value on a parameter of a `native` function (RFC-0248, metel-core#2352)",
        ));
    }
    let body = with_default_prologue(&name, &params, body)?;
    Ok(FunDecl {
        visibility,
        name,
        generics,
        where_clause,
        params,
        return_type,
        native,
        body,
        span,
    })
}

/// RFC-0248: the callee applies its own defaults. For each parameter `p: T := default`, in order, the
/// body starts with `let p: T := if (absent(&p)) { default } else { p };`, so a default is checked,
/// resolved and moved exactly like code at the top of the body: in the scope of the parameters, with
/// each earlier parameter already completed. A default that names a later parameter is rejected here,
/// since the prologue would otherwise see that parameter's argument.
fn with_default_prologue(
    fun: &str,
    params: &[Param],
    mut body: Block,
) -> Result<Block, MetelError> {
    let mut prologue = Vec::new();
    for (index, param) in params.iter().enumerate() {
        let Some(default) = &param.default else {
            continue;
        };
        let later: Vec<&str> = params[index + 1..]
            .iter()
            .map(|p| p.name.as_str())
            .collect();
        let mut later_use: Option<(String, Span)> = None;
        crate::data::decl_walk::for_each_expression_in_expr(default, &mut |expr| {
            if let Expr::Ident(used, used_span) = expr
                && later_use.is_none()
                && later.contains(&used.as_str())
            {
                later_use = Some((used.clone(), used_span.clone()));
            }
        });
        if let Some((used, used_span)) = later_use {
            return Err(MetelError::type_error(
                crate::data::error::TypeErrorCode::T0003,
                format!(
                    "the default of `{}` names `{used}`, a later parameter of `{fun}`; a default sees \
                     only the parameters declared before it",
                    param.name
                ),
                &used_span,
            ));
        }
        // Every prologue node needs a span of its own: identity and construction key bindings and
        // references by span, so reusing the default's span would make `h := w`'s `let h` the binding
        // `w` resolves to. Within the parameter's text, a prefix `[start, start + k)` or a suffix
        // `[start + k, end)` (0 < k) is no real node's span: the parameter's own span is the whole
        // text, and its type and default start later and end earlier or at the end.
        let prefix = |k: usize| inner_span(&param.span, 0, k);
        let suffix = |k: usize| inner_span(&param.span, k, param.span.end - param.span.start);
        let read = || Expr::Ident(param.name.clone(), prefix(1));
        let absent = Expr::ParamAbsent {
            operand: Box::new(Expr::UnaryOp(UnaryOp::Ref, Box::new(read()), prefix(2))),
            span: prefix(3),
        };
        let value = Expr::If {
            condition: Box::new(absent),
            then_branch: Block {
                stmts: Vec::new(),
                tail: Some(Box::new(default.clone())),
                span: suffix(2),
            },
            else_branch: Some(Block {
                stmts: Vec::new(),
                tail: Some(Box::new(read())),
                span: suffix(3),
            }),
            span: suffix(1),
        };
        prologue.push(Decl::Let(LetDecl {
            name: param.name.clone(),
            type_ann: param.type_ann.clone(),
            value,
            span: prefix(4),
        }));
    }
    if !prologue.is_empty() {
        prologue.append(&mut body.stmts);
        body.stmts = prologue;
    }
    Ok(body)
}

/// Add `method` to an aspect's methods, followed by its defaults companion when it declares defaults.
fn push_with_companion(
    methods: &mut Vec<AspectMethod>,
    method: AspectMethod,
) -> Result<(), MetelError> {
    let companion = defaults_companion_method(&method)?;
    methods.push(method);
    methods.extend(companion);
    Ok(())
}

/// RFC-0248: the hidden aspect method that applies `method`'s defaults, when it declares any (see
/// [`crate::data::ast::DEFAULTS_COMPANION_SUFFIX`]). Its default body is the defaults prologue followed by
/// the call of `method` with every parameter, so the defaults are resolved once, in the aspect's scope,
/// and each implementation receives the completed argument list.
///
/// Its nodes need spans of their own, because identity keys bindings by span: each parameter's span is
/// widened past the written parameter, so its binding and its prologue's spans differ from the written
/// method's, and the call's nodes take short prefixes of the method's span.
fn defaults_companion_method(method: &AspectMethod) -> Result<Option<AspectMethod>, MetelError> {
    if !method.params.iter().any(|p| p.default.is_some()) {
        return Ok(None);
    }
    let name = crate::data::ast::defaults_companion(&method.name);
    let widened = |span: &Span, by: usize| Span {
        end: span.end + by,
        ..span.clone()
    };
    // The companion declares the method's own generic parameters again; identity keys a written
    // type name by its span, so every type the companion writes gets a span of its own too.
    let retyped = |ty: &TypeExpr| {
        let mut ty = ty.clone();
        widen_type_spans(&mut ty, 100);
        ty
    };
    let params: Vec<Param> = method
        .params
        .iter()
        .map(|p| Param {
            span: widened(&p.span, 100),
            type_ann: p.type_ann.as_ref().map(retyped),
            ..p.clone()
        })
        .collect();
    let generics: Vec<GenericParam> = method
        .generics
        .iter()
        .map(|g| {
            let mut g = g.clone();
            for bound in &mut g.bounds {
                if let crate::data::ast::BoundHead::Aspect(head) = &mut bound.head {
                    widen_type_spans(head, 100);
                }
                for (_, ty) in &mut bound.assoc_bindings {
                    widen_type_spans(ty, 100);
                }
            }
            g
        })
        .collect();
    let args: Vec<Expr> = params
        .iter()
        .filter(|p| p.receiver.is_none())
        .map(|p| Expr::Ident(p.name.clone(), widened(&p.span, 1)))
        .collect();
    let at = |k: usize| inner_span(&method.span, 0, k);
    let call = if params.iter().any(|p| p.receiver.is_some()) {
        Expr::MethodCall {
            receiver: Box::new(Expr::Ident("self".to_string(), at(3))),
            input_first: false,
            method: method.name.clone(),
            type_args: Vec::new(),
            args,
            span: at(2),
        }
    } else {
        // An aspect function without a receiver is called through the implementing type, which
        // each implementation's copy of this body names (`crate::data::ast::with_impl_type`).
        Expr::Call {
            callee: Box::new(Expr::Path(
                vec![
                    crate::data::ast::IMPL_TYPE_SEGMENT.to_string(),
                    method.name.clone(),
                ],
                vec![at(3), at(5)],
                at(6),
            )),
            input_first: false,
            type_args: Vec::new(),
            args,
            span: at(2),
        }
    };
    let body = Block {
        stmts: Vec::new(),
        tail: Some(Box::new(call)),
        span: at(1),
    };
    let body = with_default_prologue(&method.name, &params, body)?;
    Ok(Some(AspectMethod {
        name,
        generics,
        params,
        return_type: method.return_type.as_ref().map(retyped),
        default_body: Some(body),
        span: at(4),
    }))
}

/// Move the end of every span written in `ty` `by` bytes later (see [`defaults_companion_method`]).
fn widen_type_spans(ty: &mut TypeExpr, by: usize) {
    let widen = |span: &mut Span| span.end += by;
    match ty {
        TypeExpr::Named(_, args, name_span) => {
            widen(&mut name_span.0);
            for a in args.iter_mut() {
                widen_type_spans(a, by);
            }
        }
        TypeExpr::Record(fields) => {
            for (_, t) in fields.iter_mut() {
                widen_type_spans(t, by);
            }
        }
        TypeExpr::OpenRecord(fields, tail) => {
            for (_, t) in fields.iter_mut() {
                widen_type_spans(t, by);
            }
            widen(&mut tail.span);
        }
        TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner)
        | TypeExpr::RowArgLiteral(inner) => widen_type_spans(inner, by),
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            for p in params.iter_mut() {
                widen_type_spans(p, by);
            }
            if let Some(ret) = return_type {
                widen_type_spans(ret, by);
            }
        }
        TypeExpr::ImplAspect { bound, span, .. } | TypeExpr::DynAspect { bound, span, .. } => {
            widen(span);
            widen_type_spans(bound, by);
        }
        TypeExpr::Projection { base, span, .. } => {
            widen(span);
            widen_type_spans(base, by);
        }
        TypeExpr::RecordProjection { args, span, .. } => {
            widen(span);
            for a in args.iter_mut() {
                widen_type_spans(a, by);
            }
        }
        TypeExpr::OpenRecordProjection {
            args, tail, span, ..
        } => {
            widen(span);
            widen(&mut tail.span);
            for a in args.iter_mut() {
                widen_type_spans(a, by);
            }
        }
        TypeExpr::RowArg(tail) => widen(&mut tail.span),
    }
}

/// The part `[from, to)` of `span`, by offset into it, on the span's first line.
fn inner_span(span: &Span, from: usize, to: usize) -> Span {
    Span {
        start: span.start + from,
        end: span.start + to,
        filename: span.filename.clone(),
        line: span.line,
        col: span.col + u32::try_from(from).unwrap_or(0),
    }
}

/// An empty placeholder block for `native` functions, which have no body.
fn empty_block(span: &Span) -> Block {
    Block {
        stmts: vec![],
        tail: None,
        span: span.clone(),
    }
}

fn parse_struct_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<StructDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner().peekable();
    let mut visibility = Visibility::Private;
    if inner.peek().is_some_and(|p| p.as_rule() == Rule::pub_kw) {
        inner.next();
        visibility = Visibility::Public;
    }
    let mut clauses = DeclClauses::default();
    if inner.peek().is_some_and(|p| p.as_rule() == Rule::class_kw)
        && let Some(class) = inner.next()
    {
        parse_clause_part(class, filename, &mut clauses)?;
    }
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("struct_decl: expected name"))?
        .as_str()
        .to_string();
    let mut generics = vec![];
    let mut where_clause = None;
    let mut fields = vec![];
    let row_uses = row_uses_of(inner.clone());
    for p in inner {
        match p.as_rule() {
            Rule::generic_params => generics = parse_generic_params(p, filename, &row_uses)?,
            Rule::where_clause => where_clause = Some(parse_where_clause(p, filename)?),
            Rule::struct_fields => fields = parse_struct_fields(p, filename)?,
            Rule::colon_list | Rule::derives_clause | Rule::class_kw => {
                parse_clause_part(p, filename, &mut clauses)?;
            }
            _ => {}
        }
    }
    let scope = row_binders::Scope::of(&generics);
    row_binders::lower_generics_and_where(&scope, &mut generics, &mut where_clause)?;
    row_binders::lower_fields(&scope, &mut fields)?;
    Ok(StructDecl {
        visibility,
        name,
        generics,
        clauses,
        where_clause,
        fields,
        span,
    })
}

/// A class keyword before `struct` or `enum` (RFC-0207): `copy` is `derives Clone, Copy` with no condition (RFC-0244); the flow of
/// both entries (RFC-0244), and `linear` is reserved.
fn parse_class_keyword(
    pair: &pest::iterators::Pair<Rule>,
    span: &Span,
    clauses: &mut DeclClauses,
) -> Result<(), MetelError> {
    if pair.as_str().trim() == "linear" {
        return Err(MetelError::parse(
            ParseErrorCode::P0001,
            "`linear` is reserved: linear types are not implemented yet (RFC-0089)".to_string(),
            span,
        ));
    }
    // RFC-0244: the `copy` keyword is unconditional and has no conditional form. The argument list of RFC-0239 and
    // the former `copy?` are rejected with the replacement.
    if pair
        .clone()
        .into_inner()
        .any(|p| matches!(p.as_rule(), Rule::derive_args | Rule::derive_query))
    {
        return Err(MetelError::parse(
            ParseErrorCode::P0001,
            "the `copy` keyword has no conditional form: write `derives Clone(..), Copy(..)` to compute the condition \
             from the fields, or `derives Clone(T), Copy(T)` to state it (RFC-0244)"
                .to_string(),
            span,
        ));
    }
    let mark = DeriveMark::Bare;
    clauses.derives.push(ClauseEntry {
        // The aspect the `copy` keyword names is the one with the `implicit` property; the clause
        // expansion fills the name in once names resolve.
        name: String::new(),
        from_class_keyword: true,
        flow: None,
        mark,
        span: span.clone(),
    });
    Ok(())
}

/// One piece of a struct or enum header after the name: the colon list, the `derives` clause, or a
/// class keyword (RFC-0207). The `copy` keyword is sugar for `derives Clone, Copy`; `linear` is reserved.
fn parse_clause_part(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
    clauses: &mut DeclClauses,
) -> Result<(), MetelError> {
    let span = Span::of(&pair, filename);
    match pair.as_rule() {
        Rule::class_kw => parse_class_keyword(&pair, &span, clauses)?,
        Rule::colon_list | Rule::derives_clause => {
            let is_colon = pair.as_rule() == Rule::colon_list;
            for entry in pair.into_inner() {
                // RFC-0244: the computed flow of an entry is `(..)`; the postfix `?` is the class keyword's.
                if entry.as_rule() == Rule::derive_query {
                    let aspect = clauses.derives.last().map_or("Aspect", |e| e.name.as_str());
                    return Err(MetelError::parse(
                        ParseErrorCode::P0001,
                        format!(
                            "`?` is not written after a `derives` entry: write `derives {aspect}(..)` to compute the flow (RFC-0244)"
                        ),
                        &Span::of(&entry, filename),
                    ));
                }
                // RFC-0227: an argument list belongs to the entry just before it; `(..)` asks for the computed flow.
                if entry.as_rule() == Rule::derive_args {
                    if entry
                        .clone()
                        .into_inner()
                        .any(|p| p.as_rule() == Rule::derive_rest)
                    {
                        if let Some(last) = clauses.derives.last_mut() {
                            last.mark = DeriveMark::Query;
                        }
                        continue;
                    }
                    let flow = entry
                        .into_inner()
                        .filter(|p| p.as_rule() == Rule::ident)
                        .map(|p| FlowParam {
                            name: p.as_str().to_string(),
                            span: Span::of(&p, filename),
                        })
                        .collect::<Vec<_>>();
                    if let Some(last) = clauses.derives.last_mut() {
                        last.flow = Some(flow);
                        last.mark = DeriveMark::Args;
                    }
                    continue;
                }
                // The former `via` clause (RFC-0224) is replaced by the argument list.
                if entry.as_rule() == Rule::via_clause {
                    let span = Span::of(&entry, filename);
                    let params = entry
                        .into_inner()
                        .filter(|p| p.as_rule() == Rule::ident)
                        .map(|p| p.as_str().to_string())
                        .collect::<Vec<_>>();
                    let aspect = clauses.derives.last().map_or("Aspect", |e| e.name.as_str());
                    return Err(MetelError::parse(
                        ParseErrorCode::P0001,
                        format!(
                            "`via` is replaced by the argument list of the entry: write `derives {aspect}({})`",
                            params.join(", ")
                        ),
                        &span,
                    ));
                }
                if entry.as_rule() != Rule::clause_entry {
                    continue;
                }
                let entry_span = Span::of(&entry, filename);
                let mut name = String::new();
                for part in entry.into_inner() {
                    if part.as_rule() == Rule::bang {
                        return Err(MetelError::parse(
                            ParseErrorCode::P0001,
                            "a declaration clause has no negative entries: an opt-out of an \
                             `auto` aspect is the negative impl `extend T: !A;`"
                                .to_string(),
                            &entry_span,
                        ));
                    }
                    name = part.as_str().trim().to_string();
                }
                let entry = ClauseEntry {
                    name,
                    from_class_keyword: false,
                    flow: None,
                    mark: DeriveMark::Bare,
                    span: entry_span,
                };
                if is_colon {
                    clauses.colon.push(entry);
                } else {
                    clauses.derives.push(entry);
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn parse_enum_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<EnumDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner().peekable();
    let mut visibility = Visibility::Private;
    if inner.peek().is_some_and(|p| p.as_rule() == Rule::pub_kw) {
        inner.next();
        visibility = Visibility::Public;
    }
    let mut clauses = DeclClauses::default();
    if inner.peek().is_some_and(|p| p.as_rule() == Rule::class_kw)
        && let Some(class) = inner.next()
    {
        parse_clause_part(class, filename, &mut clauses)?;
    }
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("enum_decl: expected name"))?
        .as_str()
        .to_string();
    let mut generics = vec![];
    let mut where_clause = None;
    let mut variants = vec![];
    let row_uses = row_uses_of(inner.clone());
    for p in inner {
        match p.as_rule() {
            Rule::generic_params => generics = parse_generic_params(p, filename, &row_uses)?,
            Rule::colon_list | Rule::derives_clause | Rule::class_kw => {
                parse_clause_part(p, filename, &mut clauses)?;
            }
            Rule::where_clause => where_clause = Some(parse_where_clause(p, filename)?),
            Rule::enum_variants => {
                for v in p.into_inner() {
                    if v.as_rule() == Rule::enum_variant {
                        variants.push(parse_enum_variant(v, filename)?);
                    }
                }
            }
            _ => {}
        }
    }
    let scope = row_binders::Scope::of(&generics);
    row_binders::lower_generics_and_where(&scope, &mut generics, &mut where_clause)?;
    for variant in &mut variants {
        row_binders::lower_fields(&scope, &mut variant.fields)?;
    }
    Ok(EnumDecl {
        visibility,
        name,
        generics,
        clauses,
        where_clause,
        variants,
        span,
    })
}

fn parse_impl_block(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<ImplBlock>, MetelError> {
    let inner = pair
        .into_inner()
        .next()
        .ok_or_else(|| MetelError::internal("impl_block: expected inner impl form"))?;
    match inner.as_rule() {
        Rule::extend_impl_block => parse_extend_impl_block(inner, filename),
        r => Err(MetelError::internal(format!(
            "impl_block: unexpected inner rule {r:?}"
        ))),
    }
}

#[allow(clippy::too_many_lines)]
fn parse_extend_impl_block(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<ImplBlock>, MetelError> {
    let span = Span::of(&pair, filename);
    let mut generics = vec![];
    let mut target_type = None;
    let mut where_clause = None;
    let mut assoc_type_defs = vec![];
    let mut methods = vec![];
    let mut aspects = vec![];
    let mut bodyless = false;

    let row_uses = row_uses_of(pair.clone().into_inner());
    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::generic_params => generics = parse_generic_params(p, filename, &row_uses)?,
            Rule::type_expr | Rule::open_record_type => {
                target_type = Some(parse_type_expr(p, filename)?);
            }
            Rule::extend_impl_bodyless => {
                bodyless = true;
                for inner in p.into_inner() {
                    match inner.as_rule() {
                        Rule::extend_aspect_list => {
                            aspects = parse_extend_aspect_list(inner, filename)?;
                        }
                        Rule::where_clause => {
                            where_clause = Some(parse_where_clause(inner, filename)?);
                        }
                        _ => {}
                    }
                }
            }
            Rule::extend_impl_braced => {
                for inner in p.into_inner() {
                    match inner.as_rule() {
                        Rule::extend_aspect => aspects.push(parse_extend_aspect(inner, filename)?),
                        Rule::where_clause => {
                            where_clause = Some(parse_where_clause(inner, filename)?);
                        }
                        Rule::assoc_type_def => {
                            assoc_type_defs.push(parse_assoc_type_def(inner, filename)?);
                        }
                        Rule::fun_decl => methods.push(row_binders::with_self_target(
                            target_type.as_ref(),
                            || {
                                row_binders::with_body_scope(&generics, || {
                                    parse_fun_decl(inner, filename, true)
                                })
                            },
                        )?),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let mut target_type = target_type
        .ok_or_else(|| MetelError::internal("extend_impl_block: missing target type"))?;
    // RFC-0208: the block's row binders, for its target, its `where` clause, its aspects' arguments
    // and every method (the methods already lowered their own binders; this adds the block's).
    let scope = row_binders::Scope::of(&generics);
    row_binders::lower_generics_and_where(&scope, &mut generics, &mut where_clause)?;
    row_binders::lower_type(&scope, &mut target_type, false)?;
    let mut bare_row_args = Vec::new();
    for (_, _, args) in &mut aspects {
        let mut bare = Vec::new();
        for (position, a) in args.iter_mut().enumerate() {
            row_binders::lower_type(&scope, a, true)?;
            let TypeExpr::RowArg(tail) = a else {
                continue;
            };
            // `..R` splices a row; only a binder's bare name stands for an argument.
            if !tail.bare {
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    "a row splice (`..R`) is not supported in an aspect's own type argument list",
                    &span,
                ));
            }
            *a = TypeExpr::OpenRecord(Vec::new(), tail.clone());
            bare.push(position);
        }
        bare_row_args.push(bare);
    }
    let mut determining: Vec<&TypeExpr> = vec![&target_type];
    for (_, _, args) in &aspects {
        determining.extend(args.iter());
    }
    row_binders::check_row_only_params(&generics, where_clause.as_ref(), &determining, &span)?;
    for m in &mut methods {
        let method_scope = scope.with(&m.generics);
        row_binders::lower_generics_and_where(&method_scope, &mut m.generics, &mut m.where_clause)?;
        row_binders::lower_signature(&method_scope, &mut m.params, &mut m.return_type)?;
    }

    if bodyless {
        if aspects.is_empty() {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                "a bodyless `extend` requires at least one aspect",
                &span,
            ));
        }
        if aspects.len() > 1 && where_clause.is_some() {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                "a multi-aspect bodyless `extend` cannot carry a where-clause",
                &span,
            ));
        }

        return aspects
            .into_iter()
            .zip(bare_row_args)
            .map(
                |((polarity, aspect_name, aspect_type_args), bare_row_args)| {
                    Ok(ImplBlock {
                        bare_row_args,
                        from_clause: false,
                        polarity,
                        generics: generics.clone(),
                        aspect_name: Some(aspect_name),
                        aspect_type_args,
                        target_type: target_type.clone(),
                        where_clause: where_clause.clone(),
                        assoc_type_defs: vec![],
                        methods: vec![],
                        span: span.clone(),
                    })
                },
            )
            .collect();
    }

    if aspects.len() > 1 {
        return Err(MetelError::parse(
            ParseErrorCode::P0001,
            "a braced `extend` can target at most one aspect",
            &span,
        ));
    }

    if let Some((polarity, _, _)) = aspects.first()
        && *polarity == Polarity::Negative
    {
        return Err(MetelError::parse(
            ParseErrorCode::P0001,
            "a negative `extend` must use the bodyless `;` form",
            &span,
        ));
    }

    let (aspect_name, aspect_type_args) = match aspects.into_iter().next() {
        Some((_, name, args)) => (Some(name), args),
        None => (None, vec![]),
    };
    // RFC-0248: an aspect method's defaults come from the aspect's declaration, never an impl's.
    if let Some(aspect) = &aspect_name
        && let Some(defaulted) = methods
            .iter()
            .flat_map(|m| m.params.iter())
            .find(|p| p.default.is_some())
    {
        return Err(MetelError::type_error(
            crate::data::error::TypeErrorCode::T0049,
            format!(
                "parameter `{}` of an `{aspect}` method declares a default in an `extend` block; \
                 an aspect method's defaults are declared once, on the aspect",
                defaulted.name
            ),
            &defaulted.span,
        ));
    }

    Ok(vec![ImplBlock {
        from_clause: false,
        polarity: Polarity::Positive,
        generics,
        aspect_name,
        aspect_type_args,
        bare_row_args: bare_row_args.into_iter().next().unwrap_or_default(),
        target_type,
        where_clause,
        assoc_type_defs,
        methods,
        span,
    }])
}

fn parse_extend_aspect_list(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<(Polarity, String, Vec<TypeExpr>)>, MetelError> {
    pair.into_inner()
        .filter(|p| p.as_rule() == Rule::extend_aspect)
        .map(|p| parse_extend_aspect(p, filename))
        .collect()
}

fn parse_extend_aspect(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<(Polarity, String, Vec<TypeExpr>), MetelError> {
    let mut polarity = Polarity::Positive;
    let mut aspect_name = None;
    let mut aspect_type_args = vec![];

    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::bang => polarity = Polarity::Negative,
            Rule::named_type => {
                let mut inner_pairs = p.into_inner();
                let path_pair = inner_pairs.next().ok_or_else(|| {
                    MetelError::internal("extend_aspect: expected aspect type path")
                })?;
                aspect_name = Some(collect_path_components(path_pair)?.join("::"));
                for tp in inner_pairs {
                    if tp.as_rule() == Rule::type_args {
                        for arg in tp.into_inner() {
                            match arg.as_rule() {
                                Rule::type_expr => {
                                    aspect_type_args.push(parse_type_expr(arg, filename)?);
                                }
                                // RFC-0121 item 2 (metel-core#1310): a row
                                // splice is grammar-legal here too (`type_args`
                                // is shared), but an aspect's own type argument
                                // list has no row-polymorphic meaning designed
                                // yet -- reject explicitly rather than silently
                                // dropping the argument.
                                Rule::row_arg => {
                                    return Err(MetelError::parse(
                                        ParseErrorCode::P0001,
                                        "a row splice (`..R`) is not supported in an aspect's \
                                         own type argument list",
                                        &Span::of(&arg, filename),
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    Ok((
        polarity,
        aspect_name.ok_or_else(|| MetelError::internal("extend_aspect: missing aspect name"))?,
        aspect_type_args,
    ))
}

fn parse_param_list(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<Param>, MetelError> {
    let mut params = vec![];
    for p in pair.into_inner() {
        // `fun_decl_param` (RFC-0121's `fun_decl`-only param list) shares
        // `param`'s own shape exactly except for its extra `open_record_type`
        // type-position alternative, which `parse_param`'s generic
        // `ident (":" type_expr)?` destructuring and `parse_type_expr`
        // dispatch both already handle rule-name-agnostically.
        if p.as_rule() == Rule::param || p.as_rule() == Rule::fun_decl_param {
            params.push(parse_param(p, filename)?);
        }
    }
    Ok(params)
}

fn parse_param(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Param, MetelError> {
    let span = Span::of(&pair, filename);
    let text = pair.as_str().trim();
    if text == "self" {
        return Ok(Param {
            mutable: false,
            receiver: Some(ReceiverKind::Value),
            name: "self".into(),
            type_ann: None,
            default: None,
            span,
        });
    }
    if text == "&self" {
        return Ok(Param {
            mutable: false,
            receiver: Some(ReceiverKind::Ref),
            name: "self".into(),
            type_ann: None,
            default: None,
            span,
        });
    }
    if text == "&var self" {
        return Ok(Param {
            mutable: false,
            receiver: Some(ReceiverKind::RefMut),
            name: "self".into(),
            type_ann: None,
            default: None,
            span,
        });
    }
    // ident (":" type_expr)?
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("param: expected name"))?
        .as_str()
        .to_string();
    let type_ann = inner
        .next()
        .map(|p| parse_type_expr(p, filename))
        .transpose()?;
    // RFC-0248: `name: T := value`.
    let default = inner
        .next()
        .filter(|p| p.as_rule() == Rule::param_default)
        .and_then(|p| p.into_inner().next())
        .map(|p| parse_expr(p, filename))
        .transpose()?;
    Ok(Param {
        mutable: false,
        receiver: None,
        name,
        type_ann,
        default,
        span,
    })
}

fn parse_struct_fields(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<FieldDef>, MetelError> {
    let mut fields = vec![];
    for p in pair.into_inner() {
        if p.as_rule() == Rule::struct_field {
            let span = Span::of(&p, filename);
            let mut it = p.into_inner();
            let first = it
                .next()
                .ok_or_else(|| MetelError::internal("struct_field: expected field head"))?;
            let (visibility, name_pair) = if first.as_rule() == Rule::pub_kw {
                (
                    Visibility::Public,
                    it.next().ok_or_else(|| {
                        MetelError::internal("struct_field: expected name after pub")
                    })?,
                )
            } else {
                (Visibility::Private, first)
            };
            let name = name_pair.as_str().to_string();
            let type_ann = parse_type_expr(
                it.next()
                    .ok_or_else(|| MetelError::internal("struct_field: expected type"))?,
                filename,
            )?;
            fields.push(FieldDef {
                visibility,
                name,
                type_ann,
                span,
            });
        }
    }
    Ok(fields)
}

fn parse_enum_variant(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<VariantDef, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("enum_variant: expected name"))?
        .as_str()
        .to_string();
    let mut fields = vec![];
    for p in inner {
        if p.as_rule() == Rule::struct_fields {
            fields = parse_struct_fields(p, filename)?;
        }
    }
    Ok(VariantDef { name, fields, span })
}

fn parse_aspect_method(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
    aspect_generics: &[GenericParam],
) -> Result<AspectMethod, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("aspect_method: expected name"))?
        .as_str()
        .to_string();
    let mut generics = vec![];
    let mut params = vec![];
    let mut return_type = None;
    let mut default_body = None;
    let row_uses = row_uses_of(inner.clone());
    for p in inner {
        match p.as_rule() {
            Rule::generic_params => generics = parse_generic_params(p, filename, &row_uses)?,
            Rule::param_list => params = parse_param_list(p, filename)?,
            Rule::type_expr => return_type = Some(parse_type_expr(p, filename)?),
            Rule::block => {
                let scope = row_binders::Scope::of_aspect_method(aspect_generics, &generics);
                default_body = Some(row_binders::with_scope(scope, || parse_block(p, filename))?);
            }
            _ => {}
        }
    }
    let scope = row_binders::Scope::of_aspect_method(aspect_generics, &generics);
    row_binders::lower_signature(&scope, &mut params, &mut return_type)?;
    Ok(AspectMethod {
        name,
        generics,
        params,
        return_type,
        default_body,
        span,
    })
}

fn parse_stmt(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Stmt, MetelError> {
    let inner = pair
        .into_inner()
        .next()
        .ok_or_else(|| MetelError::internal("stmt: missing inner rule"))?;
    match inner.as_rule() {
        Rule::while_stmt => Ok(Stmt::While(parse_while_stmt(inner, filename)?)),
        Rule::for_stmt => Ok(Stmt::For(Box::new(parse_for_stmt(inner, filename)?))),
        Rule::for_in_stmt => Ok(Stmt::ForIn(Box::new(parse_for_in_stmt(inner, filename)?))),
        Rule::expr_stmt => {
            let expr_pair = inner
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("expr_stmt: missing expression"))?;
            Ok(Stmt::Expr(parse_expr(expr_pair, filename)?))
        }
        r => Err(MetelError::internal(format!("stmt: unexpected rule {r:?}"))),
    }
}

fn parse_while_stmt(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<WhileStmt, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let condition = parse_expr(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("while_stmt: expected condition"))?,
        filename,
    )?;
    let body = parse_block(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("while_stmt: expected body"))?,
        filename,
    )?;
    Ok(WhileStmt {
        condition,
        body,
        span,
    })
}

fn parse_for_stmt(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<ForStmt, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();

    // for_init
    let init_pair = inner
        .next()
        .ok_or_else(|| MetelError::internal("for_stmt: expected init"))?;
    let init = if init_pair.as_rule() == Rule::for_init {
        match init_pair.into_inner().next() {
            Some(p) => match p.as_rule() {
                Rule::let_decl => Some(ForInit::Let(parse_let_decl(p, filename)?)),
                Rule::let_mut_decl => Some(ForInit::Mut(parse_mut_decl(p, filename)?)),
                Rule::expr_stmt => {
                    let ep = p.into_inner().next().ok_or_else(|| {
                        MetelError::internal("for_stmt: expected expr in expr_stmt")
                    })?;
                    Some(ForInit::Expr(parse_expr(ep, filename)?))
                }
                _ => None, // bare ";"
            },
            None => None,
        }
    } else {
        None
    };

    // condition and step are optional `expr` pairs; body is a `block`
    let mut condition = None;
    let mut step = None;
    let mut body = None;
    for p in inner {
        match p.as_rule() {
            Rule::expr => condition = Some(parse_expr(p, filename)?),
            Rule::stmt_expr => step = Some(parse_expr(p, filename)?),
            Rule::block => body = Some(parse_block(p, filename)?),
            _ => {}
        }
    }
    Ok(ForStmt {
        init,
        condition,
        step,
        body: body.ok_or_else(|| MetelError::internal("for_stmt: missing body"))?,
        span,
    })
}

fn parse_return_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<ReturnExpr, MetelError> {
    let span = Span::of(&pair, filename);
    // `.into_inner()`'s first pair is the atomic `return_kw` marker (needed for
    // its own word-boundary lookahead, see grammar.pest) — skip to the actual
    // `expr` pair, if the value was present at all.
    let value = pair
        .into_inner()
        .find(|p| p.as_rule() == Rule::expr)
        .map(|p| parse_expr(p, filename).map(Box::new))
        .transpose()?;
    Ok(ReturnExpr { value, span })
}

fn parse_break_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<BreakExpr, MetelError> {
    let span = Span::of(&pair, filename);
    let value = pair
        .into_inner()
        .find(|p| p.as_rule() == Rule::expr)
        .map(|p| parse_expr(p, filename).map(Box::new))
        .transpose()?;
    Ok(BreakExpr { value, span })
}

/// Entry point: consumes one `expr` pair.
fn parse_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    match pair.as_rule() {
        Rule::expr | Rule::stmt_expr => {
            let inner = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("expr: missing inner rule"))?;
            parse_expr(inner, filename)
        }
        Rule::assign_expr => parse_assign_expr(pair, filename),
        Rule::pipeline_expr => parse_pipeline_expr(pair, filename),
        Rule::or_expr
        | Rule::and_expr
        | Rule::cmp_expr
        | Rule::range_expr
        | Rule::add_expr
        | Rule::mul_expr => parse_lr_binary(pair, filename),
        Rule::compose_expr => parse_compose_expr(pair, filename),
        Rule::cast_expr => parse_cast_expr(pair, filename),
        Rule::asc_expr => parse_asc_expr(pair, filename),
        Rule::unary_expr => parse_unary_expr(pair, filename),
        Rule::postfix_expr => parse_postfix_expr(pair, filename),
        Rule::primary_expr => {
            let inner = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("primary_expr: missing inner rule"))?;
            parse_expr(inner, filename)
        }
        // Terminals and composites reachable from primary_expr
        Rule::int_lit
        | Rule::float_lit
        | Rule::string_lit
        | Rule::char_lit
        | Rule::bool_lit
        | Rule::unit_lit
        | Rule::int_lit_suffixed
        | Rule::float_lit_suffixed => parse_literal_expr(&pair, filename),
        Rule::path_expr => parse_path_expr(pair, filename),
        Rule::tuple_or_paren => parse_tuple_or_paren(pair, filename),
        Rule::array_lit => parse_array_lit(pair, filename),
        Rule::repeat_array => parse_repeat_array(pair, filename),
        Rule::match_expr => Ok(Expr::Match(parse_match_expr(pair, filename)?)),
        Rule::if_expr => parse_if_expr(pair, filename),
        Rule::loop_expr => parse_loop_expr(pair, filename),
        Rule::return_expr => Ok(Expr::Return(parse_return_expr(pair, filename)?)),
        Rule::break_expr => Ok(Expr::Break(parse_break_expr(pair, filename)?)),
        Rule::continue_expr => Ok(Expr::Continue(Span::of(&pair, filename))),
        Rule::closure_expr => parse_closure_expr(pair, filename),
        Rule::record_lit => parse_record_literal(pair, filename),
        Rule::record_projection_expr => parse_record_projection_expr(pair, filename),
        Rule::struct_literal => parse_struct_literal(pair, filename),
        r => Err(MetelError::internal(format!(
            "parse_expr: unexpected rule {r:?}"
        ))),
    }
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn parse_literal_expr(
    pair: &pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    use crate::data::ast::{FloatKind, IntKind};
    let span = Span::of(pair, filename);
    let text = pair.as_str();
    let lit = match pair.as_rule() {
        Rule::int_lit => {
            Literal::Int(
                text.replace('_', "")
                    .parse()
                    .map_err(|_| MetelError::ParseError {
                        code: ParseErrorCode::P0002,
                        message: format!("integer literal '{text}' is out of range for i64"),
                        start: span.start,
                        end: span.end,
                        filename: filename.to_string(),
                        line: span.line,
                        col: span.col,
                        source_line: None,
                    })?,
            )
        }
        Rule::float_lit => Literal::Float(text.parse().map_err(|_| MetelError::ParseError {
            code: ParseErrorCode::P0003,
            message: format!("invalid float literal '{text}'"),
            start: span.start,
            end: span.end,
            filename: filename.to_string(),
            line: span.line,
            col: span.col,
            source_line: None,
        })?),
        Rule::int_lit_suffixed => {
            // Split digits from suffix: find the first non-digit, non-underscore character.
            let (suffix, digits_end) =
                if let Some(pos) = text.find(|c: char| !c.is_ascii_digit() && c != '_') {
                    (&text[pos..], pos)
                } else {
                    (text, 0)
                };
            let digits = text[..digits_end].replace('_', "");
            let kind = match suffix {
                "i8" => IntKind::I8,
                "i16" => IntKind::I16,
                "i32" => IntKind::I32,
                "i64" => IntKind::I64,
                "u8" => IntKind::U8,
                "u16" => IntKind::U16,
                "u32" => IntKind::U32,
                "u64" => IntKind::U64,
                _ => {
                    return Err(MetelError::internal(format!(
                        "unknown int suffix '{suffix}'"
                    )));
                }
            };
            let value: i128 = digits.parse().map_err(|_| MetelError::ParseError {
                code: ParseErrorCode::P0002,
                message: format!("integer literal '{text}' is too large"),
                start: span.start,
                end: span.end,
                filename: filename.to_string(),
                line: span.line,
                col: span.col,
                source_line: None,
            })?;
            let in_range = match kind {
                // Allow abs(MIN) so that e.g. `-128i8` and `-32768i16` parse correctly;
                // the extra value wraps to MIN via the two's-complement cast in the evaluator.
                IntKind::I8 => value <= i128::from(i8::MAX) + 1,
                IntKind::I16 => value <= i128::from(i16::MAX) + 1,
                IntKind::I32 => value <= i128::from(i32::MAX) + 1,
                IntKind::I64 => value <= i128::from(i64::MAX) + 1,
                IntKind::U8 => value <= i128::from(u8::MAX),
                IntKind::U16 => value <= i128::from(u16::MAX),
                IntKind::U32 => value <= i128::from(u32::MAX),
                IntKind::U64 => value <= i128::from(u64::MAX),
            };
            if !in_range {
                return Err(MetelError::ParseError {
                    code: ParseErrorCode::P0002,
                    message: format!("literal '{text}' is out of range for {suffix}"),
                    start: span.start,
                    end: span.end,
                    filename: filename.to_string(),
                    line: span.line,
                    col: span.col,
                    source_line: None,
                });
            }
            Literal::SizedInt { value, kind }
        }
        Rule::float_lit_suffixed => {
            // Float literals: digits and '.' at the start, suffix follows.
            let (suffix, digits_end) = if let Some(pos) =
                text.find(|c: char| !c.is_ascii_digit() && c != '_' && c != '.')
            {
                (&text[pos..], pos)
            } else {
                (text, 0)
            };
            let digits = &text[..digits_end];
            let kind = match suffix {
                "f32" => FloatKind::F32,
                "f64" => FloatKind::F64,
                _ => {
                    return Err(MetelError::internal(format!(
                        "unknown float suffix '{suffix}'"
                    )));
                }
            };
            let value: f64 = digits.parse().map_err(|_| MetelError::ParseError {
                code: ParseErrorCode::P0003,
                message: format!("invalid float literal '{text}'"),
                start: span.start,
                end: span.end,
                filename: filename.to_string(),
                line: span.line,
                col: span.col,
                source_line: None,
            })?;
            Literal::SizedFloat { value, kind }
        }
        Rule::string_lit => return parse_string_literal_expr(text, span, filename),
        Rule::char_lit => {
            let inner = &text[1..text.len() - 1];
            let ch = parse_char_inner(inner).ok_or_else(|| MetelError::ParseError {
                code: ParseErrorCode::P0004,
                message: format!("invalid character literal {text}"),
                start: span.start,
                end: span.end,
                filename: filename.to_string(),
                line: span.line,
                col: span.col,
                source_line: None,
            })?;
            Literal::Char(ch)
        }
        Rule::bool_lit => Literal::Boolean(text == "true"),
        Rule::unit_lit => Literal::Unit,
        r => {
            return Err(MetelError::internal(format!(
                "parse_literal_expr: unexpected rule {r:?}"
            )));
        }
    };
    Ok(Expr::Literal(lit, span))
}

// Interpolated strings are lowered to plain string-concatenation here in the parser.
// No `Expr::Interpolation` AST node is emitted; downstream passes see only `BinOp(Plus, …)`
// and `.to_string()` calls. See ADR-0033.
// arch-implements: ["arch.parsing.requirement-6"]
fn parse_string_literal_expr(text: &str, span: Span, filename: &str) -> Result<Expr, MetelError> {
    let raw = &text[1..text.len() - 1];
    if !raw.contains("${") && !raw.contains("\\$") {
        return Ok(Expr::Literal(Literal::Str(unescape(raw)), span));
    }

    let mut parts: Vec<Expr> = vec![];
    let mut text_buf = String::new();
    let mut text_start: Option<usize> = None;
    let mut i = 0usize;
    while i < raw.len() {
        let c = raw[i..]
            .chars()
            .next()
            .ok_or_else(|| MetelError::internal("string interpolation: invalid char boundary"))?;
        let next = i + c.len_utf8();
        if c == '\\' {
            let escaped = raw[next..].chars().next();
            let decoded = match escaped {
                Some('n') => '\n',
                Some('t') => '\t',
                Some('r') => '\r',
                Some('\\') => '\\',
                Some('"') => '"',
                Some('$') => '$',
                Some(other) => {
                    text_buf.push('\\');
                    text_buf.push(other);
                    if text_start.is_none() {
                        text_start = Some(i);
                    }
                    i = next + other.len_utf8();
                    continue;
                }
                None => {
                    text_buf.push('\\');
                    if text_start.is_none() {
                        text_start = Some(i);
                    }
                    i = next;
                    continue;
                }
            };
            if text_start.is_none() {
                text_start = Some(i);
            }
            text_buf.push(decoded);
            i = next + escaped.map_or(0, char::len_utf8);
            continue;
        }

        if c == '$' && raw[next..].starts_with('{') {
            if !text_buf.is_empty() {
                let seg_start = text_start.unwrap_or(i);
                let seg_span = make_relative_span(&span, raw, seg_start, i);
                parts.push(Expr::Literal(
                    Literal::Str(std::mem::take(&mut text_buf)),
                    seg_span,
                ));
                text_start = None;
            }

            let interp_start = i;
            let expr_start = next + 1;
            let expr_end = find_interpolation_end(raw, expr_start, &span)?;
            let expr_span = make_relative_span(&span, raw, expr_start, expr_end);
            let placeholder_span = make_relative_span(&span, raw, interp_start, expr_end + 1);
            let mut expr =
                parse_interpolation_expr(&raw[expr_start..expr_end], &expr_span, filename)?;
            shift_expr_span(&mut expr, expr_span.start, expr_span.line, expr_span.col);
            parts.push(Expr::MethodCall {
                input_first: false,
                receiver: Box::new(expr),
                method: "to_string".to_string(),
                type_args: vec![],
                args: vec![],
                span: placeholder_span,
            });
            i = expr_end + 1;
            continue;
        }

        if text_start.is_none() {
            text_start = Some(i);
        }
        text_buf.push(c);
        i = next;
    }

    if !text_buf.is_empty() {
        let seg_start = text_start.unwrap_or(raw.len());
        let seg_span = make_relative_span(&span, raw, seg_start, raw.len());
        parts.push(Expr::Literal(Literal::Str(text_buf), seg_span));
    }

    if parts.is_empty() {
        return Ok(Expr::Literal(Literal::Str(String::new()), span));
    }
    Ok(fold_balanced_concat(parts, &span))
}

// Combine the interpolation parts into a **balanced** tree of `+` rather than a
// left-nested chain. `+` on strings is associative, so the produced string is
// unchanged, but downstream passes that recurse over the concat spine (type
// inference — `infer_binop` even calls `solve()` per node — evaluation, move
// checking) now see depth O(log n) instead of O(n). A left-nested chain of ~15
// `+` nodes (8 `${}` segments) was enough to overflow the ~2 MiB test-thread
// stack in a debug build. See metel-core#906.
fn fold_balanced_concat(mut level: Vec<Expr>, span: &Span) -> Expr {
    debug_assert!(!level.is_empty());
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut iter = level.into_iter();
        while let Some(lhs) = iter.next() {
            match iter.next() {
                Some(rhs) => next.push(Expr::BinOp(
                    Box::new(lhs),
                    BinOp::Add,
                    Box::new(rhs),
                    span.clone(),
                )),
                None => next.push(lhs),
            }
        }
        level = next;
    }
    level
        .into_iter()
        .next()
        .expect("fold_balanced_concat: non-empty by precondition")
}

fn parse_interpolation_expr(source: &str, span: &Span, filename: &str) -> Result<Expr, MetelError> {
    let source = unescape(source);
    let mut pairs = MetelParser::parse(Rule::interp_expr_entry, &source).map_err(|e| {
        let (start, end) = match e.location {
            pest::error::InputLocation::Pos(p) => (p, p),
            pest::error::InputLocation::Span((s, e)) => (s, e),
        };
        let (line, col) = match &e.line_col {
            pest::error::LineColLocation::Pos((l, c))
            | pest::error::LineColLocation::Span((l, c), _) => (*l as u32, *c as u32),
        };
        let (line, col) = shift_line_col(line, col, span.line, span.col);
        MetelError::ParseError {
            code: ParseErrorCode::P0001,
            message: e.variant.to_string(),
            start: span.start + start,
            end: span.start + end,
            filename: filename.to_string(),
            line,
            col,
            source_line: Some(e.line().to_string()),
        }
    })?;
    let entry_pair = pairs
        .next()
        .ok_or_else(|| MetelError::internal("string interpolation: missing expr pair"))?;
    let pair = entry_pair
        .into_inner()
        .next()
        .ok_or_else(|| MetelError::internal("string interpolation: missing expr pair"))?;
    parse_expr(pair, filename)
}

fn find_interpolation_end(
    raw: &str,
    expr_start: usize,
    literal_span: &Span,
) -> Result<usize, MetelError> {
    let mut depth = 1usize;
    let mut in_string = false;
    let mut escaped = false;
    let mut i = expr_start;
    while i < raw.len() {
        let (c, consumed) = decoded_interpolation_char(raw, i)?;
        if in_string {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            }
        } else {
            match c {
                '"' => in_string = true,
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(i);
                    }
                }
                _ => {}
            }
        }
        i += consumed;
    }

    Err(MetelError::parse(
        ParseErrorCode::P0001,
        "unterminated string interpolation",
        literal_span,
    ))
}

fn decoded_interpolation_char(raw: &str, start: usize) -> Result<(char, usize), MetelError> {
    let c = raw[start..]
        .chars()
        .next()
        .ok_or_else(|| MetelError::internal("string interpolation: invalid char boundary"))?;
    if c != '\\' {
        return Ok((c, c.len_utf8()));
    }

    let next_start = start + c.len_utf8();
    let escaped = raw[next_start..]
        .chars()
        .next()
        .ok_or_else(|| MetelError::internal("string interpolation: trailing backslash"))?;
    let decoded = match escaped {
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        '\\' => '\\',
        '"' => '"',
        '$' => '$',
        other => other,
    };
    Ok((decoded, c.len_utf8() + escaped.len_utf8()))
}

fn make_relative_span(literal_span: &Span, raw: &str, start: usize, end: usize) -> Span {
    let (line, col) = advance_line_col(literal_span.line, literal_span.col + 1, &raw[..start]);
    Span {
        start: literal_span.start + 1 + start,
        end: literal_span.start + 1 + end,
        filename: literal_span.filename.clone(),
        line,
        col,
    }
}

fn advance_line_col(mut line: u32, mut col: u32, text: &str) -> (u32, u32) {
    for ch in text.chars() {
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

fn shift_line_col(local_line: u32, local_col: u32, base_line: u32, base_col: u32) -> (u32, u32) {
    if local_line <= 1 {
        (base_line, base_col + local_col.saturating_sub(1))
    } else {
        (base_line + local_line - 1, local_col)
    }
}

fn shift_span(span: &mut Span, base_start: usize, base_line: u32, base_col: u32) {
    span.start += base_start;
    span.end += base_start;
    let (line, col) = shift_line_col(span.line, span.col, base_line, base_col);
    span.line = line;
    span.col = col;
}

// Exhaustive match over every Expr variant; splitting it up would scatter one
// coherent dispatch table across many small functions with no real gain in
// clarity.
#[allow(clippy::too_many_lines)]
fn shift_expr_span(expr: &mut Expr, base_start: usize, base_line: u32, base_col: u32) {
    match expr {
        Expr::Path(_, seg_spans, span) => {
            for s in seg_spans.iter_mut() {
                shift_span(s, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Literal(_, span)
        | Expr::UseDefaults(span)
        | Expr::Ident(_, span)
        | Expr::Array(_, span)
        | Expr::RepeatArray(_, _, span)
        | Expr::BinOp(_, _, _, span)
        | Expr::UnaryOp(_, _, span)
        | Expr::PropagateError { span, .. }
        | Expr::RecordProjection { span, .. }
        | Expr::ResolvedPath { span, .. } => {
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::NamedArg { value, span, .. }
        | Expr::ParamAbsent {
            operand: value,
            span,
        } => {
            shift_expr_span(value, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Assign {
            target,
            value,
            span,
            ..
        } => {
            shift_assign_target_span(target, base_start, base_line, base_col);
            shift_expr_span(value, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Call {
            callee, args, span, ..
        } => {
            shift_expr_span(callee, base_start, base_line, base_col);
            for arg in args {
                shift_expr_span(arg, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::MethodCall {
            receiver,
            args,
            span,
            ..
        } => {
            shift_expr_span(receiver, base_start, base_line, base_col);
            for arg in args {
                shift_expr_span(arg, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::FieldAccess { object, span, .. } => {
            shift_expr_span(object, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Index {
            object,
            index,
            span,
        } => {
            shift_expr_span(object, base_start, base_line, base_col);
            shift_expr_span(index, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Cast { expr, span, .. } | Expr::Ascribe { expr, span, .. } => {
            shift_expr_span(expr, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Match(m) => {
            shift_expr_span(&mut m.scrutinee, base_start, base_line, base_col);
            for arm in &mut m.arms {
                shift_match_arm_span(arm, base_start, base_line, base_col);
            }
            shift_span(&mut m.span, base_start, base_line, base_col);
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
            span,
        } => {
            shift_expr_span(condition, base_start, base_line, base_col);
            shift_block_span(then_branch, base_start, base_line, base_col);
            if let Some(block) = else_branch {
                shift_block_span(block, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Loop { body, span } => {
            shift_block_span(body, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Closure {
            params, body, span, ..
        } => {
            for param in params {
                shift_span(&mut param.span, base_start, base_line, base_col);
            }
            shift_block_span(body, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::StructLiteral { fields, span, .. } => {
            for (_, expr) in fields {
                shift_expr_span(expr, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::RecordLiteral {
            fields,
            spread,
            span,
        } => {
            for (_, expr) in fields {
                shift_expr_span(expr, base_start, base_line, base_col);
            }
            if let Some((expr, _, spread_span)) = spread {
                shift_expr_span(expr, base_start, base_line, base_col);
                shift_span(spread_span, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Expr::Return(ret) => {
            if let Some(expr) = &mut ret.value {
                shift_expr_span(expr, base_start, base_line, base_col);
            }
            shift_span(&mut ret.span, base_start, base_line, base_col);
        }
        Expr::Break(brk) => {
            if let Some(expr) = &mut brk.value {
                shift_expr_span(expr, base_start, base_line, base_col);
            }
            shift_span(&mut brk.span, base_start, base_line, base_col);
        }
        Expr::Continue(span) => shift_span(span, base_start, base_line, base_col),
    }
}

fn shift_assign_target_span(
    target: &mut AssignTarget,
    base_start: usize,
    base_line: u32,
    base_col: u32,
) {
    match target {
        AssignTarget::Ident(_, span) => shift_span(span, base_start, base_line, base_col),
        AssignTarget::FieldAccess { object, span, .. } | AssignTarget::Deref { object, span } => {
            shift_expr_span(object, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
        AssignTarget::Index {
            object,
            index,
            span,
        } => {
            shift_expr_span(object, base_start, base_line, base_col);
            shift_expr_span(index, base_start, base_line, base_col);
            shift_span(span, base_start, base_line, base_col);
        }
    }
}

fn shift_block_span(block: &mut Block, base_start: usize, base_line: u32, base_col: u32) {
    for stmt in &mut block.stmts {
        shift_decl_span(stmt, base_start, base_line, base_col);
    }
    if let Some(tail) = &mut block.tail {
        shift_expr_span(tail, base_start, base_line, base_col);
    }
    shift_span(&mut block.span, base_start, base_line, base_col);
}

fn shift_decl_span(decl: &mut Decl, base_start: usize, base_line: u32, base_col: u32) {
    match decl {
        Decl::Let(ld) => {
            shift_expr_span(&mut ld.value, base_start, base_line, base_col);
            shift_span(&mut ld.span, base_start, base_line, base_col);
        }
        Decl::LetPattern(ld) => {
            shift_pattern_span(&mut ld.pattern, base_start, base_line, base_col);
            shift_expr_span(&mut ld.value, base_start, base_line, base_col);
            shift_span(&mut ld.span, base_start, base_line, base_col);
        }
        Decl::Mut(md) => {
            shift_expr_span(&mut md.value, base_start, base_line, base_col);
            shift_span(&mut md.span, base_start, base_line, base_col);
        }
        Decl::Fun(fd) => {
            for param in &mut fd.params {
                shift_span(&mut param.span, base_start, base_line, base_col);
            }
            shift_block_span(&mut fd.body, base_start, base_line, base_col);
            shift_span(&mut fd.span, base_start, base_line, base_col);
        }
        Decl::Struct(sd) => {
            for field in &mut sd.fields {
                shift_span(&mut field.span, base_start, base_line, base_col);
            }
            shift_span(&mut sd.span, base_start, base_line, base_col);
        }
        Decl::Enum(ed) => {
            for variant in &mut ed.variants {
                for field in &mut variant.fields {
                    shift_span(&mut field.span, base_start, base_line, base_col);
                }
                shift_span(&mut variant.span, base_start, base_line, base_col);
            }
            shift_span(&mut ed.span, base_start, base_line, base_col);
        }
        Decl::Impl(ib) => {
            for method in &mut ib.methods {
                for param in &mut method.params {
                    shift_span(&mut param.span, base_start, base_line, base_col);
                }
                shift_block_span(&mut method.body, base_start, base_line, base_col);
                shift_span(&mut method.span, base_start, base_line, base_col);
            }
            shift_span(&mut ib.span, base_start, base_line, base_col);
        }
        Decl::Aspect(ad) => {
            for method in &mut ad.methods {
                for param in &mut method.params {
                    shift_span(&mut param.span, base_start, base_line, base_col);
                }
                if let Some(body) = &mut method.default_body {
                    shift_block_span(body, base_start, base_line, base_col);
                }
                shift_span(&mut method.span, base_start, base_line, base_col);
            }
            shift_span(&mut ad.span, base_start, base_line, base_col);
        }
        Decl::Stmt(stmt) => shift_stmt_span(stmt, base_start, base_line, base_col),
        Decl::TypeAlias(ta) => shift_span(&mut ta.span, base_start, base_line, base_col),
    }
}

fn shift_stmt_span(stmt: &mut Stmt, base_start: usize, base_line: u32, base_col: u32) {
    match stmt {
        Stmt::While(ws) => {
            shift_expr_span(&mut ws.condition, base_start, base_line, base_col);
            shift_block_span(&mut ws.body, base_start, base_line, base_col);
            shift_span(&mut ws.span, base_start, base_line, base_col);
        }
        Stmt::For(fs) => {
            if let Some(init) = &mut fs.init {
                match init {
                    ForInit::Let(ld) => {
                        shift_expr_span(&mut ld.value, base_start, base_line, base_col);
                        shift_span(&mut ld.span, base_start, base_line, base_col);
                    }
                    ForInit::Mut(md) => {
                        shift_expr_span(&mut md.value, base_start, base_line, base_col);
                        shift_span(&mut md.span, base_start, base_line, base_col);
                    }
                    ForInit::Expr(expr) => shift_expr_span(expr, base_start, base_line, base_col),
                }
            }
            if let Some(condition) = &mut fs.condition {
                shift_expr_span(condition, base_start, base_line, base_col);
            }
            if let Some(step) = &mut fs.step {
                shift_expr_span(step, base_start, base_line, base_col);
            }
            shift_block_span(&mut fs.body, base_start, base_line, base_col);
            shift_span(&mut fs.span, base_start, base_line, base_col);
        }
        Stmt::ForIn(fi) => {
            shift_expr_span(&mut fi.iterable, base_start, base_line, base_col);
            shift_block_span(&mut fi.body, base_start, base_line, base_col);
            shift_span(&mut fi.span, base_start, base_line, base_col);
        }
        Stmt::Expr(expr) => shift_expr_span(expr, base_start, base_line, base_col),
    }
}

fn shift_match_arm_span(arm: &mut MatchArm, base_start: usize, base_line: u32, base_col: u32) {
    shift_pattern_span(&mut arm.pattern, base_start, base_line, base_col);
    if let Some(guard) = &mut arm.guard {
        shift_expr_span(guard, base_start, base_line, base_col);
    }
    shift_block_span(&mut arm.body, base_start, base_line, base_col);
    shift_span(&mut arm.span, base_start, base_line, base_col);
}

fn shift_pattern_span(pattern: &mut Pattern, base_start: usize, base_line: u32, base_col: u32) {
    match pattern {
        Pattern::EnumVariant {
            span, field_spans, ..
        }
        | Pattern::Struct {
            span, field_spans, ..
        } => {
            for fs in field_spans.iter_mut() {
                shift_span(fs, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Pattern::Record {
            span,
            field_spans,
            rest_binding,
            nested,
            ..
        } => {
            for fs in field_spans.iter_mut() {
                shift_span(fs, base_start, base_line, base_col);
            }
            for (_, sub) in nested.iter_mut() {
                shift_pattern_span(sub, base_start, base_line, base_col);
            }
            if let Some((_, rest_span)) = rest_binding {
                shift_span(rest_span, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
        Pattern::Wildcard(span) | Pattern::Binding(_, span) | Pattern::Literal(_, span) => {
            shift_span(span, base_start, base_line, base_col);
        }
        Pattern::Array { elems, span, .. } => {
            for item in elems {
                shift_pattern_span(item, base_start, base_line, base_col);
            }
            shift_span(span, base_start, base_line, base_col);
        }
    }
}

fn parse_path_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    // One span per segment, aligned with `parts` — the module-segment
    // go-to-definition click targets (metel-core#1070).
    let seg_spans: Vec<Span> = pair
        .clone()
        .into_inner()
        .filter(|p| matches!(p.as_rule(), Rule::path_root | Rule::ident))
        .map(|p| Span::of(&p, filename))
        .collect();
    let parts = collect_path_components(pair)?;
    if parts.len() == 1 {
        Ok(Expr::Ident(parts.into_iter().next().unwrap(), span))
    } else {
        Ok(Expr::Path(parts, seg_spans, span))
    }
}

fn parse_tuple_or_paren(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let one_element_tuple = pair
        .clone()
        .into_inner()
        .any(|p| p.as_rule() == Rule::one_comma);
    let elems: Vec<Expr> = pair
        .into_inner()
        .filter(|p| p.as_rule() == Rule::expr)
        .map(|p| parse_expr(p, filename))
        .collect::<Result<_, _>>()?;
    if elems.len() == 1 && !one_element_tuple {
        Ok(elems.into_iter().next().unwrap())
    } else {
        // RFC-0151: `(a, b)` is the record literal `.{ .0 = a, .1 = b }`.
        Ok(Expr::RecordLiteral {
            fields: elems
                .into_iter()
                .enumerate()
                .map(|(index, elem)| (index.to_string(), elem))
                .collect(),
            spread: None,
            span,
        })
    }
}

fn parse_array_lit(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let elems = pair
        .into_inner()
        .filter(|p| p.as_rule() == Rule::expr)
        .map(|p| parse_expr(p, filename))
        .collect::<Result<_, _>>()?;
    Ok(Expr::Array(elems, span))
}

fn parse_repeat_array(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let elem = parse_expr(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("repeat_array: expected element expr"))?,
        filename,
    )?;
    let n_str = inner
        .next()
        .ok_or_else(|| MetelError::internal("repeat_array: expected count"))?
        .as_str();
    let n: u64 = n_str.parse().map_err(|_| {
        MetelError::internal(format!("repeat_array: count '{n_str}' is not a valid u64"))
    })?;
    Ok(Expr::RepeatArray(Box::new(elem), n, span))
}

fn wrap_expr_as_block(expr: Expr) -> Block {
    let s = expr.span().clone();
    Block {
        stmts: vec![],
        tail: Some(Box::new(expr)),
        span: s,
    }
}

// arch-implements: ["arch.parsing.requirement-4"]
fn parse_if_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();

    let condition = parse_expr(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("if_expr: expected condition"))?,
        filename,
    )?;

    let then_pair = inner
        .next()
        .ok_or_else(|| MetelError::internal("if_expr: expected then body"))?;
    let then_is_block = then_pair.as_rule() == Rule::block;
    let then_branch = if then_is_block {
        parse_block(then_pair, filename)?
    } else {
        let expr = parse_expr(then_pair, filename)?;
        // Braceless body that is itself an if–else creates dangling-else ambiguity.
        if let Expr::If {
            else_branch: Some(_),
            ..
        } = &expr
        {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                "braceless if body may not contain an if–else expression; wrap the outer body in braces",
                &span,
            ));
        }
        wrap_expr_as_block(expr)
    };

    let else_branch = match inner.next() {
        None => None,
        Some(p) => {
            let else_is_block = p.as_rule() == Rule::block;
            let else_is_if = p.as_rule() == Rule::if_expr;
            // Mixed arm styles are not allowed.
            if then_is_block && !else_is_block && !else_is_if {
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    "mismatched if arm styles: then branch uses braces but else branch does not",
                    &span,
                ));
            }
            if !then_is_block && else_is_block {
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    "mismatched if arm styles: then branch is braceless but else branch uses braces",
                    &span,
                ));
            }
            Some(match p.as_rule() {
                Rule::block => parse_block(p, filename)?,
                // `else if` — wrap the nested if_expr in a synthetic block so that
                // Expr::If.else_branch is always Option<Block>.
                Rule::if_expr => {
                    let nested = parse_if_expr(p, filename)?;
                    wrap_expr_as_block(nested)
                }
                _ => wrap_expr_as_block(parse_expr(p, filename)?),
            })
        }
    };

    Ok(Expr::If {
        condition: Box::new(condition),
        then_branch,
        else_branch,
        span,
    })
}

fn parse_loop_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let body = parse_block(
        pair.into_inner()
            .next()
            .ok_or_else(|| MetelError::internal("loop_expr: expected body"))?,
        filename,
    )?;
    Ok(Expr::Loop { body, span })
}

fn parse_closure_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut captures = vec![];
    let mut call_multiplicity = CallMultiplicity::Many;
    let mut call_mutation = CallMutation::Reading;
    let mut asserts_copy = false;
    let mut params = vec![];
    let mut return_type = None;
    let mut body = None;
    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::capture_list => captures = parse_capture_list(p, filename)?,
            Rule::copy_kw => asserts_copy = true,
            Rule::once_kw => call_multiplicity = CallMultiplicity::Once,
            Rule::mut_kw => call_mutation = CallMutation::Mutating,
            Rule::param_list => params = parse_param_list(p, filename)?,
            Rule::type_expr => return_type = Some(parse_type_expr(p, filename)?),
            Rule::block => body = Some(parse_block(p, filename)?),
            _ => {}
        }
    }
    // RFC-0248: a closure parameter has no default.
    if let Some(defaulted) = params.iter().find(|p| p.default.is_some()) {
        return Err(MetelError::type_error(
            crate::data::error::TypeErrorCode::T0049,
            format!(
                "closure parameter `{}` declares a default; a default belongs to a named function's \
                 parameter, and a closure applies one by calling that function with `..`",
                defaulted.name
            ),
            &defaulted.span,
        ));
    }
    Ok(Expr::Closure {
        captures,
        call_multiplicity,
        call_mutation,
        asserts_copy,
        params,
        return_type,
        body: body.ok_or_else(|| MetelError::internal("closure: missing body block"))?,
        span,
    })
}

fn parse_capture_list(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<CaptureSpec>, MetelError> {
    pair.into_inner()
        .filter(|p| p.as_rule() == Rule::capture_item)
        .map(|item| {
            let span = Span::of(&item, filename);
            let spelling = item.as_str().trim();
            let ident = item
                .clone()
                .into_inner()
                .find(|p| p.as_rule() == Rule::ident)
                .ok_or_else(|| MetelError::internal("capture_item: expected identifier"))?;
            let name = ident.as_str().to_string();
            // An item is classified from its grammar node, not its text: `[a = b.clone()]` ends in `.clone()`.
            if let Some(initializer) = item
                .clone()
                .into_inner()
                .find(|p| p.as_rule() == Rule::expr)
            {
                return Ok(CaptureSpec::Init {
                    name,
                    value: Box::new(parse_expr(initializer, filename)?),
                    span,
                });
            }
            Ok(if spelling.starts_with("&var") {
                CaptureSpec::MutRef { name, span }
            } else if spelling.starts_with('&') {
                CaptureSpec::SharedRef { name, span }
            } else if spelling.ends_with(".clone()") {
                // RFC-0273 section 3: `[x.clone()]` is `[x = x.clone()]`. The call and the name it reads get spans
                // of their own, because spans key the facts about a node.
                let mut call_span = span.clone();
                call_span.end += 1;
                CaptureSpec::Init {
                    value: Box::new(Expr::MethodCall {
                        receiver: Box::new(Expr::Ident(name.clone(), Span::of(&ident, filename))),
                        input_first: false,
                        method: "clone".to_string(),
                        type_args: vec![],
                        args: vec![],
                        span: call_span,
                    }),
                    name,
                    span,
                }
            } else {
                CaptureSpec::Owned { name, span }
            })
        })
        .collect()
}

/// The name a RFC-0221 `label` pair carries: its inner identifier or index, without the dot.
fn unlabel(pair: pest::iterators::Pair<Rule>) -> pest::iterators::Pair<Rule> {
    if pair.as_rule() == Rule::label {
        pair.into_inner()
            .next()
            .expect("a label holds a name or an index")
    } else {
        pair
    }
}

fn parse_struct_literal(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let path_pair = inner
        .next()
        .ok_or_else(|| MetelError::internal("struct_literal: expected path"))?;
    let path = collect_path_components(path_pair)?;
    let mut fields = vec![];
    for p in inner {
        if p.as_rule() == Rule::struct_field_init {
            let field_span = Span::of(&p, filename);
            let mut it = p.into_inner();
            let name_pair = it
                .next()
                .ok_or_else(|| MetelError::internal("struct_literal: expected field name"))?;
            let name = name_pair.as_str().to_string();
            let value = match it.next() {
                Some(expr_pair) => parse_expr(expr_pair, filename)?,
                None => Expr::Ident(name.clone(), field_span),
            };
            fields.push((name, value));
        }
    }
    Ok(Expr::StructLiteral {
        path,
        fields,
        symbol_id: None,
        span,
    })
}

fn parse_record_literal(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut fields = vec![];
    let mut spread = None;
    for p in pair.into_inner() {
        if p.as_rule() == Rule::record_initializer {
            let initializer = p
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("record_initializer: missing initializer"))?;
            if initializer.as_rule() == Rule::record_spread {
                if spread.is_some() {
                    return Err(MetelError::parse(
                        ParseErrorCode::P0001,
                        "a record literal may contain at most one `..` spread",
                        &Span::of(&initializer, filename),
                    ));
                }
                let spread_span = Span::of(&initializer, filename);
                let expr_pair = initializer
                    .into_inner()
                    .next()
                    .ok_or_else(|| MetelError::internal("record_spread: missing expression"))?;
                spread = Some((
                    Box::new(parse_expr(expr_pair, filename)?),
                    fields.len(),
                    spread_span,
                ));
            } else if initializer.as_rule() == Rule::field_init {
                let field_span = Span::of(&initializer, filename);
                let mut it = initializer.into_inner();
                let name_pair = unlabel(
                    it.next()
                        .ok_or_else(|| MetelError::internal("record_lit: expected field name"))?,
                );
                let name = name_pair.as_str().to_string();
                let value = match it.next() {
                    Some(expr_pair) => parse_expr(expr_pair, filename)?,
                    None if name_pair.as_rule() == Rule::label_index => {
                        return Err(MetelError::parse(
                            ParseErrorCode::P0001,
                            format!(
                                "the pun `{{ .{name} }}` names no variable: no variable is called `{name}`; \
                                 write `.{name} = value`"
                            ),
                            &field_span,
                        ));
                    }
                    None => Expr::Ident(name.clone(), field_span),
                };
                fields.push((name, value));
            }
        }
    }
    check_record_literal_labels(&fields, filename, &span)?;
    Ok(Expr::RecordLiteral {
        fields,
        spread,
        span,
    })
}

fn check_record_literal_labels(
    fields: &[(String, Expr)],
    filename: &str,
    span: &Span,
) -> Result<(), MetelError> {
    let mut labels = std::collections::HashSet::with_capacity(fields.len());
    for (name, _) in fields {
        if !labels.insert(name) {
            return Err(record_duplicate_label_error(
                name,
                filename,
                span,
                "record literal",
            ));
        }
    }
    Ok(())
}

fn parse_record_projection_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let path_pair = inner
        .next()
        .ok_or_else(|| MetelError::internal("record_projection_expr: expected path"))?;
    let path_span = Span::of(&path_pair, filename);
    let path = collect_path_components(path_pair)?;
    let mut fields: Vec<String> = inner.map(|p| unlabel(p).as_str().to_string()).collect();
    sort_record_labels(&mut fields, filename, &span, "record projection")?;
    Ok(Expr::RecordProjection {
        path,
        path_span,
        fields,
        span,
    })
}

/// The arguments of a `type_args` list: types, row splices and literal rows.
fn parse_type_args(
    p: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<TypeExpr>, MetelError> {
    let mut args = vec![];
    for arg in p.into_inner() {
        match arg.as_rule() {
            Rule::type_expr => args.push(parse_type_expr(arg, filename)?),
            // RFC-0121 item 2 (metel-core#1310), representation
            // only: `Session<..R>` / `Session<..>` -- a row
            // splice slotted directly into this `Named`'s
            // existing args list.
            Rule::row_arg => {
                let row = arg
                    .into_inner()
                    .next()
                    .ok_or_else(|| MetelError::internal("row_arg: expected a row"))?;
                if row.as_rule() == Rule::row_literal {
                    // RFC-0180: `..{ host: String, ..R }` / `..{}`.
                    let lit = row.into_inner().next().ok_or_else(|| {
                        MetelError::internal("row_literal: expected a record type")
                    })?;
                    args.push(TypeExpr::RowArgLiteral(Box::new(parse_type_expr(
                        lit, filename,
                    )?)));
                } else {
                    let tail_span = Span::of(&row, filename);
                    let var = row
                        .into_inner()
                        .find(|q| q.as_rule() == Rule::ident)
                        .map(|q| q.as_str().to_string());
                    args.push(TypeExpr::RowArg(RowTail {
                        var,
                        span: tail_span,
                        bare: false,
                    }));
                }
            }
            _ => {}
        }
    }
    Ok(args)
}

/// RFC-0253: `Self.{ … }` inside a nominal `extend` block is its target with its arguments.
fn self_projection_base(path: &mut Vec<String>, args: &mut Vec<TypeExpr>) {
    if path.len() == 1
        && path[0] == "Self"
        && args.is_empty()
        && let Some((target, target_args)) = row_binders::self_projection_base()
        && !target_args.is_empty()
    {
        *path = target;
        *args = target_args;
    }
}

fn collect_path_components(pair: pest::iterators::Pair<Rule>) -> Result<Vec<String>, MetelError> {
    let mut parts = Vec::new();
    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::path_root => {
                parts.push(path_root_to_component(parse_path_root(p)?));
            }
            Rule::ident => parts.push(p.as_str().to_string()),
            r => return Err(MetelError::internal(format!("path: unexpected rule {r:?}"))),
        }
    }
    Ok(parts)
}

fn path_root_to_component(root: PathRoot) -> String {
    match root {
        PathRoot::Root => "root".to_string(),
        PathRoot::Std => "std".to_string(),
        PathRoot::Self_ => "self".to_string(),
        PathRoot::Super => "super".to_string(),
        PathRoot::Name(name) => name,
    }
}

// ── Assignment ────────────────────────────────────────────────────────────────

fn parse_assign_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("assign_expr: expected first child"))?;

    // assign_expr = { unary_expr ~ assign_op ~ assign_expr | or_expr }
    // If first child is unary_expr and next is assign_op, it's an assignment.
    // Otherwise it's an or_expr chain.
    match first.as_rule() {
        Rule::unary_expr => {
            let lhs = parse_unary_expr(first, filename)?;
            match inner.next() {
                Some(op_pair) if op_pair.as_rule() == Rule::assign_op => {
                    let op = parse_assign_op(op_pair.as_str());
                    let rhs = parse_expr(
                        inner
                            .next()
                            .ok_or_else(|| MetelError::internal("assign_expr: expected rhs"))?,
                        filename,
                    )?;
                    let target = expr_to_assign_target(lhs)?;
                    Ok(Expr::Assign {
                        target,
                        op,
                        value: Box::new(rhs),
                        span,
                    })
                }
                _ => Ok(lhs), // shouldn't happen with valid grammar
            }
        }
        Rule::or_expr => parse_lr_binary(first, filename),
        _ => parse_expr(first, filename),
    }
}

// ── Binary expressions (left-recursive) ──────────────────────────────────────

/// Handles `or_expr`, `and_expr`, `cmp_expr`, `range_expr`, `add_expr`, `mul_expr`.
/// All follow the pattern: operand (op operand)* where op is a named rule.
fn parse_lr_binary(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("binary_expr: expected first operand"))?;
    let mut expr = parse_expr(first, filename)?;

    // Consume op/operand pairs
    while let Some(op_pair) = inner.next() {
        let op = parse_bin_op(&op_pair);
        let rhs_pair = inner
            .next()
            .ok_or_else(|| MetelError::internal("binary_expr: expected rhs operand"))?;
        let rhs = parse_expr(rhs_pair, filename)?;
        let op_span = Span::of(&op_pair, filename);
        expr = Expr::BinOp(Box::new(expr), op, Box::new(rhs), op_span);
    }
    let _ = span; // span used in outer call if needed
    Ok(expr)
}

// ── Ascription and Cast ───────────────────────────────────────────────────────

fn parse_asc_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("asc_expr: expected operand"))?;
    let expr = parse_expr(first, filename)?;
    match inner.next() {
        Some(ty_pair) => {
            let ann = parse_type_expr(ty_pair, filename)?;
            Ok(Expr::Ascribe {
                expr: Box::new(expr),
                ann,
                span,
            })
        }
        None => Ok(expr),
    }
}

fn parse_cast_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("cast_expr: expected operand"))?;
    let mut expr = parse_expr(first, filename)?;
    for p in inner {
        if p.as_rule() == Rule::type_expr {
            let target_type = parse_type_expr(p, filename)?;
            expr = Expr::Cast {
                expr: Box::new(expr),
                target_type,
                span: span.clone(),
            };
        }
    }
    Ok(expr)
}

// ── Unary ─────────────────────────────────────────────────────────────────────

fn parse_unary_expr(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let text = pair.as_str();
    let child = pair
        .into_inner()
        .next_back()
        .ok_or_else(|| MetelError::internal("unary_expr: expected operand"))?;
    if text.starts_with('!') {
        Ok(Expr::UnaryOp(
            UnaryOp::Not,
            Box::new(parse_expr(child, filename)?),
            span,
        ))
    } else if text.starts_with("&var") {
        Ok(Expr::UnaryOp(
            UnaryOp::RefMut,
            Box::new(parse_expr(child, filename)?),
            span,
        ))
    } else if text.starts_with('&') {
        Ok(Expr::UnaryOp(
            UnaryOp::Ref,
            Box::new(parse_expr(child, filename)?),
            span,
        ))
    } else if text.starts_with('-') {
        Ok(Expr::UnaryOp(
            UnaryOp::Neg,
            Box::new(parse_expr(child, filename)?),
            span,
        ))
    } else if text.starts_with('*') {
        // RFC-0110: explicit dereference.
        Ok(Expr::UnaryOp(
            UnaryOp::Deref,
            Box::new(parse_expr(child, filename)?),
            span,
        ))
    } else {
        parse_expr(child, filename)
    }
}

// ── Postfix ───────────────────────────────────────────────────────────────────

fn parse_pipeline_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let mut parts = pair.into_inner();
    let input = parts
        .next()
        .ok_or_else(|| MetelError::internal("pipeline_expr: expected input"))?;
    parts.try_fold(parse_expr(input, filename)?, |input, stage| {
        parse_pipeline_stage(input, stage, filename)
    })
}

/// RFC-0258: a chain `f >-> g?` is written here as a call to the marker name
/// [`crate::data::ast::COMPOSE_MARKER`] whose arguments are the operands. A stage that ends in an
/// unparenthesized `?` carries it as a [`Expr::NamedArg`] named `?`, because grouping leaves no node to tell
/// `(f()?)` from `f()?`. Name resolution runs next; the chain is then lowered to the closure it means
/// (`clause_expansion::composition`), so nothing after that pass sees the marker.
fn parse_compose_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut operands: Vec<_> = pair.into_inner().collect();
    if operands.len() == 1 {
        let only = operands
            .pop()
            .ok_or_else(|| MetelError::internal("compose_expr: missing operand"))?;
        return parse_expr(only, filename);
    }
    let mut args = Vec::new();
    for operand in operands {
        let propagates = operand.as_str().trim_end().ends_with('?');
        let operand_span = Span::of(&operand, filename);
        let parsed = parse_expr(operand, filename)?;
        args.push(match parsed {
            Expr::PropagateError { expr, .. } if propagates => Expr::NamedArg {
                name: "?".to_string(),
                value: expr,
                span: operand_span,
            },
            other => other,
        });
    }
    Ok(Expr::Call {
        callee: Box::new(Expr::Ident(
            crate::data::ast::COMPOSE_MARKER.to_string(),
            span.clone(),
        )),
        input_first: false,
        type_args: Vec::new(),
        args,
        span,
    })
}

fn parse_pipeline_stage(
    input: Expr,
    stage: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&stage, filename);
    let mut parts = stage.clone().into_inner();
    let primary_is_path = parts.next().is_some_and(|primary| {
        primary
            .into_inner()
            .next()
            .is_some_and(|inner| inner.as_rule() == Rule::path_expr)
    });
    let mut suffix = parts.next_back();
    if suffix
        .as_ref()
        .is_some_and(|postfix| postfix.as_str() == "?")
    {
        suffix = parts.next_back();
    }
    let path_call = suffix.is_some() && primary_is_path && parts.next().is_none();
    let method_call = suffix.is_some_and(|postfix| {
        let written = postfix.as_str();
        written.starts_with('.') && written.ends_with(')')
    });
    // Grouping a callee leaves no expression node, so validate its source shape.
    let mut stage = parse_postfix_expr(stage, filename)?;
    let call = match &mut stage {
        Expr::PropagateError { expr, .. } => expr.as_mut(),
        call => call,
    };
    match call {
        Expr::Call {
            args, input_first, ..
        } if path_call => {
            args.insert(0, input);
            *input_first = true;
        }
        Expr::MethodCall {
            args, input_first, ..
        } if method_call => {
            args.insert(0, input);
            *input_first = true;
        }
        _ => {
            return Err(MetelError::parse(
                ParseErrorCode::P0001,
                "a pipeline stage must be a written path or method call, optionally ending in `?`",
                &span,
            ));
        }
    }
    Ok(stage)
}

fn parse_postfix_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let mut inner = pair.into_inner();
    let primary = inner
        .next()
        .ok_or_else(|| MetelError::internal("postfix_expr: expected primary"))?;
    let mut expr = parse_expr(primary, filename)?;
    for postfix in inner {
        if postfix.as_rule() == Rule::postfix {
            expr = apply_postfix(expr, postfix, filename)?;
        }
    }
    Ok(expr)
}

fn parse_type_args_pair(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<TypeExpr>, MetelError> {
    pair.into_inner()
        .filter_map(|p| match p.as_rule() {
            Rule::type_expr => Some(parse_type_expr(p, filename)),
            // RFC-0121 item 2 (metel-core#1310): a row splice is
            // grammar-legal here too (`type_args` is shared), but an
            // explicit turbofish call's type arguments have no
            // row-polymorphic meaning designed yet -- reject explicitly
            // rather than silently dropping the argument.
            Rule::row_arg => Some(Err(MetelError::parse(
                ParseErrorCode::P0001,
                "a row splice (`..R`) is not supported in an explicit call's \
                 type argument list",
                &Span::of(&p, filename),
            ))),
            _ => None,
        })
        .collect()
}

// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn apply_postfix(
    base: Expr,
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Expr, MetelError> {
    let span = Span::of(&pair, filename);
    let text = pair.as_str();
    let mut inner = pair.into_inner();

    if text.starts_with("::<") {
        // Turbofish free function call: children are type_args, then optional arg_list
        let targs_pair = inner
            .next()
            .ok_or_else(|| MetelError::internal("turbofish call: expected type_args"))?;
        let type_args = parse_type_args_pair(targs_pair, filename)?;
        let args = match inner.next() {
            Some(a) if a.as_rule() == Rule::arg_list => collect_args(a.into_inner(), filename)?,
            _ => vec![],
        };
        Ok(Expr::Call {
            input_first: false,
            callee: Box::new(base),
            type_args,
            args,
            span,
        })
    } else if text.starts_with('(') {
        // Function call: postfix children are (arg_list?), so unwrap one level
        let args = match inner.next() {
            Some(a) if a.as_rule() == Rule::arg_list => collect_args(a.into_inner(), filename)?,
            _ => vec![],
        };
        Ok(Expr::Call {
            input_first: false,
            callee: Box::new(base),
            type_args: vec![],
            args,
            span,
        })
    } else if text.starts_with('[') {
        // Index
        let idx = parse_expr(
            inner
                .next()
                .ok_or_else(|| MetelError::internal("postfix index: expected index expr"))?,
            filename,
        )?;
        Ok(Expr::Index {
            object: Box::new(base),
            index: Box::new(idx),
            span,
        })
    } else if text == "?" {
        Ok(Expr::PropagateError {
            expr: Box::new(base),
            span,
        })
    } else {
        // Dot postfix — first named child is decimal_int or ident
        let first = inner
            .next()
            .ok_or_else(|| MetelError::internal("postfix dot: expected field name or index"))?;
        match first.as_rule() {
            Rule::decimal_int => {
                let idx = first.as_str().parse::<usize>().map_err(|_| {
                    MetelError::internal(format!(
                        "postfix dot: '{}' is not a valid tuple index",
                        first.as_str()
                    ))
                })?;
                // RFC-0151: `t.0` is field access on the numeric label `.0`.
                Ok(Expr::FieldAccess {
                    object: Box::new(base),
                    field: idx.to_string(),
                    span,
                })
            }
            Rule::ident => {
                let name = first.as_str().to_string();
                if text.contains("::<") {
                    // Method call with turbofish: next child is type_args, then optional arg_list
                    let targs_pair = inner.next().ok_or_else(|| {
                        MetelError::internal("method turbofish: expected type_args")
                    })?;
                    let type_args = parse_type_args_pair(targs_pair, filename)?;
                    let args = match inner.next() {
                        Some(a) if a.as_rule() == Rule::arg_list => {
                            collect_args(a.into_inner(), filename)?
                        }
                        _ => vec![],
                    };
                    Ok(Expr::MethodCall {
                        input_first: false,
                        receiver: Box::new(base),
                        method: name,
                        type_args,
                        args,
                        span,
                    })
                } else if text.contains('(') {
                    // Method call without turbofish (arg_list may be absent if call has no args)
                    let args = match inner.next() {
                        Some(a) if a.as_rule() == Rule::arg_list => {
                            collect_args(a.into_inner(), filename)?
                        }
                        _ => vec![],
                    };
                    Ok(Expr::MethodCall {
                        input_first: false,
                        receiver: Box::new(base),
                        method: name,
                        type_args: vec![],
                        args,
                        span,
                    })
                } else {
                    Ok(Expr::FieldAccess {
                        object: Box::new(base),
                        field: name,
                        span,
                    })
                }
            }
            r => Err(MetelError::internal(format!(
                "postfix dot: unexpected child rule {r:?}"
            ))),
        }
    }
}

fn collect_args(
    pairs: pest::iterators::Pairs<Rule>,
    filename: &str,
) -> Result<Vec<Expr>, MetelError> {
    pairs
        .filter_map(|p| match p.as_rule() {
            Rule::call_arg => Some(parse_call_arg(p, filename)),
            // RFC-0248: the final `..`.
            Rule::use_defaults => Some(Ok(Expr::UseDefaults(Span::of(&p, filename)))),
            _ => None,
        })
        .collect()
}

/// One call argument: a keyword argument `name = value` (RFC-0223) or a plain expression.
fn parse_call_arg(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Expr, MetelError> {
    let inner = pair.into_inner().next().ok_or_else(|| {
        MetelError::internal("call_arg: expected a keyword argument or an expression")
    })?;
    match inner.as_rule() {
        Rule::keyword_arg => {
            let span = Span::of(&inner, filename);
            let mut parts = inner.into_inner();
            let name = parts
                .next()
                .ok_or_else(|| MetelError::internal("keyword_arg: expected a name"))?
                .as_str()
                .to_string();
            let value = parse_expr(
                parts
                    .next()
                    .ok_or_else(|| MetelError::internal("keyword_arg: expected a value"))?,
                filename,
            )?;
            Ok(Expr::NamedArg {
                name,
                value: Box::new(value),
                span,
            })
        }
        _ => parse_expr(inner, filename),
    }
}

fn parse_match_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<MatchExpr, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let scrutinee = parse_expr(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("match_expr: expected scrutinee"))?,
        filename,
    )?;
    let arms: Vec<MatchArm> = inner
        .filter(|p| p.as_rule() == Rule::match_arm)
        .map(|p| parse_match_arm(p, filename))
        .collect::<Result<_, _>>()?;
    Ok(MatchExpr {
        scrutinee: Box::new(scrutinee),
        arms,
        span,
    })
}

fn parse_match_arm(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<MatchArm, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let pattern = parse_pattern(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("match_arm: expected pattern"))?,
        filename,
    )?;

    // Remaining children: optionally a guard `expr`, then body `block | expr`.
    let remaining: Vec<_> = inner.collect();
    let (body_pair, guard_pairs) = remaining
        .split_last()
        .ok_or_else(|| MetelError::internal("match_arm: expected body"))?;

    let guard = guard_pairs
        .iter()
        .find(|p| p.as_rule() == Rule::expr)
        .map(|p| parse_expr(p.clone(), filename))
        .transpose()?;

    let body = match body_pair.as_rule() {
        Rule::block => parse_block(body_pair.clone(), filename)?,
        Rule::expr | Rule::stmt_expr => {
            let body_span = Span::of(body_pair, filename);
            let expr = parse_expr(body_pair.clone(), filename)?;
            Block {
                stmts: vec![],
                tail: Some(Box::new(expr)),
                span: body_span,
            }
        }
        _ => return Err(MetelError::internal("match_arm: unexpected body rule")),
    };

    Ok(MatchArm {
        pattern,
        guard,
        body,
        span,
    })
}

/// `field_pat_list = { ident ~ ("," ~ ident)* ~ ("," ~ record_rest)? ~ ","? | record_rest }`
/// (RFC-0032 §4/§5) -- shared by `record_pattern` and `enum_pattern`'s fieldful forms.
/// Returns (named fields, one span per field, whether a trailing `..` was present).
fn parse_field_pat_list(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> (Vec<String>, Vec<Span>, bool) {
    let mut fields = vec![];
    let mut field_spans = vec![];
    let mut rest = false;
    for child in pair.into_inner() {
        match child.as_rule() {
            Rule::ident => {
                field_spans.push(Span::of(&child, filename));
                fields.push(child.as_str().to_string());
            }
            Rule::record_rest => rest = true,
            _ => {}
        }
    }
    (fields, field_spans, rest)
}

/// The names a record pattern binds, the row label each reads, their spans, the discarded labels, whether it
/// has a `..`, and a named remainder (RFC-0151: `.label: name` binds `name`).
type ParsedRecordFieldPatList = (
    Vec<String>,
    Vec<String>,
    Vec<Span>,
    Vec<String>,
    Vec<(String, Pattern)>,
    bool,
    Option<(String, Span)>,
);

fn parse_record_field_pat_list(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<ParsedRecordFieldPatList, MetelError> {
    let mut fields = vec![];
    let mut labels = vec![];
    let mut field_spans = vec![];
    let mut ignored_fields = vec![];
    let mut nested = vec![];
    let mut rest = false;
    let mut rest_binding = None;
    for child in pair.into_inner() {
        match child.as_rule() {
            Rule::record_field_pat => {
                let mut parts = child.into_inner();
                let field = unlabel(
                    parts
                        .next()
                        .expect("record_field_pat always contains a label"),
                );
                match parts.next() {
                    // `.label: _`: the field must be present and is discarded.
                    Some(target) if target.as_rule() == Rule::record_field_discard => {
                        ignored_fields.push(field.as_str().to_string());
                    }
                    // `.label: name` binds the field to `name`; any other pattern is matched against the field.
                    Some(target) => {
                        let sub = parse_pattern(target, filename)?;
                        if let Pattern::Binding(name, name_span) = sub {
                            field_spans.push(name_span);
                            fields.push(name);
                            labels.push(field.as_str().to_string());
                        } else {
                            let binder = crate::data::ast::nested_binder(field.as_str());
                            field_spans.push(sub.span().clone());
                            fields.push(binder.clone());
                            labels.push(field.as_str().to_string());
                            nested.push((binder, sub));
                        }
                    }
                    // `.label`: the pun binds the label's own name.
                    None => {
                        field_spans.push(Span::of(&field, filename));
                        fields.push(field.as_str().to_string());
                        labels.push(field.as_str().to_string());
                    }
                }
            }
            Rule::record_rest => rest = true,
            Rule::record_rest_binding => {
                let name = child.into_inner().next();
                if let Some(name) = name {
                    let name_span = Span::of(&name, filename);
                    rest_binding = Some((name.as_str().to_string(), name_span));
                    rest = true;
                }
            }
            _ => {}
        }
    }
    Ok((
        fields,
        labels,
        field_spans,
        ignored_fields,
        nested,
        rest,
        rest_binding,
    ))
}

#[allow(clippy::too_many_lines)]
fn parse_pattern(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Pattern, MetelError> {
    match pair.as_rule() {
        Rule::pattern => {
            // The anonymous wildcard alternative (`"_" ~ !(...))`) produces a
            // Rule::pattern pair with no children, so check for it first.
            if pair.as_str().trim() == "_" {
                return Ok(Pattern::Wildcard(Span::of(&pair, filename)));
            }
            let inner = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("pattern: missing inner rule"))?;
            parse_pattern(inner, filename)
        }
        // RFC-0151: `()` is the pattern of the empty row.
        Rule::unit_pattern => Ok(Pattern::Record {
            fields: vec![],
            labels: vec![],
            field_spans: vec![],
            ignored_fields: vec![],
            nested: vec![],
            rest: false,
            rest_binding: None,
            span: Span::of(&pair, filename),
        }),
        Rule::tuple_pattern => {
            let span = Span::of(&pair, filename);
            let one_element_tuple = pair
                .clone()
                .into_inner()
                .any(|p| p.as_rule() == Rule::one_comma);
            let mut pats: Vec<Pattern> = pair
                .into_inner()
                .filter(|p| p.as_rule() == Rule::pattern)
                .map(|p| parse_pattern(p, filename))
                .collect::<Result<_, _>>()?;
            if pats.len() == 1 && !one_element_tuple {
                return Ok(pats.remove(0));
            }
            Ok(tuple_pattern_as_record(pats, span))
        }
        Rule::record_pattern => {
            let span = Span::of(&pair, filename);
            let field_list = pair
                .into_inner()
                .find(|p| p.as_rule() == Rule::record_field_pat_list)
                .ok_or_else(|| {
                    MetelError::internal("record_pattern: missing record_field_pat_list")
                })?;
            let (
                mut fields,
                mut labels,
                mut field_spans,
                mut ignored_fields,
                nested,
                rest,
                rest_binding,
            ) = parse_record_field_pat_list(field_list, filename)?;
            sort_record_pattern_fields(
                &mut fields,
                &mut labels,
                &mut field_spans,
                filename,
                &span,
            )?;
            ignored_fields.sort_by(|a, b| crate::data::types::label_cmp(a, b));
            if let Some(duplicate) = ignored_fields
                .windows(2)
                .find(|pair| pair[0] == pair[1])
                .map(|pair| pair[0].as_str())
                .or_else(|| {
                    ignored_fields
                        .iter()
                        .find(|label| labels.contains(label))
                        .map(String::as_str)
                })
            {
                return Err(record_duplicate_label_error(
                    duplicate,
                    filename,
                    &span,
                    "record pattern",
                ));
            }
            Ok(Pattern::Record {
                fields,
                labels,
                field_spans,
                ignored_fields,
                nested,
                rest,
                rest_binding,
                span,
            })
        }
        Rule::enum_pattern => {
            let span = Span::of(&pair, filename);
            // Two grammar alternatives share this rule: qualified `Enum::Variant`
            // (optionally `{ fields }`) and, per RFC-0107, bare fieldful `Variant
            // { fields }` -- the latter also covers a struct pattern (`Point { x, y }`),
            // ambiguous with a bare enum variant until the scrutinee's type is known
            // (`resolve_bare_variant` / `resolve_struct_pattern`). Every top-level
            // `Rule::ident` child here is a path segment (one for the bare form, two
            // for `Enum::Variant`) -- `field_pat_list`'s own idents are a separate
            // top-level child, not flattened into this iteration, harvested below via
            // its own `Rule::field_pat_list` arm.
            let mut path = vec![];
            let mut fields = vec![];
            let mut field_spans = vec![];
            let mut rest = false;
            for child in pair.into_inner() {
                match child.as_rule() {
                    Rule::ident => path.push(child.as_str().to_string()),
                    Rule::field_pat_list => {
                        let (f, s, r) = parse_field_pat_list(child, filename);
                        fields = f;
                        field_spans = s;
                        rest = r;
                    }
                    _ => {}
                }
            }
            Ok(Pattern::EnumVariant {
                path,
                fields,
                field_spans,
                rest,
                span,
            })
        }
        Rule::literal_pattern => {
            let span = Span::of(&pair, filename);
            let lit_pair = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("literal_pattern: expected literal"))?;
            // Delegate to parse_literal_expr and extract the Literal.
            let Expr::Literal(lit, _) = parse_literal_expr(&lit_pair, filename)? else {
                return Err(MetelError::internal(
                    "literal_pattern: expected literal expr",
                ));
            };
            Ok(Pattern::Literal(lit, span))
        }
        Rule::bind_pattern => {
            let span = Span::of(&pair, filename);
            let name = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("bind_pattern: expected name"))?
                .as_str()
                .to_string();
            Ok(Pattern::Binding(name, span))
        }
        Rule::array_pattern => {
            let span = Span::of(&pair, filename);
            // array_pattern = { "[" ~ array_pat_body ~ "]" }
            // array_pat_body = { (pattern ~ ("," ~ pattern)* ~ ("," ~ rest_pat)? | rest_pat)? }
            let body_pair = pair
                .into_inner()
                .find(|p| p.as_rule() == Rule::array_pat_body)
                .ok_or_else(|| MetelError::internal("array_pattern: missing body"))?;
            let mut elems = vec![];
            let mut rest = None;
            for child in body_pair.into_inner() {
                match child.as_rule() {
                    Rule::pattern => elems.push(parse_pattern(child, filename)?),
                    Rule::rest_pat => {
                        let ident_pair = child
                            .into_inner()
                            .find(|p| p.as_rule() == Rule::ident)
                            .ok_or_else(|| MetelError::internal("rest_pat: expected ident"))?;
                        let ident_span = Span::of(&ident_pair, filename);
                        rest = Some((ident_pair.as_str().to_string(), ident_span));
                    }
                    _ => {}
                }
            }
            Ok(Pattern::Array { elems, rest, span })
        }
        // Wildcard: the `"_" ~ !(...)` alternative in `pattern` is anonymous;
        // pest emits no sub-rule, so `pair.as_rule() == Rule::pattern` and
        // `pair.as_str() == "_"` — handled by the outer `pattern` arm above
        // which recurses into the single child. If there is no child and the
        // text is "_", we match here.
        _ if pair.as_str().trim() == "_" => Ok(Pattern::Wildcard(Span::of(&pair, filename))),
        r => Err(MetelError::internal(format!(
            "pattern: unexpected rule {r:?}"
        ))),
    }
}

fn parse_bin_op(pair: &pest::iterators::Pair<Rule>) -> BinOp {
    match pair.as_rule() {
        Rule::add_op => {
            if pair.as_str() == "-" {
                BinOp::Sub
            } else {
                BinOp::Add
            }
        }
        Rule::mul_op => match pair.as_str() {
            "/" => BinOp::Div,
            "%" => BinOp::Rem,
            _ => BinOp::Mul,
        },
        Rule::or_op => BinOp::Or,
        Rule::and_op => BinOp::And,
        Rule::range_op => {
            if pair.as_str() == "..=" {
                BinOp::RangeInclusive
            } else {
                BinOp::Range
            }
        }
        Rule::cmp_op => match pair.as_str() {
            "==" => BinOp::Eq,
            "!=" => BinOp::Ne,
            "<=" => BinOp::Le,
            ">=" => BinOp::Ge,
            "<" => BinOp::Lt,
            _ => BinOp::Gt,
        },
        _ => BinOp::Add, // fallback
    }
}

fn parse_assign_op(s: &str) -> AssignOp {
    match s {
        "+=" => AssignOp::AddAssign,
        "-=" => AssignOp::SubAssign,
        "*=" => AssignOp::MulAssign,
        "/=" => AssignOp::DivAssign,
        "%=" => AssignOp::RemAssign,
        _ => AssignOp::Assign,
    }
}

/// Whether `expr` can be the object of a field, tuple-element or index assignment target: a name,
/// a dereference, or a field, element or index chain rooted at one of those.
fn is_assignable_place(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(..) | Expr::UnaryOp(UnaryOp::Deref, ..) => true,
        Expr::FieldAccess { object, .. } | Expr::Index { object, .. } => {
            is_assignable_place(object)
        }
        _ => false,
    }
}

/// The error for an assignment target that is not a place, or whose object is not (metel-core#1591,
/// metel-core#1740).
fn not_an_assignment_target(expr: &Expr) -> MetelError {
    MetelError::parse(
        ParseErrorCode::P0001,
        "cannot assign to this expression; an assignment target is a name, a field \
         (`x.f`), a tuple element (`t.0`), an index (`a[i]`) or a dereference (`*p`), and \
         the object of a field, element or index must itself be one of these",
        expr.span(),
    )
}

fn expr_to_assign_target(expr: Expr) -> Result<AssignTarget, MetelError> {
    if let Expr::FieldAccess { object, .. } | Expr::Index { object, .. } = &expr
        && !is_assignable_place(object)
    {
        return Err(not_an_assignment_target(object));
    }
    match expr {
        Expr::Ident(name, span) => Ok(AssignTarget::Ident(name, span)),
        // RFC-0110: `*p = v`.
        Expr::UnaryOp(UnaryOp::Deref, object, span) => Ok(AssignTarget::Deref { object, span }),
        Expr::FieldAccess {
            object,
            field,
            span,
        } => Ok(AssignTarget::FieldAccess {
            object,
            field,
            span,
        }),
        Expr::Index {
            object,
            index,
            span,
        } => Ok(AssignTarget::Index {
            object,
            index,
            span,
        }),
        other => Err(not_an_assignment_target(&other)),
    }
}

/// Shared by `open_record_type`'s own parsing and `row_equation`'s right-hand
/// side (RFC-0121 §2's row decomposition) -- both productions share the exact
/// same inner shape: a sequence of `record_type_field`s followed by one
/// `row_tail`.
fn parse_open_record_fields_and_tail(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<(Vec<(String, TypeExpr)>, RowTail), MetelError> {
    let span = Span::of(&pair, filename);
    let mut fields = vec![];
    let mut tail = None;
    for inner_pair in pair.into_inner() {
        match inner_pair.as_rule() {
            Rule::record_type_field => {
                let mut inner = inner_pair.into_inner();
                let name = unlabel(inner.next().ok_or_else(|| {
                    MetelError::internal("open_record_type: expected field name")
                })?)
                .as_str()
                .to_string();
                let ty = parse_type_expr(
                    inner.next().ok_or_else(|| {
                        MetelError::internal("open_record_type: expected field type")
                    })?,
                    filename,
                )?;
                fields.push((name, ty));
            }
            Rule::row_tail => {
                let tail_span = Span::of(&inner_pair, filename);
                let var = inner_pair
                    .into_inner()
                    .find(|p| p.as_rule() == Rule::ident)
                    .map(|p| p.as_str().to_string());
                tail = Some(RowTail {
                    var,
                    span: tail_span,
                    bare: false,
                });
            }
            Rule::bare_row_tail => {
                tail = Some(RowTail {
                    var: Some(inner_pair.as_str().to_string()),
                    span: Span::of(&inner_pair, filename),
                    bare: true,
                });
            }
            _ => {}
        }
    }
    sort_type_record_fields(&mut fields, filename, &span)?;
    let tail = tail.ok_or_else(|| MetelError::internal("open_record_type: expected a row tail"))?;
    Ok((fields, tail))
}

#[allow(clippy::only_used_in_recursion)]
// Exhaustive match over every AST/type-system variant; splitting it up would
// scatter one coherent dispatch table across many small functions with no
// real gain in clarity.
#[allow(clippy::too_many_lines)]
fn parse_type_expr(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<TypeExpr, MetelError> {
    match pair.as_rule() {
        Rule::type_expr => {
            let inner = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("type_expr: missing inner rule"))?;
            // metel-core#1461: a function parameter reaches its open projection directly
            // (`fun_decl_param`), never through `type_expr`; here it sits in a return type,
            // annotation, field or under a reference, which the type engine has no
            // representation for yet (the follow-up is metel-core#1462).
            if inner.as_rule() == Rule::open_record_projection_type {
                let span = Span::of(&inner, filename);
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    format!(
                        "an open projection `{}` is accepted only as a function parameter type; \
                         use a row argument (`Session<..R>`), an open record (`{{ fd: i64, ..R }}`), \
                         or a closed projection (`Handle.{{ fd }}`)",
                        inner.as_str()
                    ),
                    &span,
                ));
            }
            parse_type_expr(inner, filename)
        }
        // `()` is the empty closed row (RFC-0231), so it parses to the type `.{}` writes.
        Rule::unit_type => Ok(TypeExpr::Record(Vec::new())),
        // RFC-0078: `!` lowers to the same AST shape the `Never` identifier
        // spelling already produces, reusing all existing `Never` machinery.
        Rule::never_type => Ok(TypeExpr::Named(
            "Never".to_string(),
            vec![],
            Span::of(&pair, filename).into(),
        )),
        // RFC-0151: `(T)` groups; it is `T`.
        Rule::grouped_type => {
            let inner = pair
                .into_inner()
                .find(|p| p.as_rule() == Rule::type_expr)
                .ok_or_else(|| MetelError::internal("grouped_type: expected a type"))?;
            parse_type_expr(inner, filename)
        }
        Rule::tuple_type => {
            let elems = pair
                .into_inner()
                .filter(|p| p.as_rule() == Rule::type_expr)
                .map(|p| parse_type_expr(p, filename))
                .collect::<Result<_, _>>()?;
            // RFC-0151: `(A, B)` is the row type `.{ .0: A, .1: B }`.
            let elems: Vec<TypeExpr> = elems;
            Ok(TypeExpr::Record(
                elems
                    .into_iter()
                    .enumerate()
                    .map(|(index, elem)| (index.to_string(), elem))
                    .collect(),
            ))
        }
        Rule::record_type | Rule::row_literal_closed => {
            let span = Span::of(&pair, filename);
            let mut fields = vec![];
            for field_pair in pair.into_inner() {
                if field_pair.as_rule() != Rule::record_type_field {
                    continue;
                }
                let mut inner = field_pair.into_inner();
                let name = unlabel(
                    inner
                        .next()
                        .ok_or_else(|| MetelError::internal("record_type: expected field name"))?,
                )
                .as_str()
                .to_string();
                let ty = parse_type_expr(
                    inner
                        .next()
                        .ok_or_else(|| MetelError::internal("record_type: expected field type"))?,
                    filename,
                )?;
                fields.push((name, ty));
            }
            sort_type_record_fields(&mut fields, filename, &span)?;
            Ok(TypeExpr::Record(fields))
        }
        // RFC-0121: `{ x: f64, ..R }` / `{ .. }`, reached only from a
        // `fun_decl` parameter's type (`fun_decl_param`'s own
        // `open_record_type | type_expr` alternative, not `param`'s plain
        // `type_expr`) -- see `TypeExpr::OpenRecord`'s doc comment.
        Rule::open_record_type | Rule::row_literal_open => {
            let (fields, tail) = parse_open_record_fields_and_tail(pair, filename)?;
            Ok(TypeExpr::OpenRecord(fields, tail))
        }
        Rule::reference_type => {
            let elem = parse_type_expr(
                pair.into_inner().next().ok_or_else(|| {
                    MetelError::internal("reference_type: expected referent type")
                })?,
                filename,
            )?;
            Ok(TypeExpr::Reference(Box::new(elem)))
        }
        Rule::mut_reference_type => {
            let elem = parse_type_expr(
                pair.into_inner()
                    .find(|p| p.as_rule() == Rule::type_expr)
                    .ok_or_else(|| {
                        MetelError::internal("mut_reference_type: expected referent type")
                    })?,
                filename,
            )?;
            Ok(TypeExpr::MutReference(Box::new(elem)))
        }
        Rule::bracket_array_type => {
            let mut inner = pair.into_inner();
            let elem = parse_type_expr(
                inner.next().ok_or_else(|| {
                    MetelError::internal("bracket_array_type: expected element type")
                })?,
                filename,
            )?;
            // The `";" ~ decimal_int` suffix is optional (RFC-0171): present means
            // `[T; N]` (fixed-size), absent means `[T]` (dynamic).
            match inner.next() {
                Some(n_pair) => {
                    let n_str = n_pair.as_str();
                    let n: u64 = n_str.parse().map_err(|_| {
                        MetelError::internal(format!(
                            "bracket_array_type: count '{n_str}' is not a valid u64"
                        ))
                    })?;
                    Ok(TypeExpr::SizedArray(Box::new(elem), n))
                }
                None => Ok(TypeExpr::Array(Box::new(elem))),
            }
        }
        Rule::retired_fun_type => Err(MetelError::parse(
            ParseErrorCode::P0001,
            "function types now use `fun(T): U`",
            &Span::of(&pair, filename),
        )),
        Rule::fun_type => {
            let mut params = vec![];
            let mut return_type = None;
            let mut call_multiplicity = CallMultiplicity::Many;
            let mut call_mutation = CallMutation::Reading;
            let mut use_multiplicity = UseMultiplicity::Move;
            for p in pair.into_inner() {
                match p.as_rule() {
                    Rule::fun_type_qualifier => match p.as_str() {
                        "copy" => {
                            if use_multiplicity == UseMultiplicity::Copy {
                                return Err(MetelError::parse(
                                    ParseErrorCode::P0001,
                                    "duplicate `copy` function type qualifier",
                                    &Span::of(&p, filename),
                                ));
                            }
                            use_multiplicity = UseMultiplicity::Copy;
                        }
                        "once" => {
                            if call_multiplicity == CallMultiplicity::Once {
                                return Err(MetelError::parse(
                                    ParseErrorCode::P0001,
                                    "duplicate `once` function type qualifier",
                                    &Span::of(&p, filename),
                                ));
                            }
                            call_multiplicity = CallMultiplicity::Once;
                        }
                        "var" => {
                            if call_mutation == CallMutation::Mutating {
                                return Err(MetelError::parse(
                                    ParseErrorCode::P0001,
                                    "duplicate `var` function type qualifier",
                                    &Span::of(&p, filename),
                                ));
                            }
                            call_mutation = CallMutation::Mutating;
                        }
                        _ => {}
                    },
                    Rule::type_list => {
                        params = p
                            .into_inner()
                            .filter(|q| q.as_rule() == Rule::type_expr)
                            .map(|p| parse_type_expr(p, filename))
                            .collect::<Result<_, _>>()?;
                    }
                    Rule::type_expr => return_type = Some(Box::new(parse_type_expr(p, filename)?)),
                    _ => {}
                }
            }
            // `once var` is `once`: the capability chain has three steps, and `once` is the top one
            // whatever else is written (closures legality-29).
            if call_multiplicity == CallMultiplicity::Once {
                call_mutation = CallMutation::Reading;
            }
            Ok(TypeExpr::Fun {
                params,
                return_type,
                call_multiplicity,
                call_mutation,
                use_multiplicity,
            })
        }
        Rule::named_type => {
            let mut inner = pair.into_inner();
            let path_pair = inner
                .next()
                .ok_or_else(|| MetelError::internal("named_type: expected name"))?;
            let name_span = Span::of(&path_pair, filename);
            let name = collect_path_components(path_pair)?.join("::");
            let mut args = vec![];
            for p in inner {
                if p.as_rule() == Rule::type_args {
                    args.extend(parse_type_args(p, filename)?);
                }
            }
            Ok(TypeExpr::Named(name, args, name_span.into()))
        }
        Rule::record_projection_type => {
            let span = Span::of(&pair, filename);
            let mut inner = pair.into_inner();
            let path_pair = inner
                .next()
                .ok_or_else(|| MetelError::internal("record_projection_type: expected path"))?;
            let mut path = collect_path_components(path_pair)?;
            let mut args = vec![];
            let mut fields: Vec<String> = vec![];
            for p in inner {
                if p.as_rule() == Rule::type_args {
                    args = parse_type_args(p, filename)?;
                } else {
                    fields.push(unlabel(p).as_str().to_string());
                }
            }
            self_projection_base(&mut path, &mut args);
            sort_record_labels(&mut fields, filename, &span, "record projection")?;
            Ok(TypeExpr::RecordProjection {
                path,
                args,
                fields,
                span,
            })
        }
        // RFC-0121 installment 2: `Handle.{ fd, ..R }` / `Handle.{ .. }` --
        // reached only from a `fun_decl` parameter's type
        // (`open_record_projection_type`, not `record_projection_type`).
        Rule::open_record_projection_type => {
            let span = Span::of(&pair, filename);
            let mut inner = pair.into_inner();
            let path_pair = inner.next().ok_or_else(|| {
                MetelError::internal("open_record_projection_type: expected path")
            })?;
            let path = collect_path_components(path_pair)?;
            let mut args = vec![];
            let mut fields = vec![];
            let mut tail = None;
            for p in inner {
                match p.as_rule() {
                    Rule::type_args => args = parse_type_args(p, filename)?,
                    Rule::label => fields.push(unlabel(p).as_str().to_string()),
                    Rule::row_tail => {
                        let tail_span = Span::of(&p, filename);
                        let var = p
                            .into_inner()
                            .find(|q| q.as_rule() == Rule::ident)
                            .map(|q| q.as_str().to_string());
                        tail = Some(RowTail {
                            var,
                            span: tail_span,
                            bare: false,
                        });
                    }
                    Rule::bare_row_tail => {
                        tail = Some(RowTail {
                            var: Some(p.as_str().to_string()),
                            span: Span::of(&p, filename),
                            bare: true,
                        });
                    }
                    _ => {}
                }
            }
            sort_record_labels(&mut fields, filename, &span, "record projection")?;
            let tail = tail.ok_or_else(|| {
                MetelError::internal("open_record_projection_type: expected a row tail")
            })?;
            let mut path = path;
            self_projection_base(&mut path, &mut args);
            Ok(TypeExpr::OpenRecordProjection {
                path,
                args,
                fields,
                tail,
                span,
            })
        }
        // RFC-0130: `extends Aspect` (renamed from `impl Aspect`). The AST node
        // keeps the internal name `ImplAspect`.
        Rule::extends_type => {
            let span = Span::of(&pair, filename);
            let source_spell = pair.as_str().to_string();
            let bound_pair = pair
                .into_inner()
                .next()
                .ok_or_else(|| MetelError::internal("extends_type: expected bound"))?;
            let bound = parse_type_expr(bound_pair, filename)?;
            Ok(TypeExpr::ImplAspect {
                bound: Box::new(bound),
                source_spell,
                span,
            })
        }
        Rule::dyn_type => {
            let span = Span::of(&pair, filename);
            let mut inner = pair.into_inner();
            let bound_pair = inner
                .next()
                .ok_or_else(|| MetelError::internal("dyn_type: expected bound"))?;
            let bound = parse_type_expr(bound_pair, filename)?;
            let markers = inner
                .map(|marker| parse_type_expr(marker, filename))
                .collect::<Result<_, _>>()?;
            Ok(TypeExpr::DynAspect {
                bound: Box::new(bound),
                markers,
                span,
            })
        }
        r => Err(MetelError::internal(format!(
            "type_expr: unexpected rule {r:?}"
        ))),
    }
}

fn sort_type_record_fields(
    fields: &mut [(String, TypeExpr)],
    filename: &str,
    span: &Span,
) -> Result<(), MetelError> {
    fields.sort_by(|(left, _), (right, _)| crate::data::types::label_cmp(left, right));
    for pair in fields.windows(2) {
        if pair[0].0 == pair[1].0 {
            return Err(record_duplicate_label_error(
                &pair[0].0,
                filename,
                span,
                "record type",
            ));
        }
    }
    Ok(())
}

fn sort_record_labels(
    fields: &mut [String],
    filename: &str,
    span: &Span,
    context: &str,
) -> Result<(), MetelError> {
    fields.sort_by(|a, b| crate::data::types::label_cmp(a, b));
    for pair in fields.windows(2) {
        if pair[0] == pair[1] {
            return Err(record_duplicate_label_error(
                &pair[0], filename, span, context,
            ));
        }
    }
    Ok(())
}

/// Like [`sort_record_labels`] but keeps `field_spans` aligned to `fields`
/// through the sort (metel-core#1052).
fn sort_record_pattern_fields(
    fields: &mut Vec<String>,
    labels: &mut Vec<String>,
    field_spans: &mut Vec<Span>,
    filename: &str,
    span: &Span,
) -> Result<(), MetelError> {
    let mut entries: Vec<(String, String, Span)> = labels
        .drain(..)
        .zip(fields.drain(..))
        .zip(field_spans.drain(..))
        .map(|((label, binder), binder_span)| (label, binder, binder_span))
        .collect();
    entries.sort_by(|a, b| crate::data::types::label_cmp(&a.0, &b.0));
    for w in entries.windows(2) {
        if w[0].0 == w[1].0 {
            return Err(record_duplicate_label_error(
                &w[0].0,
                filename,
                span,
                "record pattern",
            ));
        }
    }
    for (label, binder, binder_span) in entries {
        labels.push(label);
        fields.push(binder);
        field_spans.push(binder_span);
    }
    Ok(())
}

fn record_duplicate_label_error(
    label: &str,
    _filename: &str,
    span: &Span,
    context: &str,
) -> MetelError {
    MetelError::parse(
        ParseErrorCode::P0001,
        format!("duplicate label `{label}` in {context}"),
        span,
    )
}

fn parse_for_in_stmt(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<ForInStmt, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let first = inner
        .next()
        .ok_or_else(|| MetelError::internal("for_in: expected binding"))?;
    let (mutable, binding) = if first.as_rule() == Rule::ident {
        (false, first.as_str().to_string())
    } else {
        let name = inner
            .next()
            .ok_or_else(|| MetelError::internal("for_in: expected binding name after var"))?
            .as_str()
            .to_string();
        (true, name)
    };
    let iterable = parse_expr(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("for_in: expected iterable expression"))?,
        filename,
    )?;
    let body = parse_block(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("for_in: expected body block"))?,
        filename,
    )?;
    Ok(ForInStmt {
        binding,
        mutable,
        iterable,
        body,
        span,
    })
}

fn parse_block(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Block, MetelError> {
    let span = Span::of(&pair, filename);
    let mut stmts = vec![];
    let mut tail = None;
    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::block_item => {
                let inner = p
                    .into_inner()
                    .next()
                    .ok_or_else(|| MetelError::internal("block_item: missing inner rule"))?;
                match inner.as_rule() {
                    Rule::block_expr_stmt => {
                        let expr_pair = inner
                            .into_inner()
                            .next()
                            .ok_or_else(|| MetelError::internal("block_expr_stmt: missing expr"))?;
                        let expr = match expr_pair.as_rule() {
                            Rule::if_expr => parse_if_expr(expr_pair, filename)?,
                            Rule::match_expr => Expr::Match(parse_match_expr(expr_pair, filename)?),
                            Rule::loop_expr => parse_loop_expr(expr_pair, filename)?,
                            r => {
                                return Err(MetelError::internal(format!(
                                    "block_expr_stmt: unexpected rule {r:?}"
                                )));
                            }
                        };
                        stmts.push(Decl::Stmt(Box::new(Stmt::Expr(expr))));
                    }
                    Rule::let_pattern_decl => {
                        let span = Span::of(&inner, filename);
                        let mutable = inner.as_str().starts_with("var")
                            || inner.as_str().starts_with("let var");
                        let mut parts = inner.into_inner();
                        if parts.peek().is_some_and(|p| p.as_rule() == Rule::mut_kw) {
                            parts.next();
                        }
                        let pattern = parse_pattern(
                            parts.next().ok_or_else(|| {
                                MetelError::internal("let_pattern_decl: missing pattern")
                            })?,
                            filename,
                        )?;
                        let value = parse_expr(
                            parts.next().ok_or_else(|| {
                                MetelError::internal("let_pattern_decl: missing value")
                            })?,
                            filename,
                        )?;
                        stmts.push(Decl::LetPattern(LetPatternDecl {
                            pattern,
                            mutable,
                            value,
                            span,
                        }));
                    }
                    Rule::decl => stmts.extend(parse_decl(inner, filename)?),
                    r => {
                        return Err(MetelError::internal(format!(
                            "block_item: unexpected rule {r:?}"
                        )));
                    }
                }
            }
            Rule::decl => stmts.extend(parse_decl(p, filename)?),
            Rule::expr => tail = Some(Box::new(parse_expr(p, filename)?)),
            _ => {}
        }
    }
    Ok(Block { stmts, tail, span })
}

/// RFC-0189: the entries of one row bound must be able to hold together, and a negative entry needs an
/// open row (a closed row already excludes every label it does not list).
fn check_row_bound_entries(
    fields: &[RowBoundField],
    open: bool,
    span: &Span,
) -> Result<(), MetelError> {
    let invalid = |message: String| {
        MetelError::type_error(crate::data::error::TypeErrorCode::T0043, message, span)
    };
    if !open && let Some(entry) = fields.iter().find(|f| f.negated) {
        return Err(invalid(format!(
            "the closed row bound has a negative entry `!.{}`, which states nothing: a closed row already \
             excludes every label it does not list; add `..` or drop the entry",
            entry.label
        )));
    }
    for negative in fields.iter().filter(|f| f.negated) {
        for positive in fields
            .iter()
            .filter(|f| !f.negated && f.label == negative.label)
        {
            let same_type = match (&positive.ty, &negative.ty) {
                (Some(p), Some(n)) => format!("{p:?}") == format!("{n:?}"),
                _ => false,
            };
            if negative.ty.is_none() || same_type {
                return Err(invalid(format!(
                    "the entries for `.{}` cannot all hold: the bound requires the label and also forbids it",
                    negative.label
                )));
            }
        }
    }
    Ok(())
}

/// A bound that carries negative entries is the positive bound of its other entries plus the negative
/// bound of the negative ones: `{ .p: T, !.x, !.y: U, .. }` is `{ .p: T, .. }` and `!{ .x, .y: U }`
/// (RFC-0189: the whole-row `!{ .. }` is sugar for the entry form), which the checker already knows.
fn split_negative_entries(bound: Bound) -> Result<Vec<Bound>, MetelError> {
    let BoundHead::Row(row) = &bound.head else {
        return Ok(vec![bound]);
    };
    let has_negative_entry = row.fields.iter().any(|f| f.negated);
    if bound.polarity == Polarity::Negative && has_negative_entry {
        return Err(MetelError::type_error(
            crate::data::error::TypeErrorCode::T0043,
            "a negative entry inside an outer `!{ .. }` is a double negation: the outer `!` already means \
             \"none of these\"; write the positive spelling, `.{ .a, !.b, .. }`",
            &bound.span,
        ));
    }
    if bound.polarity == Polarity::Positive {
        check_row_bound_entries(&row.fields, row.open, &bound.span)?;
    }
    if !has_negative_entry {
        return Ok(vec![bound]);
    }
    let (negatives, positives): (Vec<RowBoundField>, Vec<RowBoundField>) =
        row.fields.iter().cloned().partition(|f| f.negated);
    let mut out = Vec::new();
    if !positives.is_empty() {
        out.push(Bound {
            polarity: Polarity::Positive,
            head: BoundHead::Row(RowBound {
                fields: positives,
                open: true,
            }),
            assoc_bindings: bound.assoc_bindings.clone(),
            span: bound.span.clone(),
        });
    }
    out.push(Bound {
        polarity: Polarity::Negative,
        head: BoundHead::Row(RowBound {
            fields: negatives
                .into_iter()
                .map(|f| RowBoundField {
                    negated: false,
                    ..f
                })
                .collect(),
            open: false,
        }),
        assoc_bindings: vec![],
        span: bound.span,
    });
    Ok(out)
}

fn parse_bound_list(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<Vec<Bound>, MetelError> {
    let mut bounds = Vec::new();
    for p in pair.into_inner().filter(|p| p.as_rule() == Rule::bound) {
        bounds.extend(split_negative_entries(parse_bound(p, filename)?)?);
    }
    Ok(bounds)
}

fn parse_bound(pair: pest::iterators::Pair<Rule>, filename: &str) -> Result<Bound, MetelError> {
    let span = Span::of(&pair, filename);
    let mut polarity = Polarity::Positive;
    let mut head = None;
    let mut assoc_bindings = vec![];
    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::bang => polarity = Polarity::Negative,
            // RFC-0225: a whole-row negative bound, `!{ .token: i64, .. }`.
            Rule::neg_row_bound => {
                polarity = Polarity::Negative;
                head = Some(BoundHead::Row(parse_row_bound(p, filename)?));
            }
            Rule::bound_head => {
                let mut inner = p.into_inner();
                let first = inner
                    .next()
                    .ok_or_else(|| MetelError::internal("bound_head: expected content"))?;
                match first.as_rule() {
                    Rule::row_bound => {
                        if polarity == Polarity::Negative {
                            return Err(MetelError::parse(
                                ParseErrorCode::P0001,
                                "a whole-row negative bound is written `!{ ... }`, not `!.{ ... }`",
                                &Span::of(&first, filename),
                            ));
                        }
                        head = Some(BoundHead::Row(parse_row_bound(first, filename)?));
                    }
                    Rule::type_path => {
                        let name_span = Span::of(&first, filename);
                        let name = collect_path_components(first)?.join("::");
                        let mut args = vec![];
                        for arg in inner.filter(|q| q.as_rule() == Rule::bound_arg) {
                            let inner_arg = arg.into_inner().next().ok_or_else(|| {
                                MetelError::internal("bound_arg: expected content")
                            })?;
                            match inner_arg.as_rule() {
                                Rule::assoc_binding => {
                                    let mut it = inner_arg.into_inner();
                                    let assoc_name = it
                                        .next()
                                        .ok_or_else(|| {
                                            MetelError::internal("assoc_binding: expected name")
                                        })?
                                        .as_str()
                                        .to_string();
                                    let ty = parse_type_expr(
                                        it.next().ok_or_else(|| {
                                            MetelError::internal("assoc_binding: expected type")
                                        })?,
                                        filename,
                                    )?;
                                    assoc_bindings.push((assoc_name, ty));
                                }
                                Rule::type_expr => args.push(parse_type_expr(inner_arg, filename)?),
                                r => {
                                    return Err(MetelError::internal(format!(
                                        "bound_arg: unexpected rule {r:?}"
                                    )));
                                }
                            }
                        }
                        head = Some(BoundHead::Aspect(TypeExpr::Named(
                            name,
                            args,
                            name_span.into(),
                        )));
                    }
                    r => {
                        return Err(MetelError::internal(format!(
                            "bound_head: unexpected rule {r:?}"
                        )));
                    }
                }
            }
            _ => {}
        }
    }
    let head = head.ok_or_else(|| MetelError::internal("bound: expected bound_head"))?;

    // RFC-0118 §2: a negative row bound takes no `..` — absence has no rest to quantify
    // over. The grammar cannot express that (polarity and the row are separate pairs), and
    // the checker ignores `open` on the negative path, so without this the `..` would be
    // silently accepted as a no-op.
    if polarity == Polarity::Negative
        && let BoundHead::Row(row) = &head
        && row.open
    {
        return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    "a negative row bound takes no `..`: it names labels that must be absent, and absence has no rest to quantify over".to_string(),
                    &span,
                ));
    }

    Ok(Bound {
        polarity,
        head,
        assoc_bindings,
        span,
    })
}

fn parse_row_bound(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<RowBound, MetelError> {
    let span = Span::of(&pair, filename);
    let mut fields = Vec::new();
    let open = pair
        .clone()
        .into_inner()
        .any(|p| p.as_rule() == Rule::row_bound_tail);
    for p in pair.into_inner() {
        // The only other thing `row_bound` can yield is the trailing `..`, which is
        // already captured in `open` above.
        if p.as_rule() == Rule::row_field {
            let mut inner = p.into_inner().peekable();
            let negated = inner.next_if(|q| q.as_rule() == Rule::bang).is_some();
            let label = unlabel(
                inner
                    .next()
                    .ok_or_else(|| MetelError::internal("row_field: expected label"))?,
            )
            .as_str()
            .to_string();
            let ty = inner
                .next()
                .map(|te| parse_type_expr(te, filename))
                .transpose()?;
            fields.push(RowBoundField { label, ty, negated });
        }
    }
    // A stable sort keeps the written order of the repeated negative entries of one label.
    fields.sort_by(|a, b| crate::data::types::label_cmp(&a.label, &b.label));
    for pair in fields.windows(2) {
        if pair[0].label == pair[1].label && !pair[0].negated && !pair[1].negated {
            return Err(record_duplicate_label_error(
                &pair[0].label,
                filename,
                &span,
                "row bound",
            ));
        }
    }
    Ok(RowBound { fields, open })
}

fn parse_where_clause(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<WhereClause, MetelError> {
    let mut constraints = vec![];
    let mut row_equations = vec![];
    let mut field_wise = vec![];
    for p in pair.into_inner() {
        if p.as_rule() != Rule::where_constraint {
            continue;
        }
        let mut it = p.into_inner();
        let first = it
            .next()
            .ok_or_else(|| MetelError::internal("where_constraint: expected a constraint"))?;
        if first.as_rule() == Rule::row_equation {
            let span = Span::of(&first, filename);
            let mut inner = first.into_inner();
            let var = inner
                .next()
                .ok_or_else(|| MetelError::internal("row_equation: expected row variable"))?
                .as_str()
                .to_string();
            let rhs = inner
                .next()
                .ok_or_else(|| MetelError::internal("row_equation: expected right-hand side"))?;
            let (fields, tail) = if matches!(
                rhs.as_rule(),
                Rule::open_record_type | Rule::row_literal_open
            ) {
                parse_open_record_fields_and_tail(rhs, filename)?
            } else {
                // RFC-0121 §2: a decomposition with no tail at all is
                // pointless -- identical to an ordinary bound -- so the
                // grammar accepts a bare `type_expr` here (matching the
                // RFC's own literal production) only to give this a clear
                // rejection rather than a silent parse failure.
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    "a row equation's right-hand side must be an open record \
                     type with a `..Rest` tail (e.g. `R = { token: Token, ..Rest }`)",
                    &Span::of(&rhs, filename),
                ));
            };
            row_equations.push(RowEquation {
                var,
                fields,
                tail,
                span,
            });
            continue;
        }
        if first.as_rule() == Rule::field_wise_constraint {
            let span = Span::of(&first, filename);
            let mut inner = first.into_inner();
            let var = inner
                .next()
                .ok_or_else(|| {
                    MetelError::internal("field_wise_constraint: expected row variable")
                })?
                .as_str()
                .to_string();
            let bounds = inner
                .next()
                .map(|bl| parse_bound_list(bl, filename))
                .transpose()?
                .unwrap_or_default();
            field_wise.push(FieldWiseConstraint { var, bounds, span });
            continue;
        }
        let is_record = false;
        if first.as_rule() == Rule::record_kw {
            let span = Span::of(&first, filename);
            let written = it.next().map_or("T", |name| name.as_str()).to_string();
            return Err(retired_parameter_kind("record", &written, &span));
        }
        let name_pair = first;
        let name = name_pair.as_str().to_string();
        let bounds = it
            .next()
            .map(|bl| parse_bound_list(bl, filename))
            .transpose()?
            .unwrap_or_default();
        constraints.push(WhereConstraint {
            name,
            is_record,
            bounds,
        });
    }
    Ok(WhereClause {
        constraints,
        row_equations,
        field_wise,
    })
}

/// Names written as the row of a record parameter anywhere in an item: a `..R` tail or row
/// argument, the variable of a field-wise constraint, or the left side of a row equation.
/// RFC-0186: a `record R` parameter used this way is a row parameter; no separate kind
/// keyword says so.
fn row_uses_of<'i>(
    pairs: impl Iterator<Item = pest::iterators::Pair<'i, Rule>>,
) -> std::collections::HashSet<String> {
    let mut uses = std::collections::HashSet::new();
    for top in pairs {
        for p in std::iter::once(top.clone()).chain(top.into_inner().flatten()) {
            match p.as_rule() {
                Rule::row_tail => {
                    if let Some(name) = p.into_inner().next() {
                        uses.insert(name.as_str().to_string());
                    }
                }
                Rule::bare_row_tail => {
                    uses.insert(p.as_str().to_string());
                }
                Rule::field_wise_constraint | Rule::row_equation => {
                    if let Some(name) = p.into_inner().find(|inner| inner.as_rule() == Rule::ident)
                    {
                        uses.insert(name.as_str().to_string());
                    }
                }
                _ => {}
            }
        }
    }
    uses
}

/// RFC-0243 (records legality-1): `record X { … }` is not a declaration form. The error asks for a
/// struct with every field public, and a row binder for each `record`-kinded parameter.
fn retired_record_declaration(pair: pest::iterators::Pair<Rule>, filename: &str) -> MetelError {
    let span = Span::of(&pair, filename);
    let mut name = String::new();
    let mut row_params = vec![];
    for p in pair.into_inner() {
        match p.as_rule() {
            Rule::ident if name.is_empty() => name = p.as_str().to_string(),
            Rule::generic_params => {
                for param in p.into_inner() {
                    let mut it = param.into_inner();
                    if let (Some(kw), Some(ident)) = (it.next(), it.next())
                        && matches!(kw.as_rule(), Rule::record_kw | Rule::row_kw)
                    {
                        row_params.push(format!("`<..{}>`", ident.as_str()));
                    }
                }
            }
            _ => {}
        }
    }
    let params = if row_params.is_empty() {
        String::new()
    } else {
        format!(", with {} for its row parameters", row_params.join(", "))
    };
    MetelError::parse(
        ParseErrorCode::P0001,
        format!(
            "the `record` declaration is retired: declare `struct {name} {{ pub … }}` with every \
             field public{params}; a struct meets row bounds through its public fields"
        ),
        &span,
    )
}

/// RFC-0254: `record T` (and the older `row R`) as a generic parameter kind is retired.
fn retired_parameter_kind(kw: &str, name: &str, span: &Span) -> MetelError {
    MetelError::parse(
        ParseErrorCode::P0001,
        format!(
            "the `{kw}` parameter kind is retired; a parameter's kind follows its use: write \
             `<..{name}>` with `.{{ {name} }}` for a row, or `<{name}>` with a row bound \
             (`{name}: .{{ .x: i64, .. }}`) to keep the argument's type"
        ),
        span,
    )
}

fn parse_generic_params(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
    row_uses: &std::collections::HashSet<String>,
) -> Result<Vec<GenericParam>, MetelError> {
    let mut params = vec![];
    for p in pair.into_inner() {
        if p.as_rule() == Rule::generic_param {
            let mut it = p.into_inner();
            let mut is_record = false;
            let mut is_row = false;
            let mut row_binder = false;
            let first = it
                .next()
                .ok_or_else(|| MetelError::internal("generic_param: expected name"))?;
            let name_pair = match first.as_rule() {
                Rule::row_binder_dots => {
                    // RFC-0208: `<..R>` binds a row; it is always a row parameter.
                    row_binder = true;
                    is_row = true;
                    it.next()
                        .ok_or_else(|| MetelError::internal("generic_param: expected name"))?
                }
                Rule::record_kw | Rule::row_kw => {
                    // RFC-0254: the `record` parameter kind is retired (and `row` before it); a
                    // parameter's kind follows its use.
                    let span = Span::of(&first, filename);
                    let kw = first.as_str().to_string();
                    let written = it.next().map_or("R", |name| name.as_str()).to_string();
                    return Err(retired_parameter_kind(&kw, &written, &span));
                }
                _ => first,
            };
            let name = name_pair.as_str().to_string();
            // RFC-0254: a parameter's kind follows its use, not a keyword. One whose row is
            // extracted (`..T`) is a row parameter, as `record T` used that way always was.
            if !row_binder && row_uses.contains(&name) {
                is_record = false;
                is_row = true;
            }
            let bounds = it
                .next()
                .map(|bl| parse_bound_list(bl, filename))
                .transpose()?
                .unwrap_or_default();
            // RFC-0254: a row bound on a plain parameter (`<T: .{ .x: f64, .. }>`) makes it
            // record-kinded, as `<T: …>` was.
            if !is_row && bounds.iter().any(|b| b.row_bound().is_some()) {
                is_record = true;
            }
            params.push(GenericParam {
                name,
                is_record,
                is_row,
                row_binder,
                bounds,
            });
        }
    }
    Ok(params)
}

/// An aspect's own parameters. A bound on a row binder is rejected: nothing would enforce it.
fn parse_aspect_generics(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
    row_uses: &std::collections::HashSet<String>,
    span: &Span,
) -> Result<Vec<GenericParam>, MetelError> {
    let generics = parse_generic_params(pair, filename, row_uses)?;
    if let Some(g) = generics
        .iter()
        .find(|g| g.row_binder && !g.bounds.is_empty())
    {
        return Err(MetelError::parse(
            ParseErrorCode::P0001,
            format!(
                "a bound on an aspect's row binder `{}` is not supported",
                g.name
            ),
            span,
        ));
    }
    Ok(generics)
}

/// A super-aspect entry's aspect and the arguments it names.
fn parse_super_aspect_type(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<(String, Vec<TypeExpr>), MetelError> {
    let mut parts = pair.into_inner();
    let path = parts
        .next()
        .ok_or_else(|| MetelError::internal("super_aspect: expected aspect path"))?
        .as_str()
        .trim()
        .to_string();
    let mut args = Vec::new();
    for list in parts.filter(|part| part.as_rule() == Rule::type_args) {
        for arg in list.into_inner() {
            if arg.as_rule() != Rule::type_expr {
                return Err(MetelError::parse(
                    ParseErrorCode::P0001,
                    "a row splice (`..R`) is not supported in an aspect's own type argument list",
                    &Span::of(&arg, filename),
                ));
            }
            args.push(parse_type_expr(arg, filename)?);
        }
    }
    Ok((path, args))
}

fn parse_aspect_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<AspectDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner().peekable();
    let mut visibility = Visibility::Private;
    if inner.peek().is_some_and(|p| p.as_rule() == Rule::pub_kw) {
        inner.next();
        visibility = Visibility::Public;
    }
    let mut properties = vec![];
    while inner
        .peek()
        .is_some_and(|p| p.as_rule() == Rule::aspect_property)
    {
        let Some(p) = inner.next() else { break };
        let span = Span::of(&p, filename);
        let property = match p.as_str().trim() {
            "declared" => crate::data::ast::AspectProperty::Declared,
            "derivable" => crate::data::ast::AspectProperty::Derivable,
            "implicit" => crate::data::ast::AspectProperty::Implicit,
            _ => crate::data::ast::AspectProperty::Auto,
        };
        properties.push((property, span));
    }
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("aspect_decl: expected name"))?
        .as_str()
        .to_string();
    let mut generics: Vec<GenericParam> = vec![];
    let mut supers = vec![];
    let mut assoc_types = vec![];
    let mut methods = vec![];
    let row_uses = row_uses_of(inner.clone());
    for p in inner {
        match p.as_rule() {
            Rule::super_aspects => {
                for entry in p.into_inner() {
                    if entry.as_rule() != Rule::super_aspect {
                        continue;
                    }
                    let span = Span::of(&entry, filename);
                    let mut negative = false;
                    let mut derived = false;
                    let mut name = String::new();
                    let mut args = Vec::new();
                    for part in entry.into_inner() {
                        match part.as_rule() {
                            Rule::bang => negative = true,
                            Rule::derived_mark => derived = true,
                            _ => (name, args) = parse_super_aspect_type(part, filename)?,
                        }
                    }
                    for arg in &mut args {
                        row_binders::lower_super_argument(&generics, arg)?;
                    }
                    supers.push(crate::data::ast::SuperAspect {
                        name,
                        args,
                        negative,
                        derived,
                        span,
                    });
                }
            }
            // RFC-0235: the colon list and the `deriving` mark are replaced by `requires` and `derived`.
            Rule::legacy_super_aspects => {
                let span = Span::of(&p, filename);
                let mut message = format!(
                    "super-aspects follow `requires`: write `aspect {name} requires ...`, not a colon list"
                );
                if p.as_str().contains("deriving") {
                    message.push_str(" (the mark `deriving` is spelled `derived`)");
                }
                return Err(MetelError::parse(ParseErrorCode::P0001, message, &span));
            }
            Rule::generic_params => {
                generics = parse_aspect_generics(p, filename, &row_uses, &span)?;
            }
            Rule::assoc_type_decl => {
                assoc_types.push(parse_assoc_type_decl(p, filename)?);
            }
            Rule::aspect_method => {
                push_with_companion(&mut methods, parse_aspect_method(p, filename, &generics)?)?;
            }
            _ => {}
        }
    }
    Ok(AspectDecl {
        visibility,
        name,
        row_binders: generics
            .iter()
            .filter(|g| g.row_binder)
            .map(|g| g.name.clone())
            .collect(),
        generics: generics.into_iter().map(|g| g.name).collect(),
        properties,
        supers,
        assoc_types,
        methods,
        span,
    })
}

fn parse_assoc_type_decl(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<AssocTypeDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("assoc_type_decl: expected name"))?
        .as_str()
        .to_string();
    let bounds = inner
        .next()
        .map(|bl| parse_bound_list(bl, filename))
        .transpose()?
        .unwrap_or_default();
    Ok(AssocTypeDecl { name, bounds, span })
}

fn parse_type_alias(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<crate::data::ast::TypeAliasDecl, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner().peekable();
    let visibility = if inner.peek().map(pest::iterators::Pair::as_rule) == Some(Rule::pub_kw) {
        inner.next();
        Visibility::Public
    } else {
        Visibility::Private
    };
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("type_alias: expected name"))?
        .as_str()
        .to_string();
    let mut generics = vec![];
    let mut target = None;
    let row_uses = row_uses_of(inner.clone());
    for p in inner {
        match p.as_rule() {
            Rule::generic_params => generics = parse_generic_params(p, filename, &row_uses)?,
            Rule::type_expr => target = Some(parse_type_expr(p, filename)?),
            _ => {}
        }
    }
    Ok(crate::data::ast::TypeAliasDecl {
        visibility,
        name,
        generics,
        target: target.ok_or_else(|| MetelError::internal("type_alias: expected target type"))?,
        span,
    })
}

fn parse_assoc_type_def(
    pair: pest::iterators::Pair<Rule>,
    filename: &str,
) -> Result<AssocTypeDef, MetelError> {
    let span = Span::of(&pair, filename);
    let mut inner = pair.into_inner();
    let name = inner
        .next()
        .ok_or_else(|| MetelError::internal("assoc_type_def: expected name"))?
        .as_str()
        .to_string();
    let ty = parse_type_expr(
        inner
            .next()
            .ok_or_else(|| MetelError::internal("assoc_type_def: expected type"))?,
        filename,
    )?;
    Ok(AssocTypeDef { name, ty, span })
}

fn parse_char_inner(s: &str) -> Option<char> {
    if let Some(rest) = s.strip_prefix('\\') {
        let mut chars = rest.chars();
        match chars.next()? {
            'n' => Some('\n'),
            't' => Some('\t'),
            'r' => Some('\r'),
            '\\' => Some('\\'),
            '\'' => Some('\''),
            'u' => {
                let hex = rest.strip_prefix("u{")?.strip_suffix('}')?;
                let code = u32::from_str_radix(hex, 16).ok()?;
                char::from_u32(code)
            }
            _ => None,
        }
    } else {
        let mut chars = s.chars();
        let c = chars.next()?;
        if chars.next().is_none() {
            Some(c)
        } else {
            None
        }
    }
}

fn unescape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('\\') | None => out.push('\\'),
                Some('"') => out.push('"'),
                Some('$') => out.push('$'),
                Some(c) => {
                    out.push('\\');
                    out.push(c);
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[cfg(test)]
mod path_segment_span_tests {
    use super::parse;
    use crate::data::ast::{Decl, Expr};

    /// The tail expression of `fn main`.
    fn main_tail(src: &str) -> Expr {
        let program = parse(src, "t.mtl").expect("parse");
        let main = program
            .decls
            .iter()
            .find_map(|d| match d {
                Decl::Fun(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .expect("fn main");
        main.body.tail.as_deref().expect("tail expr").clone()
    }

    // arch-verifies: ["arch.parsing.requirement-3"]
    #[test]
    fn multi_segment_path_carries_one_span_per_segment() {
        // `mod::inner::Thing` — three segments, each span slicing its own name.
        let src = "fun main() -> i64 { mod::inner::Thing }\n";
        let Expr::Path(segments, seg_spans, _) = main_tail(src) else {
            panic!("expected an Expr::Path");
        };
        assert_eq!(segments, ["mod", "inner", "Thing"]);
        assert_eq!(seg_spans.len(), 3);
        for (name, span) in segments.iter().zip(&seg_spans) {
            assert_eq!(&src[span.start..span.end], name);
            assert_eq!(span.filename, "t.mtl");
        }
        // Segments are in source order, non-overlapping, left to right.
        assert!(seg_spans[0].end <= seg_spans[1].start);
        assert!(seg_spans[1].end <= seg_spans[2].start);
    }

    #[test]
    fn keyword_root_path_spans_cover_the_root_segment() {
        let src = "fun main() -> i64 { root::top::V }\n";
        let Expr::Path(segments, seg_spans, _) = main_tail(src) else {
            panic!("expected an Expr::Path");
        };
        assert_eq!(segments, ["root", "top", "V"]);
        assert_eq!(seg_spans.len(), segments.len());
        assert_eq!(&src[seg_spans[0].start..seg_spans[0].end], "root");
    }

    #[test]
    fn two_segment_path_in_call_position_keeps_segment_spans() {
        let src = "fun main() -> i64 { helpers::run() }\n";
        let Expr::Call { callee, .. } = main_tail(src) else {
            panic!("expected the tail to be a call");
        };
        let Expr::Path(segments, seg_spans, _) = *callee else {
            panic!("expected the callee to be an Expr::Path");
        };
        assert_eq!(segments, ["helpers", "run"]);
        assert_eq!(seg_spans.len(), 2);
        assert_eq!(&src[seg_spans[0].start..seg_spans[0].end], "helpers");
        assert_eq!(&src[seg_spans[1].start..seg_spans[1].end], "run");
    }
}

#[cfg(test)]
mod keyword_reservation_tests {
    //! Every word in the grammar's `keyword` rule is reserved. PEG ordered choice commits to the first
    //! matching alternative, so a keyword listed after one of its own prefixes (`as` before `aspect`)
    //! silently stopped being reserved; this test reads the rule and checks each word.

    use super::parse;

    fn keywords() -> Vec<String> {
        let grammar = include_str!("../../../grammar.pest");
        let start = grammar.find("keyword = @{").expect("keyword rule");
        let body = &grammar[start..];
        let end = body
            .find("~ !(ASCII_ALPHANUMERIC")
            .expect("keyword rule end");
        let mut words = Vec::new();
        let mut rest = &body[..end];
        while let Some(open) = rest.find('"') {
            let after = &rest[open + 1..];
            let close = after.find('"').expect("closing quote");
            words.push(after[..close].to_string());
            rest = &after[close + 1..];
        }
        words
    }

    #[test]
    fn every_keyword_is_reserved() {
        let words = keywords();
        assert!(words.len() > 30, "found only {} keywords", words.len());
        for word in &words {
            let source = format!("fun main() {{ let {word} := 1; }}\n");
            assert!(
                parse(&source, "t.mtl").is_err(),
                "`{word}` parses as a binding name, so it is not reserved"
            );
        }
    }

    #[test]
    fn identifiers_that_begin_with_a_keyword_are_not_reserved() {
        for word in keywords() {
            let source = format!("fun main() {{ let {word}_value := 1; let {word}2 := 2; }}\n");
            assert!(
                parse(&source, "t.mtl").is_ok(),
                "`{word}_value` or `{word}2` was rejected as an identifier"
            );
        }
    }
}

#[cfg(test)]
mod keyword_argument_tests {
    //! RFC-0223 section 3 (metel-core#1857): `call_arg = { keyword_arg | expr }`. These are the grammar cases of the
    //! prototype, kept as parse-level tests. Binding a keyword to a parameter is the checker's (metel-core#1858).

    use super::parse;
    use crate::data::ast::{BinOp, Decl, Expr};

    fn main_tail(src: &str) -> Expr {
        let program = parse(src, "t.mtl").expect("parse");
        let main = program
            .decls
            .iter()
            .find_map(|d| match d {
                Decl::Fun(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .expect("fn main");
        main.body.tail.as_deref().expect("tail expr").clone()
    }

    fn call_args(src: &str) -> Vec<Expr> {
        match main_tail(src) {
            Expr::Call { args, .. } | Expr::MethodCall { args, .. } => args,
            other => panic!("expected a call, found {other:?}"),
        }
    }

    fn named(arg: &Expr) -> (&str, &Expr) {
        match arg {
            Expr::NamedArg { name, value, .. } => (name.as_str(), value),
            other => panic!("expected a keyword argument, found {other:?}"),
        }
    }

    #[test]
    fn a_keyword_argument_is_a_named_arg_with_its_value() {
        let args = call_args("fun main() { f(x = 1) }\n");
        assert_eq!(args.len(), 1);
        let (name, value) = named(&args[0]);
        assert_eq!(name, "x");
        assert!(matches!(value, Expr::Literal(..)));
    }

    #[test]
    fn positional_and_keyword_arguments_mix_in_written_order() {
        let args = call_args("fun main() { f(a, b = 2, c = d) }\n");
        assert_eq!(args.len(), 3);
        assert!(matches!(&args[0], Expr::Ident(n, _) if n == "a"));
        assert_eq!(named(&args[1]).0, "b");
        let (name, value) = named(&args[2]);
        assert_eq!(name, "c");
        assert!(matches!(value, Expr::Ident(n, _) if n == "d"));
    }

    #[test]
    fn a_positional_argument_after_a_keyword_parses_and_is_a_checker_error() {
        // Grammar level only: rule 1's "positional first" is the checker's error (T0040), not a parse error.
        let args = call_args("fun main() { f(a = 1, 2) }\n");
        assert_eq!(args.len(), 2);
        assert_eq!(named(&args[0]).0, "a");
        assert!(matches!(&args[1], Expr::Literal(..)));
    }

    #[test]
    fn a_trailing_comma_and_a_method_call_take_keyword_arguments() {
        let args = call_args("fun main() { p.m(k = 1,) }\n");
        assert_eq!(args.len(), 1);
        assert_eq!(named(&args[0]).0, "k");
    }

    #[test]
    fn a_turbofish_call_takes_keyword_arguments() {
        let args = call_args("fun main() { f::<i64>(k = 1) }\n");
        assert_eq!(named(&args[0]).0, "k");
    }

    #[test]
    fn a_path_callee_takes_keyword_arguments() {
        let args = call_args("fun main() { Type::make(x = 1, y = 2) }\n");
        assert_eq!(args.len(), 2);
        assert_eq!(named(&args[0]).0, "x");
        assert_eq!(named(&args[1]).0, "y");
    }

    #[test]
    fn a_closure_is_a_keyword_value_and_a_positional_neighbour() {
        let args = call_args("fun main() { f(|v: i64| { v }, k = |w: i64| { w }) }\n");
        assert!(matches!(&args[0], Expr::Closure { .. }));
        let (name, value) = named(&args[1]);
        assert_eq!(name, "k");
        assert!(matches!(value, Expr::Closure { .. }));
    }

    #[test]
    fn a_comparison_is_not_a_keyword_argument() {
        let args = call_args("fun main() { f(x == y) }\n");
        assert_eq!(args.len(), 1);
        assert!(matches!(&args[0], Expr::BinOp(_, BinOp::Eq, _, _)));
    }

    #[test]
    fn type_ascription_keeps_its_meaning_as_a_positional_argument() {
        let args = call_args("fun main() { f(x: i64) }\n");
        assert_eq!(args.len(), 1);
        assert!(matches!(&args[0], Expr::Ascribe { .. }));
    }

    #[test]
    fn the_keyword_argument_span_covers_name_and_value() {
        let src = "fun main() { f(a, port = 5432) }\n";
        let args = call_args(src);
        let Expr::NamedArg { span, .. } = &args[1] else {
            panic!("expected a keyword argument");
        };
        assert_eq!(&src[span.start..span.end], "port = 5432");
    }

    #[test]
    fn a_keyword_value_may_itself_be_a_call_with_keywords() {
        let args = call_args("fun main() { f(a = g(b = 1)) }\n");
        let (name, value) = named(&args[0]);
        assert_eq!(name, "a");
        let Expr::Call { args: inner, .. } = value else {
            panic!("expected a nested call");
        };
        assert_eq!(named(&inner[0]).0, "b");
    }

    #[test]
    fn assignment_is_a_statement_not_an_argument() {
        // RFC-0183: `=` in an argument is always a keyword argument, and `:=` introduces names only,
        // so neither spelling is an assignment passed as a positional argument.
        assert!(parse("fun main() { f(x := 1) }\n", "t.mtl").is_err());
        let args = call_args("fun main() { f(x = 1) }\n");
        assert!(matches!(&args[0], Expr::NamedArg { .. }));
    }
}

#[cfg(test)]
mod architecture_evidence_tests {
    //! Targeted evidence for `arch.parsing.*` claims.

    use super::parse;
    use crate::data::ast::{BinOp, Decl, Expr, Span, Stmt};

    fn main_body(src: &str) -> crate::data::ast::Block {
        let program = parse(src, "t.mtl").expect("parse");
        program
            .decls
            .iter()
            .find_map(|d| match d {
                Decl::Fun(f) if f.name == "main" => Some(f.body.clone()),
                _ => None,
            })
            .expect("fn main")
    }

    // arch-verifies: ["arch.parsing.requirement-3"]
    #[test]
    fn span_is_eq_hash_and_carries_resolved_line_and_column() {
        fn assert_key<T: Eq + std::hash::Hash>() {}
        assert_key::<Span>();

        let program = parse("fun a() {}\n  fun b() {}\n", "t.mtl").expect("parse");
        let Decl::Fun(second) = &program.decls[1] else {
            panic!("expected a fun decl");
        };
        assert_eq!(second.name, "b");
        assert_eq!((second.span.line, second.span.col), (2, 3));
        assert_eq!(second.span.filename, "t.mtl");
        assert!(second.span.start < second.span.end);
    }

    // arch-verifies: ["arch.parsing.requirement-4"]
    #[test]
    fn else_if_is_a_nested_if_in_the_else_block_and_a_bare_if_has_no_else() {
        let body = main_body("fun main() { if (a) { 1 } else if (b) { 2 } else { 3 } }\n");
        let Expr::If {
            else_branch: Some(outer_else),
            ..
        } = *body.tail.expect("tail")
        else {
            panic!("expected an if with an else");
        };
        let Some(nested) = outer_else.tail.as_deref() else {
            panic!("the else block should hold the nested if as its tail");
        };
        assert!(
            matches!(
                nested,
                Expr::If {
                    else_branch: Some(_),
                    ..
                }
            ),
            "`else if` must be a nested `if` inside a block, not a separate chain node"
        );

        let body = main_body("fun main() { if (a) { 1 } }\n");
        assert!(matches!(
            *body.tail.expect("tail"),
            Expr::If {
                else_branch: None,
                ..
            }
        ));
    }

    // arch-verifies: ["arch.parsing.requirement-4"]
    #[test]
    fn control_flow_is_an_expression_in_tail_and_statement_position() {
        // Statement position wraps the very same `Expr` -- there are no
        // statement-only `if`/`match`/`loop` forms.
        let body = main_body(
            "fun main() { if (a) { 1 } else { 2 }; loop { break 1 }; match (x) { _ => 1 }; }\n",
        );
        assert_eq!(body.stmts.len(), 3);
        let stmt_expr = |d: &Decl| match d {
            Decl::Stmt(stmt) => match &**stmt {
                Stmt::Expr(expr) => Some(expr.clone()),
                _ => None,
            },
            _ => None,
        };
        assert!(matches!(stmt_expr(&body.stmts[0]), Some(Expr::If { .. })));
        assert!(matches!(stmt_expr(&body.stmts[1]), Some(Expr::Loop { .. })));
        assert!(matches!(stmt_expr(&body.stmts[2]), Some(Expr::Match(_))));

        let body = main_body("fun main() { match (x) { _ => 1 } }\n");
        assert!(matches!(*body.tail.expect("tail"), Expr::Match(_)));
    }

    // arch-verifies: ["arch.parsing.requirement-6"]
    #[test]
    fn interpolation_lowers_to_add_of_to_string_calls() {
        let body = main_body("fun main() { \"a${x}b\" }\n");
        let Expr::BinOp(_, BinOp::Add, _, _) = *body.tail.expect("tail") else {
            panic!("interpolation should lower to a `+` chain");
        };
        // Somewhere in the chain each hole is a `.to_string()` call.
        fn has_to_string(e: &Expr) -> bool {
            match e {
                Expr::MethodCall { method, .. } if method == "to_string" => true,
                Expr::BinOp(l, _, r, _) => has_to_string(l) || has_to_string(r),
                _ => false,
            }
        }
        let body = main_body("fun main() { \"a${x}b\" }\n");
        assert!(has_to_string(&body.tail.expect("tail")));
    }

    // arch-verifies: ["arch.parsing.requirement-6"]
    #[test]
    fn the_ast_has_no_interpolation_node() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/data/ast.rs");
        let code: String = std::fs::read_to_string(&path)
            .expect("data/ast.rs readable")
            .lines()
            .filter(|line| !line.trim_start().starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            !code.contains("Interpolat"),
            "{} defines an interpolation node; interpolation must lower during parsing",
            path.display()
        );
    }
}

/// RFC-0151: the tuple pattern `(p₀, …, pₙ)` is the record pattern `.{ .0: p₀, …, .n: pₙ }`. A name binds the field, `_`
/// discards it, and any other pattern is matched against it through a generated binder.
fn tuple_pattern_as_record(patterns: Vec<Pattern>, span: Span) -> Pattern {
    let mut fields = vec![];
    let mut labels = vec![];
    let mut field_spans = vec![];
    let mut ignored_fields = vec![];
    let mut nested = vec![];
    for (index, pattern) in patterns.into_iter().enumerate() {
        let label = index.to_string();
        match pattern {
            Pattern::Binding(name, name_span) => {
                field_spans.push(name_span);
                fields.push(name);
                labels.push(label);
            }
            Pattern::Wildcard(_) => ignored_fields.push(label),
            sub => {
                let binder = crate::data::ast::nested_binder(&label);
                field_spans.push(sub.span().clone());
                fields.push(binder.clone());
                labels.push(label);
                nested.push((binder, sub));
            }
        }
    }
    Pattern::Record {
        fields,
        labels,
        field_spans,
        ignored_fields,
        nested,
        rest: false,
        rest_binding: None,
        span,
    }
}
