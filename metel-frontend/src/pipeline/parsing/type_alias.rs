//! RFC-0160: transparent type aliases.
//!
//! `type Name<G> := T;` introduces a name that is **erased to its right-hand side
//! before any further reasoning** — name resolution, coherence, and the
//! typechecker never see an alias. This pass runs right after `module_loader`:
//! it collects every module's aliases, fully expands their targets against one
//! another (rejecting cycles), rewrites every `TypeExpr` in the graph, and drops
//! the alias declarations.
//!
//! Scope covered:
//! - **Module-level aliases**, parameterised, alias-of-alias.
//! - **Block / function-local aliases** (`type` inside a body), with lexical
//!   shadowing of an outer alias of the same name.
//! - **Cross-module aliases** — a `pub type` imported by name (`import m::{A};`),
//!   under a local rename (`import m::A as B;`), through a glob (`import m::*;`),
//!   re-exported by an intermediate module (`export m::{A};`, one hop), or
//!   referenced qualified in type position (`m::A`). Referencing another
//!   module's non-`public` alias is `T0009`.
//! - Every `TypeExpr` position: signatures, fields, generic / where bounds, and
//!   type annotations nested inside expressions (a closure parameter annotation,
//!   a cast, an ascription, a turbofish).
//! - A **value / pattern path** that leads with an alias for a plain named type:
//!   `P { … }`, `P.{ … }`, `P::Variant`, a `P { … }` match arm. A parameterised
//!   alias, or one whose target is not a bare `Named`, is left untouched.

use std::collections::{HashMap, HashSet};

use crate::data::ast::{
    AssignTarget, Block, Bound, BoundHead, Decl, Expr, ForInit, GenericParam, ImportDecl,
    ImportPath, ImportTree, Param, PathRoot, Program, Span, Stmt, TypeAliasDecl, TypeExpr,
    Visibility, WhereClause,
};
use crate::data::error::{MetelError, TypeErrorCode};
use crate::pipeline::name_resolution::name_resolver::canonical_path;
use crate::pipeline::parsing::module_loader::{LoadedModule, ModuleGraph};

type ModKey = Vec<String>;
type AliasKey = (ModKey, String);

/// A type alias as written, before its target has been expanded.
struct RawAlias {
    params: Vec<String>,
    target: TypeExpr,
    span: Span,
    is_pub: bool,
}

thread_local! {
    /// RFC-0253 (visibility legality-5): per module, the warnings for its `pub` aliases whose
    /// expansion names one of its private fields. Filled by [`expand`], read once by the type
    /// checker through [`take_inert_pub_alias_warnings`].
    static INERT_PUB_ALIASES: std::cell::RefCell<HashMap<ModKey, Vec<String>>> =
        std::cell::RefCell::new(HashMap::new());
}

/// The legality-5 warnings recorded for `module` by the last [`expand`].
#[must_use]
pub fn take_inert_pub_alias_warnings(module: &[String]) -> Vec<String> {
    INERT_PUB_ALIASES.with(|w| w.borrow_mut().remove(module).unwrap_or_default())
}

/// A `pub` alias whose expansion names a private field of a struct in its own module can be
/// named by no other module (visibility legality-3), so its `pub` has no effect.
fn record_inert_pub_alias_warnings(
    graph: &ModuleGraph,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    resolved: &HashMap<AliasKey, Alias>,
) {
    let mut warnings: HashMap<ModKey, Vec<String>> = HashMap::new();
    for module in &graph.modules {
        let Some(per) = raw.get(&module.module_path) else {
            continue;
        };
        let private: HashMap<&str, HashSet<&str>> = module
            .program
            .decls
            .iter()
            .filter_map(|decl| match decl {
                Decl::Struct(sd) => Some((
                    sd.name.as_str(),
                    sd.fields
                        .iter()
                        .filter(|f| f.visibility != crate::data::ast::Visibility::Public)
                        .map(|f| f.name.as_str())
                        .collect(),
                )),
                _ => None,
            })
            .collect();
        let mut names: Vec<&String> = per.keys().collect();
        names.sort();
        for name in names {
            if !per[name].is_pub {
                continue;
            }
            let Some(alias) = resolved.get(&(module.module_path.clone(), name.clone())) else {
                continue;
            };
            let mut exposed = vec![];
            private_fields_named(&alias.target, &private, &mut exposed);
            if let Some((ty, field)) = exposed.first() {
                warnings
                    .entry(module.module_path.clone())
                    .or_default()
                    .push(format!(
                        "type alias `{name}` is marked public, but its expansion names the private \
                     field `{ty}.{field}`; no other module can name it, so the annotation is inert"
                    ));
            }
        }
    }
    INERT_PUB_ALIASES.with(|w| *w.borrow_mut() = warnings);
}

/// Every `(struct, field)` a residual in `te` names that `private` lists.
fn private_fields_named(
    te: &TypeExpr,
    private: &HashMap<&str, HashSet<&str>>,
    out: &mut Vec<(String, String)>,
) {
    if let TypeExpr::RecordProjection { path, fields, .. }
    | TypeExpr::OpenRecordProjection { path, fields, .. } = te
        && let Some(hidden) = path.last().and_then(|ty| private.get(ty.as_str()))
    {
        for field in fields {
            if hidden.contains(field.as_str()) {
                out.push((path.join("::"), field.clone()));
            }
        }
    }
    let mut copy = te.clone();
    for child in children_mut(&mut copy) {
        private_fields_named(child, private, out);
    }
}

/// A type alias whose target is fully expanded — no remaining alias references.
#[derive(Clone)]
struct Alias {
    home: ModKey,
    params: Vec<String>,
    target: TypeExpr,
    span: Span,
}

/// Which external alias names a module can see, and from where.
struct ImportScope {
    /// local name → `(source module, source name)`
    items: HashMap<String, AliasKey>,
    /// modules brought in wholesale by `import m::*;`
    globs: Vec<ModKey>,
    /// alias names this module re-exposes with `export other::{A};` → the true
    /// declaring `(module, name)`. One level only, matching `name_resolver`.
    re_exports: HashMap<String, AliasKey>,
}

/// Expand every type alias in the graph, in place.
///
/// # Errors
/// `T0003` for a recursive alias (direct or chained) or a duplicate alias name;
/// `T0004` for a generic-argument arity mismatch on an alias use; `T0009` for a
/// reference to an alias that is private to another module.
pub fn expand(graph: &mut ModuleGraph) -> Result<(), MetelError> {
    // 1. Collect every module's *module-level* raw aliases, keyed by (module,
    //    name). Block-local aliases are collected lazily during the step-4 walk.
    let mut raw: HashMap<ModKey, HashMap<String, RawAlias>> = HashMap::new();
    for m in &graph.modules {
        let mut per = HashMap::new();
        collect_aliases(&m.program, &mut per)?;
        if !per.is_empty() {
            raw.insert(m.module_path.clone(), per);
        }
    }

    let known_modules: HashSet<ModKey> = graph
        .modules
        .iter()
        .map(|m| m.module_path.clone())
        .collect();

    let local_type_names: HashMap<ModKey, HashSet<String>> = graph
        .modules
        .iter()
        .map(|module| {
            let names = module
                .program
                .decls
                .iter()
                .filter_map(|decl| match decl {
                    Decl::Struct(decl) => Some(decl.name.clone()),
                    Decl::Enum(decl) => Some(decl.name.clone()),
                    Decl::Aspect(decl) => Some(decl.name.clone()),
                    _ => None,
                })
                .collect();
            (module.module_path.clone(), names)
        })
        .collect();

    // 2. Per-module import scope — which external alias names are in view.
    let mut import_scopes: HashMap<ModKey, ImportScope> = HashMap::new();
    for m in &graph.modules {
        import_scopes.insert(
            m.module_path.clone(),
            module_import_scope(m, &known_modules, &graph.path_aliases, &raw),
        );
    }

    // 3. Fully resolve every alias's target (cross-module, cycle-checked).
    let mut resolved: HashMap<AliasKey, Alias> = HashMap::new();
    for (mk, per) in &raw {
        for name in per.keys() {
            let key = (mk.clone(), name.clone());
            if !resolved.contains_key(&key) {
                let mut chain = HashSet::new();
                resolve_alias(&key, &raw, &import_scopes, &mut chain, &mut resolved)?;
            }
        }
    }
    record_inert_pub_alias_warnings(graph, &raw, &resolved);

    // 4. Rewrite every type expression in every module, drop the alias decls,
    //    and drop the now-dangling `import` / `export` leaves that named an
    //    erased alias.
    let path_aliases = graph.path_aliases.clone();
    for m in &mut graph.modules {
        let mut ex = Expander {
            current: m.module_path.clone(),
            scopes: Vec::new(),
            raw: &raw,
            import_scopes: &import_scopes,
            resolved: &resolved,
            local_type_names: &local_type_names,
            synthetic_imports: Vec::new(),
            synthetic_type_names: HashMap::new(),
            self_target: None,
            self_aspect: None,
        };
        ex.walk_program(&mut m.program)?;
        prune_erased_alias_paths(
            &mut m.program,
            &m.module_path,
            &raw,
            &import_scopes,
            &path_aliases,
        );
        m.program.imports.extend(ex.synthetic_imports);
    }
    Ok(())
}

/// Remove `import` / `export` tree leaves that named a type alias — the alias
/// declaration is gone, so the path would otherwise fail downstream as an
/// unknown item (or, for an `export`, a `T0009` re-export of a vanished name).
/// The local binding was already recorded in the module's [`ImportScope`] during
/// step 2, so alias expansion still works; this only tidies the AST.
fn prune_erased_alias_paths(
    program: &mut Program,
    module_path: &ModKey,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &HashMap<ModKey, ImportScope>,
    path_aliases: &HashMap<ModKey, ModKey>,
) {
    program.imports.retain_mut(|imp: &mut ImportDecl| {
        let base = imp.path.root.resolve(module_path);
        !prune_alias_tree(&mut imp.path.tree, &base, raw, import_scopes, path_aliases)
    });
    program.exports.retain_mut(|exp| {
        let base = exp.path.root.resolve(module_path);
        !prune_alias_tree(&mut exp.path.tree, &base, raw, import_scopes, path_aliases)
    });
}

/// Returns `true` if the whole subtree resolved only to erased aliases and
/// should be removed. A leaf counts as erased when it names a **public** alias
/// directly or through one `export` hop; a private-alias leaf is left in place
/// so `name_resolver` still raises its own `T0009`.
fn prune_alias_tree(
    tree: &mut ImportTree,
    base: &[String],
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &HashMap<ModKey, ImportScope>,
    path_aliases: &HashMap<ModKey, ModKey>,
) -> bool {
    let canon = canonical_path(base, path_aliases);
    match tree {
        ImportTree::Glob => false,
        ImportTree::Name { name, .. } => resolve_in_module(&canon, name, raw, import_scopes)
            .is_some_and(|key| pub_alias(raw, &key)),
        ImportTree::Path { name, tree } => {
            let mut nested = canon.clone();
            nested.push(name.clone());
            prune_alias_tree(tree, &nested, raw, import_scopes, path_aliases)
        }
        ImportTree::Group(items) => {
            items.retain_mut(|t| !prune_alias_tree(t, &canon, raw, import_scopes, path_aliases));
            items.is_empty()
        }
    }
}

// ── Collection ───────────────────────────────────────────────────────────────

fn collect_aliases(
    program: &Program,
    out: &mut HashMap<String, RawAlias>,
) -> Result<(), MetelError> {
    // metel-core#1560: an alias is expanded away before name resolution, so the resolver never
    // sees it beside the struct, enum or aspect that shares its name. Types share one namespace.
    let declared_types: HashMap<&str, &Span> = program
        .decls
        .iter()
        .filter_map(|decl| match decl {
            Decl::Struct(d) => Some((d.name.as_str(), &d.span)),
            Decl::Enum(d) => Some((d.name.as_str(), &d.span)),
            Decl::Aspect(d) => Some((d.name.as_str(), &d.span)),
            _ => None,
        })
        .collect();
    for decl in &program.decls {
        if let Decl::TypeAlias(ta) = decl {
            if crate::stdlib::is_intrinsic_type_name(&ta.name) {
                return Err(
                    crate::pipeline::name_resolution::name_resolver::reserved_type_name_error(
                        &ta.name, &ta.span,
                    ),
                );
            }
            if let Some(other) = declared_types.get(ta.name.as_str()) {
                let (later, earlier) = if (other.line, other.col) > (ta.span.line, ta.span.col) {
                    (*other, &ta.span)
                } else {
                    (&ta.span, *other)
                };
                return Err(MetelError::type_error(
                    TypeErrorCode::T0037,
                    format!(
                        "duplicate declaration of type `{}`: already declared at {}:{}:{}",
                        ta.name, earlier.filename, earlier.line, earlier.col
                    ),
                    later,
                ));
            }
            let def = RawAlias {
                params: ta.generics.iter().map(|g| g.name.clone()).collect(),
                target: ta.target.clone(),
                span: ta.span.clone(),
                is_pub: ta.visibility == Visibility::Public,
            };
            if out.insert(ta.name.clone(), def).is_some() {
                return Err(err_t0003(
                    format!(
                        "type alias `{}` is declared more than once in this module",
                        ta.name
                    ),
                    &ta.span,
                ));
            }
        }
    }
    Ok(())
}

fn module_import_scope(
    loaded: &LoadedModule,
    known_modules: &HashSet<ModKey>,
    path_aliases: &HashMap<ModKey, ModKey>,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
) -> ImportScope {
    let mut scope = ImportScope {
        items: HashMap::new(),
        globs: Vec::new(),
        re_exports: HashMap::new(),
    };
    for import in &loaded.program.imports {
        let base = import.path.root.resolve(&loaded.module_path);
        collect_import_tree(
            &base,
            &import.path.tree,
            known_modules,
            path_aliases,
            &mut scope,
        );
    }
    for export in &loaded.program.exports {
        let base = export.path.root.resolve(&loaded.module_path);
        collect_export_tree(&base, &export.path.tree, path_aliases, raw, &mut scope);
    }
    scope
}

/// Record each alias name an `export` re-exposes, mapped to its true declaring
/// `(module, name)`. Only `public` aliases are recorded — re-exporting a private
/// one is `name_resolver`'s `T0009` to raise.
fn collect_export_tree(
    base: &[String],
    tree: &ImportTree,
    path_aliases: &HashMap<ModKey, ModKey>,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    scope: &mut ImportScope,
) {
    let canon = canonical_path(base, path_aliases);
    match tree {
        ImportTree::Glob => {
            if let Some(per) = raw.get(&canon) {
                for (name, a) in per {
                    if a.is_pub {
                        scope
                            .re_exports
                            .insert(name.clone(), (canon.clone(), name.clone()));
                    }
                }
            }
        }
        ImportTree::Name { name, alias } => {
            let is_pub = raw
                .get(&canon)
                .is_some_and(|per| per.get(name).is_some_and(|a| a.is_pub));
            if is_pub {
                let local = alias.clone().unwrap_or_else(|| name.clone());
                scope.re_exports.insert(local, (canon, name.clone()));
            }
        }
        ImportTree::Path { name, tree } => {
            let mut nested = canon.clone();
            nested.push(name.clone());
            collect_export_tree(&nested, tree, path_aliases, raw, scope);
        }
        ImportTree::Group(trees) => {
            for t in trees {
                collect_export_tree(&canon, t, path_aliases, raw, scope);
            }
        }
    }
}

fn collect_import_tree(
    base: &[String],
    tree: &ImportTree,
    known_modules: &HashSet<ModKey>,
    path_aliases: &HashMap<ModKey, ModKey>,
    scope: &mut ImportScope,
) {
    let base = canonical_path(base, path_aliases);
    match tree {
        ImportTree::Glob => scope.globs.push(base),
        ImportTree::Name { name, alias } => {
            let mut candidate = base.clone();
            candidate.push(name.clone());
            if known_modules.contains(&candidate) {
                return; // a module handle, not an item
            }
            let local = alias.clone().unwrap_or_else(|| name.clone());
            scope.items.insert(local, (base, name.clone()));
        }
        ImportTree::Path { name, tree } => {
            let mut nested = base.clone();
            nested.push(name.clone());
            collect_import_tree(&nested, tree, known_modules, path_aliases, scope);
        }
        ImportTree::Group(trees) => {
            for t in trees {
                collect_import_tree(&base, t, known_modules, path_aliases, scope);
            }
        }
    }
}

// ── Cross-module name resolution ─────────────────────────────────────────────

/// The `AliasKey` a type name refers to when seen inside module `home`, or
/// `None` if the name is not an alias at all. Visibility is *not* checked here.
fn resolve_alias_name(
    name: &str,
    home: &ModKey,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &HashMap<ModKey, ImportScope>,
) -> Option<AliasKey> {
    if name.contains("::") {
        let (module, item) = split_qualified(name, home)?;
        return resolve_in_module(&module, &item, raw, import_scopes);
    }
    if raw.get(home).is_some_and(|per| per.contains_key(name)) {
        return Some((home.clone(), name.to_string()));
    }
    let scope = import_scopes.get(home)?;
    if let Some((src_mod, src_name)) = scope.items.get(name)
        && let Some(key) = resolve_in_module(src_mod, src_name, raw, import_scopes)
    {
        return Some(key);
    }
    for g in &scope.globs {
        // A glob only brings in the target module's *public* names.
        if raw
            .get(g)
            .is_some_and(|per| per.get(name).is_some_and(|a| a.is_pub))
        {
            return Some((g.clone(), name.to_string()));
        }
        if let Some(real) = import_scopes.get(g).and_then(|s| s.re_exports.get(name))
            && pub_alias(raw, real)
        {
            return Some(real.clone());
        }
    }
    None
}

/// `(module, item)` as an alias key when `module` declares that alias directly,
/// or re-exports it (one `export` hop). Visibility of a *directly* declared alias
/// is the caller's to check; a re-exported one is only followed if `public`.
fn resolve_in_module(
    module: &ModKey,
    item: &str,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &HashMap<ModKey, ImportScope>,
) -> Option<AliasKey> {
    if raw.get(module).is_some_and(|per| per.contains_key(item)) {
        return Some((module.clone(), item.to_string()));
    }
    let real = import_scopes.get(module)?.re_exports.get(item)?;
    pub_alias(raw, real).then(|| real.clone())
}

fn pub_alias(raw: &HashMap<ModKey, HashMap<String, RawAlias>>, key: &AliasKey) -> bool {
    raw.get(&key.0)
        .is_some_and(|per| per.get(&key.1).is_some_and(|a| a.is_pub))
}

/// Split a `::`-qualified type name into the module it names and the final
/// segment, resolving the path root relative to `current`.
fn split_qualified(name: &str, current: &ModKey) -> Option<AliasKey> {
    let segs: Vec<&str> = name.split("::").collect();
    if segs.len() < 2 {
        return None;
    }
    let root = match segs[0] {
        "root" => PathRoot::Root,
        "std" => PathRoot::Std,
        "self" => PathRoot::Self_,
        "super" => PathRoot::Super,
        other => PathRoot::Name(other.to_string()),
    };
    let mut base = root.resolve(current);
    base.extend(segs[1..segs.len() - 1].iter().map(|s| (*s).to_string()));
    Some((base, segs[segs.len() - 1].to_string()))
}

// ── Global target resolution ────────────────────────────────────────────────

/// Fully expand an alias's target, memoising the result in `memo`.
fn resolve_alias(
    key: &AliasKey,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &HashMap<ModKey, ImportScope>,
    chain: &mut HashSet<AliasKey>,
    memo: &mut HashMap<AliasKey, Alias>,
) -> Result<Alias, MetelError> {
    if let Some(a) = memo.get(key) {
        return Ok(a.clone());
    }
    let (home, name) = key;
    let raw_alias = &raw[home][name];
    if !chain.insert(key.clone()) {
        return Err(err_t0003(
            format!(
                "recursive type alias `{name}` — a transparent alias must expand to a finite type; \
                 use a `struct` or `enum` for a genuinely recursive shape"
            ),
            &raw_alias.span,
        ));
    }
    let local: HashSet<&str> = raw_alias.params.iter().map(String::as_str).collect();
    let mut target = raw_alias.target.clone();
    expand_refs(&mut target, home, &local, raw, import_scopes, chain, memo)?;
    chain.remove(key);
    let alias = Alias {
        home: home.clone(),
        params: raw_alias.params.clone(),
        target,
        span: raw_alias.span.clone(),
    };
    memo.insert(key.clone(), alias.clone());
    Ok(alias)
}

/// Replace every alias reference inside `te` (which lives in module `home`).
/// `local` names are the enclosing alias's own generic parameters — left as-is.
fn expand_refs(
    te: &mut TypeExpr,
    home: &ModKey,
    local: &HashSet<&str>,
    raw: &HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &HashMap<ModKey, ImportScope>,
    chain: &mut HashSet<AliasKey>,
    memo: &mut HashMap<AliasKey, Alias>,
) -> Result<(), MetelError> {
    for child in children_mut(te) {
        expand_refs(child, home, local, raw, import_scopes, chain, memo)?;
    }
    if let Some(mut base) = projection_base(te) {
        expand_refs(&mut base, home, local, raw, import_scopes, chain, memo)?;
        set_projection_base(te, base);
        return Ok(());
    }
    let TypeExpr::Named(name, args, _) = te else {
        return Ok(());
    };
    if local.contains(name.as_str()) {
        return Ok(());
    }
    let Some(key) = resolve_alias_name(name, home, raw, import_scopes) else {
        return Ok(());
    };
    if &key.0 != home && !raw[&key.0][&key.1].is_pub {
        return Err(err_t0009(&key, raw));
    }
    let alias = resolve_alias(&key, raw, import_scopes, chain, memo)?;
    check_arity(&key.1, alias.params.len(), args.len(), &alias.span)?;
    let subst = zip_params(alias.params.iter().map(String::as_str), args);
    *te = subst_params(&alias.target, &subst);
    Ok(())
}

/// Replace every bare type name in `names` throughout `block` -- annotations, casts,
/// ascriptions, turbofish, closure parameters, nested items -- by its type, using the same
/// traversal alias expansion does with the names as one block-local frame of
/// parameterless aliases. For code lifted out of the scope that gave those names meaning
/// (an aspect's inherited default method copied into an impl: its type parameters and
/// associated types stand for the impl's arguments and definitions). `self_target`, the impl's
/// target, is what the copy's `Self` paths name (RFC-0282): `[Self, "..as A", f]` becomes the
/// target's implementation of `f`.
///
/// # Errors
/// Propagates an error the traversal raises; none is expected for parameterless frames.
pub(crate) fn substitute_type_names_in_block(
    block: &mut Block,
    names: &HashMap<&str, &TypeExpr>,
    self_target: Option<&str>,
) -> Result<(), MetelError> {
    let span = Span {
        start: 0,
        end: 0,
        filename: String::new(),
        line: 0,
        col: 0,
    };
    let frame: HashMap<String, Alias> = names
        .iter()
        .map(|(name, target)| {
            (
                (*name).to_string(),
                Alias {
                    home: vec![],
                    params: vec![],
                    target: (*target).clone(),
                    span: span.clone(),
                },
            )
        })
        .collect();
    let raw = HashMap::new();
    let import_scopes = HashMap::new();
    let resolved = HashMap::new();
    let local_type_names = HashMap::new();
    let mut ex = Expander {
        current: vec![],
        scopes: vec![frame],
        raw: &raw,
        import_scopes: &import_scopes,
        resolved: &resolved,
        local_type_names: &local_type_names,
        synthetic_imports: Vec::new(),
        synthetic_type_names: HashMap::new(),
        self_target: self_target.map(|target| target.split("::").map(str::to_string).collect()),
        self_aspect: None,
    };
    ex.walk_block(block)
}

// ── Per-module rewrite ───────────────────────────────────────────────────────

struct Expander<'a> {
    current: ModKey,
    /// block-local alias frames, innermost last; targets already fully expanded
    scopes: Vec<HashMap<String, Alias>>,
    raw: &'a HashMap<ModKey, HashMap<String, RawAlias>>,
    import_scopes: &'a HashMap<ModKey, ImportScope>,
    resolved: &'a HashMap<AliasKey, Alias>,
    local_type_names: &'a HashMap<ModKey, HashSet<String>>,
    synthetic_imports: Vec<ImportDecl>,
    synthetic_type_names: HashMap<(ModKey, String), String>,
    /// The written type of the innermost `extend` block whose methods are being walked: what `Self`
    /// names at the head of a brace literal or as a constructor callee (RFC-0100 section 3).
    self_target: Option<Vec<String>>,
    /// The aspect whose default bodies are being walked: a `Self::f` there names the
    /// implementation's own `f` (RFC-0282), so it becomes `[Self, "..as A", f]`.
    self_aspect: Option<String>,
}

impl Expander<'_> {
    fn import_alias_for_type(&mut self, home: &[String], type_name: &str, span: &Span) -> String {
        let key = (home.to_vec(), type_name.to_string());
        if let Some(local_name) = self.synthetic_type_names.get(&key) {
            return local_name.clone();
        }
        let local_name = format!("__metel_alias_dependency_{}", self.synthetic_imports.len());
        let mut segments = home.to_vec();
        segments.push(type_name.to_string());
        let mut path = ImportTree::Name {
            name: segments.pop().expect("type name appended above"),
            alias: Some(local_name.clone()),
        };
        for name in segments.into_iter().rev() {
            path = ImportTree::Path {
                name,
                tree: Box::new(path),
            };
        }
        self.synthetic_imports.push(ImportDecl {
            path: ImportPath {
                root: PathRoot::Root,
                tree: path,
            },
            span: span.clone(),
        });
        self.synthetic_type_names.insert(key, local_name.clone());
        local_name
    }

    fn qualify_alias_local_types(
        &mut self,
        te: &mut TypeExpr,
        home: &[String],
        type_names: &HashSet<String>,
        span: &Span,
    ) {
        for child in children_mut(te) {
            self.qualify_alias_local_types(child, home, type_names, span);
        }
        // RFC-0253: a residual's base is resolved in the alias's defining module too.
        if let TypeExpr::RecordProjection { path, .. } | TypeExpr::OpenRecordProjection { path, .. } =
            te
            && let [type_name] = path.as_slice()
            && type_names.contains(type_name)
        {
            let local_name = self.import_alias_for_type(home, &type_name.clone(), span);
            *path = local_name.split("::").map(str::to_string).collect();
            return;
        }
        let TypeExpr::Named(name, _, _) = te else {
            return;
        };
        let type_name = name.clone();
        if type_name.contains("::") || !type_names.contains(&type_name) {
            return;
        }
        let local_name = self.import_alias_for_type(home, &type_name, span);
        if let TypeExpr::Named(name, _, _) = te {
            *name = local_name;
        }
    }
}

impl Expander<'_> {
    fn local_lookup(&self, name: &str) -> Option<Alias> {
        self.scopes.iter().rev().find_map(|f| f.get(name).cloned())
    }

    /// Resolve a type name to its fully-expanded alias, or `None` if the name is
    /// not an alias. Errors only for a reference to another module's private
    /// alias.
    fn resolve_named(&self, name: &str) -> Result<Option<Alias>, MetelError> {
        if let Some(a) = self.local_lookup(name) {
            return Ok(Some(a));
        }
        let Some(key) = resolve_alias_name(name, &self.current, self.raw, self.import_scopes)
        else {
            return Ok(None);
        };
        if key.0 != self.current && !self.raw[&key.0][&key.1].is_pub {
            return Err(err_t0009(&key, self.raw));
        }
        Ok(self.resolved.get(&key).cloned())
    }

    /// Substitute alias references throughout a single type expression.
    fn subst_type(&mut self, te: &mut TypeExpr) -> Result<(), MetelError> {
        for child in children_mut(te) {
            self.subst_type(child)?;
        }
        if let Some(mut base) = projection_base(te) {
            self.subst_type(&mut base)?;
            set_projection_base(te, base);
            return Ok(());
        }
        // `Self::Name` where the frame binds `Name` (only `substitute_type_names_in_block`
        // does: an associated type of an aspect, lifted into an impl)
        if let TypeExpr::Projection {
            base, assoc_name, ..
        } = te
            && matches!(base.as_ref(), TypeExpr::Named(n, a, _) if n == "Self" && a.is_empty())
            && let Some(alias) = self.local_lookup(assoc_name)
        {
            *te = alias.target;
            return Ok(());
        }
        let TypeExpr::Named(name, args, use_span) = te else {
            return Ok(());
        };
        let Some(alias) = self.resolve_named(name)? else {
            return Ok(());
        };
        check_arity(name, alias.params.len(), args.len(), &alias.span)?;
        let mut target = alias.target.clone();
        if alias.home != self.current {
            if let Some(type_names) = self.local_type_names.get(&alias.home).cloned() {
                self.qualify_alias_local_types(&mut target, &alias.home, &type_names, &alias.span);
            }
            // A projection the alias writes is checked where the alias is used, so an error about
            // it (a private field, T0009) points at the use, not at the other module's alias
            // (metel-core#2239). The arguments substituted below keep their own spans.
            place_projections_at(&mut target, &use_span.0);
        }
        let subst = zip_params(alias.params.iter().map(String::as_str), args);
        *te = subst_params(&target, &subst);
        Ok(())
    }

    /// Rewrite the leading segment of a value / pattern path (`P { … }`, `P.{ … }`,
    /// `P::Variant`, a `P { … }` match arm) when `P` is an alias for a plain named
    /// type. A parameterised alias, or one whose target is a tuple / function /
    /// reference type, is left untouched — it is meaningless in value position and
    /// the later passes will say so.
    /// `Self` at the head of a brace literal's path, a constructor callee or a value path, inside an
    /// `extend` block, is the type that block extends (RFC-0100 section 3, RFC-0282): `Self { .. }`,
    /// `Self::V { .. }`, `Self(..)` and `Self::f(..)` mean what the type's written name would.
    fn rewrite_self_head(&self, segs: &mut Vec<String>) {
        if segs.first().is_some_and(|head| head == "Self")
            && let Some(target) = &self.self_target
        {
            segs.splice(0..1, target.iter().cloned());
        }
    }

    /// RFC-0282: in a default body of aspect `A`, `Self::f` names the implementation's `f`. So does
    /// a defaults companion's call through the implementing type (RFC-0248), which must not reach
    /// an inherent `f` of the same name either.
    fn qualify_self_path(&self, segs: &mut Vec<String>) {
        if let (Some(aspect), [head, _]) = (&self.self_aspect, segs.as_slice())
            && (head == "Self" || head == crate::data::ast::IMPL_TYPE_SEGMENT)
        {
            segs.insert(1, crate::data::ast::aspect_qualifier(aspect));
        }
    }

    fn rewrite_value_path(&self, segs: &mut Vec<String>) -> Result<(), MetelError> {
        let Some(head) = segs.first() else {
            return Ok(());
        };
        let Some(alias) = self.resolve_named(head)? else {
            return Ok(());
        };
        if !alias.params.is_empty() {
            return Ok(());
        }
        let TypeExpr::Named(real, real_args, _) = &alias.target else {
            return Ok(());
        };
        if !real_args.is_empty() {
            return Ok(());
        }
        let rest = segs.split_off(1);
        *segs = real.split("::").map(str::to_string).collect();
        segs.extend(rest);
        Ok(())
    }

    fn walk_pattern(&self, pat: &mut crate::data::ast::Pattern) -> Result<(), MetelError> {
        use crate::data::ast::Pattern;
        match pat {
            Pattern::EnumVariant { path, .. } => self.rewrite_value_path(path)?,
            Pattern::Array { elems, .. } => {
                for p in elems {
                    self.walk_pattern(p)?;
                }
            }
            Pattern::Wildcard(_)
            | Pattern::Literal(..)
            | Pattern::Binding(..)
            | Pattern::Struct { .. }
            | Pattern::Record { .. } => {}
        }
        Ok(())
    }

    // -- declarations --

    fn walk_program(&mut self, program: &mut Program) -> Result<(), MetelError> {
        for decl in &mut program.decls {
            self.walk_decl(decl)?;
        }
        program.decls.retain(|d| !matches!(d, Decl::TypeAlias(_)));
        Ok(())
    }

    fn walk_decl(&mut self, decl: &mut Decl) -> Result<(), MetelError> {
        match decl {
            Decl::TypeAlias(_) => {}
            Decl::Fun(fd) => {
                self.walk_generics(&mut fd.generics)?;
                if let Some(wc) = &mut fd.where_clause {
                    self.walk_where(wc)?;
                }
                self.walk_params(&mut fd.params)?;
                if let Some(rt) = &mut fd.return_type {
                    self.subst_type(rt)?;
                }
                self.walk_block(&mut fd.body)?;
            }
            Decl::Struct(sd) => {
                self.walk_generics(&mut sd.generics)?;
                if let Some(wc) = &mut sd.where_clause {
                    self.walk_where(wc)?;
                }
                for f in &mut sd.fields {
                    self.subst_type(&mut f.type_ann)?;
                }
            }
            Decl::Enum(ed) => {
                self.walk_generics(&mut ed.generics)?;
                if let Some(wc) = &mut ed.where_clause {
                    self.walk_where(wc)?;
                }
                for v in &mut ed.variants {
                    for f in &mut v.fields {
                        self.subst_type(&mut f.type_ann)?;
                    }
                }
            }
            Decl::Impl(ib) => {
                self.walk_generics(&mut ib.generics)?;
                self.subst_type(&mut ib.target_type)?;
                for a in &mut ib.aspect_type_args {
                    self.subst_type(a)?;
                }
                for atd in &mut ib.assoc_type_defs {
                    self.subst_type(&mut atd.ty)?;
                }
                if let Some(wc) = &mut ib.where_clause {
                    self.walk_where(wc)?;
                }
                let target = match &ib.target_type {
                    TypeExpr::Named(name, _, _) => {
                        Some(name.split("::").map(str::to_string).collect())
                    }
                    _ => None,
                };
                let outer = std::mem::replace(&mut self.self_target, target);
                let outer_aspect = self.self_aspect.take();
                for m in &mut ib.methods {
                    self.walk_generics(&mut m.generics)?;
                    if let Some(wc) = &mut m.where_clause {
                        self.walk_where(wc)?;
                    }
                    self.walk_params(&mut m.params)?;
                    if let Some(rt) = &mut m.return_type {
                        self.subst_type(rt)?;
                    }
                    self.walk_block(&mut m.body)?;
                }
                self.self_aspect = outer_aspect;
                self.self_target = outer;
            }
            Decl::Aspect(ad) => {
                for argument in ad.supers.iter_mut().flat_map(|entry| &mut entry.args) {
                    self.subst_type(argument)?;
                }
                self.walk_aspect_methods(&ad.name, &mut ad.methods)?;
            }
            Decl::Let(ld) => {
                if let Some(t) = &mut ld.type_ann {
                    self.subst_type(t)?;
                }
                self.walk_expr(&mut ld.value)?;
            }
            Decl::LetPattern(ld) => self.walk_expr(&mut ld.value)?,
            Decl::Mut(md) => {
                if let Some(t) = &mut md.type_ann {
                    self.subst_type(t)?;
                }
                self.walk_expr(&mut md.value)?;
            }
            Decl::Stmt(s) => self.walk_stmt(s)?,
        }
        Ok(())
    }

    /// An aspect's methods. A default body's `Self` is no type known here: it is bound to each
    /// implementation when the body is checked for it, and its `Self::f` names that
    /// implementation's `f` (RFC-0282).
    fn walk_aspect_methods(
        &mut self,
        aspect: &str,
        methods: &mut [crate::data::ast::AspectMethod],
    ) -> Result<(), MetelError> {
        let outer = self.self_target.take();
        let outer_aspect = self.self_aspect.replace(aspect.to_string());
        for m in methods {
            self.walk_generics(&mut m.generics)?;
            self.walk_params(&mut m.params)?;
            if let Some(rt) = &mut m.return_type {
                self.subst_type(rt)?;
            }
            if let Some(body) = &mut m.default_body {
                self.walk_block(body)?;
            }
        }
        self.self_aspect = outer_aspect;
        self.self_target = outer;
        Ok(())
    }

    fn walk_params(&mut self, params: &mut [Param]) -> Result<(), MetelError> {
        for p in params {
            if let Some(t) = &mut p.type_ann {
                self.subst_type(t)?;
            }
        }
        Ok(())
    }

    fn walk_generics(&mut self, generics: &mut [GenericParam]) -> Result<(), MetelError> {
        for g in generics {
            for b in &mut g.bounds {
                self.walk_bound(b)?;
            }
        }
        Ok(())
    }

    fn walk_where(&mut self, wc: &mut WhereClause) -> Result<(), MetelError> {
        for c in &mut wc.constraints {
            for b in &mut c.bounds {
                self.walk_bound(b)?;
            }
        }
        Ok(())
    }

    fn walk_bound(&mut self, b: &mut Bound) -> Result<(), MetelError> {
        match &mut b.head {
            BoundHead::Aspect(te) => self.subst_type(te)?,
            BoundHead::Row(row) => {
                for f in &mut row.fields {
                    if let Some(t) = &mut f.ty {
                        self.subst_type(t)?;
                    }
                }
            }
        }
        for (_, te) in &mut b.assoc_bindings {
            self.subst_type(te)?;
        }
        Ok(())
    }

    // -- blocks & block-local aliases --

    fn walk_block(&mut self, block: &mut Block) -> Result<(), MetelError> {
        let frame = self.collect_local_frame(block)?;
        self.scopes.push(frame);
        for decl in &mut block.stmts {
            self.walk_decl(decl)?;
        }
        if let Some(tail) = &mut block.tail {
            self.walk_expr(tail)?;
        }
        self.scopes.pop();
        block.stmts.retain(|d| !matches!(d, Decl::TypeAlias(_)));
        Ok(())
    }

    /// Resolve this block's own `type` declarations against the enclosing
    /// environment (outer frames + module / import scope) plus each other.
    fn collect_local_frame(&self, block: &Block) -> Result<HashMap<String, Alias>, MetelError> {
        let mut siblings: HashMap<String, &TypeAliasDecl> = HashMap::new();
        for decl in &block.stmts {
            if let Decl::TypeAlias(ta) = decl
                && siblings.insert(ta.name.clone(), ta).is_some()
            {
                return Err(err_t0003(
                    format!(
                        "type alias `{}` is declared more than once in this block",
                        ta.name
                    ),
                    &ta.span,
                ));
            }
        }
        if siblings.is_empty() {
            return Ok(HashMap::new());
        }
        let mut frame = HashMap::new();
        for (name, ta) in &siblings {
            let mut chain = HashSet::new();
            let target = self.resolve_local_target(ta, &siblings, &mut chain)?;
            frame.insert(
                name.clone(),
                Alias {
                    home: self.current.clone(),
                    params: ta.generics.iter().map(|g| g.name.clone()).collect(),
                    target,
                    span: ta.span.clone(),
                },
            );
        }
        Ok(frame)
    }

    fn resolve_local_target(
        &self,
        ta: &TypeAliasDecl,
        siblings: &HashMap<String, &TypeAliasDecl>,
        chain: &mut HashSet<String>,
    ) -> Result<TypeExpr, MetelError> {
        if !chain.insert(ta.name.clone()) {
            return Err(err_t0003(
                format!(
                    "recursive type alias `{}` — a transparent alias must expand to a finite type; \
                     use a `struct` or `enum` for a genuinely recursive shape",
                    ta.name
                ),
                &ta.span,
            ));
        }
        let local_params: HashSet<&str> = ta.generics.iter().map(|g| g.name.as_str()).collect();
        let mut target = ta.target.clone();
        self.expand_local_refs(&mut target, &local_params, siblings, chain)?;
        chain.remove(&ta.name);
        Ok(target)
    }

    fn expand_local_refs(
        &self,
        te: &mut TypeExpr,
        local_params: &HashSet<&str>,
        siblings: &HashMap<String, &TypeAliasDecl>,
        chain: &mut HashSet<String>,
    ) -> Result<(), MetelError> {
        for child in children_mut(te) {
            self.expand_local_refs(child, local_params, siblings, chain)?;
        }
        if let Some(mut base) = projection_base(te) {
            self.expand_local_refs(&mut base, local_params, siblings, chain)?;
            set_projection_base(te, base);
            return Ok(());
        }
        let TypeExpr::Named(name, args, _) = te else {
            return Ok(());
        };
        if local_params.contains(name.as_str()) {
            return Ok(());
        }
        if let Some(sib) = siblings.get(name.as_str()) {
            let body = self.resolve_local_target(sib, siblings, chain)?;
            check_arity(name, sib.generics.len(), args.len(), &sib.span)?;
            let params: Vec<&str> = sib.generics.iter().map(|g| g.name.as_str()).collect();
            let subst = zip_params(params.iter().copied(), args);
            *te = subst_params(&body, &subst);
            return Ok(());
        }
        if let Some(alias) = self.resolve_named(name)? {
            check_arity(name, alias.params.len(), args.len(), &alias.span)?;
            let subst = zip_params(alias.params.iter().map(String::as_str), args);
            *te = subst_params(&alias.target, &subst);
        }
        Ok(())
    }

    // -- statements & expressions --

    fn walk_stmt(&mut self, stmt: &mut Stmt) -> Result<(), MetelError> {
        match stmt {
            Stmt::Expr(e) => self.walk_expr(e)?,
            Stmt::While(w) => {
                self.walk_expr(&mut w.condition)?;
                self.walk_block(&mut w.body)?;
            }
            Stmt::For(f) => {
                if let Some(init) = &mut f.init {
                    match init {
                        ForInit::Expr(e) => self.walk_expr(e)?,
                        ForInit::Let(ld) => {
                            if let Some(t) = &mut ld.type_ann {
                                self.subst_type(t)?;
                            }
                            self.walk_expr(&mut ld.value)?;
                        }
                        ForInit::Mut(md) => {
                            if let Some(t) = &mut md.type_ann {
                                self.subst_type(t)?;
                            }
                            self.walk_expr(&mut md.value)?;
                        }
                    }
                }
                if let Some(c) = &mut f.condition {
                    self.walk_expr(c)?;
                }
                if let Some(s) = &mut f.step {
                    self.walk_expr(s)?;
                }
                self.walk_block(&mut f.body)?;
            }
            Stmt::ForIn(fi) => {
                self.walk_expr(&mut fi.iterable)?;
                self.walk_block(&mut fi.body)?;
            }
        }
        Ok(())
    }

    // clippy-allow: one exhaustive `Expr` dispatch table; splitting it scatters
    // the traversal with no clarity gain (mirrors `path_normalizer::normalize_expr`).
    #[allow(clippy::too_many_lines)]
    fn walk_expr(&mut self, expr: &mut Expr) -> Result<(), MetelError> {
        match expr {
            Expr::Literal(..)
            | Expr::UseDefaults(..)
            | Expr::Ident(..)
            | Expr::ResolvedPath { .. }
            | Expr::Continue(_) => {}
            // A value path (`E::Variant`, `Alias::assoc()`) or a record
            // projection (`P.{ f }`) may lead with a type-alias name. RFC-0282: inside an `extend`
            // block, `Self::f` is exactly the path `X::f` through the type the block extends,
            // in nested local functions too.
            Expr::Path(segs, _, _) => {
                self.rewrite_self_head(segs);
                self.qualify_self_path(segs);
                self.rewrite_value_path(segs)?;
            }
            Expr::RecordProjection { path, .. } => self.rewrite_value_path(path)?,
            Expr::Array(elems, _) => {
                for e in elems {
                    self.walk_expr(e)?;
                }
            }
            Expr::RecordLiteral { fields, spread, .. } => {
                for (_, e) in fields {
                    self.walk_expr(e)?;
                }
                if let Some((e, _, _)) = spread {
                    self.walk_expr(e)?;
                }
            }
            Expr::StructLiteral { path, fields, .. } => {
                self.rewrite_self_head(path);
                self.rewrite_value_path(path)?;
                for (_, e) in fields {
                    self.walk_expr(e)?;
                }
            }
            Expr::RepeatArray(e, _, _)
            | Expr::UnaryOp(_, e, _)
            | Expr::NamedArg { value: e, .. }
            | Expr::ParamAbsent { operand: e, .. } => self.walk_expr(e)?,
            Expr::BinOp(l, _, r, _) => {
                self.walk_expr(l)?;
                self.walk_expr(r)?;
            }
            Expr::Assign { target, value, .. } => {
                self.walk_assign_target(target)?;
                self.walk_expr(value)?;
            }
            // RFC-0100 section 2: `Alias(args)` constructs the type the alias names, so a call's
            // bare-name callee is rewritten as a struct literal's path is.
            Expr::Call {
                callee,
                type_args,
                args,
                ..
            } if matches!(callee.as_ref(), Expr::Ident(..)) => {
                let rewritten = match callee.as_ref() {
                    Expr::Ident(name, span) => {
                        let mut segs = vec![name.clone()];
                        self.rewrite_self_head(&mut segs);
                        self.rewrite_value_path(&mut segs)?;
                        match segs.as_slice() {
                            [same] if same == name => None,
                            [single] => Some(Expr::Ident(single.clone(), span.clone())),
                            _ => Some(Expr::Path(segs, Vec::new(), span.clone())),
                        }
                    }
                    _ => None,
                };
                if let Some(rewritten) = rewritten {
                    **callee = rewritten;
                }
                for t in type_args {
                    self.subst_type(t)?;
                }
                for a in args {
                    self.walk_expr(a)?;
                }
            }
            Expr::Call {
                callee,
                type_args,
                args,
                ..
            }
            | Expr::MethodCall {
                receiver: callee,
                type_args,
                args,
                ..
            } => {
                self.walk_expr(callee)?;
                for t in type_args {
                    self.subst_type(t)?;
                }
                for a in args {
                    self.walk_expr(a)?;
                }
            }
            Expr::FieldAccess { object, .. } => {
                self.walk_expr(object)?;
            }
            Expr::PropagateError { expr, .. } => self.walk_expr(expr)?,
            Expr::Index { object, index, .. } => {
                self.walk_expr(object)?;
                self.walk_expr(index)?;
            }
            Expr::Cast {
                expr: inner,
                target_type,
                ..
            } => {
                self.walk_expr(inner)?;
                self.subst_type(target_type)?;
            }
            Expr::Ascribe {
                expr: inner, ann, ..
            } => {
                self.walk_expr(inner)?;
                self.subst_type(ann)?;
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.walk_expr(condition)?;
                self.walk_block(then_branch)?;
                if let Some(eb) = else_branch {
                    self.walk_block(eb)?;
                }
            }
            Expr::Loop { body, .. } => self.walk_block(body)?,
            Expr::Closure {
                params,
                return_type,
                body,
                ..
            } => {
                self.walk_params(params)?;
                if let Some(rt) = return_type {
                    self.subst_type(rt)?;
                }
                self.walk_block(body)?;
            }
            Expr::Match(m) => {
                self.walk_expr(&mut m.scrutinee)?;
                for arm in &mut m.arms {
                    self.walk_pattern(&mut arm.pattern)?;
                    if let Some(g) = &mut arm.guard {
                        self.walk_expr(g)?;
                    }
                    self.walk_block(&mut arm.body)?;
                }
            }
            Expr::Return(r) => {
                if let Some(v) = &mut r.value {
                    self.walk_expr(v)?;
                }
            }
            Expr::Break(b) => {
                if let Some(v) = &mut b.value {
                    self.walk_expr(v)?;
                }
            }
        }
        Ok(())
    }

    fn walk_assign_target(&mut self, target: &mut AssignTarget) -> Result<(), MetelError> {
        match target {
            AssignTarget::Ident(..) => {}
            AssignTarget::FieldAccess { object, .. } | AssignTarget::Deref { object, .. } => {
                self.walk_expr(object)?;
            }
            AssignTarget::Index { object, index, .. } => {
                self.walk_expr(object)?;
                self.walk_expr(index)?;
            }
        }
        Ok(())
    }
}

// ── Shared helpers ───────────────────────────────────────────────────────────

fn zip_params<'t>(
    params: impl IntoIterator<Item = &'t str>,
    args: &'t [TypeExpr],
) -> HashMap<&'t str, &'t TypeExpr> {
    params.into_iter().zip(args.iter()).collect()
}

/// Substitute both ordinary parameters and row splices in an alias target.
fn subst_params(body: &TypeExpr, subst: &HashMap<&str, &TypeExpr>) -> TypeExpr {
    let mut out = body.clone();
    subst_params_in_place(&mut out, subst);
    out
}

fn subst_params_in_place(te: &mut TypeExpr, subst: &HashMap<&str, &TypeExpr>) {
    if let TypeExpr::Named(name, args, _) = te
        && args.is_empty()
        && let Some(replacement) = subst.get(name.as_str())
    {
        *te = (*replacement).clone();
        return;
    }
    if let TypeExpr::RowArg(tail) = te
        && let Some(name) = &tail.var
        && let Some(replacement) = subst.get(name.as_str())
    {
        *te = (*replacement).clone();
        return;
    }
    for child in children_mut(te) {
        subst_params_in_place(child, subst);
    }
    if let TypeExpr::OpenRecord(fields, tail) = te
        && let Some(name) = &tail.var
        && let Some(replacement) = subst.get(name.as_str())
    {
        match replacement {
            TypeExpr::Record(rest) => {
                fields.extend(rest.iter().cloned());
                *te = TypeExpr::Record(std::mem::take(fields));
            }
            TypeExpr::OpenRecord(rest, rest_tail) => {
                fields.extend(rest.iter().cloned());
                *te = TypeExpr::OpenRecord(std::mem::take(fields), rest_tail.clone());
            }
            TypeExpr::RowArg(rest_tail) => tail.var.clone_from(&rest_tail.var),
            TypeExpr::Named(name, args, _) if args.is_empty() => tail.var = Some(name.clone()),
            _ => {}
        }
    }
}

/// RFC-0253: a residual type's base as the named type it spells (`Wrap<i64>` in
/// `Wrap<i64>.{ .value }`), so an alias used as a base expands before the projection resolves.
/// The base's arguments are already expanded (they are the projection's children).
fn projection_base(te: &TypeExpr) -> Option<TypeExpr> {
    match te {
        TypeExpr::RecordProjection {
            path, args, span, ..
        }
        | TypeExpr::OpenRecordProjection {
            path, args, span, ..
        } if !(path.len() == 1 && path[0] == "Self") => Some(TypeExpr::Named(
            path.join("::"),
            args.clone(),
            span.clone().into(),
        )),
        _ => None,
    }
}

/// Write an expanded base back into a projection. A base that expanded to something other
/// than a named type is left as written, for the projection pass to reject.
fn set_projection_base(te: &mut TypeExpr, base: TypeExpr) {
    let TypeExpr::Named(name, new_args, _) = base else {
        return;
    };
    if let TypeExpr::RecordProjection { path, args, .. }
    | TypeExpr::OpenRecordProjection { path, args, .. } = te
    {
        *path = name.split("::").map(str::to_string).collect();
        *args = new_args;
    }
}

/// Mutable references to the directly-nested `TypeExpr` children of `te`
/// (including a `Named`'s type arguments).
/// Give every record projection in `te` the span `at`.
fn place_projections_at(te: &mut TypeExpr, at: &Span) {
    for child in children_mut(te) {
        place_projections_at(child, at);
    }
    if let TypeExpr::RecordProjection { span, .. } | TypeExpr::OpenRecordProjection { span, .. } =
        te
    {
        *span = at.clone();
    }
}

fn children_mut(te: &mut TypeExpr) -> Vec<&mut TypeExpr> {
    match te {
        TypeExpr::Named(_, args, _) => args.iter_mut().collect(),
        TypeExpr::Record(fields) => fields.iter_mut().map(|(_, t)| t).collect(),
        TypeExpr::Array(inner)
        | TypeExpr::SizedArray(inner, _)
        | TypeExpr::Reference(inner)
        | TypeExpr::MutReference(inner)
        | TypeExpr::ImplAspect { bound: inner, .. }
        | TypeExpr::DynAspect { bound: inner, .. }
        | TypeExpr::Projection { base: inner, .. }
        // RFC-0180: a literal row argument's payload is an ordinary record type.
        | TypeExpr::RowArgLiteral(inner) => vec![inner.as_mut()],
        TypeExpr::Fun {
            params,
            return_type,
            ..
        } => {
            let mut v: Vec<&mut TypeExpr> = params.iter_mut().collect();
            if let Some(rt) = return_type {
                v.push(rt.as_mut());
            }
            v
        }
        // RFC-0253: a projection's own children are its base's type arguments
        // (`Box<T>.{ .value }`); its labels and tail are not types.
        TypeExpr::RecordProjection { args, .. } | TypeExpr::OpenRecordProjection { args, .. } => {
            args.iter_mut().collect()
        }
        // RFC-0121 item 2 (metel-core#1310): `Session<..R>`'s row splice is a
        // leaf -- no nested `TypeExpr` to expose for substitution. This runs
        // during type-alias resolution (parsing), well before
        // `projections::check` gets a chance to reject a `RowArg` -- a leaf,
        // not `unreachable!()`.
        TypeExpr::RowArg(_) => vec![],
        // RFC-0121: a `fun_decl` parameter's own type can reference a type
        // alias in a named field (`{ x: MyAlias, ..R }`) exactly as a closed
        // `Record` can -- expose each field's type for substitution; the
        // tail carries no `TypeExpr` of its own.
        TypeExpr::OpenRecord(fields, _tail) => fields.iter_mut().map(|(_, t)| t).collect(),
    }
}

fn check_arity(name: &str, want: usize, got: usize, span: &Span) -> Result<(), MetelError> {
    if want == got {
        Ok(())
    } else {
        Err(MetelError::type_error(
            TypeErrorCode::T0004,
            format!("type alias `{name}` takes {want} type argument(s), but {got} were supplied"),
            span,
        ))
    }
}

fn err_t0003(msg: String, span: &Span) -> MetelError {
    MetelError::type_error(TypeErrorCode::T0003, msg, span)
}

fn err_t0009(key: &AliasKey, raw: &HashMap<ModKey, HashMap<String, RawAlias>>) -> MetelError {
    MetelError::type_error(
        TypeErrorCode::T0009,
        format!(
            "type alias `{}` is private to module `{}`",
            key.1,
            key.0.join("::")
        ),
        &raw[&key.0][&key.1].span,
    )
}
