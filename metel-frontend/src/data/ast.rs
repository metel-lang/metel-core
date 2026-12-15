use crate::data::types::{CallMultiplicity, CallMutation, UseMultiplicity};
use crate::identity::symbols::SymbolId;

/// The callee name that stands for a `>->` chain between parsing and the composition lowering (RFC-0258). No
/// program can write it as a name.
pub const COMPOSE_MARKER: &str = ">->";

// ── Span ──────────────────────────────────────────────────────────────────────

/// Source location (byte offsets + resolved line/col into the original source string).
///
/// `Eq`/`Hash` are derived so a `Span` can key the reference-resolution side table
/// (see `reference_resolver`): each reference site has a unique `(start, end, filename)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub filename: String,
    pub line: u32,
    pub col: u32,
}

impl Span {
    pub fn new(start: usize, end: usize, filename: impl Into<String>) -> Self {
        Self {
            start,
            end,
            filename: filename.into(),
            line: 0,
            col: 0,
        }
    }
}

impl Span {
    pub fn of<R: pest::RuleType>(
        pair: &pest::iterators::Pair<R>,
        filename: impl Into<String>,
    ) -> Self {
        let s = pair.as_span();
        let (line, col) = line_col_for(s.start());
        Span {
            start: s.start(),
            end: s.end(),
            filename: filename.into(),
            line: line as u32,
            col: col as u32,
        }
    }
}

// ── Line/column lookup (metel-core#1232) ───────────────────────────────────────
//
// `pest::Position::line_col()` finds a byte offset's line by scanning the
// input from its *start*, counting newlines as it goes -- O(offset) per call.
// `Span::of` is called once per parsed AST node (every sub-expression in a
// precedence-climbing grammar gets its own node), so a module of `n`
// declarations at increasing file positions paid a sum of `O(offset)` costs
// that totals `O(n^2)` in the file's own length: parsing an 8,000-function
// module took over a minute, almost all of it in this one call, even though
// nothing about the grammar or the declarations themselves was quadratic.
//
// `LineIndexCache` precomputes each line's starting byte offset once per
// parse (`O(file length)`) and answers each `line_col` query by binary search
// (`O(log line count)`), matching `pest`'s own 1-based line/1-based-character
// column convention. It's a thread-local rather than a parameter threaded
// through the ~100 `parse_*` helpers in `parser/mod.rs` (all of which call
// `Span::of` several layers removed from `parse`'s own entry point) because
// every one of them would need it purely to forward it to `Span::of`, never
// to read it themselves.
thread_local! {
    static LINE_INDEX: std::cell::RefCell<Option<LineIndex>> = const { std::cell::RefCell::new(None) };
}

struct LineIndex {
    /// Owned copy of the source being parsed -- cloned once per parse
    /// (`O(file length)`) so the index needs no lifetime of its own and can
    /// live in a plain `'static` thread-local.
    source: String,
    /// Byte offset of each line's first byte; `line_starts[0] == 0`.
    line_starts: Vec<usize>,
}

impl LineIndex {
    fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        line_starts.extend(
            source
                .bytes()
                .enumerate()
                .filter(|&(_, b)| b == b'\n')
                .map(|(i, _)| i + 1),
        );
        Self {
            source: source.to_string(),
            line_starts,
        }
    }

    /// 1-based (line, column), column counted in `char`s like `pest`'s own
    /// `Position::line_col()` -- only the line lookup is binary-searched;
    /// the column still counts forward from that line's own start, but that
    /// is bounded by one line's length, never by the whole file's.
    fn line_col(&self, byte_offset: usize) -> (usize, usize) {
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= byte_offset)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx];
        let col = self.source[line_start..byte_offset].chars().count() + 1;
        (line_idx + 1, col)
    }
}

/// Installs `source`'s line index for the duration of `f` (normally one
/// `parser::parse` call), so every `Span::of` inside it hits the fast path.
/// Restores whatever was installed before on the way out -- parsing one
/// module never nests inside parsing another today, but this stays correct
/// if that changes.
pub(crate) fn with_line_index<T>(source: &str, f: impl FnOnce() -> T) -> T {
    let previous = LINE_INDEX.with(|cell| cell.borrow_mut().replace(LineIndex::new(source)));
    let result = f();
    LINE_INDEX.with(|cell| *cell.borrow_mut() = previous);
    result
}

fn line_col_for(byte_offset: usize) -> (usize, usize) {
    LINE_INDEX
        .with(|cell| {
            cell.borrow()
                .as_ref()
                .map(|index| index.line_col(byte_offset))
        })
        .unwrap_or((1, byte_offset + 1))
}

// ── Top-level ─────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct Program {
    #[allow(dead_code)]
    pub imports: Vec<ImportDecl>,
    #[allow(dead_code)]
    pub exports: Vec<ExportDecl>,
    pub decls: Vec<Decl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Visibility {
    Private,
    Public,
}

#[derive(Debug, Clone)]
pub struct ImportDecl {
    #[allow(dead_code)]
    pub path: ImportPath,
    #[allow(dead_code)]
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ExportDecl {
    #[allow(dead_code)]
    pub path: ImportPath,
    #[allow(dead_code)]
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportPath {
    pub root: PathRoot,
    pub tree: ImportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathRoot {
    Root,
    Std,
    Self_,
    Super,
    Name(String),
}

impl PathRoot {
    /// Compute the absolute module path prefix for this root, relative to the
    /// current module path. See ADR-0023.
    #[must_use]
    pub fn resolve(&self, current: &[String]) -> Vec<String> {
        match self {
            PathRoot::Root => vec![],
            PathRoot::Std => vec!["std".to_string()],
            PathRoot::Self_ => current.to_vec(),
            PathRoot::Super => {
                if current.is_empty() {
                    vec![]
                } else {
                    current[..current.len() - 1].to_vec()
                }
            }
            PathRoot::Name(n) => {
                let mut path = current.to_vec();
                path.push(n.clone());
                path
            }
        }
    }
}

#[cfg(test)]
mod path_root_tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn root_always_empty() {
        assert_eq!(PathRoot::Root.resolve(&s(&["a", "b"])), s(&[]));
        assert_eq!(PathRoot::Root.resolve(&s(&[])), s(&[]));
    }

    #[test]
    fn std_always_std() {
        assert_eq!(PathRoot::Std.resolve(&s(&["a", "b"])), s(&["std"]));
        assert_eq!(PathRoot::Std.resolve(&s(&[])), s(&["std"]));
    }

    #[test]
    fn self_returns_current() {
        assert_eq!(PathRoot::Self_.resolve(&s(&["a", "b"])), s(&["a", "b"]));
        assert_eq!(PathRoot::Self_.resolve(&s(&[])), s(&[]));
    }

    #[test]
    fn super_drops_last_segment() {
        assert_eq!(
            PathRoot::Super.resolve(&s(&["a", "b", "c"])),
            s(&["a", "b"])
        );
        assert_eq!(PathRoot::Super.resolve(&s(&["a"])), s(&[]));
        assert_eq!(PathRoot::Super.resolve(&s(&[])), s(&[]));
    }

    #[test]
    fn name_appends_to_current() {
        assert_eq!(
            PathRoot::Name("foo".to_string()).resolve(&s(&["a", "b"])),
            s(&["a", "b", "foo"])
        );
        assert_eq!(
            PathRoot::Name("foo".to_string()).resolve(&s(&[])),
            s(&["foo"])
        );
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportTree {
    Name { name: String, alias: Option<String> },
    Group(Vec<ImportTree>),
    Glob,
    Path { name: String, tree: Box<ImportTree> },
}

// ── Declarations ──────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Decl {
    Let(LetDecl),
    LetPattern(LetPatternDecl),
    Mut(MutDecl),
    Fun(FunDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Impl(ImplBlock),
    Aspect(AspectDecl),
    /// RFC-0160: `type Name<G> := T;` — a transparent alias, expanded away before
    /// name resolution / typechecking (see `crate::pipeline::parsing::type_alias`).
    TypeAlias(TypeAliasDecl),
    Stmt(Box<Stmt>),
}

#[derive(Debug, Clone)]
pub struct TypeAliasDecl {
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub target: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct LetDecl {
    pub name: String,
    pub type_ann: Option<TypeExpr>,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct LetPatternDecl {
    pub pattern: Pattern,
    pub mutable: bool,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MutDecl {
    pub name: String,
    pub type_ann: Option<TypeExpr>,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FunDecl {
    #[allow(dead_code)] // read by name_resolver; not yet wired into the typechecker pipeline
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub where_clause: Option<WhereClause>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    /// Host binding for stdlib-only `native(@…)` functions (METEL-182). When
    /// present, `body` is an empty placeholder and the function dispatches to a
    /// host implementation keyed by the lowered [`NativeKey`].
    pub native: Option<NativeBinding>,
    pub body: Block,
    pub span: Span,
}

/// A `native(@std.core.print)` host-binding attribute on a stdlib function.
#[derive(Debug, Clone)]
pub struct NativeBinding {
    /// Dotted surface id segments, e.g. `["std", "core", "print"]`.
    pub key_path: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructDecl {
    #[allow(dead_code)]
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    /// The colon list and `derives` clause (RFC-0207); empty when none is written.
    pub clauses: DeclClauses,
    pub where_clause: Option<WhereClause>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumDecl {
    #[allow(dead_code)]
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<GenericParam>,
    /// The colon list and `derives` clause (RFC-0207); empty when none is written.
    pub clauses: DeclClauses,
    pub where_clause: Option<WhereClause>,
    pub variants: Vec<VariantDef>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ImplBlock {
    /// `Negative` for `impl !Aspect for Type {}` (RFC-0081) — body must be empty,
    /// checked by the parser. Coherence checks it (`coherence.rs`: polarity
    /// mismatches and negative-impl overlap, RFC-0081 §2.2), and `registry.rs`
    /// uses it so a negative impl is never registered as a positive one.
    pub polarity: Polarity,
    /// Type parameters scoped to this impl block (RFC-0036), e.g. `impl<T: Bound>
    /// Aspect for Type<T> { ... }`. Empty for a non-generic impl.
    pub generics: Vec<GenericParam>,
    pub aspect_name: Option<String>,
    pub aspect_type_args: Vec<TypeExpr>,
    /// The positions of `aspect_type_args` written as a row binder's bare name (`extend<..A> S: Op<A>`),
    /// which only a row parameter of the aspect accepts. The argument itself is lowered to `.{ A }`.
    pub bare_row_args: Vec<usize>,
    pub target_type: TypeExpr,
    /// The `where T: Bound` form of RFC-0036's conditional impls, equivalent to an
    /// inline bound in `generics`. Coherence merges it into the impl's bounds
    /// (`coherence.rs`), and bound satisfaction is checked at each instantiation.
    #[allow(dead_code)]
    pub where_clause: Option<WhereClause>,
    /// `type Name = ConcreteType;` definitions (RFC-0082). Checked against the
    /// aspect's own declared associated types: a missing definition is `T0017`.
    #[allow(dead_code)]
    pub assoc_type_defs: Vec<AssocTypeDef>,
    pub methods: Vec<FunDecl>,
    /// Written by a declaration clause (`struct T: A`, `derives A`, `copy struct`) and not by `extend`
    /// (RFC-0207): the impl a `declared` aspect allows, with no methods of its own.
    pub from_clause: bool,
    pub span: Span,
}

/// `type Name = ConcreteType;` inside an `impl` block (RFC-0082 SS2).
#[derive(Debug, Clone)]
pub struct AssocTypeDef {
    pub name: String,
    pub ty: TypeExpr,
    #[allow(dead_code)] // not yet consumed; will back diagnostics once needed
    pub span: Span,
}

/// `type Name;` / `type Name: Bound;` inside an `aspect` block (RFC-0082 SS1).
#[derive(Debug, Clone)]
pub struct AssocTypeDecl {
    pub name: String,
    pub bounds: Vec<Bound>,
    #[allow(dead_code)] // not yet consumed; will back diagnostics once needed
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct AspectDecl {
    #[allow(dead_code)]
    pub visibility: Visibility,
    pub name: String,
    pub generics: Vec<String>,
    /// The names in `generics` declared as row binders (`<..Args>`).
    pub row_binders: Vec<String>,
    /// Properties written before `aspect` (RFC-0212), in source order.
    pub properties: Vec<(AspectProperty, Span)>,
    /// The direct super-aspects listed after the name (RFC-0213 section 1).
    pub supers: Vec<SuperAspect>,
    /// `type Name;` / `type Name: Bound;` member declarations (RFC-0082 SS1).
    /// Enforced against impl definitions (a missing one is `T0017`).
    pub assoc_types: Vec<AssocTypeDecl>,
    pub methods: Vec<AspectMethod>,
    pub span: Span,
}

/// The clauses a struct or enum declaration carries after its name (RFC-0207).
#[derive(Debug, Clone, Default)]
pub struct DeclClauses {
    /// `struct T: A, B`: facts the type claims; each must be a `declared` method-less aspect.
    pub colon: Vec<ClauseEntry>,
    /// `struct T derives A, B` (and the `copy` class keyword, which adds `Copy` here).
    pub derives: Vec<ClauseEntry>,
}

impl DeclClauses {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.colon.is_empty() && self.derives.is_empty()
    }
}

/// One aspect named in a declaration clause.
#[derive(Debug, Clone)]
pub struct ClauseEntry {
    /// The aspect as written, resolved against the declaring module.
    pub name: String,
    /// The `copy` class keyword stands for `derives Clone, Copy`; its entry is marked so a diagnostic can say so.
    pub from_class_keyword: bool,
    /// RFC-0227: the type parameters a `derives Clone, Copy(A, B)` entry states its flow from (empty for `derives Clone()`);
    /// `None` when the entry has no argument list. Read it through [`ClauseEntry::stated_flow`], which also
    /// answers for a bare entry.
    pub flow: Option<Vec<FlowParam>>,
    /// RFC-0244: how the entry's flow was written.
    pub mark: DeriveMark,
    pub span: Span,
}

/// How a `derives` entry or the `copy` class keyword writes its flow (RFC-0244).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeriveMark {
    /// `derives A`, `copy`: no condition on the type parameters (an empty flow).
    Bare,
    /// `derives A(..)`: the compiler computes the flow from the fields. The `copy` keyword has no such form.
    Query,
    /// `derives A(P, Q)`: the flow is stated.
    Args,
}

impl ClauseEntry {
    /// The flow the entry states, or `None` when the compiler computes it. A bare entry states an empty flow.
    #[must_use]
    pub fn stated_flow(&self) -> Option<&[FlowParam]> {
        match self.mark {
            DeriveMark::Query => None,
            DeriveMark::Bare => Some(&[]),
            DeriveMark::Args => self.flow.as_deref(),
        }
    }
}

/// A type parameter named in the argument list of a `derives` entry (RFC-0227).
#[derive(Debug, Clone)]
pub struct FlowParam {
    pub name: String,
    pub span: Span,
}

/// A declaration property of an aspect (RFC-0212).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AspectProperty {
    /// Granted only through a type's declaration clauses, never by `extend`.
    Declared,
    /// Granted structurally with no entry (std only; reserved).
    Auto,
    /// Has a compiler-written derivation, requested with `derives` (RFC-0207; std only until comptime).
    Derivable,
    /// A by-value use copies the representation instead of moving (std only).
    Implicit,
}

impl AspectProperty {
    #[must_use]
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Declared => "declared",
            Self::Auto => "auto",
            Self::Derivable => "derivable",
            Self::Implicit => "implicit",
        }
    }
}

/// One entry of an aspect's super-aspect list: `aspect A requires B, derived C, !D` (RFC-0213, RFC-0235).
#[derive(Debug, Clone)]
pub struct SuperAspect {
    /// The aspect as written; resolved against the declaring module's scope.
    pub name: String,
    /// The aspect arguments the entry names, written over the declaring aspect's parameters
    /// (`requires CallOnce<Args, Ret>`). Empty when the entry names the aspect alone.
    pub args: Vec<TypeExpr>,
    /// `!D`: an exclusion. No type may be granted both aspects (RFC-0213 section 3).
    pub negative: bool,
    /// `derived C`: a type that derives the sub-aspect must also derive `C`, in its own entry (RFC-0234).
    /// Std aspects only.
    pub derived: bool,
    pub span: Span,
}

// ── Supporting types ──────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Polarity {
    Positive,
    Negative,
}

/// A single bound in a bound-list position (`GenericParam.bounds`,
/// `WhereClause.constraints`'s values). `assoc_bindings` is separate, additive
/// storage for RFC-0082's equality constraints (`Deref<Target = Node>`) — these
/// aren't ordinary recursive `TypeExpr` args and must not leak into `named_type`'s
/// general instantiation grammar (see `grammar.pest`'s `bound_head`/`bound_arg`).
#[derive(Debug, Clone)]
pub struct Bound {
    pub polarity: Polarity,
    pub head: BoundHead,
    pub assoc_bindings: Vec<(String, TypeExpr)>,
    #[allow(dead_code)] // not yet consumed; will back diagnostics once bounds are checked
    pub span: Span,
}

impl Bound {
    #[must_use]
    pub fn aspect_name(&self) -> Option<&str> {
        match &self.head {
            BoundHead::Aspect(TypeExpr::Named(name, _, _)) => Some(name.as_str()),
            _ => None,
        }
    }

    #[must_use]
    pub fn row_bound(&self) -> Option<&RowBound> {
        match &self.head {
            BoundHead::Row(row) => Some(row),
            BoundHead::Aspect(_) => None,
        }
    }
}

#[derive(Debug, Clone)]
pub enum BoundHead {
    Aspect(TypeExpr),
    Row(RowBound),
}

#[derive(Debug, Clone)]
pub struct RowBound {
    pub fields: Vec<RowBoundField>,
    pub open: bool,
}

#[derive(Debug, Clone)]
pub struct RowBoundField {
    pub label: String,
    pub ty: Option<TypeExpr>,
    /// A negative entry `!.x` / `!.x: T` (RFC-0189). Only the parser sees it set: `parse_bound_list`
    /// splits a bound that carries negative entries into the positive bound and a negative bound, so
    /// every later pass reads the existing `!{ .. }` machinery.
    pub negated: bool,
}

/// RFC-0121: the `..R` (or anonymous `..`) tail of an `OpenRecord` type.
/// `var: None` is the anonymous form; `var: Some(name)` must name a `row`-kinded
/// generic parameter declared by the enclosing generic declaration (checked
/// during projection validation, not by the parser).
#[derive(Debug, Clone)]
pub struct RowTail {
    pub var: Option<String>,
    pub span: Span,
    /// RFC-0208: written as a row binder's bare name (`.{ .x: f64, R }`) rather than `..R`. Only
    /// the row-binder lowering reads it, to report the spelling that does not match the binder.
    pub bare: bool,
}

#[derive(Debug, Clone)]
pub struct GenericParam {
    pub name: String,
    pub is_record: bool,
    /// RFC-0121 / RFC-0186: a `record R` parameter used as a row (`..R` in a tail or bound, or a row equation) rather than as a whole record `T`.
    /// Mutually exclusive with `is_record` (the grammar's `record_kw | row_kw`
    /// alternation already guarantees this); never a bound carrier itself --
    /// a row variable is used as `..R` in an open record type or as a row
    /// argument in a nominal type.
    pub is_row: bool,
    /// RFC-0208: declared `<..R>`. Always `is_row`; its bare name is the row (`.{ R }`, `Packet<R>`).
    pub row_binder: bool,
    pub bounds: Vec<Bound>, // empty = unconstrained
}

#[derive(Debug, Clone)]
pub struct WhereConstraint {
    pub name: String,
    pub is_record: bool,
    pub bounds: Vec<Bound>,
}

/// RFC-0121 §2's row decomposition (`where R = { token: Token, ..Rest }`):
/// names a row variable's current row by equation rather than by bound,
/// splitting it into one or more named fields plus a remainder row variable
/// (`tail`). A deliberately separate `WhereClause` field, not a `WhereConstraint`
/// variant -- every existing `WhereConstraint`-consuming pass (ordinary bound
/// collection) stays oblivious to this, exactly like installments 1-3's own
/// parallel-side-table pattern. `var`/`tail.var` are both validated as declared
/// `row`-kinded generics in `collect_open_record_param_vars`, which has that
/// generic-param context and the parser does not.
#[derive(Debug, Clone)]
pub struct RowEquation {
    pub var: String,
    pub fields: Vec<(String, TypeExpr)>,
    pub tail: RowTail,
    pub span: Span,
}

/// RFC-0123 §1's `where ..R: Aspect`: every field of the row `var` satisfies
/// each bound. Like `RowEquation`, a separate `WhereClause` field rather than a
/// `WhereConstraint` variant, so every ordinary-bound pass stays oblivious to it.
#[derive(Debug, Clone)]
pub struct FieldWiseConstraint {
    pub var: String,
    pub bounds: Vec<Bound>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct WhereClause {
    pub constraints: Vec<WhereConstraint>,
    pub row_equations: Vec<RowEquation>,
    pub field_wise: Vec<FieldWiseConstraint>,
}

impl WhereClause {
    #[must_use]
    pub fn constraint_for(&self, name: &str) -> Option<&WhereConstraint> {
        self.constraints
            .iter()
            .find(|constraint| constraint.name == name)
    }

    #[must_use]
    pub fn row_equation_for(&self, name: &str) -> Option<&RowEquation> {
        self.row_equations.iter().find(|eq| eq.var == name)
    }
}

#[derive(Debug, Clone)]
pub enum ReceiverKind {
    Value,
    Ref,
    RefMut,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub mutable: bool,
    pub receiver: Option<ReceiverKind>,
    pub name: String,
    pub type_ann: Option<TypeExpr>,
    /// RFC-0248: the declared default, `name: T := value`. A call uses it only through a final `..`.
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub visibility: Visibility,
    pub name: String,
    pub type_ann: TypeExpr,
    /// Reserved for span propagation through the type registry (v0.4.3, #133).
    #[allow(dead_code)]
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct VariantDef {
    pub name: String,
    pub fields: Vec<FieldDef>,
    /// Reserved for span propagation through the type registry (v0.4.3, #133).
    #[allow(dead_code)]
    pub span: Span,
}

/// RFC-0248: the suffix of the hidden aspect method that applies an aspect method's defaults. A call
/// that leaves a parameter of `m` to its default calls `m..defaults`, whose default body evaluates the
/// missing defaults and calls `m` with the completed arguments. `..` cannot occur in a written name, so
/// no implementation can name or override it.
pub const DEFAULTS_COMPANION_SUFFIX: &str = "..defaults";

/// RFC-0248: the first segment of the call through which the defaults companion of an aspect function
/// without a receiver calls that function: `Self..impl::f(..)`. It cannot be written, and each place
/// that checks a default body for an implementation names the implementing type in it instead
/// ([`with_impl_type`]).
pub const IMPL_TYPE_SEGMENT: &str = "Self..impl";

/// RFC-0282: the middle segment of `[head, "..as A", f]`, the path a default body of aspect `A` makes
/// of its written `Self::f`. It names the implementation's own `f`, found in `A` or an aspect `A`
/// requires, never an inherent function of the same name. `..` cannot occur in a written name.
pub const ASPECT_QUALIFIER_PREFIX: &str = "..as ";

/// The middle segment that qualifies a path by `aspect` ([`ASPECT_QUALIFIER_PREFIX`]).
#[must_use]
pub fn aspect_qualifier(aspect: &str) -> String {
    format!("{ASPECT_QUALIFIER_PREFIX}{aspect}")
}

/// `(head, aspect, member)` when `segments` is an aspect-qualified path `[head, "..as A", member]`.
#[must_use]
pub fn split_aspect_qualified(segments: &[String]) -> Option<(&str, &str, &str)> {
    let [head, qualifier, member] = segments else {
        return None;
    };
    let aspect = qualifier.strip_prefix(ASPECT_QUALIFIER_PREFIX)?;
    Some((head, aspect, member))
}

/// `body`, a default body, with a companion's call through [`IMPL_TYPE_SEGMENT`] naming `target`, the
/// implementing type, instead; `None` when the body makes no such call. Only a companion makes one, as
/// its tail.
#[must_use]
pub fn with_impl_type(body: &Block, target: &str) -> Option<Block> {
    fn segments(body: &mut Block) -> Option<&mut Vec<String>> {
        let Expr::Call { callee, .. } = body.tail.as_deref_mut()? else {
            return None;
        };
        let Expr::Path(segments, _, _) = &mut **callee else {
            return None;
        };
        (segments.first().map(String::as_str) == Some(IMPL_TYPE_SEGMENT)).then_some(segments)
    }
    let mut patched = body.clone();
    *segments(&mut patched)?.first_mut()? = target.to_string();
    Some(patched)
}

/// The name of the hidden aspect method that applies `method`'s defaults.
#[must_use]
pub fn defaults_companion(method: &str) -> String {
    format!("{method}{DEFAULTS_COMPANION_SUFFIX}")
}

/// An aspect method declaration. Completeness checking (a missing required method
/// is `T0012`) and default-body dispatch use it; some fields are kept for
/// diagnostics that don't read them yet.
#[derive(Debug, Clone)]
#[allow(dead_code)]
pub struct AspectMethod {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub default_body: Option<Block>,
    pub span: Span,
}

// ── Block ─────────────────────────────────────────────────────────────────────

/// `{ decl* expr? }` — the `tail` expression is the block's value when used in
/// expression position (if-expr, loop-expr, closure body, etc.).
#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Decl>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

// ── Statements ────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Stmt {
    While(WhileStmt),
    For(Box<ForStmt>),
    ForIn(Box<ForInStmt>),
    Expr(Expr),
}

#[derive(Debug, Clone)]
pub struct WhileStmt {
    pub condition: Expr,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ForStmt {
    pub init: Option<ForInit>,
    pub condition: Option<Expr>,
    pub step: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ForInit {
    Let(LetDecl),
    Mut(MutDecl),
    Expr(Expr),
}

#[derive(Debug, Clone)]
pub struct ForInStmt {
    pub binding: String,
    pub mutable: bool,
    pub iterable: Expr,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ReturnExpr {
    pub value: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct BreakExpr {
    pub value: Option<Box<Expr>>,
    pub span: Span,
}

// ── Expressions ───────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Expr {
    Literal(Literal, Span),
    Ident(String, Span),
    /// A multi-segment path in expression position (`foo::Bar`,
    /// `root::mod::item`). The second field holds one span per segment, in the
    /// same order as the first — the click targets for module-segment
    /// go-to-definition (metel-core#1070). It is empty for paths the parser
    /// never produced directly (a few construction/inference passes synthesise
    /// an `Expr::Path` from already-resolved data); the identity walk only
    /// consults it when its length matches the segment count.
    Path(Vec<String>, Vec<Span>, Span),
    /// Produced by the path normalizer (#185). A multi-segment `Expr::Path` that
    /// has been resolved to a single bare name. `resolved` is the name the
    /// typechecker uses for lookup; `original` is retained for error messages.
    /// Produced by the path normalizer: a multi-segment module-qualified path rewritten to its
    /// local alias. `resolved` is the local name used for lookup; `symbol_id` is the stable
    /// identity of the underlying declaration (None for keyword-root paths like `root::` or
    /// `self::`, and for glob-resolved names without an explicit binding).
    /// `original` preserves the full source spelling for diagnostics.
    ResolvedPath {
        resolved: String,
        symbol_id: Option<SymbolId>,
        original: Vec<String>,
        span: Span,
    },
    Array(Vec<Expr>, Span),
    RecordLiteral {
        fields: Vec<(String, Expr)>,
        /// Optional owned row spread and its insertion position among `fields`.
        spread: Option<(Box<Expr>, usize, Span)>,
        span: Span,
    },
    RepeatArray(Box<Expr>, u64, Span),
    BinOp(Box<Expr>, BinOp, Box<Expr>, Span),
    UnaryOp(UnaryOp, Box<Expr>, Span),
    Assign {
        target: AssignTarget,
        op: AssignOp,
        value: Box<Expr>,
        span: Span,
    },
    /// A keyword argument `name = value` (RFC-0223). It occurs only as an element of a call's `args`;
    /// the parser builds it for `keyword_arg`, and binding it to a parameter belongs to the checker
    /// (metel-core#1858). Anywhere else it is an internal error.
    NamedArg {
        name: String,
        value: Box<Expr>,
        span: Span,
    },
    /// RFC-0248: the final bare `..` of a call's argument list, which binds every parameter the call
    /// left unbound to its declared default. Only ever the last argument of a call.
    UseDefaults(Span),
    /// RFC-0248: whether the parameter `operand` borrows (`&p`) received no argument, so its default
    /// applies. Only the parser writes it, in the prologue it adds for each parameter with a default:
    /// `let p: T := if (absent(&p)) { default } else { p };`.
    ParamAbsent {
        operand: Box<Expr>,
        span: Span,
    },
    Call {
        callee: Box<Expr>,
        input_first: bool,
        type_args: Vec<TypeExpr>,
        args: Vec<Expr>,
        span: Span,
    },
    MethodCall {
        receiver: Box<Expr>,
        input_first: bool,
        method: String,
        type_args: Vec<TypeExpr>,
        args: Vec<Expr>,
        span: Span,
    },
    FieldAccess {
        object: Box<Expr>,
        field: String,
        span: Span,
    },
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
        span: Span,
    },
    Cast {
        expr: Box<Expr>,
        target_type: TypeExpr,
        span: Span,
    },
    Ascribe {
        expr: Box<Expr>,
        ann: TypeExpr,
        span: Span,
    },
    Match(MatchExpr),
    If {
        condition: Box<Expr>,
        then_branch: Block,
        else_branch: Option<Block>,
        span: Span,
    },
    Loop {
        body: Block,
        span: Span,
    },
    Closure {
        captures: Vec<CaptureSpec>,
        call_multiplicity: CallMultiplicity,
        call_mutation: CallMutation,
        /// `copy` written in the prefix (RFC-0219, metel-core#2175): the closure is checked to be copyable, which holds
        /// exactly when every capture is `Copy`. It changes no type, and a closure without it is copyable by the same rule.
        asserts_copy: bool,
        params: Vec<Param>,
        return_type: Option<TypeExpr>,
        body: Block,
        span: Span,
    },
    StructLiteral {
        path: Vec<String>,
        fields: Vec<(String, Expr)>,
        /// Stable identity of the constructed struct/enum type, resolved by the path
        /// normalizer for module-qualified literals (METEL-185 / ADR-0041). Lets
        /// construction stamp the correct per-reference type id onto the value instead
        /// of re-deriving it from the name-keyed registry (which collides for
        /// same-named cross-module types). `None` for local/unqualified literals,
        /// which resolve correctly via the declaring-module index.
        symbol_id: Option<SymbolId>,
        span: Span,
    },
    RecordProjection {
        path: Vec<String>,
        /// The span of `path` alone, not including the trailing `.{ fields }`
        /// (metel-core#1054's record-projection identity slice). Distinct from
        /// `span` (the whole projection) because construction re-types the
        /// base as a synthesised `Ident`/`Path` node and needs the exact span
        /// the identity walker recorded a use at, not the enclosing one.
        path_span: Span,
        fields: Vec<String>,
        span: Span,
    },
    PropagateError {
        expr: Box<Expr>,
        span: Span,
    },
    /// Issue #229: `return`/`break`/`continue` are expressions of type `!`
    /// (RFC-0078 bottom-type subtyping/coercion), reachable anywhere an
    /// expression is valid, not just inside a braced statement.
    Return(ReturnExpr),
    Break(BreakExpr),
    Continue(Span),
}

#[derive(Debug, Clone)]
pub enum CaptureSpec {
    Owned {
        name: String,
        span: Span,
    },
    /// RFC-0273: `name = expression`. The expression is of the enclosing scope and is evaluated once, when the
    /// closure is created; `name` is an owned capture holding its value.
    Init {
        name: String,
        value: Box<Expr>,
        span: Span,
    },
    SharedRef {
        name: String,
        span: Span,
    },
    MutRef {
        name: String,
        span: Span,
    },
    Clone {
        name: String,
        span: Span,
    },
}

impl Expr {
    #[must_use]
    pub fn span(&self) -> &Span {
        match self {
            Expr::Literal(_, s)
            | Expr::Ident(_, s)
            | Expr::Path(_, _, s)
            | Expr::ResolvedPath { span: s, .. }
            | Expr::Array(_, s)
            | Expr::RecordLiteral { span: s, .. }
            | Expr::RepeatArray(_, _, s)
            | Expr::BinOp(_, _, _, s)
            | Expr::UnaryOp(_, _, s)
            | Expr::Assign { span: s, .. }
            | Expr::NamedArg { span: s, .. }
            | Expr::UseDefaults(s)
            | Expr::ParamAbsent { span: s, .. }
            | Expr::Call { span: s, .. }
            | Expr::MethodCall { span: s, .. }
            | Expr::FieldAccess { span: s, .. }
            | Expr::Index { span: s, .. }
            | Expr::Cast { span: s, .. }
            | Expr::Ascribe { span: s, .. }
            | Expr::If { span: s, .. }
            | Expr::Loop { span: s, .. }
            | Expr::Closure { span: s, .. }
            | Expr::StructLiteral { span: s, .. }
            | Expr::RecordProjection { span: s, .. }
            | Expr::PropagateError { span: s, .. }
            | Expr::Continue(s) => s,
            Expr::Return(r) => &r.span,
            Expr::Break(b) => &b.span,
            Expr::Match(m) => &m.span,
        }
    }
}

// ── Match ─────────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct MatchExpr {
    pub scrutinee: Box<Expr>,
    pub arms: Vec<MatchArm>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

// ── Patterns ──────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum Pattern {
    Wildcard(Span),
    Literal(Literal, Span),
    Binding(String, Span),
    EnumVariant {
        path: Vec<String>,
        fields: Vec<String>,
        /// One span per entry of `fields`, in the same order — the declaration
        /// site of each field-shorthand binding (metel-core#1052). Empty for
        /// patterns not produced directly by the parser; a consumer zips only
        /// when the lengths match.
        field_spans: Vec<Span>,
        /// RFC-0032 §4/§5: a trailing bare `..`, omitting the fields not named.
        /// A one-segment `path` here is ambiguous until name resolution/
        /// inference sees the scrutinee's type: it's a bare fieldful variant
        /// (RFC-0107, `resolve_bare_variant`) if the scrutinee is that enum,
        /// or a struct pattern (`resolve_struct_pattern`, RFC-0032/0034) if
        /// the scrutinee is that struct instead. Rewritten to `Pattern::Struct`
        /// in the latter case; every other consumer sees only genuine
        /// (two-segment) enum-variant patterns.
        rest: bool,
        span: Span,
    },
    /// A named struct pattern (`Point { x, y }`, `Token { kind, span, .. }`),
    /// rewritten from a one-segment `EnumVariant` by `resolve_struct_pattern`
    /// once the scrutinee's type identifies which struct is meant — never
    /// produced directly by the parser (RFC-0032 §4/§5, RFC-0034 §5).
    Struct {
        name: String,
        fields: Vec<String>,
        /// See `EnumVariant::field_spans`.
        field_spans: Vec<Span>,
        rest: bool,
        span: Span,
    },
    /// A bare, unnamed record pattern (`{ x, y }`) — always structural,
    /// matching `Type::Record`, never a named struct.
    Record {
        /// The names the pattern binds. For a pun (`.x`) the name is the label; for `.label: name` (RFC-0151) it is
        /// `name`, the label being in `labels`.
        fields: Vec<String>,
        /// The row label each entry of `fields` reads, parallel to it: equal to the bound name for a pun.
        labels: Vec<String>,
        /// See `EnumVariant::field_spans`.
        field_spans: Vec<Span>,
        /// Labels explicitly discarded with `field: _`; they are required to
        /// exist and count as named fields, but introduce no local binding.
        ignored_fields: Vec<String>,
        /// RFC-0151: entries `.label: pattern` whose pattern is not a plain name or `_` (a literal, an enum, tuple,
        /// record or array pattern). Each such entry is also an ordinary entry of `fields`/`labels` whose binder is a
        /// compiler-generated name (see `nested_binder`); this list pairs that binder with the sub-pattern matched
        /// against the bound field.
        nested: Vec<(String, Pattern)>,
        rest: bool,
        /// A named, owned remainder binding (`..name`); bare `..` leaves this empty.
        rest_binding: Option<(String, Span)>,
        span: Span,
    },
    Array {
        elems: Vec<Pattern>,
        /// The rest-binding's name paired with its own declaration span
        /// (metel-core#1097) — the span lets identity allocation and
        /// construction stamp it with a real `LocalId`, the same as every
        /// other pattern binding site.
        rest: Option<(String, Span)>,
        span: Span,
    },
}

// ── Operators ─────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Range,
    RangeInclusive,
}

impl BinOp {
    /// The operator as written in source, for diagnostics.
    #[must_use]
    pub fn symbol(&self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "and",
            BinOp::Or => "or",
            BinOp::Range => "..",
            BinOp::RangeInclusive => "..=",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum UnaryOp {
    Neg,
    Not,
    Ref,
    RefMut,
    Deref,
    /// RFC-0248: whether the borrowed parameter received no argument (`Expr::ParamAbsent`, lowered).
    /// Never written in source; `boolean`.
    Absent,
    /// RFC-0248: the argument a call's final `..` passes for a parameter it leaves to its default.
    /// Never written in source; its operand is `()` and its type the parameter's.
    Omitted,
}

#[derive(Debug, Clone, PartialEq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
}

// ── Assignment targets ────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum AssignTarget {
    Ident(String, Span),
    FieldAccess {
        object: Box<Expr>,
        field: String,
        span: Span,
    },
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
        span: Span,
    },
    /// RFC-0110: `*p = v` — write through an explicit dereference. The only spelling
    /// that writes through a bare reference-typed binding, now that plain `p = v`
    /// rebinds instead.
    Deref {
        object: Box<Expr>,
        span: Span,
    },
}

// ── Types ─────────────────────────────────────────────────────────────────────

/// Where a type name is written (metel-core#1612). It keys the identity pass's resolution of the
/// name, but it is not part of the type: two annotations that spell the same type are the same
/// `TypeExpr` wherever they sit. `Debug` therefore prints no position, so the places that compare
/// annotations by their rendering (`format!("{ty:?}")`, e.g. row-bound entailment) keep comparing
/// shape and spelling only.
#[derive(Clone)]
pub struct NameSpan(pub Span);

impl std::fmt::Debug for NameSpan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("..")
    }
}

impl From<Span> for NameSpan {
    fn from(span: Span) -> Self {
        Self(span)
    }
}

impl TypeExpr {
    /// A bare type name that no source wrote (one built from a resolved type, or by lowering), so it
    /// has no position to resolve through.
    #[must_use]
    pub fn synthetic_named(name: &str) -> Self {
        Self::Named(name.to_string(), vec![], Span::new(0, 0, "").into())
    }
}

#[derive(Debug, Clone)]
pub enum TypeExpr {
    Named(String, Vec<TypeExpr>, NameSpan),
    Record(Vec<(String, TypeExpr)>),
    /// RFC-0121: `{ x: f64, ..R }` or `{ ..R }` -- a record type with an open
    /// row tail. A top-level function parameter has dedicated row-bound
    /// checking; nested occurrences retain this structural representation.
    OpenRecord(Vec<(String, TypeExpr)>, RowTail),
    Array(Box<TypeExpr>),
    SizedArray(Box<TypeExpr>, u64),
    Reference(Box<TypeExpr>),
    MutReference(Box<TypeExpr>),
    Fun {
        params: Vec<TypeExpr>,
        return_type: Option<Box<TypeExpr>>,
        call_multiplicity: CallMultiplicity,
        call_mutation: CallMutation,
        /// RFC-0219: `copy fun(T): U` is `Copy`; a bare written function type is `Move` (RFC-0166).
        use_multiplicity: UseMultiplicity,
    },
    /// `extends Aspect` in parameter position (spelled `impl Aspect` before RFC-0130;
    /// the AST node keeps the internal name). Lowered to a fresh anonymous type param
    /// before inference. Retained in the AST only until the lowering pass runs.
    ImplAspect {
        bound: Box<TypeExpr>,
        // Reserved for aspect-related error messages (e.g. "expected `extends Display`") — not yet surfaced.
        #[allow(dead_code)]
        source_spell: String,
        #[allow(dead_code)]
        span: Span,
    },
    /// `T::AssocType` (RFC-0082 SS3) — a projection of a generic parameter's
    /// associated type. `base` is the generic parameter (e.g. `Named("T", [])`);
    /// produced by a post-parse lowering pass (`lower_projections`), not the parser
    /// itself, since recognizing this requires knowing which names are declared
    /// generics — the parser has no such context. Real resolution to a concrete
    /// type (or the ambiguity check for two same-named associated types) is issue
    /// #242's job; this variant exists so the syntax parses and threads through.
    Projection {
        base: Box<TypeExpr>,
        assoc_name: String,
        #[allow(dead_code)] // not yet consumed; will back diagnostics once resolved
        span: Span,
    },
    RecordProjection {
        path: Vec<String>,
        /// RFC-0253: the base's type arguments (`Box<String>.{ .value }`).
        args: Vec<TypeExpr>,
        fields: Vec<String>,
        span: Span,
    },
    /// RFC-0121 installment 2: `Handle.{ fd, ..R }` or `Handle.{ .. }` -- a
    /// struct's own residual-projection tail. This remains restricted to the
    /// parameter/projection positions handled by the residual narrowing pass.
    OpenRecordProjection {
        path: Vec<String>,
        /// RFC-0253: the base's type arguments.
        args: Vec<TypeExpr>,
        fields: Vec<String>,
        tail: RowTail,
        span: Span,
    },
    /// `dyn Aspect` (RFC-0008) — an unsized existential type: the concrete type is
    /// erased, dispatch happens through a vtable. Unlike `ImplAspect`, this is a real
    /// type (not per-call-site generic sugar), so it is not positionally restricted
    /// and is never lowered away.
    DynAspect {
        bound: Box<TypeExpr>,
        /// RFC-0232 rule 9: aspects added with `+` (`dyn Call<A, R> + Copy`). Only `Copy` is allowed,
        /// and only on a callable object; the checker rejects anything else.
        markers: Vec<TypeExpr>,
        span: Span,
    },
    /// RFC-0121 item 2 (metel-core#1310): `Session<..R>`
    /// (or anonymous `Session<..>`) -- a row splice in generic-argument position,
    /// slotted directly into the enclosing `Named`'s existing `Vec<TypeExpr>` args
    /// rather than changing that field's shape. Grammar-restricted to `type_args`
    /// (a `named_type`'s own argument list) -- never a bare top-level type
    /// position. The row variable is validated (must name a declared `row`-kinded
    /// generic). Named splices survive instantiation as part of a reusable type;
    /// anonymous splices in function and instance-method parameter signatures are
    /// freshened to a per-signature type variable.
    RowArg(RowTail),
    /// RFC-0180: `Req<..{ host: String, ..R }>` -- a literal row in generic-argument
    /// position. The payload is the `Record` / `OpenRecord` the row spells; the
    /// wrapper survives so the kind check can reject a literal row where an
    /// ordinary type parameter is expected, and is otherwise lowered as the
    /// payload (a row argument is an ordinary record type once bound).
    RowArgLiteral(Box<TypeExpr>),
}

// ── Literals ──────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum IntKind {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FloatKind {
    F32,
    F64,
}

#[derive(Debug, Clone)]
pub enum Literal {
    Int(i64),
    Float(f64),
    /// An integer literal with an explicit bit-width suffix, e.g. `42u8`, `100i32`.
    /// `value` is stored as `i128` to accommodate the full u64 range.
    SizedInt {
        value: i128,
        kind: IntKind,
    },
    /// A float literal with an explicit precision suffix, e.g. `3.14f32`.
    SizedFloat {
        value: f64,
        kind: FloatKind,
    },
    Char(char),
    Boolean(bool),
    Str(String),
    Unit,
}

// ── String unescaping ─────────────────────────────────────────────────────────

/// The generated name that binds the field `.label` of a record pattern entry `.label: sub-pattern` (RFC-0151),
/// whose sub-pattern is then matched against the bound value. It cannot be written in source.
#[must_use]
pub fn nested_binder(label: &str) -> String {
    format!("<field {label}>")
}

impl Pattern {
    #[must_use]
    pub fn span(&self) -> &Span {
        match self {
            Pattern::Wildcard(s)
            | Pattern::Binding(_, s)
            | Pattern::Literal(_, s)
            | Pattern::EnumVariant { span: s, .. }
            | Pattern::Struct { span: s, .. }
            | Pattern::Record { span: s, .. }
            | Pattern::Array { span: s, .. } => s,
        }
    }
}
