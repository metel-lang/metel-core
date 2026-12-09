use crate::data::ast::Span;

/// One frame in a runtime call stack.
#[derive(Debug, Clone)]
pub struct FrameInfo {
    /// Name of the function that was entered.
    pub fn_name: String,
    /// Span of the call expression that invoked this frame.
    pub call_site: Span,
}

// ── Error code enums, one per pipeline phase ──────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseErrorCode {
    P0001, // Syntax error
    P0002, // Invalid integer literal
    P0003, // Invalid float literal
    P0004, // Invalid character literal
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeErrorCode {
    T0001, // Type mismatch
    T0002, // Annotation required
    T0003, // Undefined name
    T0004, // Arity mismatch
    T0005, // Invalid operand types
    T0006, // Assignment to immutable binding
    T0007, // Invalid cast
    T0008, // Non-exhaustive match
    T0009, // Private item access
    T0010, // Unannotated pub declaration
    T0011, // Import name conflict
    T0012, // Aspect bound not satisfied
    T0013, // Ambiguous aspect method resolution
    T0014, // Orphan implementation
    T0015, // Conflicting implementation
    T0016, // Function declared `-> !` does not diverge on all paths
    T0017, // Impl missing a required associated type definition (RFC-0082 §2)
    T0018, // Naming the concrete type of an opaque `extends Aspect` return value (RFC-0037)
    T0019, // Use of moved value
    T0021, // `break` or `continue` outside an enclosing loop
    T0022, // `extends Aspect` used outside parameter or return position
    T0023, // Assignment through a non-owning view (`[T]`)
    T0024, // Retired (RFC-0185): the read-copy out of a reference it rejected no longer exists; the number is never reused
    T0025, // Aspect is not object-safe, used in `dyn` position (RFC-0008 §3)
    T0026, // Closure capture-list error (RFC-0050)
    T0027, // Closure requires `once` (RFC-0134)
    T0028, // Closure requires `var` (RFC-0153)
    T0029, // Mutating closure called through shared reference (RFC-0153)
    T0030, // Borrow into enclosing closure environment (RFC-0050)
    T0031, // Invalid program entry point (RFC-0167)
    T0032, // Anonymous row generic argument outside function/method parameters (RFC-0121)
    T0033, // A record spread through a reference needs every field `Copy` (RFC-0178; was also RFC-0121 §4 by-value width subtyping until RFC-0179)
    T0034, // Duplicate method definition on overlapping inherent impls (#1322)
    T0035, // Use not granted by a generic definition's declared bounds (RFC-0173)
    T0036, // By-value open-row parameter over a `Deinit` brand would drop a narrowed residual (RFC-0179, #949)
    T0037, // Duplicate top-level declaration in one namespace (#1560)
    T0038, // A type declared with the name of an intrinsic type (#1582)
    T0039, // A keyword argument binds no free parameter: unknown, repeated or already bound (RFC-0223, #1858)
    T0040, // A positional argument after a keyword argument (RFC-0223, #1858)
    T0041, // A keyword argument in a call through a function value (RFC-0223, #1858)
    T0042, // An impl method's parameter name differs from the aspect's (RFC-0223, #1858)
    T0043, // An invalid row-bound entry: a negative entry in a closed row, contradictory entries, or nested negation (RFC-0189, #1866)
    T0044, // An invalid super-aspect list: a cycle, a self-exclusion, or `deriving` on a user aspect (RFC-0213, #1801)
    T0047, // Ownership the abstract analysis cannot decide in a generic body: reuse of a value whose copy-or-move status depends on an undecided condition (RFC-0206 section 2 rule 3, #1814)
    T0046, // A declaration-clause entry the language rejects: not an aspect, not `declared`, has methods, or not derivable (RFC-0207, #1800)
    T0045, // A misused aspect declaration property: `implicit`/`auto` outside std, a bad `implicit` aspect, or an `extend` of a `declared` aspect (RFC-0212, #1803)
    T0048, // A nominal brace literal outside an `extend` block of its own type; construct with the call form instead (RFC-0100 section 3, #2200)
    T0049, // A default value on a closure parameter or an aspect-impl method's parameter (RFC-0248, #2352)
    T0050, // The destructor `deinit` called by name (RFC-0284, #2414)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeErrorCode {
    // R0001 and R0002 are retired (RFC-0167): their `main`-entry meaning moved to
    // T0031, a compile-time Legality Rule; R0002's other two raise sites moved to
    // I0007 and I0009. Retired numbers are never reused (STYLEGUIDE.md).
    R0004, // Index out of bounds
    R0005, // Tuple index out of bounds
    R0007, // Arithmetic error (division or remainder by zero)
    R0012, // Assertion failed
    R0013, // Unwrap on `None`/`Err` (`.yolo()`)
    R0014, // Explicit panic (`panic()`)
    R0015, // Re-entrant call to a mutating closure (RFC-0153)
    R0016, // Invalid Unicode scalar value
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InternalErrorCode {
    I0001, // Internal interpreter error (interpreter bug — should never happen)
    I0002, // Not implemented (feature not yet supported in this version)
    I0003, // Scoping/hoisting invariant violated (was R0003, RFC-0167)
    I0004, // Exhaustiveness-checker invariant violated (was R0006, RFC-0167)
    I0005, // Field-resolution invariant violated (was R0008, RFC-0167)
    I0006, // Method-dispatch invariant violated (was R0009, RFC-0167)
    I0007, // Callability invariant violated (was R0010, merged with R0002's non-`main` call-target case, RFC-0167)
    I0008, // Iterator-dispatch invariant violated (was R0011, RFC-0167)
    I0009, // Generic construction-at-call-time invariant violated (was R0002's construction-machinery case, RFC-0167)
    I0010, // Generic definition and construction disagree (RFC-0173)
    I0011, // Move checking could not analyze a body, so its result is incomplete (ADR-0063)
}

macro_rules! impl_display_via_debug {
    ($t:ty) => {
        impl std::fmt::Display for $t {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "{self:?}")
            }
        }
    };
}

impl_display_via_debug!(ParseErrorCode);
impl_display_via_debug!(TypeErrorCode);
impl_display_via_debug!(RuntimeErrorCode);
impl_display_via_debug!(InternalErrorCode);

// ── Error variants ────────────────────────────────────────────────────────────

/// All errors that can be produced at any stage of the pipeline.
#[derive(Debug)]
pub enum MetelError {
    ParseError {
        code: ParseErrorCode,
        message: String,
        /// Raw byte offsets from the pest span. Exposed via [`MetelError::primary_span`]
        /// for IDE/LSP span mapping (see RFC-0059).
        start: usize,
        end: usize,
        filename: String,
        line: u32,
        col: u32,
        /// Source line text, if available (from the pest grammar failure).
        source_line: Option<String>,
    },
    TypeError {
        code: TypeErrorCode,
        message: String,
        /// Raw byte offsets from the pest span. Exposed via [`MetelError::primary_span`]
        /// for IDE/LSP span mapping (see RFC-0059).
        start: usize,
        end: usize,
        filename: String,
        line: u32,
        col: u32,
    },
    RuntimePanic {
        code: RuntimeErrorCode,
        message: String,
        start: usize,
        end: usize,
        filename: String,
        line: u32,
        col: u32,
        /// Call stack at the point of the panic, innermost frame first.
        stack: Vec<FrameInfo>,
    },
    /// A bug in the interpreter or an unimplemented feature — never caused by user input.
    Internal {
        code: InternalErrorCode,
        message: String,
    },
}

impl std::fmt::Display for MetelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MetelError::ParseError {
                code,
                message,
                filename,
                line,
                col,
                source_line: None,
                ..
            } => write!(
                f,
                "[{code}] parse error in {filename}:{line}:{col}: {message}"
            ),
            MetelError::ParseError {
                code,
                message,
                filename,
                line,
                col,
                source_line: Some(src),
                ..
            } => write!(
                f,
                "[{code}] parse error in {filename}:{line}:{col} (`{src}`): {message}"
            ),
            MetelError::TypeError {
                code,
                message,
                filename,
                line,
                col,
                ..
            } => write!(
                f,
                "[{code}] type error in {filename}:{line}:{col}: {message}"
            ),
            MetelError::RuntimePanic {
                code,
                message,
                filename,
                line,
                col,
                stack,
                ..
            } => {
                write!(
                    f,
                    "[{code}] runtime error: {message}\n  at {filename}:{line}:{col}"
                )?;
                for frame in stack.iter().rev() {
                    write!(
                        f,
                        "\n  in {} at {}:{}:{}",
                        frame.fn_name,
                        frame.call_site.filename,
                        frame.call_site.line,
                        frame.call_site.col,
                    )?;
                }
                Ok(())
            }
            MetelError::Internal { code, message } => {
                write!(f, "[{code}] internal error: {message}")
            }
        }
    }
}

impl std::error::Error for MetelError {}

#[cfg(test)]
mod tests;

// ── Constructor helpers ───────────────────────────────────────────────────────

impl MetelError {
    pub fn parse(code: ParseErrorCode, msg: impl Into<String>, span: &Span) -> Self {
        Self::ParseError {
            code,
            message: msg.into(),
            start: span.start,
            end: span.end,
            filename: span.filename.clone(),
            line: span.line,
            col: span.col,
            source_line: None,
        }
    }

    pub fn type_error(code: TypeErrorCode, msg: impl Into<String>, span: &Span) -> Self {
        Self::TypeError {
            code,
            message: msg.into(),
            start: span.start,
            end: span.end,
            filename: span.filename.clone(),
            line: span.line,
            col: span.col,
        }
    }

    pub fn panic(code: RuntimeErrorCode, msg: impl Into<String>, span: &Span) -> Self {
        Self::RuntimePanic {
            code,
            message: msg.into(),
            start: span.start,
            end: span.end,
            filename: span.filename.clone(),
            line: span.line,
            col: span.col,
            stack: vec![],
        }
    }

    /// Attach a call stack to a `RuntimePanic`; no-op if already set or not a panic.
    #[must_use]
    pub fn with_stack(self, frames: Vec<FrameInfo>) -> Self {
        match self {
            Self::RuntimePanic {
                code,
                message,
                start,
                end,
                filename,
                line,
                col,
                stack,
            } if stack.is_empty() => Self::RuntimePanic {
                code,
                message,
                start,
                end,
                filename,
                line,
                col,
                stack: frames,
            },
            other => other,
        }
    }

    /// Interpreter bug — the typechecker should have prevented this state.
    pub fn internal(msg: impl Into<String>) -> Self {
        Self::Internal {
            code: InternalErrorCode::I0001,
            message: msg.into(),
        }
    }

    /// Feature not yet implemented in this version of the interpreter.
    pub fn not_implemented(msg: impl Into<String>) -> Self {
        Self::Internal {
            code: InternalErrorCode::I0002,
            message: msg.into(),
        }
    }

    /// Interpreter bug under a specific `I00NN` code — the typechecker (or an
    /// earlier static check) should have prevented this state. Use this over
    /// [`Self::internal`] when the invariant being violated has its own
    /// documented code (see `error-codes.md`'s I0003-I0011).
    pub fn internal_with_code(code: InternalErrorCode, msg: impl Into<String>) -> Self {
        Self::Internal {
            code,
            message: msg.into(),
        }
    }

    /// The primary source span this error refers to, if it carries location data.
    ///
    /// Returns `None` for `Internal` errors, which are interpreter bugs not tied
    /// to a source location. Provides a uniform accessor over the per-variant
    /// `start`/`end`/`filename`/`line`/`col` fields so consumers (diagnostics,
    /// tooling) do not need to match every variant. See RFC-0059.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        match self {
            Self::ParseError {
                start,
                end,
                filename,
                line,
                col,
                ..
            }
            | Self::TypeError {
                start,
                end,
                filename,
                line,
                col,
                ..
            }
            | Self::RuntimePanic {
                start,
                end,
                filename,
                line,
                col,
                ..
            } => Some(Span {
                start: *start,
                end: *end,
                filename: filename.clone(),
                line: *line,
                col: *col,
            }),
            Self::Internal { .. } => None,
        }
    }
}
