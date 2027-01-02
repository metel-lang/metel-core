# Roadmap

Planned work is organised by **theme**, not by version number. A version number is a
statement about what shipped, so it is chosen when a release is cut (`/cut-release`), by
the rule in `metel-docs-internal/internal/versioning.md`: a spec change needs at least a minor bump, a patch never
changes the language. Until then nothing refers to a future number.

## How milestones work

- **The lowest numbered milestone is the release in progress** (`vX.Y.Z`, horizon **now**). Its
  issues are what the next tag will contain; `/gap-analysis`, the integration session and
  `/cut-release` run on it.
- **One more release may be numbered beside the release in progress, with horizon
  **next**.** While the release in progress is a patch, that is the next minor
  (`vX.(Y+1).0`), so it can be planned and analysed before the patch ships. The minor does not
  merge ahead of the patch: a patch never changes the language and is tagged from `develop`, so
  nothing language-visible from the minor merges to `develop`, and no docs change only the minor
  needs reaches the pinned docs commit, until the patch tag is pushed. Meanwhile: gap analysis,
  issue rewriting, RFC lifecycle changes, and branches and draft pull requests. When the patch
  is tagged the minor becomes the release in progress and its held pull requests merge.
  While the release in progress is a minor, that is the patch that follows it (`vX.Y.(Z+1)`),
  and the minor is not held: this is how a patch is moved behind a minor when the minor's work
  should start first (v0.16.1 became v0.17.1 on 2026-11-23). A fix that lands on `develop` before
  the minor's tag ships in the minor, not in the patch. Never two patches, two minors, or a
  numbered milestone beyond that one.
- **A release may be staged.** A large release can be built from several stage milestones and still
  be one release. A stage is a theme (no version number) with a `[vX.Y.Z] Theme name` title. The
  numbered milestone holds the release-level issues (decisions, reconciliation, tracking); the stages
  hold the work. The release in progress is the numbered milestone together with its stages, and the
  tag waits for all of them. Stages do not count toward the limit on numbered milestones.
- **A stage is linked to its release in both directions.** The stage's description has the line
  `Part of: vX.Y.Z` after its `Horizon:` line, then its outcome and exit test. The release's
  description has a `Stages:` block after its outcome, one `- [vX.Y.Z] Theme name` per line, in the order
  the stages are meant to finish. A stage that cannot finish before another has a `Needs: <name>; <name>`
  line after `Part of:` (stage names without the tag), and the `Stages:` order must put it after the
  stages it needs; the milestone due dates follow the same order. A need is a hard dependency or a
  sequencing constraint, not a coordination (two stages that must agree on a design but can run in
  parallel do not need each other). A registry feature a stage delivers carries that stage's name in its
  `stage` field (`tools/feature-matrix/registry.toml`). `tools/release_stages.py` is the one reader of
  all this, and `/gap-analysis`, `/stage-gate`, the integration session and `/cut-release` call it:

  ```bash
  tools/release_stages.py list  vX.Y.Z           # the stages in order: state, open issues, gate report
  tools/release_stages.py open  vX.Y.Z           # the open issues of the release and of every stage
  tools/release_stages.py check vX.Y.Z           # the two links agree, titles are tagged, due dates and Needs: are in order
  ```

- **A stage is gated when it completes.** The gates are not saved for the end. When a stage's issues
  are closed, `/stage-gate vX.Y.Z "<stage>"` checks its exit test, repository-wide bugs, the feature
  matrix for the stage together with the stages already gated (a stage gate is cumulative, so a later
  stage's unfinished features never block it), the full test suite on `develop`, and the lifecycle of
  its RFCs, and commits a report. A stage that passes is closed, and a closed stage is a gated stage;
  one that does not stays open, and the release does not move past it. Stages are gated in the order
  they finish, not the order they were planned. `/gap-analysis` runs at the start of a stage the same
  way it runs at the start of a release.
- **The cut then has little left to find.** `/cut-release` requires every stage closed with a passing
  report (`tools/release_stages.py check vX.Y.Z --gated`), then runs the integration session once more
  over the whole release on the frozen tree. That run is the only place the pairs that span two
  stages are first exercised together, so a stage gate does not replace it. A stage that has not
  been gated can slip: delete its `Part of:` line, remove it from the `Stages:` list, drop the tag from
  its title, and move its registry features to the release they will ship in; it stays a theme. A gated
  stage's work is already on `develop`, so it stays in the release.

- **Release kinds** (decided 2026-12-14). A release milestone says what kind of release it is on a
  `Kind:` line after `Horizon:`, and the gates select their checks by it (AGENTS.md, "Release kinds"):
  - **`Kind: spec`**: the release ends in accepted and integrated RFCs, spec text that agrees with them,
    and the formal model one layer behind (Metel-Core and MIR design). It builds no new behaviour in the
    implementation. Every rule it adds has a route to implementation: a fixture that runs, or a `pending:`
    fixture and a Pending marker naming an issue in an implementation theme or Rewrite backlog. Its
    integration session (`/milestone-integration-test --spec`) writes the worked examples that become those
    `pending:` fixtures, so a spec release leaves the acceptance corpus for the implementation behind it.
  - **`Kind: implementation`**: the release ships behaviour, gated as every release before v0.17.0 was. A
    milestone with no `Kind:` line is one.
  - **`Kind: mixed`**: stages of both kinds. A stage may carry its own `Kind: spec` (a design stage);
    otherwise it is an implementation stage. A spec release cannot hold an implementation stage.
    `tools/release_stages.py check` enforces these, and `kind` prints them.

  The version number names the spec. A minor is a spec version: spec changes from RFCs accepted and
  integrated, whether or not they run yet. A patch is implementation work against an unchanged spec, so the
  implementation catching up with a spec is a patch of that spec (`metel-docs-internal`,
  `internal/versioning.md`). Every release publishes a conformance report beside its feature-matrix table
  (`tools/feature_matrix.py <version> --conformance`): how many spec rules the implementation runs, which
  are pending and the issue for each, and which are limited by a record.
- **The rewrite joins through the same machinery.** The new pipeline runs beside the current interpreter
  behind a flag, against the whole fixture corpus. A Rewrite backlog issue closes when its `pending:`
  fixtures run in the default pipeline. The pipeline becomes the default in an implementation release gated
  on three things: no difference from the current interpreter on the corpus that runs today, a stated
  conformance level against the latest spec, and no new `severity:soundness` bug. Until then the current
  interpreter takes soundness fixes only. An RFC reaches `4-implemented` when its fixtures run in the default
  pipeline; the RFCs already there keep that state through the switch while their fixtures still pass.
  Once the new pipeline produces releases, a release can be mixed: spec themes and implementation stages in
  one tag.
- **Milestone order.** GitHub lists milestones by due date, so every milestone carries a placeholder
  due date that encodes only the order of this file: a release, then its stages, then the next
  release, the `next` themes, the `later` themes and the `parallel` themes. The dates are not
  deadlines; when the order changes, re-date the affected milestones to match.

- **Every other milestone is a theme**, named for the capability it delivers and carrying no
  version number. The first line of its description is `Horizon: next`, `later` or
  `parallel`, then the outcome, the exit test (`Exit:`), what it must come `After:`, and
  what it was `Formerly:`. `parallel` is work off the critical path (website, documentation,
  project, and language additions with no ordering constraint): it can be taken whenever its
  listed prerequisites are met.
- **A theme is coherent.** It has one outcome in a sentence, an exit test, and every issue in
  it is a necessary step to that outcome. An issue that is not goes to its nearest theme, to
  Backlog if it is a bug, or stays without a milestone (with `needs-design` or
  `rfc-tracking`) until it has a home.
- **Promotion.** When a release is cut, pick the theme(s) that follow, choose the version
  by the versioning rule, and **rename the theme milestone to that version** (renaming keeps
  its issues and links). A theme can also be split: move its issues into the numbered
  milestone and keep the rest as a theme.
- **Re-planning is free.** Moving an issue between themes, merging or reordering themes does
  not rename anything that was ever published. Order lives in this file; the horizon in each
  description says how near it is.
- **Referring to the future.** Issues, RFC `target` fields, spec availability notes, the
  blog and release notes say *planned*, or name the theme. They never name a version that
  has not been cut. A shipped feature gets its real version (`Since v0.14.0`).

## Bugs

Bugs are not planned work, so they are not scheduled into themes.

- **What counts.** A bug is observable behaviour that contradicts the spec or a documented
  guarantee: a wrong result, a program accepted that should be rejected (or the reverse), an
  internal error (`I00xx`), a crash, or a wrong diagnostic. A known, intentional limitation
  or a not-yet-built feature is a feature, not a bug; limitations ship as limitation
  records with the issue linked. Defects in tooling (CI, doc checkers, release scripts) are
  bugs too and also carry `tooling`.
- **Where they live.** Every bug carries the `bug` label and one severity label, and sits in
  the **Backlog** milestone. Backlog is never promoted or renamed. A bug is not placed in a
  theme.
- **Severity.**
  - `severity:soundness`: accepts a program that breaks a language guarantee (type,
    ownership, memory safety). Blocks the next release wherever it is found, unless deferred (below).
  - `severity:incorrect`: wrong result, crash, internal error, or a spurious rejection.
  - `severity:diagnostic`: wrong or misleading message only; the behaviour is right.
- **Regressions.** A bug that worked in an earlier tag also carries `regression`, and is
  fixed ahead of other bugs of the same severity.
- **Entering a release.** A bug moves from Backlog into a numbered milestone only when we
  commit to fixing it in that release. With a patch and a minor both numbered, it goes to the
  patch when the fix makes the implementation follow the unchanged spec (Release type, below);
  otherwise to the minor. A soundness bug or a regression introduced since the
  last tag is committed by default. Deferring one moves it back to Backlog, never to a theme.
- **Deferring a soundness bug.** Until the new compiler pipeline replaces the current one, the
  language owner may defer a soundness bug that has no small fix. All three must exist: the decision,
  written in the issue; a limitation record that cites the issue; and a fixture that shows the bug,
  skipped with `pending: #N`. A soundness bug without all three still blocks. A regression keeps
  its own rule.
- **Release type.** A fix can ship in a patch when it makes the implementation follow the
  unchanged spec, including when it changes which programs are accepted (a spurious rejection
  removed, or a program the spec forbids now rejected). A fix that needs a spec change, or where
  the spec is silent or contradicts itself, is not a bug fix: the spec question is decided first
  (an RFC where one is required) and the change ships in a minor.
- **Findings from `/milestone-integration-test`** are filed as bugs with a severity and go to
  Backlog, except soundness bugs and regressions, which go to the release in progress.

## Architecture

The surface language evolves independently of compiler implementation. The frontend elaborates supported constructs into an explicitly typed, ownership-aware Metel-Core, and the interpreter, the Core evaluator and the compiler target progressively larger subsets of it (RFC-0241 section 7). Core is one datatype with two phases, before and after ownership elaboration, and it contains no layout, calling-convention or SSA concepts. An execution IR for the compiler is a separate representation, built when a trigger requires it: drop flags with early exits, alias facts, effects lowering, an optimizer, or a second backend. The first backend is LLVM. Compiling does not wait on a language-wide freeze: each supported Core subset has its own correctness and execution contract, and the Stability commitment is a user-facing gate, not a compiler prerequisite.

Borrow safety is rolled out in two steps; the spec states the target, B2, and each step is an implementation limit against it (RFC-0067 and RFC-0122 section 10; the earlier first stage, B0, was dropped on 2026-12-23). B1 (Basic borrow-conflict checking) restricts references to parameters and block-scoped locals, never stored, returned or captured outside an explicit list, and enforces many readers or one writer on that subset by default and makes no general memory-safety claim. B2 (Full Core borrow verification) adds origins, stored and returned references and the rest, and only then is general static memory safety claimed. What B1 accepts as stable, B2 accepts too. A compiled profile never relies on guarantees nothing has proved: no aliasing attributes, fast-math or overflow flags without a justification.

Memory and identity: borrow origins describe reference dependencies, row-polymorphic views describe structural access, and rigid generative brands distinguish authority domains. A universal allocator storage-identity kind (`@s`) and `T@a` placement are not part of the target design (decided 2026-11-20); the RFC reconciliation is tracked in Memory model settlement. A panic is a non-resumable effect handled by effect handlers and arrives with algebraic effects; Drop runs during recovery, and an unhandled panic exits immediately.

## Order

The numbered list is the priority order: each theme comes after the ones it lists in its
milestone description (`After:`). The first tag is its horizon, how near it is.

**Lanes.** The list is one priority order, but its themes are of two kinds. Most form the
*implementation lane*, a chain in which each theme is built after the ones it lists in `After:`.
The chain has three threads that share little code: ownership and safety (Move check default-on, Drop and partial moves,
Basic borrow-conflict checking (B1), then Ownership-explicit core jointly with the compiler thread);
numeric (Numeric and operator model); and compiler (Core representation, Comptime, Instance preparation, Compiled kernel
experiment). They meet at the operand-mode decision, where an operator takes non-`Copy` operands, and at Ownership-explicit
core (decided 2026-11-19 and 2026-11-20).
A theme tagged `design lane` ends in accepted RFCs, not code; a theme tagged `settlement in design
lane` ends in an implementation but its RFCs can be settled earlier. Design-lane settlement starts
as soon as its *design* prerequisites are met and runs alongside the implementation chain; it does
not wait for the implementation themes listed before it, and its implementation then joins the
chain at its numbered position. Added 2026-11-19 (RFC-0241, #2095); until then the same overlap
was written into individual milestone descriptions ("design settlement can start during ...").

**Spec releases (decided 2026-12-14).** Until the rewrite, each minor release after v0.17.0 is mainly a spec release that closes one dependency layer of the language: accepted and integrated RFCs, spec text that agrees with them, and the Rocq model (Metel-Core and MIR design, #2083) one layer behind. The implementation of those decisions is built in the new pipeline, not in the current interpreter, whose issues sit in Rewrite backlog. Only v0.18.0 is numbered for now; the later releases are planned themes that say `Planned for:` and are numbered in turn:

- **v0.18.0, Memory foundations**: a staged spec release of eleven stages (numbered 2026-12-15; Reference rules (B0) dropped 2026-12-23; Linear types added 2027-01-01; Layout and representation and Function representation review moved out 2027-01-02; Aspect objects added 2027-01-02): Lang items and metadata, Memory model settlement (origins, the reference lang items and the shared-mutation choice), Storage contract, Existential types, Drop and partial moves, Operators through aspects, Desugaring through aspects, Surface settlement, the design half of Numeric and operator model, the design half of Linear types, and Aspect objects.
- **v0.19.0, Effects and comptime**: Effects design settlement and the RFC of Effect rows and markers (RFC-0140, RFC-0245, panic recovery), the shared-mutation design chosen in v0.18.0, Generative brands and identity domains (RFC-0076 against RFC-0291, #2519; context parameters, RFC-0113), Comptime (RFC-0132, RFC-0272, RFC-0174), and Function representation review (#2642) with RFC-0318 (`Closure<F, Env>` and `Extern<F>`, #2640) after them.
- **v0.20.0, The systems boundary**: Layout and representation (#2515, with callable layouts after Function representation review), Raw storage, typed handles and custody (RFC-0143, RFC-0242, arena boxes), unsafe code and uninitialized memory (RFC-0026), Interop (C FFI, RFC-0027), statics (RFC-0145), `Rc` and `Arc` (RFC-0074) and packages (RFC-0276).
- **v0.21.0, Concurrency and scope**: Concurrency (RFC-0003, RFC-0080, atomics), the 1.0 scope of linear types if it was not decided with RFC-0089 in v0.18.0, a yes, no or later for every remaining `addition` and `undecided` draft, and the stability scope (#1358) matched against what the proofs cover.

Three lanes run beside every spec release: the formal model (from v0.18.0, an RFC that changes Core needs a formal sketch before it is accepted, RFC-0241 section 5.7); spec hygiene (the holes of #2520, and every Pending marker either pointed at Rewrite backlog or written as spec text); and RFC triage under the review-queue rules of #2521. The rewrite starts once v0.18.0 is accepted, with Core representation written against the Rocq kernel sketch.

1. **v0.17.0** [released 2026-12-15, staged release, `Kind: mixed`]: A large release of five stages (eight until 2026-12-10), each gated when it completes (`/stage-gate`, tracker #2132; the stages are listed in the release milestone). Named records, function types and move checking as an analysis are the priority. The next minor release, v0.18.0, fills lower-level gaps, and effects follow it (decided 2026-12-10). Work merges to `develop` as each stage is built; the hold behind a patch ended on 2026-11-23, when v0.16.1 was renamed v0.17.1 and moved behind this release. In dependency order (each stage lists the stages it needs; `tools/release_stages.py check` fails on an order that breaks them):
   1. **Row visibility and named records** [stage, design then implementation]: Structural bounds see a type's public row, the named `record` kind is retired (RFC-0243), and the `record` parameter kind gives way to universal row extraction `..T` (RFC-0254), with generic residual projections such as `Box<T>.{ .value }` (RFC-0253). The stage also delivers the basic row binder `<..R>` (RFC-0208, #1789 and #2167) that RFC-0254 needs and that Function types and Effect rows and markers use. Row-based impls for nominal types, including RFC-0250's named grants, are deferred (2026-11-28).
   2. **Function types** [stage]: A written function type is a regular type, `dyn Callable` with marker aspects, and `once`, `var` and `copy` are markers (RFC-0161 Phase A, RFC-0232, which also covers RFC-0155 and RFC-0163). The marker set is open so effect rows use the same mechanism, and function types satisfy `Linear` through the auto-impl mechanism. The call features are here too, in this order: overloading of free functions is removed (#2344), then default parameter values used through an explicit `..` (RFC-0248, #2181), variadic parameters (RFC-0247, #2173), and `once` and `var` inferred for closure literals (RFC-0262, #2259). Variadics use the basic row binder `<..R>` (RFC-0208, #1789 and #2167) that Row visibility and named records delivers; general row-equation inference is outside that slice. The stage also settles RFC-0228 (#2001), whose instantiated aspect identities underpin `Callable<Args, Ret>` and dispatch for owned and borrowed aspect objects (#2062).
   3. **Unconditional derivation** [stage, design then implementation]: A `derives` entry with no arguments is unconditional and `derives A(..)` asks the compiler to compute the condition from the fields; `copy` is `derives Clone, Copy`, with no conditional form, and the `copy(T)` and `copy()` forms are removed (RFC-0244, tracker #2150; amends RFC-0227, RFC-0239, RFC-0234, RFC-0207 and RFC-0224). Derivation registration and arguments (RFC-0238, RFC-0246) moved to Metaprogramming and derive on 2026-11-24, because a deriver is comptime code. Before Linear types because the `linear` class keyword shares its grammar rule, and coordinated with Row visibility and named records, whose option O4 uses `derives` as its vehicle.
   4. **Move check default-on** [stage]: The ownership groundwork for Drop. The move check runs by default on every program, std included (#267, #2345), as an analysis: its known gaps are documented, and values still deep-copy at run time until Runtime value semantics (#277), planned for v0.18.0 (decided 2026-12-10). It waits neither for the string-literal decision (#2113) nor for the operand modes (decided 2026-12-04).
   5. **Pipelines** [stage]: `x |> f(a)` lowers to an ordinary call (RFC-0204, implemented in #2265), and `f >-> g` is one closure that calls `f` and then `g` (RFC-0258, #2269 and #2346). After Function types, for the inferred `once` and `var`. Hole sections (RFC-0205) moved to Records and surface syntax; the `then` method, `try_then` and operator functions are outside this stage.

   If the release must shrink, stages slip in this order: Pipelines, then the implementation half of Row visibility and named records (the design stays). A stage that has passed its gate cannot slip.
2. **v0.17.1** [next]: Defect fixes that make the implementation follow the unchanged spec: a method of a blanket implementation can be called through a bound (#2185), module-qualified paths are order-independent (#1769), and literals in generic bodies are typed and range-checked (#1774). A patch: the spec does not change. It was planned as v0.16.1, the patch after v0.16.0 (decided 2026-11-06), and renamed v0.17.1 on 2026-11-23 so that v0.17.0 could start; it ships after v0.17.0, and a fix that lands on `develop` before the v0.17.0 tag ships in v0.17.0.
3. **v0.18.0** [now, staged release, `Kind: spec`; numbered 2026-12-15]: **Memory foundations**, the first spec release (decided 2026-12-14; it was "Lower-level gaps", 2026-12-10). Its exit is every stage gated, accepted and integrated RFCs, spec text that agrees with them, every new rule stating the design with a Pending marker and a `blocked` exemption naming its implementation issue, and a `pending:` fixture where one can already be written (decided 2026-12-22, `rfcs/PROCESS.md`), and the whole-release spec integration session (`/milestone-integration-test --spec`). Nothing in it is built in the current interpreter: the implementation follows in the new pipeline (Rewrite backlog, Core representation onward). Formal model: a Core-changing RFC may be accepted in v0.18.0 with its formal-model status sketched or deferred to the kernel sketch (#2083), which catches up alongside the release; the rule that a Core-changing RFC needs a formal sketch before acceptance applies in full from v0.19.0 (language owner, 2026-12-15). Ten design stages (Reference rules (B0) was dropped on 2026-12-23), in dependency order (each stage's `Needs:` line; `tools/release_stages.py check v0.18.0`):
   1. **Lang items and metadata**: RFC-0249 accepted (#2451); the attribute form and the compiler's attributes of RFC-0095 (#934), whose library attributes are reserved syntax until comptime in v0.19.0; native bindings as `@native` (#2559); cyclic imports (RFC-0294) and module-level declarations (RFC-0297, initializers limited to constant expressions until RFC-0132), which std's import cycle `core → lang → attr → core` needs (added 2026-12-17); the primitive and core types declared in std as lang items (#2463); the name-based fallbacks removed from the design (#2462); `Copy`, `Clone` and the user-name fallbacks.
   2. **Memory model settlement** [needs 1]: what B1 and B2 each allow is written down, and origins and stored references are designed: RFC-0067 and RFC-0122 rewritten, accepted and integrated (#2557); `&T` and `&var T` stay one primitive reference, named by lang items (#2117, option A); RFC-0242's dereference, guards and anchors integrated (#2556); the refused `@s` removed from the RFCs (#2116); and anchor-generic callable types, RFC-0303 (#2582), the stage's last open item. The shared-mutation model is chosen (RFC-0290 with RFC-0300, decided 2026-12-20, #2518), which fixes what `&T` promises; it is accepted with effects in Effects design settlement.
   3. **Storage contract** [needs 1, 2]: the slice model (RFC-0124 question 2: a `Copy` view `T[]` or an unsized `[T]` behind a pointer), Sized and Unsized (RFC-0172, #2452), strings (RFC-0277, #2113), comptime-known array sizes (#726), and, after RFC-0172, the owning pointer `Box<T>` with `Box<[T]>` and `Box<str>` (RFC-0289, #2516), with the seven drafts that still use the refused `@a T` rewritten against it (#2517).
   4. **Existential types** [needs 3]: RFC-0274 (`Dyn<T>`, #2453) and RFC-0286 (added aspects on aspect objects, `+ Copy`, #2441) accepted and integrated, with owned `Dyn<A>` as `Box<Dyn<A>>`; the implementation, with #2443, is #2554 in Rewrite backlog (gap analysis, 2026-12-29).
   5. **Drop and partial moves** [needs 2, 4]: RFC-0147, RFC-0261 and RFC-0283 (unwinding) accepted; when a called `once` object destroys its value (#2461); consuming patterns (#1843).
   6. **Operators through aspects** [needs 1]: operators, equality, ordering and hashing as std aspects (RFC-0011, RFC-0168, RFC-0062, RFC-0176; #2460), and the row impls of `Eq`, `Ord` and `Hash` (#2031, #2044).
   7. **Desugaring through aspects** [needs 1]: `?` through a `Try` aspect (#1637) and `for` through `Iterable`, borrowing and consuming (#2455).
   8. **Surface settlement**: `let` and `var` hoisting (RFC-0131), module paths (RFC-0099) and RFC-0250 section 0, the surface forms that must stop changing before the stability commitment.
   9. **Numeric and operator model**, design half [needs 6]: float semantics (IEEE 754, #2110) and checked arithmetic (RFC-0142) settled as spec; the scalar natives stay with the implementation.
   10. **Linear types**, design half [needs 4, 5]: RFC-0089 (#953), RFC-0194 (#1670) and RFC-0260 (#2241) accepted and integrated, with the panic rule written down for Effects design settlement to reconcile (#2122); the implementation (#1831, #1828) is in Rewrite backlog. Brought in on 2027-01-01 from the unscheduled theme (planned for v0.21.0 as an in-or-out-of-1.0 decision since 2026-12-14), because the reasons it left v0.17.0 were the implementation's.
   11. **Aspect objects** [needs 4]: objects of several aspects and upcasting (#2634, starting from RFC-0286), implicit opening of an existential at a generic call (#2636), and `Self` beyond the receiver (#2633, after #2636), each an RFC accepted and integrated. Added on 2027-01-02 from Concurrency and Aspects and generics; no stage needs it.

   Slip order if the release must shrink: 11 (added 2027-01-02), then 9, 8, 7 and 6 (the stages added on 2026-12-15). A stage not yet gated can slip; a gated one cannot.
4. **Effects design settlement** [next, design lane]: Planned for v0.19.0, Effects and comptime (moved 2026-12-10; named 2026-12-14), after Linear types. Effect rows, markers, capability objects and handler control behaviour are settled as RFCs that share one calculus. Also decides panic recovery (RFC-0014, RFC-0164): a panic is a non-resumable effect with handlers, arriving with effects; Drop runs during recovery; `Panic` is ambient in the first slice as the working position (2026-11-22, #2121; RFC-0245 leaves open whether it is ambient or tracked in rows) and a no-panic guarantee is available where asked (working name `NoPanic`; whether it is spelled as a marker or as the negative entry `!.Panic` is decided in #1672). The surface is the keywords `effect` and `effects`, not RFC-0140's `^`. Reconciles the panic clauses of Drop and partial moves and of Linear types (neither waits on it). The dependency audit of RFC-0140 is done (#2139); the first task is the row-calculus RFC (#1672), at full scope.
5. **Effect rows and markers** [next]: Planned for v0.19.0 for its RFC, with the implementation in the new pipeline (moved 2026-12-10; 2026-12-14), after Effects design settlement. The first slice of Effect markers and capabilities: rows and markers are checked through functions, closures, generics and dispatch, and std `native` declarations carry checked effect metadata (markers only, on the working position that `Panic` is ambient). It also defines and checks the no-panic guarantee (working name `NoPanic`, #2163) and uses the row binder `<..R>` supplied by Row visibility and named records (RFC-0208, #1789 and #2167). An effect-row parameter stands for a row, while `record E` would let it be used as a type. Known limit, accepted 2026-11-22: it ships without useful integer arithmetic, because plain integer arithmetic is unavailable in such a body until checked arithmetic (RFC-0142, #841) exists. It waits on the row-calculus RFC (#1672) and Function types, not on capability objects, restricted interpolation or the rest of RFC-0140's reconciliation. Handlers and resumption are in Algebraic effects.
6. **Surface settlement** [next, design lane]: The surface forms that must stop changing before the stability commitment are decided: `let` and `var` hoisting (RFC-0131) and module layout (RFC-0099 and the `mod.mtl` question). Overloading of free functions is not one of them any more: it is removed in v0.17.0 (#2112, #2344). The named record kind (RFC-0243; RFC-0209 is superseded) and function types (RFC-0232) are settled in v0.17.0 stages. Implementation of each decision goes to the parallel surface themes.
7. **Storage contract** [next, design lane]: The roles of `T[N]`, `T[]` and `List<T>` (inline fixed storage, borrowed contiguous view, owning runtime-sized buffer) are settled before the stability commitment. The same settlement covers text: `String`, a borrowed `&str` view and the type of a string literal (#2113), which should be decided early, because the default move check makes it visible in every program.
8. **Memory model settlement** [next, design lane]: The memory and identity model is settled as RFCs: origins, rigid brands, privileged std reference types, typed handles and custody, without a universal storage-identity kind (`@s` dropped, decided 2026-11-20). Tracker #2116.
9. **Metel-Core and MIR design** [next, design lane]: The design of Metel-Core and of the low-level IR (MIR) is settled as integrated RFCs and an ADR, with no code in the compiler (RFC-0241 split into direction, Core IR and MIR contract; its open questions 25 to 34 resolved or deferred). It starts now with a small kernel sketch and runs alongside releases. The sketch is its first exit: the firm part of the rules works in a small checker for all five foundations (evidence, ownership, places, names, layout). The checker is a crate of its own that nothing shipped depends on. Tracker #2095.
10. **Syntax catch-up** [next]: The parser and the AST catch up with the specified syntax (milestone #108, #2648): every production a chapter states and the parser lacks (the Pending lines of `grammar.md`: existential types and `pack`, the attribute form, `pub let` and constant lengths, `@native`, block expressions and `:=` bodies, result-less function types, `~Sized`) is parsed into a real AST node, and a form whose semantics is not built yet is rejected with I0002 naming its Rewrite backlog issue. Planned for the implementation lane after v0.18.0 is accepted, before Core representation, which is lowered from the typed AST; the rewrite keeps the frontend, so the work is not replaced.
11. **Core representation** [next]: Metel-Core exists as the compiler's typed representation (L2 of RFC-0241 section 7): lowered from the typed AST, checked by a well-formedness lint, and run by a reference evaluator that agrees with the tree-walking interpreter on the whole fixture corpus and follows ownership by construction. The same evaluator is the execution model Comptime needs. Core has two phases (before and after ownership elaboration) and no layout or ABI concepts; the shape of generics in Core is left open (RFC-0241 open question 25) and the first lowering emits monomorphic instances only. Thread C of the implementation lane, not waiting on move-check default-on. It is the implementation of the design that Metel-Core and MIR design settles, and starts when that is integrated. The design tracker is #2095.
12. **Numeric and operator model** [next]: Scalar types, the equality and ordering aspects and the operators are std aspects with native scalar bodies, so f32 and f64 follow IEEE 754, with checked arithmetic. Operators, equality, ordering, hashing, the scalar impls and the operand modes moved to Operators through aspects, and `x?` to Desugaring through aspects, in v0.18.0 (2026-12-10). Planned for the minor release after v0.18.0 (moved 2026-12-10; first decided 2026-11-22).
13. **Comptime** [next]: Comptime execution, comptime-known generic parameters and `comptime for` over a record's fields are settled and built, so fixed-size arrays and record `Clone` no longer need typechecker or native special cases.
14. **Structural kinds after comptime** [later]: Arrays, the native record `Clone` hook and the remaining structural kinds become std impls, so the compiler rules that v0.16.0 keeps for them are deleted.
15. **Basic borrow-conflict checking (B1)** [next, settlement in design lane]: The first borrow checker. References are second-class: parameters and block-scoped locals (#1361), never stored, returned or captured outside an explicit list, with no flag that permits stored references (#1360, #274); this escape restriction is a `LIMIT-*` record against the spec, lifted by B2. Shared and exclusive borrows are checked on by default (many readers or one writer, field-sensitive, including closure-capture loans) on that subset. It makes no general memory-safety claim; its guarantee inventory is written down (#2118), and the closure in-call guard R0015 is removed with it if capture loans are modeled (#1712).
16. **Ownership-explicit core** [next]: Moves, copies, clones and drops are explicit operations in Core (L4 of RFC-0241), with dynamic drop flags, and the move check runs over that layer instead of the surface-shaped typed AST.
17. **Instance preparation** [next]: Frozen, monomorphized instances and an InstanceKey cache, with no run-time generic reconstruction. Pulled ahead of Borrow checking on 2026-11-19: instances are the Core-to-Core pass L3 of RFC-0241 section 7.1, so the theme follows Core representation.
18. **Compiled kernel experiment** [next]: A deliberately small monomorphic kernel compiles and runs end to end, as an independently scoped experiment that does not wait on the stability commitment. The first backend is LLVM, emitted from monomorphic Core with no second IR and no aliasing, fast-math or overflow assumptions without a justification; references are absent; panics abort, a deliberate deviation for the experiment from the unwinding decided on 2026-12-08 (#1835) that a production backend must not inherit without revisiting it. The integration choice stays open (#2120).
19. **Abstract ownership solver** [later]: The hybrid end state of the Copy and Clone design: nominal types get stored ownership interfaces (explicit conditions first, then computed once per declaration by the obligation solver), generic bodies consult only stored interfaces, witnesses are carried to elaboration, and the v0.16.0 limitation (an undecided abstract ownership is a diagnostic in generic bodies) is lifted for what is proven. Epic #1821.
20. **Spec and audit hygiene** [next]: The spec claims only what the implementation does, before the stability commitment.
21. **Usability** [next]: A newcomer can install Metel and finish the first tutorial without hand-rolled workarounds. (Added to this list 2026-11-19; the milestone already existed.)
22. **Effect markers and capabilities** [later]: Effect rows are checked through functions, closures, generics and dispatch, native declarations in std carry checked effect metadata, and capability APIs pass authority explicitly. Its first slice (rows and markers checked, native effect metadata) is the theme Effect rows and markers; this theme keeps capability APIs, filesystem delegation and implicit formatting.
23. **Algebraic effects** [later]: Handlers run with specified resumption, abandonment, borrowing and cleanup.
24. **Stability commitment** [later]: The language surface and std API are declared stable for users (user-declared native, slice validity and the std redesign excluded); a package design and a conformance corpus exist. A user-facing gate, not a prerequisite for compiler, Interop or Godot work.
25. **Interop** [later]: User libraries declare native functions through a backend-neutral contract (which types cross, ownership at the call, errors, opaque handles, key checking), extending the effect metadata std natives already carry. Panics never cross a native boundary.
26. **Linear records** [later, design lane]: Per-field multiplicity and automatic downgrade are settled against the borrow and drop rules.
27. **Origins and stored references** [later, settlement in design lane]: Reference origins across storage, function boundaries and slices are expressible and checked, so stored and returned references, including `T[]` and `&str`, are allowed. The first step is an opt-in `--origin-check` mode (#2124), on the interpreter and Core evaluator only.
28. **Generative brands and identity domains** [later, design lane]: Rigid generative brands identify authority domains without being a lifetime, a permission or a storage-validity proof; there is no universal storage-identity kind.
29. **Full Core borrow verification (B2)** [later, settlement in design lane]: A borrow checker over Metel-Core verifies origins, stored and returned references, reborrowing, partial moves, closures and unwind and abandonment edges, and only then is general static memory safety claimed. What B1 accepts as stable, B2 accepts too.
30. **Compiled profile v0** [later]: A first program compiles end to end, including the compiled Godot bridge. Stays behind Interop, for the bridge; the earlier compiled target is Compiled kernel experiment.
31. **Godot integration** [later]: Godot embeds Metel through the Interop contract.
32. **Raw storage, typed handles and custody** [later]: Raw storage allocation is separated from typed initialized allocation; allocators and handles are library types whose validity is carried by ownership, origin dependency or custody protocols.
33. **Views and row-polymorphic borrowing** [later]: Generic structural views compose and preserve the access footprint, the returned origins and the nominal identity; disjoint simultaneous borrows are expressible through disjointness bounds and opaque views.
34. **Metel-backed List** [later]: A runtime-sized buffer.
35. **Tracing GC (experimental)** [later]: Local tracing GC.
36. **Compiler expansion** [later]: Broad end-to-end code generation.
37. **Compiler MVP** [later]: Standalone multi-module compilation.
38. **Standard library redesign** [later]: A usable, separately versioned std API.
39. **Concurrency** [later, design lane]: The concurrency model (RFC-0003) is settled.
40. **Standard library additions** [parallel]: Small std additions that do not wait on the redesign.
41. **Aspects and generics** [parallel]: Aspect system gaps: alias syntax, method constraints, where clauses, overlap, dyn Callable.
42. **Metaprogramming and derive** [parallel]: Type-as-value reflection, derive, attributes and auto-impl aspects designed and built on the comptime core. Derivation registration through a `Derivable` aspect (RFC-0238, #2158), its arguments (RFC-0246, #2172) and aspects as comptime values (RFC-0237, #2183) moved here from the v0.17.0 stage Unconditional derivation on 2026-11-24; RFC-0248's derivation section lands with them.
43. **Records and surface syntax** [parallel]: Surface-syntax additions: conversions, unions, closure ergonomics, hoisting.
44. **Patterns and receivers** [parallel]: Destructuring assignment, field renaming, mutable-by-value receivers.
45. **Playground and interactive docs** [parallel]: Run Metel in the browser.
46. **Website content and experience** [parallel]: The website and tutorials are current.
47. **Docs and RFC tooling** [parallel]: The RFC and docs tooling is reliable.
48. **Engineering hygiene** [parallel]: Small repo-hygiene and lint debt.

Dependencies behind this order:

- v0.17.0 is a staged release (`ROADMAP.md`, "How milestones work"). The order of its stages is a dependency order, derived from each stage's `Needs:` line (2026-11-22, #2160): it puts the stages with no prerequisites first (Row visibility and named records, Function types after it, Unconditional derivation, Move check default-on), then Drop and partial moves, then Linear types and Narrowed drop receivers, with Pipelines any time after Function types. It is not a strict sequence: stages run in parallel by thread, a stage can start before the stages it needs finish, and each stage is gated when it completes. Row visibility and named records is first because it has no prerequisites and gates two other stages. The real dependencies: Drop and partial moves waits on Move check default-on, because values are cloned on every read until then; Linear types waits on Drop and partial moves, on Function types, and on Unconditional derivation (the `linear` class keyword and `copy?` change the same grammar rule, so it goes first); Unconditional derivation coordinates with Row visibility and named records, because RFC-0243's option O4 uses `derives` as its vehicle and the `derives` argument model should be settled once; Narrowed drop receivers waits on Drop and partial moves and on Row visibility and named records (RFC-0109's open opacity question is RFC-0243's V2), and until it lands a partial move out of a type with a `Drop` impl stays rejected; the panic clauses do not gate anything (Drop on a recovered panic is RFC-0014's, specified in Effects design settlement and taking effect with Algebraic effects, and Linear types states its own rule, which Effects design settlement reconciles). Numeric and operator model, effects (rows, markers and handlers), hole sections, `.then`/`try_then`, operator functions and `let` and `var` hoisting are not in it.
- Move check default-on waits on the Copy decisions of #741, settled in v0.16.0, which stay on the critical path. Copy migration also waits on them and is a stage of v0.16.0, so it ships in the same release.
- Comptime design settlement runs alongside the Copy decisions, Drop and Move check, and its implementation follows Move check default-on: RFC-0132 (execution model and comptime-known generic parameters) first, then RFC-0174 (`comptime for`). Structural kinds after comptime consumes it: `[T; N]: Copy` cannot leave the typechecker without RFC-0132 §3 (the array half of #263, now #1811), and the native record `Clone` hook (#1390) waits on RFC-0174. v0.16.0 keeps arrays and that hook as named compiler rules, which that theme deletes. The rest of metaprogramming (type-as-value, `typeinfo` and `emit`, derive, attributes, auto-impl) stays parallel.
- Linear types follows the Copy decisions of v0.16.0. It left v0.17.0 on 2026-12-10 and was unscheduled; its design half is a v0.18.0 stage from 2027-01-01, and its implementation is in Rewrite backlog. It is design settlement and implementation (RFC-0089, then RFC-0194 on linear closures and captures, which needs RFC-0089 and function types satisfying `Linear` via the auto-impl mechanism, #739); the implementation follows Drop and partial moves and Function types, which is why both are stages of the same release. Linear records (RFC-0091) also waits on Basic borrow-conflict checking (B1) (its open question is the type of a borrow taken before a downgrade) and on Narrowed drop receivers.
- Core representation (RFC-0241 section 7) is thread C of the implementation lane. Its design is a theme of its own with no compiler code (Metel-Core and MIR design, #2095). That theme starts now and runs alongside releases. It is finalized after Linear types, Row visibility and named records (RFC-0243 fixes the nominal-with-row kind in Core), Effects design settlement (handler abandonment decides MIR's cleanup edges) and Function types (closure lowering). The implementation starts when the design is integrated; the Core datatype, lint, lowering and evaluator do not wait on move-check default-on (#277, which stops the interpreter deep-cloning, is Runtime value semantics, planned for v0.18.0). Its first lowering emits monomorphic instances taken from today's per-instance reconstruction, so it does not wait on the shape of generics in Core (RFC-0241 open question 25).
- Comptime runs on the Core evaluator, so it follows Core representation; its design settlement still runs alongside. Ownership-explicit core (the move check over a Core with explicit moves, copies and drops) follows Core representation, Drop and partial moves and Move check default-on, and spikes drop elaboration with early exits on structured Core.
- Instance preparation is the Core-to-Core pass L3 and follows Core representation. Compiled kernel experiment is the thin backend over it: monomorphic Core to LLVM IR directly, no second IR, references absent, panics abort, no aliasing, fast-math or overflow assumptions without a justification. Both were pulled ahead of the borrow-checking themes on 2026-11-19, because a compiled path does not need the borrow checker (an accepted program means the same under the reference semantics). Neither waits on the stability commitment.
- Borrow checking is rolled out in two steps against a spec that states B2. Basic borrow-conflict checking (B1) comes first, with the escape restriction (the rejection inventory of #1360 and #274, and the lexical locals of #1361) and the conflict check together; it follows Move check default-on, is the first borrow checker on by default and makes no general memory-safety claim. Full Core borrow verification (B2) follows Origins and stored references and Ownership-explicit core, and is the only theme that claims general static safety. The stable subset B1 accepts must be accepted by B2 (monotone). No compiled profile relies on guarantees B1 has not proved.
- Effects design settlement and Effect rows and markers are planned for the minor release after v0.18.0 (moved 2026-12-10). Effects design settlement draws on Linear types (exactly-once consumption, one-shot resumption) and the Copy decisions (callable multiplicity). Its exit is a set of accepted RFCs, and no effects implementation starts before them. Effect rows and markers, the first implementation slice, follows it and Function types (the marker mechanism carries effect rows); RFC-0140's dependency audit (#2139, 2026-11-22) found that the slice needs only Function types and the row-calculus RFC #1672 (which, at full scope, needs RFC-0140's open questions 4, the Koka `fun`/`ctl` split, and 6, handler nesting against RFC-0113's uniqueness rule). RFC-0113 context parameters, the allocator RFCs, borrow checking, linear types, concurrency, B1 and Core representation gate handlers or the rest of the theme, not the slice. Handlers and resumption (Algebraic effects) are not in that slice: RFC-0140's sections 2, 3, 6, 7 and 8 rest on allocator tags that Memory model settlement (#2116) amends, so they cannot be specified yet.
- Panic recovery is decided with effects (decided 2026-11-20): a panic is a non-resumable effect, no special-case `catch` is added before effects exist, Drop runs during recovery, an unhandled panic exits immediately, and panics never cross a native boundary. Effects design settlement owns RFC-0014 and RFC-0164. `Panic` is ambient in the first slice as the working position (2026-11-22, #2121): effect rows list declared markers only and handlers can still catch a panic. RFC-0245 leaves open whether it stays ambient or is tracked as `.Panic` in rows, and the slice is built on the ambient position. A no-panic guarantee (working name `NoPanic`, built on the RFC-0232 marker mechanism; spelled as a marker or as the negative entry `!.Panic`, to be decided in #1672) is available where asked, for RFC-0202 and restricted interpolation, and the ambient default is revisited before the Stability commitment, because tracking `Panic` later breaks explicit rows that omitted it. The spec says integer overflow panics unconditionally, so a `NoPanic` body cannot use plain integer arithmetic until checked arithmetic (RFC-0142, #841) exists. The compiled kernel stays `panic=abort`.
- Effect markers and capabilities covers the `native` declarations std already has: each carries checked effect metadata, so a native cannot silently erase an effect. Interop extends that to user-declared natives as an additive surface.
- The Stability commitment (#1358) is a user-facing stability gate, not a compiler prerequisite. It waits for Algebraic effects, so the model is validated by a working implementation before it is promised, and for Surface settlement, Storage contract, Basic borrow-conflict checking (B1), Narrowed drop receivers and Spec and audit hygiene. It covers std's own `native` bindings; user-declared `native`, slice validity and the std redesign are outside it. Interop (#1344, #1355) waits on Effect markers and capabilities and the scalar natives contract (#2111), not on the freeze; Compiled profile v0 waits on the kernel, Instance preparation and Interop; the Godot prototype follows Interop and Compiled profile v0.
- Storage contract (#1292, with the `T[]` nominal question #1123) is settled before the stability commitment: it fixes the roles of `T[N]`, `T[]` and `List<T>` and promises no allocation or interpreter fallback in compiled programs. It coordinates RFC-0053, RFC-0124, RFC-0126 and RFC-0133, and its sized-array half uses Comptime (RFC-0132 §3). The slice half of RFC-0124 (#932) waits on the lifetime-anchor design and moves to Origins and stored references, so slice validity rules are not frozen; `List<T>` itself (#276) stays behind Allocator foundation.
- Memory model settlement is a design-lane theme (#2116): it drops `@s`, supersedes or amends RFC-0063 (accepted), rewrites RFC-0143 and RFC-0242, narrows RFC-0076 and re-scopes RFC-0159, and decides whether references are privileged std types (#2117). Raw storage, typed handles and custody needs Full Core borrow verification (B2), Origins and stored references and Memory model settlement; Generative brands and identity domains needs Memory model settlement and Basic borrow-conflict checking (B1) and is independent of the allocator theme.
- Surface settlement is a design-lane theme: its exit is accepted RFCs, and it must finish before the stability commitment, which promises the surface it decides. RFC-0243 left it for the v0.17.0 stage Row visibility and named records, which also implements the decision (RFC-0209, which it built on, is superseded by RFC-0243 and RFC-0250), and RFC-0232 for Function types; opaque views (RFC-0243) wait on Reference rules (B0) and Basic borrow-conflict checking (B1).
- Numeric and operator model is thread B of the implementation lane. Its internal order is float semantics (#2110), then the Eq, PartialEq, Ord, PartialOrd split (RFC-0168), then scalar natives (#2111), then checked arithmetic (operators as aspects, RFC-0011, moved to Operators through aspects and `?` with RFC-0190 to Desugaring through aspects, both v0.18.0, on 2026-12-10). The removal of free-function overloading (#2344, in v0.17.0) comes before the operator desugaring. Operator desugaring is the frontend half of Core's L1 to L2 rule (RFC-0241 section 7.4), so Core inherits it.
- Storage contract now includes `String` and `&str` (#2113). The string-literal decision should come early: a string literal is an affine `String` today, so once the move check is the default, using one twice by value needs a `clone`. Move check default-on does not wait for it (2026-12-04).
- Parallel themes are off the critical path and can be taken whenever their prerequisites are met.

## Unscheduled design work

Draft RFCs with no tracking issue. They are listed here so they are not lost; each gets a tracker in its theme when the RFC is committed to a release (RFC process). The home is a proposal, not a commitment, and a draft that is stale is refused in the draft-RFC cleanup (#1671).

- **Aspects and generics**
  - RFC-0104: Multi-Aspect Extend Blocks with Shared Bodies
  - RFC-0105: Struct-Embedded Aspect Lists
  - RFC-0114: Constructor Aspect and Canonical Construction
- **Records and surface syntax** (RFC-0183, RFC-0189, RFC-0191, RFC-0221 and RFC-0223 moved to the v0.16.0 stage "Call and record syntax" on 2026-11-07; RFC-0100 moved with them and left the stage exit on 2026-11-11, when it was reopened as a release-level review, #807; the rest stay in this theme)
  - RFC-0151: Tuples as Numeric-Label Rows (moved to the v0.16.0 stage "Copy migration" on 2026-11-12, under review: #1956)
  - RFC-0170: Literal Types and Discriminated Structural Unions
  - RFC-0175: Label Polymorphism
  - RFC-0188: Label syntax
  - RFC-0033: Field-Level Mutability
  - RFC-0015: Unwrap Syntax
  - RFC-0004: main() return type — should main return Result instead of ()?
  - RFC-0005: Warn on unreachable match arms
  - RFC-0101: Grammar-Enforced Naming Case Conventions
- **Interop**
  - RFC-0027: C FFI
  - RFC-0026: Unsafe Blocks
- **Raw storage, typed handles and custody, Origins and stored references**
  - RFC-0074: Shared Pointers — Rc and Arc
  - RFC-0075: Region Inference — Local AutoRegion
  - RFC-0145: Static Storage Duration
- **Storage contract**
  - RFC-0172: Sized and Unsized Kinds, and a Generalized Unsizing Coercion
- **No theme yet**
  - RFC-0017: Language Edition System

## Retired numbering

The numbers below were used before 2026-10-19. They appear in older issues, RFCs and
release notes; read them through this table. On 2026-10-20 the mixed theme milestones were
regrouped (below); a number in an issue body names the old grouping, so the issue's current
milestone is authoritative. The retired `v0.17.0` (Compiler-ready pipeline) is not the live
`v0.17.0`, the staged release numbered on 2026-11-22; an older reference to it names the retired grouping.

| Old | Theme |
|---|---|
| v0.14.2 | Website, docs and project |
| v0.14.3 | Copy/Clone settlement |
| v0.15.0 | Ownership core |
| v0.16.0 | Ownership on by default |
| v0.17.0 | Compiler-ready pipeline |
| v0.18.0 | Compiled profile v0 |
| v0.18.1 | Ownership extensions and views |
| v0.19.0 | Borrow checking |
| v0.19.1 | Lifetimes and abstract regions |
| v0.20.0 | Storage identity |
| v0.21.0 | Allocator foundation |
| v0.21.1 | Language expansion |
| v0.22.0 | Metel-backed List |
| v0.23.0 | Tracing GC (experimental) |
| v0.24.0 | Compiler expansion |
| v0.25.0 | Compiler MVP |

### Old themes after the regrouping

| Old theme | Now |
|---|---|
| Ownership core | Drop and partial moves, Copy migration, Storage contract, Runtime value semantics, Aspects and generics, Standard library additions |
| Ownership on by default | Move check default-on, Reference rules (B0, dropped 2026-12-23), Borrow checking, Native contract, Narrowed drop receivers, Spec and audit hygiene, Patterns and receivers |
| Ownership extensions and views | Views and projections, Narrowed drop receivers |
| Borrow checking, Lifetimes and abstract regions | Borrow checking, Lifetimes and regions |
| Compiler-ready pipeline | Compiler-ready pipeline, Godot integration |
| Language expansion | Aspects and generics, Comptime, Metaprogramming and derive, Records and surface syntax, Concurrency, Linear types, Linear records, Effects design settlement |
| Website, docs and project | Playground and interactive docs, Website content and experience, Docs and RFC tooling, Engineering hygiene, Standard library additions |

### Regrouping of 2026-10-29

Effects became a main track before the core-surface freeze; linear types moved up behind Copy/Clone settlement. Three themes were split.

| Before | Now |
|---|---|
| Concurrency, effects and linear types | Concurrency, Linear types, Linear records, Effects design settlement |
| Native contract | Interop |
| Compiler-ready pipeline | Instance preparation, Core surface freeze |
| Metaprogramming and derive | Comptime, Metaprogramming and derive |

Storage contract moved before the core-surface freeze; its slice half (#932) moves to Lifetimes and regions. New: Effect markers and capabilities, Algebraic effects. Comptime is a main track (RFC-0132 and RFC-0174 first; #1390 is its first consumer). Runtime value semantics moved up to follow Linear types. Copy/Clone settlement stays on the critical path; Copy migration became a parallel theme.

### Regrouping of 2026-11-20

The architecture review (Metel-Core as a layered representation, staged borrow checking, no universal storage identity, a compiler thread with LLVM first) renamed and rescoped these themes. Core surface freeze is no longer a prerequisite for compiler, Interop or Godot work.

| Before | Now |
|---|---|
| Borrow checking | Basic borrow-conflict checking (B1), and a new Full Core borrow verification (B2) |
| Core surface freeze | Stability commitment (a user-facing gate) |
| Lifetimes and regions | Origins and stored references |
| Storage identity | Generative brands and identity domains |
| Allocator foundation | Raw storage, typed handles and custody |
| Views and projections | Views and row-polymorphic borrowing |
| New | Memory model settlement (design lane) |

Runtime value semantics (#277) now closes Move check default-on, after being merged into Core representation on 2026-11-19. RFC-0014 and RFC-0164 left the unscheduled list for Effects design settlement.

### Planning of v0.17.0, 2026-11-22

v0.17.0 was numbered as a staged release of eight stages (#2132), after the staged-release process changed to gate each stage when it completes and to link a stage and its release in both directions (#2130). Three themes became stages under their own names (Drop and partial moves, Linear types, Effects design settlement); five stages are new (Function types, Row visibility and named records, Effect rows and markers, Pipelines, Metel-Core and MIR design). Linear types gained its implementation, which pulled Drop and partial moves and Function types into the release. Numeric and operator model moved to the release after. Core's implementation waits for its design: Core representation no longer starts now, and the v0.17.0 stage settles Metel-Core and the low-level IR as RFCs with no code. Issues moved into stages: #2060, #904, #936, #923, #893 and #894 (Function types); #1790 and #2099 (Row visibility and named records); #1754 (Pipelines); #2095 (Metel-Core and MIR design). The same day RFC-0244 (unconditional derivation and the conditional marker, a draft on docs `main`) was added as a ninth stage, Unconditional derivation (#2150), placed before Linear types. A review of the stage dependencies then found two gaps (#2155): the Drop stage listed #949 (row-bounded Drop dispatch against a narrowed residual), which needs a narrowed `drop` receiver that does not exist (RFC-0109 and RFC-0147 are under review), so Narrowed drop receivers became a tenth stage after Row visibility and named records and #949 moved into it; and the Drop stage claimed to specify Drop on a recovered panic, which is RFC-0014's and takes effect only with Algebraic effects, so the stage now only shapes its cleanup paths for recovery. The stages were then ordered by dependency, with a checked `Needs:` line per stage (#2160), and the effects dependency audit (#2139) settled four points: `Panic` is ambient as the working position for the v0.17.0 slice, with a no-panic guarantee, working name `NoPanic`, whose spelling (a marker or the negative entry `!.Panic`) is left to #1672 (#2121, #2163), and RFC-0245 leaves open whether `Panic` is ambient or tracked in rows; the effects surface is the keywords `effect` and `effects`, not `^`; the row-calculus RFC (#1672) is at full scope, so RFC-0140's open questions 4 and 6 are decided with it; and the slice waits on #1672 and Function types, not on the whole Effects design stage. A review of RFC-0245's example then found that an effect row is not a value, so its row parameter needs RFC-0208's row binder `<..R>` and not `record E`; #1789 moved into Effect rows and markers, with an implementation issue (#2167), and Views and row-polymorphic borrowing no longer lists RFC-0155, RFC-0163 or RFC-0208 in its exit.

### Rename of 2026-11-23

v0.16.1, the patch with the defect fixes, was renamed v0.17.1 (#2169). It had been held ahead of v0.17.0, whose language-visible work could not merge to `develop` until the patch was tagged. With the rename v0.17.0 is the lowest numbered milestone and the release in progress (horizon now), its ten stages merge as they are built, and v0.17.1 follows it as the patch (horizon next). The milestone kept its 13 open issues and 1 closed. A fix that lands on `develop` before the v0.17.0 tag ships in v0.17.0. The rule under "How milestones work" now covers a patch after a minor as well as a minor after a patch.

### RFC-0258 scheduled into v0.17.0, 2026-12-02

The release now includes design settlement for reusable function composition, tracked by #2269 at the release level. RFC-0258 moved from draft to under review. The Pipelines stage remains focused on implementing RFC-0204 and RFC-0205; implementing `.then` waits on Function types and generic closures, while `try_then` also depends on the Try design. Composition implementation and symbolic operators remain outside the stage and may be deferred beyond v0.17.0.

### Metel-Core and MIR design leaves v0.17.0, 2026-12-04

Metel-Core and MIR design is no longer a stage of v0.17.0, which now has nine stages. It is a design-lane theme with its five issues (#2095, #2145 to #2148) and the same exit test, placed before Core representation. As a stage it had to finish last and held the release; as a theme it starts now with a small kernel sketch that tests the wanted features together, and no release waits for it. Core representation, Numeric and operator model, Move check default-on and Comptime were re-dated by one day to keep the milestone order.

### Effects leave v0.17.0, 2026-12-04

Effects design settlement and Effect rows and markers are no longer stages of v0.17.0, which ends with ownership. They are themes after v0.17.1, with their issues (eight and three open) and exit tests, planned for the next minor release. Linear types and Drop, which effects rest on, stay in v0.17.0. Pipelines and v0.17.1 were re-dated to make room.

The same day Metel-Core and MIR design got a first exit, the kernel sketch. The first slice of the new compiler pipeline waits for that and not for the finished RFCs.

### v0.17.0 follows the kernel plan, 2026-12-04

- **Move check default-on is a stage**, before Drop and partial moves, with six `I0011` bugs from other milestones and a new issue for std (#2345). #271, #272, #721 and #1026 moved to other themes.
- **Overloading of free functions is removed** (#2112, #2344), before default values and variadic parameters.
- **Function types is smaller.** Removing the old axes from `unify` is not planned, and RFC-0262 keeps only the inference of `once` and `var`.
- **Pipelines ends with `>->`** (#2269, #2346) and no longer with hole sections (#2142, #2144).
- The release has eight stages.
- **Exit tests are lower** for Drop and partial moves, Linear types and Narrowed drop receivers: the main path works, and the rest gives a "not implemented yet" error. #842, #1351, #1822, #1826, #1827, #1840 and #1844 moved to other themes.
- **The open bugs were sorted.** v0.17.1 keeps #1769, #1774 and #2185. #2315 and #2318 are recorded as limitations. #1704, #2093 and #2094 are closed as not planned, because the new compiler pipeline replaces the code they are about.

### v0.18.0 is planned for lower-level gaps, 2026-12-10

- **v0.17.0 makes move checking an analysis.** It is on by default with its gaps documented, and it does not wait for values to move at run time. #277 left the release.
- **Drop and partial moves, Linear types and Narrowed drop receivers left v0.17.0.** Drop needs #277: until values move, a destructor would run once per copy. Drop and partial moves is planned for v0.18.0; Linear types and Narrowed drop receivers are unscheduled. v0.17.0 has five stages.
- **The next minor release, v0.18.0, fills lower-level gaps:** Lang items and metadata, Storage contract (with Sized and Unsized), Memory model settlement, Existential types, Desugaring through aspects, Runtime value semantics, Drop and partial moves, and One ownership analysis. It is numbered after the v0.17.0 tag, because v0.17.1 holds the one numbered slot beside the release in progress.
- **Numeric and operator model, Effects design settlement and Effect rows and markers move to the minor release after v0.18.0.** `?` and the `Try` aspect (#1637) moved from Numeric and operator model to Desugaring through aspects.
- **One ownership analysis** is new. A scoping experiment lowered the corpus's ordinary free functions to abstract bodies: 2,392 of 2,667 already agree with the typed checker, 258 cannot be lowered yet (108 for one reason), and 8 disagree (#2456, #2457, #2458).
- **Callable types:** steps 1 and 2 of the shared callable rules stay in v0.17.0 Function types (#2442, #2440). `+ Copy` on objects moves to Existential types (#2443).
- **v0.18.0 has a slip order and three likely cut lines** (Ownership runs; Storage and types; Desugaring), recorded in its Order entry. Operators through aspects split off from Desugaring through aspects so it can slip on its own.
- **A review of the language's open gaps added foundations to v0.18.0** the same day: panic unwinding (RFC-0283), consuming patterns and the end of a called `once` object join Drop and partial moves; the comptime array-size slice (#726) joins Storage contract, while the rest of Comptime stays on the Core evaluator; operators, equality, ordering and hashing join v0.18.0 (now Operators through aspects), leaving Numeric and operator model with float semantics and checked arithmetic; Reference rules (B0) is planned for v0.18.0, and #2439, which needs returned borrows, moved to Origins and stored references; `Copy`, `Clone` and the user-name fallbacks join Lang items and metadata. The generic instantiation model (Instance preparation) stays with Core.

### v0.18.0 becomes a spec release, 2026-12-14

- **v0.17.0's deliverable is the spec, and the implementation will be rewritten**, so the releases after it are spec releases: v0.18.0 Memory foundations, v0.19.0 Effects and comptime, v0.20.0 The systems boundary, v0.21.0 Concurrency and scope (Order, "Spec releases"). Only v0.18.0 is numbered.
- **Implementation work left v0.18.0.** Runtime value semantics and One ownership analysis were retired: #277 moved to Core representation, and #2456, #2457, #2458 and #2511 moved to Rewrite backlog with #2432, #2335, #2338 and #2446. Drop and partial moves, Reference rules (B0), Lang items and metadata, Existential types and Storage contract keep their design halves in v0.18.0.
- **Desugaring through aspects and Operators through aspects moved to v0.19.0**, design half.
- **Layout and representation is new** (#2515): no RFC owned memory layout (spec coverage audit, 2026-12-14).
- **Memory model settlement gained** `Box<T>` (RFC-0289, #2516), the rewrite of the drafts that use the refused `@a T` (#2517) and the shared-mutation decision (#2518).
- **Machine-checked soundness in Rocq with Iris is a goal before 1.0** (RFC-0241, #2083): the kernel sketch is in Rocq and runs one layer behind the spec. Stability commitment gained a proof exit.
- **Process**: RFC review-queue rules (#2521) and RFC numbering and registry tooling (#2514) are tracked in Docs and RFC tooling; the spec holes found by the audit are #2520.

### v0.18.0 is numbered with eleven stages, 2026-12-15

- **v0.17.0 was tagged on 2026-12-15**, so v0.18.0 is numbered (milestone #105, `Kind: spec`). Its seven planned themes became stages, in dependency order with `Needs:` lines.
- **A spec release can cover more of the language**, so four design stages joined it: Operators through aspects and Desugaring through aspects (back from v0.19.0), Surface settlement, and the design half of Numeric and operator model (float semantics and checked arithmetic). Each needs only stages of v0.18.0. They slip first.
- **Formal model, option B**: in v0.18.0 a Core-changing RFC may be accepted with its formal-model status sketched or deferred to the kernel sketch (#2083). The rule that a Core-changing RFC needs a formal sketch before acceptance applies in full from v0.19.0, so this release is not gated on the Rocq work starting.
- **Stays out**: effects, comptime and generative brands (v0.19.0, which needs v0.18.0's shared-mutation decision), Linear types (decided after the Drop design) and the systems boundary (v0.20.0).

### `Box` moves after the Sized decision, 2026-12-18

- **RFC-0289 (`Box<T>`, #2516) and the rewrite of the `@a T` drafts (#2517) moved from Memory model settlement to Storage contract.** `Box`'s declaration depends on RFC-0172 (how a library pointer type accepts an unsized payload) and on #2117 with RFC-0242 (whether `&T` is primitive, and so what `*b` is). `Box<[T]>` and `Box<str>` join it from #2551; owned `dyn A` stays in Existential types. Memory model settlement starts with origins (#2557).

### Stage B0 is dropped, 2026-12-23

- **Reference rules (B0) is no longer a stage** (language owner). It was a first step that checked escapes and not conflicts, planned to keep the spec level with the interpreter; with the spec stating the target ahead of the implementation it only added a step that is not monotone (B1 rejects aliasing B0 accepts). The spec states B2; B1 then B2 are the implementation's rollout, each an implementation limit (RFC-0067 and RFC-0122 section 10, metel-docs#948).
- **B1 takes B0's escape restriction**: #1360, #274 and #1361 are the restriction's inventory, recorded as a `LIMIT-*` record when B1 ships. #1361 moves to Basic borrow-conflict checking (B1).
- **v0.18.0 has ten stages.** Milestone #49 is closed, and #1349 (write the interim rules into the spec) is closed as not planned.

### Memory model settlement narrows, 2026-12-23

- **Closed as done:** #2556 (RFC-0242 with #2117), #2117 (option A), #2116 (`@s` dropped from the RFCs) and #2557 (origins). Its last open item is RFC-0303, anchor-generic callable types (#2582).
- **Moved out:** the shared-mutation issue (#2518) to Effects design settlement, where RFC-0290 is accepted with effects; the anchor parsing fix (#2577) to Rewrite backlog, as implementation work; and RFC-0302, binding modes (#2583), to Patterns and receivers.

### Linear types and Function representation review join v0.18.0, 2027-01-01

- **Function representation review** is a new stage (#2642), from the function-representation cost report (metel-docs-internal#122). It decides the report's twelve decisions for before 1.0, may revisit deeper parts of the design, and holds the constraint that closure types stay semantically parametric until then (metel-docs-internal#123).
- **Linear types' design half** joins as the stage before it. It left v0.17.0 on 2026-12-10 for the implementation's reasons (#277, B0) and was parked for v0.21.0 as an in-or-out-of-1.0 decision on 2026-12-14. A spec release builds nothing in the current interpreter and B0 was dropped on 2026-12-23, so neither reason applies to the design, and Effects design settlement (v0.19.0) already draws on it. Its implementation (#1831, #1828) moved to Rewrite backlog; RFC-0260 (#2241) joined its exit.
- v0.18.0 has twelve stages. Neither new stage is in the slip order yet.

### Function representation review and Layout and representation leave v0.18.0, 2027-01-02

- **Function representation review moves to v0.19.0**, with RFC-0318 (#2640). Its inputs are settled there (effect rows and effects for decisions 7 and 8, comptime for decision 1's main exposure), and RFC-0318 rests on the same designs (RFC-0293's elision of type parameters, RFC-0132, RFC-0245), so the review and RFC-0318 are integrated once. It comes after Comptime and the effects themes, with Linear types (v0.18.0) before it. RFC-0318 leaves Existential types' exit, whose other item was done on 2026-12-31, so that stage can be gated.
- **Layout and representation moves to v0.20.0**, The systems boundary. No v0.18.0 stage needs it and it was already in the slip order; its `repr` control is for interop (RFC-0027) and its uninitialized memory is the layout side of RFC-0026, both in v0.20.0; and its callable layouts follow the v0.19.0 review (decision 10).
- v0.18.0 has ten stages. The comptime theme carries the constraint that closure types stay semantically parametric (metel-docs-internal#123) until the review.

### Aspect objects joins v0.18.0, 2027-01-02

- **Aspect objects is a new stage** after Existential types (language owner, stage review of Existential types). It takes the work that RFC-0274 deferred: objects of several aspects and upcasting (#2634, from Concurrency, which gets its `Send` objects from it), implicit opening at a generic call (#2636) and `Self` beyond the receiver (#2633), both from Aspects and generics.
- **Existential types stays as it was** and can be gated: Linear types and Drop and partial moves need it, not the new stage, so they do not wait on the new RFCs.
- **Negative bounds on a hidden parameter stay deferred** to RFC-0276 section 5 (packages, v0.20.0), since the question is what `!A` means when a package compiled later can add an implementation.
- v0.18.0 has eleven stages. Aspect objects is first in the slip order.

### Syntax catch-up is scheduled, 2027-01-02

- **Syntax catch-up is a new implementation theme** (milestone #108, one issue, #2648), before Core representation. Parsing the forms the spec states and the parser lacks was proposed for v0.18.0 during the review of the `exists` syntax, and left out of it: v0.18.0 is a spec release and builds nothing.
- **Not Rewrite backlog:** that milestone holds work in code the rewrite replaces, and the rewrite keeps the frontend (Core is lowered from the typed AST). The forms get real AST nodes for the same reason.
- The semantics of each form stays in its Rewrite backlog issue (#2554, #2566, #2568, #2553, #2586, #2588, #2594).

