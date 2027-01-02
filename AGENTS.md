# Metel — Agent Guide

## Project

Metel is a statically typed, expression-oriented language. This repository contains the
shared frontend and the shipped tree-walk interpreter:

- `metel-frontend`: parser, module loading, name resolution, typechecking, typed AST,
  elaboration, and move checking.
- `metel-interpreter`: evaluator, CLI, runtime integration, and test harness.

The interpreter is a first-class product and the semantic reference for the planned
compiler. Do not treat it as disposable compiler scaffolding.

## Repository map

| Path | Purpose |
|---|---|
| `metel-frontend/src/` | Shared language frontend |
| `metel-frontend/docs/typechecker.md` | Typechecker implementation notes |
| `metel-interpreter/src/` | Evaluator and CLI |
| `metel-interpreter/docs/evaluator.md` | Evaluator implementation notes |
| `metel-interpreter/tests/integration/sources/` | End-to-end fixture corpus |
| `docs/` | Public `metel-docs` submodule: spec, RFCs, tutorials, changelog, ADRs |
| `docs/reference/spec/` | Normative language specification |
| `docs/rfcs/` | RFC corpus and lifecycle tooling |
| `docs/architecture/decisions/` | Architecture decision records |

Private strategy and research reports live in the separate
`metel-docs-internal` repository. They are not a submodule of this implementation
repository and are not required reading for ordinary issues. Consult them only when a
task explicitly concerns strategy or research.

Initialize the public docs before a task that needs them:

```bash
git submodule update --init docs
```

## Sources of truth

- Language behavior: `docs/reference/spec/`.
- RFC lifecycle and design history: `docs/rfcs/PROCESS.md` and the RFC file.
- Implementation work and release assignment: GitHub issues and milestones; the order of
  planned themes and the milestone rules: `ROADMAP.md`.
- Current code architecture: the crate docs named above and the code itself.
- Process contracts (work, release, deployment, documentation, CI): the Operations
  Specification, https://metel-lang.org/docs/operations/ (source: `docs/operations/index.md`).
  Each requirement has an id (`PROC-<AREA>-<NNN>`);
  cite the id instead of copying the contract.
- How to run a release or recover a failed one: `RELEASING.md` (the runbook). The versioning
  rule: `metel-docs-internal/internal/versioning.md`. Release history:
  `docs/release-notes/changelog.md`.

If these disagree, stop and resolve the inconsistency before implementing against it. The
specification wins over a document that states a process contract differently.

## Task workflow

### Start narrowly

1. Read the issue and its explicit blockers.
2. Read only the spec/RFC sections governing the behavior being changed.
3. Reproduce the bug or establish the missing behavior before editing.
4. Locate the relevant symbols with search; read bounded sections before opening an
   entire large module.
5. State the intended change and focused regression test.

Do not re-audit the whole language or dependency graph for a localized issue. Expand
scope only when the repro or code provides evidence that the cause crosses a boundary.
If there is no causal hypothesis after 15 minutes of exploration, stop and report what
is missing instead of continuing an open-ended search.

### Implement

- Preserve the pipeline and typechecker invariants below.
- Reuse an existing mechanism when the adjacent code already expresses the rule.
- Add a focused regression fixture that fails without the change.
- A second concern discovered during the task gets its own issue; do not widen the PR.
- A feature may land in parts. The main path must run correctly together with the other features.
  Reject a case that is not handled yet with an error that names it and says it is not implemented
  yet; never accept it silently, give a wrong result or fail with an internal error. Track the
  missing part in an open issue, and mark it with `Pending` in the spec and a fixture skipped with
  `pending: #N`.
- Keep docs and changelog changes paired with language-visible behavior.

### Verification tiers

Contract: `PROC-WORK-002`. Use the cheapest tier that can falsify the current edit. Full
release verification is a merge gate, not an inner-loop command.

**Tier 1 — iteration, after each meaningful edit**

```bash
cargo check -p metel-frontend                 # frontend-only change
cargo check -p metel                          # evaluator/CLI change
cargo test --test integration <exact-filter> -- --exact
```

Use the exact new regression test or the smallest relevant unit-test module. Do not run
the full release suite repeatedly while the diff is still changing.

**Tier 2 — handoff/review, once the focused test is stable**

```bash
cargo test --workspace
cargo fmt --check --all
```

For a delegated change, the delegate runs Tier 1 and reports the commands. The reviewing
agent runs Tier 2 after reading the diff. Do not make both agents independently run the
full release gate.

**Tier 3 — pre-merge, exactly once on the final tree**

```bash
cargo test --release --workspace
cargo clippy --release --workspace --lib -- -D warnings -D clippy::pedantic
cargo fmt --check --all
```

Read the `test result:` and Clippy tails. If Tier 3 exposes a defect, fix it, rerun the
focused regression first, then rerun only the failed gate and finally one complete Tier
3 pass. CI runs the same release-level gate.

**Milestone gate — once per release, not per PR** (`PROC-WORK-007`). Tier 3 proves each
diff in isolation. Run order for a release: `/gap-analysis` → implement the issues →
`/milestone-integration-test <version>` (the features *in combination*; commits
`docs/release-notes/integration/<version>.md`) → `/cut-release`, which gates on that report.

**Release kinds** (`ROADMAP.md`, "Release kinds"). A release milestone says `Kind: spec`,
`implementation` or `mixed` (no line means `implementation`; `tools/release_stages.py kind <version>`
reads it). The order above is the same for every kind; what changes is what each step checks:

- A **spec** release ends in accepted and integrated RFCs and builds nothing new. `/gap-analysis`
  checks that the RFCs and the release's open decisions are ready; the integration session runs as
  `/milestone-integration-test <version> --spec` and writes worked examples instead of running
  fixtures; `/cut-release` skips the new-feature score, keeps
  every repository-wide check, runs the test suite as a no-regression check, and adds the
  spec-release items: every rule new in the release is routed (it runs, or a Pending marker or a
  `pending:` fixture names the issue that will make it run, `tools/feature_matrix.py <version>
  --conformance --since <previous tag>`), and every RFC that changes Metel-Core has its formal-model
  status recorded.
- An **implementation** release is what every release before v0.17.0 was, gated as before.
- A **mixed** release has stages of both kinds; each stage is gated by its own kind and the cut runs
  the union.

Every release publishes the conformance report (`--conformance`) beside the feature-matrix table:
how many spec rules the implementation runs, which are pending and the issue for each. A spec
release leaves `pending:` fixtures behind; they are the acceptance corpus of the implementation that
follows it.

### Clippy suppressions

Fix the warning by default. A `#[allow(clippy::...)]` is acceptable only when the lint
is a false positive, or the fix would be worse than the warning — and then it carries a
`// clippy-allow: <one-line reason>` comment, either trailing the attribute or in the
comment block directly above it. Module-level `#![allow(clippy::...)]` is not accepted
for new code — scope the allow to the item.

`tools/clippy_allow_ratchet.py --check` runs in CI and fails a PR that adds a *bare*
(unjustified) allow beyond the grandfathered counts in `tools/clippy-allow-baseline.json`,
or any new module-level `#![allow]`. A justified `// clippy-allow:` suppression is never
counted and needs no baseline change. When you fix a warning and remove an allow, run
`tools/clippy_allow_ratchet.py --write-baseline` to lock in the improvement;
`--list` (no args) prints the current inventory for gradual burndown (metel-core#882).

Cargo's workspace cache is `/target/` and is intentionally ignored. Do not delete it to
obtain a clean worktree. Disposable worktrees should use `sccache` when available rather
than sharing one writable target directory concurrently.

## GitHub and branch workflow

GitHub Issues are the task source of truth (`PROC-WORK-001`). The lowest numbered milestone is
the release in progress; while it is a patch the next minor may also be numbered, but its
language-visible work does not merge to `develop` until the patch is tagged, and while it is a
minor the patch that follows it may be numbered (a fix that lands on `develop` before the minor's
tag ships in the minor). A release may be staged: theme milestones whose description says `Part of: vX.Y.Z`, and which the
release lists under `Stages:`, belong to that release and are read with it
(`tools/release_stages.py`, `ROADMAP.md`). Each stage is gated when it completes
(`/stage-gate`), not only at the release cut. Later work sits in
unnumbered theme milestones, and a version is chosen at the release cut (`PROC-WORK-004`,
`ROADMAP.md`). Dependencies are written as `Blocked by #N` /
`Blocks #N` in issue bodies.

Bugs are not scheduled into themes (`PROC-WORK-006`): file them with the `bug` label, one
`severity:*` label (`soundness`, `incorrect`, `diagnostic`), and the **Backlog** milestone; add
`regression` if it worked in an earlier tag. A bug enters a numbered milestone only when we
commit to fixing it in that release. Definitions: `ROADMAP.md` § Bugs.

Normal implementation flow:

1. Branch from current `develop`, never `main`.
2. Use `<type>/<issue>-<slug>` (`feat`, `fix`, `refactor`, `test`, `docs`, `chore`).
3. One issue, branch, and pull request.
4. Rebase onto `origin/develop`; never merge `develop` into the branch.
5. Run Tier 3, open the PR to `develop`, and merge it with the hosting service's rebase merge.
6. `main` moves only when the numbered release milestone completes.

After review and green checks, merge with a rebase merge:

```bash
gh pr merge <number> --rebase
```

A rebase merge replays the branch's commits onto `develop`, so history stays linear: there
is no merge commit on `develop`, and `main` is a prefix of it at every release. The commits
get new hashes, so do not cite a branch commit from another document; a `last_reviewed`
that named one stops resolving and is re-recorded at the next review (a warning, not a
failure). The pre-push hook still refuses a merge commit in a local push to `develop`.

### Branch retirement

Retire a topic branch as part of handoff once its change has reached `develop`; do not
accumulate merged branches as an archive. Before deleting a branch, fetch with
`git fetch --prune origin` and confirm its PR is merged (`gh pr view <branch> --json state`);
a rebase merge rewrites the commits, so the tip is not an ancestor of `origin/develop`. Never delete `main`, `develop`, a branch with an open PR, an
unmerged branch, or a branch checked out in any worktree.

Delete the verified remote branch and its local counterpart after the merge.
Before each release, audit both the core and public-docs repositories for merged remote
topic branches using the same criteria. Branch age alone is never sufficient evidence for
deletion.

**Local git hooks (metel-core#1268), one-time per clone:**

```bash
git config core.hooksPath .githooks
```

`commit-msg` rejects Claude/Anthropic attribution; `pre-commit` runs `cargo fmt --check`
plus the two instant text-scan tools (`clippy_allow_ratchet.py --check`,
`check_no_semantic_name_lookup.py`); `pre-push` runs clippy, `cargo test --workspace`,
`check_no_flat_module_dir_collision.py --check`, and refuses to push a merge commit
reaching `develop`. A push that changes only the `docs` pin, `ROADMAP.md`, `docs/` or the
root process documents (`AGENTS.md`, `CLAUDE.md`, `PROCESSES.md`, `RELEASING.md`) skips
clippy and the test suite (`tools/push_scope.py` decides; `METEL_PREPUSH_FULL=1` forces the
full run); CI still runs everything on the pull request. The hook is the full local run: do
not run `cargo test --workspace` by hand right before a push, which doubles the wait. Batch
small documentation changes into one pull request, and let a docs pin bump ride along with
the next code pull request unless something needs the new pin sooner. Not a substitute for Tier 3 or CI —
branch protection ("Require linear history" on `develop`) is the actual backstop; these
hooks just catch the same classes of mistake earlier, for whoever has them enabled.

"Commit and push directly" means push the completed work to `develop`; it does not
authorize writing to `main`. Only an instruction that explicitly names `main` and
acknowledges its release-only role can override this convention.

Commit format for tracked work:

```text
<type>(#<number>): <description>
```

Use `Closes #N` in the PR body or commit body only when all acceptance criteria are met.
Do not add Claude/Codex attribution trailers.

Detailed mechanics are on demand rather than duplicated here:

- `.claude/commands/start-issue.md`
- `.claude/commands/ship-issue.md`
- `.claude/commands/cut-release.md`
- `.claude/skills/codex-delegate/SKILL.md`

## Documentation and RFC workflow

Public docs changes are committed to the `metel-docs` repository first, then the `docs`
gitlink is updated in the core issue branch. The core release pins an exact public-docs
commit.

To move the pin, run `tools/bump-docs.sh` (see `--help`; `--dry-run` previews) when core work
needs new docs content (`PROC-DOCS-003`). It opens the pull request and never merges. A change
to which code is cited needs no bump (`PROC-DOCS-004`); the pin may otherwise lag `metel-docs`
`main`.

An RFC's stage is its frontmatter `status:` field; every RFC is one file directly in `docs/rfcs/`, and a transition
never moves it (`docs/rfcs/PROCESS.md`, "Where an RFC lives"):

```text
draft → under-review → accepted → integrated → implemented
                                       ↘ superseded / refused
```

Use the lifecycle tool; do not move RFC files manually:

```bash
python3 docs/rfcs/tools/rfc.py check
python3 docs/rfcs/tools/rfc.py transition <id> --to <stage> ...
```

Implementation of an RFC merges only after `integrated`. A prototype may start while the RFC is
under review or accepted, when running it helps to answer an open question; it stays on a branch or
in a draft PR until then (`docs/rfcs/PROCESS.md`, Prototypes). From `integrated` the RFC has
one umbrella `impl_tracking` issue and an `impl_status`. When implementation finishes,
transition it to `implemented` in the same work.

The specification contains current rules, not design rationale or issue history. Put
rationale in RFCs/ADRs and issue state on GitHub. Add or update the changelog when a
language-visible change lands, not at the end of the release (`PROC-WORK-003`).

## Architecture invariants

The product pipeline is:

```text
.mtl root
  → module loader
  → name resolver
  → path normalizer
  → coherence
  → typechecker
  → move checker (when enabled)
  → elaborator
  → evaluator
```

Do not create a shortcut entry point that silently skips stages.

- `pipeline::parsing::module_loader::load_root` produces a topologically ordered module graph.
- `pipeline::name_resolution::name_resolver::resolve` owns import scopes, visibility, and re-exports.
- `pipeline::path_normalization::normalize` rewrites qualified paths before typechecking.
- `pipeline::type_checking::check_graph` consumes normalized modules and resolved names.
- Cross-module public APIs require explicit annotations.
- A boundary change requires architecture-doc review and usually an ADR.

## Type-system invariants

The typechecker has two passes:

- Inference emits constraints and solves substitutions. It does not build typed AST.
- Construction reads solved results and builds typed AST. It does not infer or mutate
  substitutions.

If a task appears to require blurring this boundary, stop and surface the architectural
choice. Prefer recording more resolved facts in the inference result for construction to
consume rather than repeating the semantic decision in both passes.

Sensitive rules:

- `Substitution::compose` is ordered; verify direction at every changed call.
- `Never` is a bottom type; typechecking alone cannot prove runtime behavior.
- `Option` and `Result` are distinct `Type` variants; normalize through established
  conversions where named types are handled uniformly.
- Apply substitutions before `infer_type_to_type`; unresolved variables are errors.
- `crate::data::types::Type` contains no type variables. Abstract parameters are
  `InferType::Var(TypeVar)`.
- Generic instantiation follows `instantiate_scheme_for_call`: fresh variables,
  initial substitution, unification, composed substitution, then extraction.
- Imported schemes must reach both inference and construction.
- `construct_block` must receive the expected tail type when one exists.

For typechecker changes, use `.claude/commands/review-typechecker.md` after the focused
regression passes. Add an ADR when multiple reasonable architectural choices exist, a
prior decision is reversed, or a workaround would surprise a future contributor.

## Review discipline

Read the actual diff before trusting a green suite. In particular check:

- fallback arms that silently copy, ignore, or erase a new variant;
- workarounds added only to make a fixture pass;
- a helper that is never called from the fixture's `main`;
- inference/construction behavior that changed on only one side;
- specification examples that no longer compile.

For a substantial type-system or architecture change, obtain an adversarial review whose
job is to produce runnable counterexamples, not a summary. Reproduce findings before
fixing them and keep review separate from implementation.

## Stop conditions

Stop and ask when:

- the spec is ambiguous in a way that changes behavior;
- a required RFC is below `integrated` and the task is not a prototype of it;
- a dependency is closed but its code does not provide the assumed contract;
- multiple architectural choices have materially different consequences;
- the task would require destructive cleanup, unrelated edits, or broader authority;
- a substitution/pass-boundary change breaks an existing test.

Never use destructive git commands to obtain a clean tree, rewrite shared history, create
merge commits, silently change RFC lifecycle state, or merge behavior absent from the
spec.
