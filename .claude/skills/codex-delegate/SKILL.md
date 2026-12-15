---
name: codex-delegate
description: Delegate a well-scoped implementation task to Codex through the OpenAI Codex plugin (`/codex:rescue`), track the job, then review its diff before committing. Use when the user asks to hand work to codex, delegate a bug fix to codex, or run codex on an issue.
user-invocable: true
allowed-tools:
  - Read
  - Write
  - Edit
  - Bash
  - Agent
  - AskUserQuestion
---

# Delegating to Codex

Codex is a *separate* agentic coder. Reach it through the OpenAI Codex plugin
(`codex@openai-codex`), whose runtime is `codex-companion.mjs`.

Arguments passed: `$ARGUMENTS`

Use it for **well-scoped, verifiable** work: a filed bug with a repro, a mechanical
refactor, a migration across many files. Do not use it for design decisions, for anything
touching an open language-design question, or for work you cannot state a pass/fail
verification for.

## Runtime facts

| | |
|---|---|
| Commands | `~/.claude/plugins/cache/openai-codex/codex/1.0.6/commands/` |
| Runtime script | `~/.claude/plugins/cache/openai-codex/codex/1.0.6/scripts/codex-companion.mjs` (`$COMPANION` below) |
| Readiness | `/codex:setup` |
| CLI | codex-cli 0.173.0, logged in with ChatGPT |

The paths carry the plugin version; adjust them after an update.

`/codex:status`, `/codex:result`, `/codex:cancel`, `/codex:review` and
`/codex:adversarial-review` can only be typed by the user: the model cannot invoke them.
When you need one yourself, run the same subcommand of `$COMPANION` with `Bash`.

Jobs are recorded per repository root. For a worktree, pass `--cwd <absolute worktree path>`
on every call; without it a call acts on the session's directory.

---

## 1. Preflight

```bash
git -C <worktree> status --short                          # MUST be clean
node "$COMPANION" setup --json --cwd <worktree>           # "ready": true
node "$COMPANION" status --all --cwd <worktree>           # no running job
```

A clean tree is not optional. The whole value of this workflow is reviewing exactly what
Codex changed; uncommitted work of your own makes that impossible.

**One at a time.** Two runs against the same worktree will collide — they edit overlapping
files with no coordination. Queue them; write the second brief while the first runs.

---

## 2. Write the brief

The brief is the whole job. Codex starts cold: it has no idea what you have established
in conversation, which decisions are deliberately open, or what "done" means here.

Write it to a markdown file outside the worktree (the session scratchpad), so the tree
stays clean and nothing is lost to shell quoting.

```markdown
Fix bug #NNN in this Rust codebase (a language interpreter for the Metel language).

## The bug
<one-paragraph statement, then a COPY-PASTEABLE repro with the exact command to run it>

## Cause
<file:line, the offending code quoted, and the adjacent code that does it correctly>

## What to do
<the intended fix, plus any mechanism it should REUSE rather than reinvent>

## Constraints - important
- Do NOT change <X>. It is a deliberately open design question (issue #NNN).
- Do NOT modify anything under `docs/rfcs/` — lifecycle-managed elsewhere.
- You MAY update `docs/reference/spec/*.md` if behaviour changes.
- Do not commit anything. Leave changes in the working tree.
- There may be uncommitted changes from a previous task. Leave them alone.

## Verification - delegate tier
Run from the workspace root:
  cargo check -p <metel-frontend or metel>
  cargo test --test integration <exact-new-test> -- --exact

Do not run the full release suite or release Clippy unless this brief explicitly asks
for the final merge gate. The reviewing agent runs the workspace handoff gate once
after reading the diff; `ship-issue` runs the release gate once on the final tree.

Add regression fixtures. Conventions:
- Positive: `.mtl` under `tests/integration/sources/<suite>/`, must exit 0, use `assert(...)`.
- Negative in the `typechecking` suite: `// ERROR[T0005]` as a trailing comment ON the
  offending line.
- Negative in the `evaluator` suite: `// TYPECHECK_ERROR[T0002]` on its own line near the top.
- A new fixture defining helper functions must CALL them from `main` — an uncalled
  function silently tests nothing.
See `tests/integration/sources/typechecking/addressability/` for recent examples.

Cover: <enumerate the cases explicitly>

Report at the end: what you changed, what you verified, and anything you found that you
did NOT fix.
```

That last line earns its place — Codex reliably reports honest "did not fix" notes, and
they are often a real second bug worth filing.

---

## 3. Delegate with `/codex:rescue`

```
/codex:rescue --fresh --background Pass --cwd <worktree> --prompt-file <brief.md> to the task command.
```

`/codex:rescue` runs the `codex:codex-rescue` agent (from the model: the `Agent` tool with
`subagent_type: "codex:codex-rescue"` and the same text as the prompt; do not call it
through `Skill`). The agent is a forwarder: it makes one call to
`codex-companion.mjs task --write` and returns the output unchanged. `--write` gives Codex
a `workspace-write` sandbox; without it the run is read-only. A short request can be written
inline in place of `--prompt-file`.

| Flag | Effect |
|---|---|
| `--background` | Run the agent in the background; you are notified when it finishes. Use for anything multi-step. |
| `--wait` | Run in the foreground. For a small, bounded request. |
| `--resume` | Continue the last Codex thread (`task --resume-last`). For a follow-up on the same work. |
| `--fresh` | Start a new thread. Use for every new brief. |
| `--model <name>` | Pick a model; `spark` means `gpt-5.3-codex-spark`. Leave unset unless the user asks. |
| `--effort <level>` | `none`, `minimal`, `low`, `medium`, `high` or `xhigh`. Leave unset unless the user asks. |

With neither `--resume` nor `--fresh`, the command asks which to use when a resumable thread
exists. With neither `--background` nor `--wait`, it runs in the foreground.

Ending the Claude session terminates the jobs it started. Do not end it with a run in flight.

---

## 4. Track the job

| User types | You run | Does |
|---|---|---|
| `/codex:status [job-id]` | `node "$COMPANION" status [job-id] --cwd <worktree>` | Active and recent jobs, or one job in detail |
| `/codex:result [job-id]` | `node "$COMPANION" result [job-id] --cwd <worktree>` | Final output of a finished job |
| `/codex:cancel [job-id]` | `node "$COMPANION" cancel [job-id] --cwd <worktree>` | Stop an active job |

A background run notifies you when it ends, so do not poll in a loop. Check status when you
have a reason to, and confirm on the first check that the job is listed under the worktree.
File churn (`git -C <worktree> status --short`) shows what it has changed so far.

---

## 5. Review the diff — this is the part that matters

**A green test run from Codex is necessary, not sufficient.** In practice its self-report
has been accurate about what it *did*, and its fixtures have still been incomplete.

```bash
git diff --stat
git diff -- <the core file>
```

Read the actual diff. Then, specifically:

- **Check the seams.** Every gap found so far sat exactly at the boundary between the
  briefed task and adjacent code the brief did not mention. Codex fixes what you pointed
  at; it does not know what recently changed nearby.
- **Look for fallback branches that silently degrade.** A `_ =>` or `other =>` arm that
  copies, ignores, or wraps is where a new variant leaks through wrongly.
- **Re-run the original repro yourself**, plus the *compositions* the fix newly makes
  possible. Those cannot have been in Codex's fixtures, because they did not exist until
  its change landed.
- **Run the handoff tier yourself after review.** Do not take the report's word:
  `cargo test --workspace` and `cargo fmt --check --all`. The full release suite and
  release Clippy belong to `ship-issue`, once on the final tree.
- **A workaround-looking construct in the diff is a question, not a detail.** Codex reaches
  for whatever makes the checker/compiler pass — an explicit deref before a method call, a
  rewritten algorithm, a hardcoded literal standing in for a computed read. Stop and ask why
  it was necessary before moving past it. The answer is sometimes a real bug worth filing,
  sometimes a silently dropped feature, sometimes nothing — but a green suite doesn't tell
  you which, and letting it pass as "just an implementation detail" is exactly how the real
  ones stay unfiled forever.

Worked example — delegating metel-core#282 (`&` on a field snapshotting instead of
aliasing): Codex's approach and self-report were both correct, tests were green, and two
real gaps remained. `&*r` (reborrow) re-wrapped the new value variant into a fresh cell,
producing an internal error; and `&var *r` on a shared reference failed at run time rather
than compile time. Both lived at the seam with the immediately-preceding RFC-0110 work.

Worked example — metel-core#310 (migrating fixtures to pass under move checking): three
findings, each found only by reading the diff rather than trusting the green suite.
(1) A typechecking-only fixture's read-back through an array index (`table.rows[0]`) was
replaced with a hardcoded literal — passed the checker, but silently stopped exercising the
indexing path the fixture existed to test; invisible to `cargo test` since the fixture has
no runtime assert to catch the drift. (2) A fixture whose own header comment named
"recursive functions" as a covered feature had its recursive functions rewritten to
iterative ones to dodge a move-check violation on the array argument — same silent
feature-loss, just runtime-visible this time, so the header comment was the only clue
something was wrong. (3) An explicit `(*arr).len()`, added purely to make a reference-typed
array parameter compile, turned out to be masking a real, filed bug (#314): array intrinsic
methods don't peel references through auto-deref the way struct/aspect methods do — the
"workaround" was correct, but leaving it unquestioned would have meant the bug never got
filed at all.

---

## 6. A second opinion from Codex

| Command | Use |
|---|---|
| `/codex:review [--wait\|--background] [--base <ref>] [--scope auto\|working-tree\|branch]` | Defect review of the working tree or a branch. Takes no focus text. |
| `/codex:adversarial-review [same flags] [focus]` | Challenges the approach, its assumptions and design choices; the focus text steers it. |

Both are **review-only** and return Codex's output verbatim: no fixes are applied, and none
should be started from the same command. From the model, run
`node "$COMPANION" review|adversarial-review ... --cwd <worktree>`, with `Bash`
`run_in_background: true` for anything larger than a couple of files.

A Codex review adds to §5; it does not replace reading the diff. Reproduce a finding before
fixing it.

---

## 7. Finish the work yourself

- **You** write the commit message, and it credits the delegation plainly
  (`The bulk of this change was delegated to a codex agent.`) along with anything you
  fixed on top.
- **You** push, close the issue, and write the closing comment.
- Never let Codex commit. `git log` attribution and message quality stay yours.
- Follow this repo's usual rules: no Claude/Codex trailers in commit messages; metel-docs
  commits go to `main` first, then bump the submodule pointer.

---

## Failure modes

| Symptom | Cause |
|---|---|
| Two runs clobber each other | Concurrent runs on one worktree. Run sequentially. |
| Cannot tell what changed | Tree was dirty at launch. Commit first, or use a fresh worktree. |
| `status` shows no job, or the wrong tree changed | `--cwd <worktree>` was missing from the delegation or the status call. |
| The rescue agent returns nothing | The companion call failed or Codex is unavailable. Run `/codex:setup`. |
| Codex "fixed" an open design question | Brief did not name it as off-limits. Always list them. |
| Fixture added but tests nothing | Helper function never called from `main`. |
| Green tests, broken composition | Review gap — see §5. Test what the fix newly enables. |
| Codex says its build "went inert" | A release rebuild here takes minutes. Tell it so in the brief (§2), and check the job with `status` before intervening. |
| Codex reports clippy-only verification | Its sandboxed cargo could not return exit codes. Its work is then **entirely unverified** — run the full gate yourself before believing any of it. |
