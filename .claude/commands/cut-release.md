# /cut-release

Cut a release: run the release gate, fast-forward `main` to `develop`, tag, and publish.

**Arguments:** `$ARGUMENTS` — the version, e.g. `v0.12.0`. The version is chosen here, by the
rule in gate item 2, not when the work was planned (`ROADMAP.md`). If the release was
built from a theme milestone, rename that milestone to `$ARGUMENTS` first (renaming keeps its
issues); after the cut, promote the next theme the same way.

**Nothing is pushed until every gate item passes.** AGENTS.md ("Milestone gate", "Release
kinds") sets the order and the kinds; this command defines the items. If the two disagree,
AGENTS.md wins.

**Read the release's kind first** (ROADMAP.md, "Release kinds"):

```bash
python3 tools/release_stages.py kind "$ARGUMENTS"     # spec | implementation | mixed
```

Each gate item below applies to every kind unless it says otherwise. In short:

| Item | spec | implementation | mixed |
|---|---|---|---|
| Step 1b integration session | `--spec` report | report and `Gate: PASS` | both, each for its stages |
| 1b feature-matrix table and conformance report | conformance report | both | both |
| 2 version chosen, `Cargo.toml` follows the tag | yes | yes | yes |
| 3–3d, 4–7, 9 repository-wide checks | yes | yes | yes |
| 3e every new rule routed | yes | yes | yes |
| 3f formal-model status of Core-changing RFCs | yes | no | for its spec stages |
| 8 full suite | as no-regression | yes | yes |

A release is cut when a **version milestone completes**, not on a calendar. This is the
periodic half of the two gates: it sweeps repository-wide state that no single pull
request owns. It does **not** re-run the per-PR gate — those checks already passed on
every branch that landed — and it assumes `/milestone-integration-test` has already
exercised the milestone's features in combination (Step 1b); this command gates on that
session's report, it does not perform it.

---

## Step 0 — Freeze `develop`

Merge nothing into `develop` between the gate passing and the tag being pushed. `main`
must land on `develop`'s **tip**, not on a commit inside a longer line of work — that is
how `v0.11.0` ended up tagged 116 commits into `sprint/27` with 72 more still to come,
bracketing a range nobody had decided on.

Announce the freeze, then:

```bash
git checkout develop && git pull --recurse-submodules
git log --oneline $(git describe --tags --abbrev=0 origin/main)..develop
```

That range is what this release ships. Read it — it is the input to every gate item below.

## Step 1 — Milestone is actually complete

```bash
# the release milestone, then each of its stages (ROADMAP.md)
python3 tools/release_stages.py open "$ARGUMENTS"
```

A staged release is complete when the numbered milestone has no open issue and **every stage has
been gated**: closed, with no open issue and a passing report from `/stage-gate`. The stages were
closed at their own gates, so nothing is closed here:

```bash
python3 tools/release_stages.py check "$ARGUMENTS" --gated
```

A stage that is still open, or has no passing report at
`docs/release-notes/integration/$ARGUMENTS/stage-<slug>.md`, is not done: run `/stage-gate` for it, or
slip it (`ROADMAP.md`) before the cut. The links must also agree; `check` reports a stage the release
does not list or whose title lacks its tag.

Every remaining open issue is either genuinely done and needs closing, or is deferred and
must be **re-milestoned to a later version** — not left silently attached to this one.
A deferred **bug** goes back to the `Backlog` milestone, never to a theme.

Then check bugs repo-wide, not just in this milestone:

```bash
gh issue list --label severity:soundness --state open
gh issue list --label regression --state open
```

An open `severity:soundness` bug blocks the release wherever it is milestoned, unless it was
deferred with a decision, a limitation record and a `pending:` fixture (`ROADMAP.md` § Bugs);
check all three. An open `regression` introduced since the last tag blocks it unless the user
explicitly defers it.
Confirm closed issues had their acceptance criteria satisfied; a closed box is not proof.

## Step 1b — Integration session

```bash
ls docs/release-notes/integration/$ARGUMENTS.md
python3 tools/feature_matrix.py "$ARGUMENTS"
```

`/milestone-integration-test $ARGUMENTS` has been run, and its report exists, is dated
**on or after the Step 0 freeze**, and its `**Result:**` line reads `PASS`. Every finding
it lists is a closed fix or a deferred issue re-milestoned off `$ARGUMENTS` (the Step 1
rule, applied to the session's findings). A stale report — `<short-sha>` older than
`develop`'s tip — does not count; re-run the session on the frozen tree.

If the report is missing, stop and run `/milestone-integration-test $ARGUMENTS` first.
For a `Kind: spec` release the report is the spec-mode one (`--spec`), and its **Result** line is what
gates; the computed new-feature gate below does not apply. For a `Kind: mixed` release both apply, each to
its own stages.

The computed gate must also print `Gate: PASS` on the frozen tree. It checks the new
features' Tier A cells against the full registry; partial scores block until they reach
100% or have an explicit `n/a` or deferred disposition.

For a staged release this is the whole-release run, with no `--stage` scope: it is the only gate
that sees the pairs spanning two stages, which no stage gate did (each stage gate saw only the stages
gated before it). Expect it to find little; a finding here that a stage gate should have caught is itself
a finding about that gate.

## Step 2 — Release gate

**1. Changelog finalized** — `docs/release-notes/changelog.md`'s in-progress
section is complete and accurate against the commit range from Step 0. Reword for
clarity, then replace the "in progress on `develop` — not yet released" line with the
release date. Cross-check with:

```bash
tools/changelog-status.sh
```

**1b. Feature-matrix table published** — the release publishes its coverage metrics. Generate the table on the
frozen tree, put it in the `## $ARGUMENTS` changelog section (between its `<!-- feature-matrix:start -->` and
`<!-- feature-matrix:end -->` markers), and verify it is current:

```bash
python3 tools/feature_matrix.py "$ARGUMENTS" --table
python3 tools/feature_matrix.py "$ARGUMENTS" --check-table docs/release-notes/changelog.md
```

Every kind also publishes the conformance report in the same section (a spec release publishes it instead
of the table, which has no new features to score):

```bash
python3 tools/feature_matrix.py "$ARGUMENTS" --conformance
```

The GitHub Release body is sourced from that section, so the table ships with the release. A stale table
(fixtures changed since it was generated) fails the check: regenerate it, in the same commit as the changelog
finalization.

**2. Version number chosen** (a `Kind: spec` release is a minor: it changes the spec; there is
one version number, so the interpreter's `version` follows the tag even though nothing else in
the implementation moved) — per the major/minor/patch rule in `metel-docs-internal/internal/versioning.md`:
a spec change requires at least a minor bump; a patch must not touch language-visible
behaviour at all. Bump `metel-interpreter/Cargo.toml`'s `version` to match, in the same
commit as the changelog finalization.

**3. RFC state** —

```bash
python3 docs/rfcs/tools/rfc.py check --strict
```

Reports clean, with no warnings: on a pull request a due spec-block review or a scheduled
RFC that is still a draft is only a warning (metel-core#1510), so the release is where it is
enforced. Any RFC this release implements end-to-end moves to `4-implemented`
(`rfc.py transition <id> --to implemented`) rather than being left at `3-integrated` with
stale "Not yet implemented" spec callouts.

**3b. Architecture reviews current** — a stale `last_reviewed` is only a warning on a pull
request (metel-core#1417), so the release is where it is enforced:

```bash
python3 docs/architecture/tools/generate_architecture_evidence.py --core . --check --strict
```

Exits 0. Each warning names a requirement whose cited code changed after its recorded
review: reread the claim against the code and bump its `last_reviewed`, or fix the claim.
Do not tag with a warning outstanding.

**3c. No pending part left in this release** — a `> **Pending** metel-core#N` marker in the
Language Spec, or a fixture skipped with `skip = "pending: #N"`, says a part is not implemented
yet and an issue tracks it (metel-core#1418, #1514):

```bash
python3 docs/architecture/tools/check_architecture.py --release-gate $ARGUMENTS --core .
```

Exits 0. It fails while a marker or fixture cites an issue still open in `$ARGUMENTS`, an issue
with no milestone, a closed or missing issue, or one it could not verify (GitHub unreachable; run
it where `gh` is authenticated). For each: implement it (the marker leaves with the issue), move
the issue to a later milestone, or convert the part to a `Gap`/`Limitation` record. Do not tag
with a finding outstanding.

**3c-bis. Record reproductions current** — a gap or limitation record's executable reproduction
(`` ```metel repro=T0002 ``) says what its example does today. On a pull request a mismatch is only
a warning (the record lives in metel-docs, so the fix that outdates it cannot resolve it in the
same change), so the release is where it is enforced:

```bash
cargo build --release -p metel && python3 tools/check_record_repros.py --strict
```

Exits 0. A mismatch means the limitation was fixed or changed shape: resolve the record (with exit
evidence, and remove its `// limit:` marker), or update the reproduction. Do not tag with one
outstanding.

**3c-ter. Records do not overlap or contradict** — `record.py new` flags overlaps when a record is
created, but records also drift against each other and against the world afterwards (a tracking
issue closed, a pair acknowledged for a reason that no longer holds). On a pull request an
unacknowledged pair is only a warning, so the release is where it is enforced (PROC-DOCS-014):

```bash
python3 docs/architecture/tools/record.py check --strict
```

Exits 0. Resolve each finding in `metel-docs`: close or merge the duplicate record, correct the
one that contradicts a fact, or acknowledge the pair with a reason (`relates:`). Do not tag with
one outstanding.

**3d. Operations Specification current** — every requirement's cited assets exist and every
process asset is mapped (metel-core#1507). On a pull request an asset in another repository is
only a warning, so the release, with all four repositories checked out side by side, enforces it:

```bash
python3 docs/architecture/tools/check_operations.py --strict --workspace ..
```

Exits 0. Fix the asset or the specification; do not tag with a finding outstanding.

Also bump the spec's fixture-viewer ref to the tag being cut (metel-core#944): in the
`metel-docs` working tree, set `SPEC_FIXTURE_REF` in `rfcs/tools/rfc.py` to `$ARGUMENTS`,
run `python3 docs/rfcs/tools/rfc.py index --write-spec-origins`, and commit both on
`metel-docs main` — so every Formal-rules block's fixture `href` and inlined source
snapshot point at this release's tag, not `main`. This is the once-per-release move that
keeps `--check-drift` quiet between releases.

**3e. Every new rule is routed** — a rule the release adds to the spec runs, or names the issue
that will make it run (a Pending marker under the rule, or a `pending:` fixture), or is limited by
a record:

```bash
python3 tools/feature_matrix.py "$ARGUMENTS" --conformance --since <previous tag>
```

Exits 0. An unrouted rule gets a fixture, a `pending:` fixture and a Pending marker citing an
implementation issue (an implementation theme or Rewrite backlog), or a record. Gate 3c still
applies: a Pending marker may not cite an issue left open in this release.

**3f. Formal model current** (`Kind: spec`, and the spec stages of a mixed release) — every RFC
the release integrates that changes Metel-Core has its formal-model status written in the
integration report: sketched in the Rocq model, proved, or deferred with a reason and an issue
(RFC-0241 section 5.7). Do not tag with one missing.

**4. Docs submodule in lockstep** — bump the `docs` pointer to `metel-docs main`'s tip as
part of the release commit. This is the only time `main`'s pointer moves. Since
`metel-docs` is trunk-based, its `main` should already hold everything the changelog and
spec entries were written against; if it doesn't, something bypassed the pair rule.

**5. Spec correctness** — spot-check `docs/reference/spec.md` and its linked
sections against the behaviour actually being released, not an aspirational version of it.

**6. Internal docs** — `docs/architecture/architecture.md`,
`metel-frontend/docs/typechecker.md`, and `metel-interpreter/docs/evaluator.md` reflect
the pipeline, inference, construction, runtime, and builtin behaviour as it now is. Read
them against the release's diff, not from memory.

**7. Decision records** — every non-obvious architectural decision, reversal, or
workaround this release introduced has an ADR in
`docs/architecture/decisions/`. A
reversal especially: why a past decision stopped holding is the part that gets lost.

**8. Full suite green on the release commit** (for a `Kind: spec` release this is the
no-regression check: the implementation did not change, and nothing that ran stops running) — the per-PR gate ran per branch, but not
on this exact tree:

```bash
cd metel-interpreter && cargo test --release
cargo clippy --release --lib -- -W clippy::pedantic
```

Confirm by reading the `test result:` lines and a 0-warning clippy tail.

**9. Doc examples green** — `tools/check_doc_examples.py` reports clean:

```bash
cargo build --release -p metel
python3 tools/check_doc_examples.py --binary target/release/metel \
    README.md docs/getting-started/tutorials docs/reference/spec
```

Confirm by reading the CI job `doc-examples`'s result on the release commit rather than
re-running it locally, unless the submodule pointer just moved and CI hasn't caught up.

## Step 3 — Fix findings, then re-run

Every failing item gets fixed on its own issue branch through the normal per-PR flow —
a release does not license committing straight to `develop`. Then re-run the gate.

## Step 4 — Fast-forward and tag

```bash
git checkout main
git merge --ff-only develop
git push origin main
git tag -a $ARGUMENTS -m "$ARGUMENTS: <theme>"
git push origin $ARGUMENTS
```

There is no release merge commit. Because every issue branch is rebase-merged into
`develop`, its history is linear and `main` is by construction a prefix of it, and what a release contained is read
off the tags bracketing the range.

The tag is created on `main` after the fast-forward, never before, and its name must match
the version in the changelog and in `Cargo.toml`.

## Step 5 — Publish

Pushing the tag in Step 4 already triggers both of the following automatically
(`.github/workflows/release.yml`, metel-core#614 and #643) — nothing to do here but
verify they actually ran and succeeded:

1. A GitHub Release is created from the tag, with the body sourced directly from the
   changelog section just finalized — not regenerated separately. The changelog is the
   single source of truth for release notes. A release binary (`metel`, Linux x86_64)
   is attached alongside it.
2. `metel-website`'s `docs` pointer is bumped to this repo's own pinned `metel-docs`
   commit, its versioned docs snapshot cut, and the website built and deployed to
   staging (see `RELEASING.md`). Production promotion is still a deliberate manual
   step — review the staging URL and run `promote.yml`.

Lift the freeze on `develop` once both are confirmed green.

## Step 6 — Report

```
## $ARGUMENTS — released

**Range:** <prev-tag>..$ARGUMENTS (<N> commits)
**Gate:** integration session PASS + all release-gate items passed.

### Shipped
- #N: <title>
…

### RFCs reaching implemented
- RFC-NNNN: <title>
…

### Deferred out of this milestone
- #N: <title> → re-milestoned to <version>
…
```

## Notes

- Do not tag before `main` is pushed and verified — check the remote rather than trusting
  the push output, which has reported "Everything up-to-date" against a stale ref before.
- A patch release that turns out to contain a spec change is not a patch release; go back
  to gate item 2.
- If gaps surfaced that need design rather than a fix, prompt the user to run `/new-rfc`.
