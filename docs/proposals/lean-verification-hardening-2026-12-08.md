# Proposal: Lean verification hardening (admission coverage, pin integrity, fork hygiene)

| Field | Value |
| --- | --- |
| Status | PARTIAL for formalization on `origin/main` `f2a27dcf` (2026-12-30): WP1–WP5 checkers are present and GitHub CI runs them; F10 / WP7 remains open because `docs/architecture/LEAN_TOOLCHAIN_POLICY.md` is absent; F5 / WP8 remains open because `.gitea/workflows/ci.yml` is still present (`__pycache__/` is already gitignored); arena-fork findings (F6–F9, F11) remain open |
| Date | 2026-12-08 |
| Author | `opencode` (session agent) |
| Scope | `hummbl-io/hummbl-formalization`; `hummbl-dev/lean-kernel-arena` (fork) |
| Artifact state | Findings measured against working trees: formalization at `73f24b6` (`origin/main`, re-measured in the fix worktree); arena fork at `origin/master` `ad73fa1` |
| Change authority | None implied. This document proposes; the operator decides. |

## Summary

The formalization repo's honesty machinery is unusually strong where it applies:
frozen statement hashes, negative tests, an axiom manifest, and external-kernel
replay. The weakness is that it applies to a listed subset of the library, and
the document that states the pins had drifted from the files it describes
(reconciled on main in #71; this branch adds the checker that keeps it honest). Separately, the arena fork's merged PR record no longer matches its
merged content, and its local branch carries superseded, unpushed work.

Nothing found is a soundness bug in a proof. The findings are about the
verification perimeter, the truth of the records, and reproducibility.

No P0 findings.

## Findings

| ID | Severity | Surface | Finding |
| --- | --- | --- | --- |
| F1 | P1 | formalization | Admission gate covers only part of the library (coverage checker added here) |
| F2 | P1 | formalization | `research/PINS.md` disagreed with `lean-toolchain` and `lake-manifest.json` (fixed on main in #71; checker added here) |
| F12 | P1 | formalization | `README.md` said Apache 2.0; `LICENSE` says proprietary, all rights reserved (summaries aligned here) |
| F6 | P1 | arena fork | Merged PR #1 title/body describe claim-drift tests; merged content is Nat-literal tests |
| F7 | P1 | arena fork | Local branch is stale/divergent, adds then deletes ~2,000 lines, has unpushed commits |
| F3 | P2 | formalization | Base120 is 120 files each proving only `base ≠ transformed` under doctrine-named headers |
| F4 | P2 | formalization | Axiom audit can be skipped by the manifest it audits (`axiom_inspection: not_run`; opt-out removed here) |
| F8 | P2 | arena fork | No `upstream` remote; sync with `leanprover/lean-kernel-arena` is manual |
| F9 | P2 | arena fork | `nat-lit-add-bad` depends on `debug.skipKernelTC` and elaborator internals |
| F10 | P2 | cross-repo | Three Lean versions in use (v4.29.1, v4.34.0-rc2, v4.34.1) with no policy |
| F11 | P2 | arena fork | `hummbl.repo.yaml` stub (purpose unresolved, `FAIL:wip`) rides a test branch |
| F5 | P3 | formalization | Local hygiene: `__pycache__/` is gitignored on current main; leftover `.gitea/workflows/ci.yml` remains |

### F1 (P1) — Admission gate coverage

`scripts/seed_lab/admit.py` audits six modules (`SeedLab`, `Transformations`,
`FieldCarrier`, `AshbyWissnerGross`, `InversionExhibit`, `CriticalLineExhibit`)
plus the Base120 family through its `CORE_MANIFESTS` list, and sorry-scans only
`Basic.lean` and `Base120.lean` through `SORRY_ONLY`. These are in no manifest:

- `HummblFormalization/Logic/*` (incl. `FoundationBridge`, which imports Foundation)
- `HummblFormalization/Linguistics/*` (incl. `AgreementGrammar`, which imports Mathlib)
- `HummblFormalization/Physics/*` (imports Physlib)
- `HummblFormalization/Tenable.lean`
- `HummblFormalization/Base120/BondingRules.lean`

Consequence: adding `sorry` to one of those files passes CI. `lake build`
accepts `sorry` with a warning; `admit.py` never reads the file
(CI runs it in the Seed Lab and build jobs).

Recommendation (implemented on this branch): an explicit admission-coverage
map. Every `.lean` file is either bound to a manifest or listed in
`research/admission-exemptions.json` with an owner, a reason, and a tracking
reference. A global forbidden-token scan over all `.lean` files (comments
stripped, reusing `admit.py`'s own scanner) runs independently of manifests.

### F2 (P1) — Pin document drift

| Pin | Document said | File says |
| --- | --- | --- |
| Lean toolchain | `v4.34.0-rc2` (`research/PINS.md`) | `v4.34.1` (`lean-toolchain`) |
| Mathlib | `inputRev` = rev `8fa28a0…` | `inputRev` = `v4.34.1`, rev `d13f23b…` (`lake-manifest.json`) |

`PINS.md` is the document whose whole purpose is "what we actually check".
Nothing compared it to the files, so it went stale silently until the main
branch reconciled it in PR #71.

Recommendation (implemented on this branch): `scripts/check_pins.py` reads
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json` and requires
PINS.md to state the Lean pin and every direct dependency's `inputRev` and
`rev`, with negative self-tests. The document keeps its prose and provenance;
the check is one-directional (the document may say more than the files,
never less).

### F12 (P1) — License claim mismatch

`README.md:68` states "Apache 2.0 — see LICENSE". `LICENSE` reads
"Copyright (c) 2026 Reuben Bowlby. All rights reserved… proprietary and
confidential", consistent with commit `220484a` ("proprietary license;
transfer copyright"). One of the two is wrong. Under
`claim-honesty-protocol.md` this is a load-bearing public claim with a
contradicting primary source.

Recommendation (implemented on this branch): the README and SECURITY summaries
now match `LICENSE` (proprietary, all rights reserved). If a different license
is intended, `LICENSE` must change first — that is an owner decision, and the
summaries follow it.

### F6 (P1) — Merged PR record vs merged content

PR #1 is titled "test: claim-drift and proof-swap reject cases for
lean4export" and its body contains a verification table for those three tests.
The merged squash `ad73fa1` contains only Nat-literal tests
(`nat-lit-add-bad.lean`, `nat-lit-add-bad.yaml`, `nat-lit-add.yaml`,
`nat-lit-arith.lean`, `nat-lit-ble.yaml`, `nat-lit-sub.yaml`). The artifact was
replaced mid-PR; title and headline were never re-checked against it.

Recommendation: correct the record (edit the merged PR title/body or post a
correction comment naming `ad73fa1`), and adopt the rule that a PR whose
artifact changes materially gets its title/body re-verified before merge.

### F7 (P1) — Stale local branch

`tests/claim-drift-rejects` is 3 commits ahead of `origin/master`:

- `ce8c173` adds hand-mutated NDJSON exports (~2,000 lines)
- `18cf7e0` deletes them again and instead edits `tutorial/Tutorial.lean`
- `77d88df` commits a `hummbl.repo.yaml` stub (not on any remote)

`origin/master` received a squashed `ad73fa1` instead, so the branch can never
fast-forward and its content duplicates, differently, work already merged.
Left in place, a future session can resurrect the superseded exports.

Recommendation: after confirming the merged tests cover the intent, delete or
archive the branch and reset local `master`. Deletion is destructive and needs
the operator's explicit approval of the exact branch.

### F3 (P2) — Base120 stub semantics

Each of the 120 `Base120_*.lean` files declares a two-constructor inductive
named after a doctrine (`Base120_CO1.lean:1-2` "Synergy Principle") and proves
`CO1Concept.base ≠ CO1Concept.transformed` by `decide`
(`Base120_CO1.lean:8-15`). The per-file docstring says "Formal representation
of Synergy Principle"; the theorem proves only that two constructors differ.
The README is honest that these are stubs; the files are not.

Recommendation: put the same scope sentence in every generated file header
(or rename to `*_Stub`), and add a test asserting the scope line is present.

### F4 (P2) — Self-skippable axiom audit

admit.py:11 and admit.py:410-411 skip the `#print axioms` stage when the
manifest itself declares `"axiom_inspection": "not_run"`. No manifest uses it
today (checked), but the audited artifact controls whether the audit runs.

Recommendation (implemented on this branch): the field is refused outright. A
manifest carrying `axiom_inspection` fails admission, and a negative test in
`admit.py` asserts that rejection on every run.

### F8/F9/F10/F11/F5 (P2-P3)

- F8: `git remote` in the fork lists only `origin`. Add `upstream` and fetch.
- F9: `tests/other/nat-lit-add-bad.lean` (on `origin/master`) injects a bad
  declaration via `debug.skipKernelTC` + `addDecl` under
  `tests/lean-toolchain` v4.29.1. On a toolchain bump this fails as a build
  error, not as a checker verdict. Prefer a checked-in static export for the
  reject case, or add a smoke job that builds it under the pin.
- F10: v4.29.1 (arena tests), v4.34.0-rc2 (origin of the reject exports),
  v4.34.1 (formalization) coexist. Document which cross-version evidence is
  admissible.
- F11: `hummbl.repo.yaml` declares `purpose: unresolved`, `status: dormant`,
  `index_verdict: FAIL:wip`. Registration is fine; carrying it on a test branch
  is scope creep. Land it separately or drop it.
- F5: `__pycache__/` is now in `.gitignore` on current main. A search of this
  tree found no `test_site_build` source and no tracked orphan `.pyc`. A
  `.gitea/workflows/ci.yml` file remains from the decommissioned host.
  GitHub CI already runs the Gitea jobs (`unittest`, `admit.py`, and
  docs-layout) and additional checkers. Removing `.gitea/workflows/ci.yml`
  is still the remaining hygiene step, and it has not been done in this
  refresh.

## Work packages

Each package is independently reviewable. Acceptance criteria are runnable.

### WP1 — Repo-wide admission coverage (F1)

- New `scripts/seed_lab/coverage_check.py`: walks `HummblFormalization/**/*.lean`,
  requires each file to be in a manifest or in an explicit exemption table
  (reason + owner + issue). Exit 1 on an unlisted file.
- Global token scan over all `.lean` files (comments stripped) for
  `sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, `partial`, `unsafe`.
- CI job runs both.
- Acceptance: `python scripts/seed_lab/coverage_check.py` exits 0 on the current
  tree after exemptions are filled; planting `sorry` in an exempt-but-scanned
  file exits 1; adding a new unlisted module exits 1.

### WP2 — Pin consistency (F2)

- `scripts/check_pins.py` compares `lean-toolchain` and each direct require's
  manifest `inputRev`/`rev` against the claims in `PINS.md` prose.
- Acceptance: checker exits 0 on the tree; perturbing one value exits 1; CI runs it.

### WP3 — License truth (F12)

- `scripts/check_license.py` requires the `## License` summaries in `README.md`
  and `SECURITY.md` to name the same license family as `LICENSE`.
- Acceptance: checker exits 0; a summary naming another family exits 1; CI runs it.

### WP4 — Base120 scope honesty (F3)

- Every `Base120_*.lean` header states the stub scope, and `admit.py` refuses a family file without the marker.
- Acceptance: `python scripts/seed_lab/admit.py --static-only` exits 0; overriding the marker exits 1.

### WP5 — Axiom audit hardening (F4)

- `axiom_inspection` is refused by `admit.py`; the axiom stage can no longer be switched off by the manifest.
- Acceptance: `python scripts/seed_lab/admit.py --static-only` exits 0 and its negative test asserts the rejection.

### WP6 — Fork bookkeeping (F6, F7, F8, F11)

- Add `upstream` remote and fetch.
- Correct PR #1's record.
- With operator approval, delete `tests/claim-drift-rejects` and reset `master`;
  decide where `hummbl.repo.yaml` lands.
- Acceptance: `git remote -v` shows upstream; `git status` clean; no local branch
  contains unmerged duplicate work; PR #1's title/body match `ad73fa1`.

### WP7 — Toolchain policy and test portability (F9, F10)

- `docs/architecture/LEAN_TOOLCHAIN_POLICY.md`: allowed versions per surface,
  admissibility of cross-version evidence, bump checklist.
- Replace or guard the `debug.skipKernelTC` test.
- Acceptance: policy doc exists and is linked from README; `lka.py build-test`
  for the nat-lit tests succeeds under the pinned toolchain, and a version bump
  fails in that step with a named test, not inside a checker run.

### WP8 — Hygiene (F5)

- Add `__pycache__/` to `.gitignore` (already present on current main), confirm
  the orphan `.pyc` is absent, and remove `.gitea/` only after exact-target
  approval. `.gitea/workflows/ci.yml` is still present.
- Acceptance: `git status --short` shows only intended files.

## Sequencing

1. WP2 and WP3 (mechanical, small, immediate truth fixes).
2. WP1 (largest value; touches CI).
3. WP4, WP5 (manifest discipline).
4. WP6 (independent; fork only).
5. WP7, WP8.

## Non-goals

- No change to upstream `leanprover/lean-kernel-arena` code.
- No Mathlib or Lean version bump as part of this proposal; WP7 only documents policy.
- No re-export of existing NDJSON test assets.
- No deletion of any branch, file, or directory without explicit operator approval.
- No change to fleet governance rules.

## Review and merge gate

Per `cross-check-protocol.md`, this is consequential (governance-adjacent CI and
verification surfaces). Proposed route, to be locked before edits begin:

- Requested reviewer: an eligible independent peer (proposed `codex`).
- Fallback: `claude-code` if scope-fit and quota available; otherwise operator waiver.
- Fallback trigger: no response within one active turn or 4 hours, whichever is earlier.
- Artifact binding: this file's path + content hash at review time; each work package
  gets its own PR against the current `head` SHA.
