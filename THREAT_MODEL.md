# hummbl-formalization — Trusted Base & Verification Limits

Version: v0.2.0 · Date: 2026-12-25 · Status: living document.
Graduated from the formalization room's desk draft v0.1.0 on
Reuben's ruling, 2026-12-20; refreshed in v0.2.0 following the Issue #133
firsthand audit of `statement_identity.py` and `main` (`55ff34a`).

Modelled on `anthropics/rattle`'s `THREAT_MODEL.md`: one page, plain
about where verification stops. Historical gap findings from the
2026-12-13/14 review passes (`v0.1.0`, `main` `a42beec1`) are retained
below with explicit resolution status where firsthand-verified against
`main` (`55ff34a`); a new head does not by itself close a finding, and
closure is asserted only where verified directly against current files.

## What a merged exhibit guarantees

Assuming the trusted base below is correct, a statement admitted to
the frozen registry on `main` (`150` manifests = `30` core modules +
`120` Base120 stubs; `503` frozen statements at `55ff34a`) has been:

- checked by the Lean kernel at the pinned toolchain (`leanprover/lean4:v4.34.1`),
  with its axioms enumerable via `#print axioms` (core modules);
- bound, since #86, to a live declaration — module, declaration
  name, and complete source statement — with a kernel verdict
  required, not merely a build pass;
- for Init-only modules built in CI's `External kernel check` job,
  exported via pinned `lean4export` and replayed through four kernels
  (`leanchecker`, `nanoda`, `sokonanoda`, and the arena official
  kernel checker, all pinned in `research/PINS.md` and run in
  `--aggregate` mode since #116).

That is all it guarantees. It does **not** guarantee that the frozen
statement says what its claims-index entry, README line, or PR
description says it says; that the model formalised is the system
deployed; or that an exhibit in an open PR is part of the verified
corpus at all.

## What is trusted

- **The Lean kernel and the pinned toolchain** — Lean v4.34.1,
  Mathlib / PhysLib at v4.34.1, Foundation at `611d57c`, plus pinned
  external-checker commits (`nanoda`, `sokonanoda`, `lean4export`,
  `lean-kernel-arena` official checker) enforced by
  `scripts/check_pins.py`. Anything compiled off-pin is outside the
  guarantee until re-verified on the pin.
- **The admission machinery** — `scripts/seed_lab/` (`admit.py`,
  `external_check.py`, `statement_identity.py`, `coverage_check.py`) is
  ordinary stdlib-only Python, itself unverified. The kernel checks the
  proofs; these scripts decide what counts as the statement, the
  identity, and the admission. A bug there verifies the wrong thing
  cleanly.
- **The frozen registry and claims index** — `research/claims-index.json`
  and the frozen-statement records are data, maintained by the same
  process that writes the exhibits. Their fidelity to the Lean
  statements is a review obligation, not a theorem.
- **Reviewers** — Copilot, CodeRabbit, and cross-lineage fleet reviews.
  The vendor is not the verifier: an author's own verification report is
  a claim, not a check. No exhibit should be treated as independently
  verified on the strength of its author's report alone.
- **Executable conformance fixtures** — `tests/conformance/` emits
  deterministic Lean trace fixtures (`KillSwitch`, `CostGovernor`,
  `Idempotency`, `PositionalNumeral`, `Window`) and `tests/policy_languages/`
  cross-checks `KillSwitch` against TLA+, Cedar, Dafny, and Rego. These
  verify *agreement on tested cases* only, with intentional divergences
  documented in `manual_comparison_deltas`.

## Where verification stops — known gaps

1. **Statement fidelity is a review obligation, not a proof (standing).**
   The claims index has overstated frozen statements in review (#81,
   #83 — both edited prior to merge). Prose can always claim more than
   the Lean hypotheses support; keeping them aligned remains a human and
   cross-lineage review obligation.
2. **A frozen claim can be false as stated (standing).**
   #80's fixed-point claim initially needed bounded inflationary ascent
   (`n <= f n <= B`) before merging. The Lean statement, not the
   surrounding claim, is what the kernel checks — and the claim is what
   travels.
3. **Freeze integrity & open PRs (#102 closed; #84 still open).**
   #82's incomplete freeze was re-frozen before merge, and Issue #102
   (depth-0 `let`/`have` bindings truncating theorem signatures before
   the conclusion) was fixed in `statement_identity.py` with regression
   tests in `tests/test_verification.py`. #84 remains an open PR — **an
   exhibit in an open PR is not verified corpus**, however complete its
   proofs look.
4. **Layout-parser boundaries in `statement_identity.py` (#86 P1 resolved in #133; residual boundaries documented).**
   Firsthand audit at `55ff34a` (Issue #133) confirmed that #86's
   pre-merge quotation-awareness P1 was **still open on `main`**:
   `code_mask()` masked comments, strings, raw strings, char literals,
   and guillemets, but did not mask Lean syntax quotations
   (`` `(command| ...) `` / `` `(...) ``), allowing column-0 `theorem`
   text inside a macro quotation to spoof a declaration. The audit also
   found dotted `namespace`/`end` scope-stack mismatches, `mutual ... end`
   popping the enclosing namespace, `namespace ... in` scope leaks,
   column-0 `where`/`|`/`termination_by`/`decreasing_by` continuations
   omitted from `def Frontier.*` hashes, multiline scope headers
   (`namespace`/`section`/`end`) and segmented named sections (`section A.B`),
   nested interpolated strings (`s!"{")"}"`) inside syntax quotations,
   comment masking inside quotations when `hide_literals=False`, and
   adjacent primed identifiers (`x'=y'` / `(x',y')`) corrupted by the
   char-literal regex. All defects were fixed and covered by negative
   tests in #133. **Residual boundaries (fail-closed by design):**
   `statement_identity.py` remains a column-0 layout scanner; indented
   scope commands (`namespace`/`section`/`mutual`/`end`), indented
   declarations, `private`/`protected`/same-line-attribute `@[...]`
   theorems, and equation-compiler theorems without a depth-0 `:=`
   (including those followed by `where`) are rejected or not extracted
   (causing `admit.py` to reject any manifest attempting to bind them).
5. **Toolchain drift voids the pin's guarantee (standing principle; #85 resolved).**
   #85's off-pin v4.36.0 concern was resolved before merge by
   re-verifying on pinned `v4.34.1`, and `scripts/check_pins.py` enforces
   agreement between `lean-toolchain`, `lake-manifest.json`, and
   `research/PINS.md`. Off-pin build receipts still do not count.
6. **Manifests can record acceptance nobody gave (standing; Issue #105 open).**
   #90 merged with `semantic_review: pending`, but firsthand inspection
   at `55ff34a` confirms **five inherited core manifests** still carry
   top-level `semantic_review: accepted` (`ashby-wg`, `field-carrier`,
   `inversion-exhibit`, `seed-lab`, `transformations`), tracked in open
   Issue #105. A manifest entry is a claim about review, not review.
7. **Models are not the systems they model (standing).**
   The governance exhibits (`KillSwitch`, `CostGovernor`, `Delegation`,
   `GovernanceGate`, `CapabilityLattice`, `AuditTrail`, `ProvenanceLedger`,
   `ContractCompat`, `GovernanceCompose`, and open #84's Wave 4 exhibits)
   formalise Init-only transition systems. Proof != model != deployed
   runtime; conformance trace bridges narrow this gap only on tested
   scenarios (tracked in #130).
8. **Stubs are not results (standing).**
   All 120 `Base120_*.lean` files prove only `base != transformed`
   (deepening protocol & pilot tracked in #131), and open issues (#47,
   #54, #55) name intended or orphaned work. A stub or issue title is
   never a checked result.
9. **An approval on a stale head is not readiness (standing principle).**
   #79 was closed and superseded by #110 (`PipelineAlgebra`); any review
   acceptance binds strictly to the exact reviewed commit SHA, never to
   rebased or subsequently mutated heads.
10. **Exempted modules sit outside frozen manifests (standing; Issue #132 open).**
    `15` `.lean` modules listed in `research/admission-exemptions.json`
    (`Base120.lean`, `Base120/BondingRules.lean`, `Basic.lean`,
    `Tenable.lean`, `Logic/*`, `Linguistics/*`, `Physics/*`) are scanned
    for forbidden tokens by `coverage_check.py`, but have no frozen
    statement manifests or manifest-bound `#print axioms` checks yet
    (Init-only graduation tracked in #132).

## The discipline this page exists to keep

- Verification artifacts bind to exact source: statement, identity,
  toolchain, head. Anything else is a claim about verification.
- A statement's reach is audited separately from its proof — prose,
  claims-index entries, and manifest records included.
- The trusted remainder is enumerable and printed: axioms via
  `#print axioms`, exemptions via `research/admission-exemptions.json`,
  and gaps via this page.
- Merges are Reuben's taps. This page authorises nothing.

## Open questions

- *(Resolved 2026-12-25, Issue #133)* #86's identity-parser quotation
  P1 was verified still open on `main` (`55ff34a`) and closed together
  with dotted `namespace`/`end`, `mutual`, `namespace ... in`,
  `Frontier.*` `where`, and primed-identifier char-masking fixes.
- *(Resolved 2026-12-20)* This page graduated to the repo root on
  Reuben's ruling.
- **Issue #105**: Should the five inherited manifests with top-level
  `semantic_review: accepted` be explicitly grandfathered with provenance
  or reset to `pending` pending independent review?
- **Issue #132 / exemptions**: Timeline for graduating the 15 exempted
  modules (starting with Init-only `Tenable.lean`, `BondingRules.lean`,
  and `Basic.lean`) into frozen manifests.
