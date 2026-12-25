# Base120 Formalization: Model Deepening Protocol

This document ratifies the acceptance criteria for pull requests that deepen
individual HUMMBL Base120 models beyond the breadth-wave structural stubs. It
sits alongside [`BASE120_REVIEW_PROTOCOL.md`](BASE120_REVIEW_PROTOCOL.md)
(which governs the 120 breadth-wave stubs) and promotes the eight-point rule
proposed and reviewed in
[`docs/research/2026-12-23-base120-model-semantics-prior-art.md`](../research/2026-12-23-base120-model-semantics-prior-art.md)
(Section 3, including the 2026-12-24 non-author review corrections from PR #113).

## Objective and Relationship to Breadth-Wave Stubs

The breadth wave established 120 Init-only structural stubs
(`HummblFormalization/Base120_*.lean`, each proving `base ≠ transformed`) and
120 frozen admission manifests (`research/base120-*/admitted.json`). Those
stubs remain untouched under Claim Freeze (`research/seed-lab/CONTRACT.md`).

Deepening waves replace prose-only coverage with **conditional formal
semantics**: typed carriers, procedures, success theorems, failure limits, and
needed-hypothesis witnesses for individual Base120 models. Deepened modules
sit **beside** the stubs under `HummblFormalization/Base120/Semantics/` and
link back to their stub's admitted statement via `parent_ids`.

**PR granularity:** Land **one PR per deepened model** (or an explicit
strongly-coupled pair such as IN8/IN6 when one formalization directly binds
another). Do not bundle unrelated models into a single PR.

## The Eight-Point Acceptance Rule

Every deepened Base120 model PR MUST satisfy all eight criteria below:

### 1. Binding

Cite the exact Base120 registry definition and the operator steps and pitfalls
being formalized:

- Record the repository commit SHA and git blob hash for each cited registry or
  operator source file (and, when quoting a public surface, the URL and access
  date).
- When citing private operator text in this public repository, paraphrase the
  steps and pitfalls and cite the source by commit and blob hash so reviewers
  with repository access can verify every reading without leaking private text.

### 2. Carrier

Define a typed mathematical or computational structure with a non-trivial
operation on it — **never** a two-constructor enumeration or degenerate marker
type.

### 3. Success Theorem

Prove that under stated hypotheses, the formal procedure achieves its stated
aim:

- Hypotheses MUST NOT restate or trivially unpack the conclusion.
- Per [`MISSION.md`](../../MISSION.md), theorems with unused hypotheses or
  tautologies that merely project a hypothesis field do not satisfy this rule
  (for example, assuming "every local optimum is global" and concluding that a
  stopped local optimum is global is a corollary, not a success theorem).

### 4. Limit

Prove at least one limit theorem or concrete counterexample demonstrating where
the procedure fails outside its hypotheses (modeling the operator's documented
pitfalls):

- Explicitly label whether each limit result is a **general theorem** (over an
  arbitrary domain/size) or a **concrete worked finite example** (such as a
  specific 2- or 3-element witness). Do not describe a single finite example as
  a general theorem in module headers, `research/claims-index.json`, or PR
  prose.

### 5. Needed Hypotheses

For each load-bearing hypothesis of the success theorem, provide a Lean-checked
witness (theorem or counterexample) showing that dropping that hypothesis makes
the conclusion fail:

- Every main precondition of the success theorem must earn its place.
- Example: if a superadditivity success theorem requires both superadditivity
  and `v [] = 0`, provide witnesses showing failure when superadditivity fails
  and when `v [] = 0` fails.

### 6. Scope ("What this is not")

Include an explicit **"What this is not"** section in the module header that:

- Names every formal simplification (e.g., deterministic vs. stochastic model,
  lists vs. sets, finite witness vs. general theorem, minimal vs. classical
  logic).
- Lists operator pitfalls or stopping criteria that are **not** formalized.
- Explicitly leaves all empirical questions open.

### 7. Admission, Claim Freeze, and Wiring

Satisfy every gate required by
[`research/seed-lab/CONTRACT.md`](../../research/seed-lab/CONTRACT.md) and the
repository's CI suite:

- **Stub preservation (Claim Freeze):** Do NOT modify the existing stub file
  (`HummblFormalization/Base120_<CODE>.lean`) or its admitted manifest
  (`research/base120-<code-lower>/admitted.json`).
- **Frozen manifest:** Add a new `seed-lab.admitted.v0.2` manifest outside the
  `research/base120-*/admitted.json` stub-discovery glob (e.g.,
  `research/semantics-<code-lower>/admitted.json`) with
  `"statement_identity": "statement-identity.v0.2"`. (`scripts/seed_lab/admit.py`
  reserves `research/base120-*/admitted.json` exclusively for top-level
  `HummblFormalization/Base120_*.lean` breadth-wave stubs.)
- **Parent lineage:** Every candidate statement record in the deepened manifest
  MUST include `"parent_ids": ["base120-<code-lower>-defined"]` (pointing to
  the exact stub statement `id` in `research/base120-<code-lower>/admitted.json`).
- **Forbidden tokens:** Zero `sorry`, `admit`, `axiom`, `partial`, `unsafe`,
  `sorryAx`, or `native_decide` anywhere in the module.
- **Claims index:** Every statement's `bibliography_claim_id` MUST resolve to
  accurate, scope-honest prose in `research/claims-index.json` (`TBD` is
  rejected).
- **Live axiom manifest:** Every statement's `axioms` field MUST match a live
  `#print axioms` verdict under the toolchain pinned in `lean-toolchain`, with
  zero `sorryAx`.
- **Semantic review:** `semantic_review` MUST stay `"pending"` in the authoring
  PR until an independent non-author reviewer (different model lineage under
  fleet practice) verifies that each Lean statement faithfully matches its
  `claims-index.json` prose.
- **Repository wiring:**
  - Import the module in `HummblFormalization.lean`.
  - Register it in `CORE_MANIFESTS` in `scripts/seed_lab/admit.py`.
  - Register it in `MODULES` in `scripts/seed_lab/external_check.py`.
  - Prefer **Init-only** imports (plus existing Init-only repository modules
    such as `Logic/*` or `RecursionExhibit`) so the module builds in the hosted
    Init-only CI jobs. When Init-only, add the module to `Lake build Init-only
    modules` in both `seedlab` and `external-check` jobs of
    `.github/workflows/lean_action_ci.yml`. If Mathlib or another external
    package is strictly required, justify that dependency explicitly in the PR
    body and scope header.

### 8. No Benefit Claim

The theorems characterize a specific formal reading of a heuristic — nothing
more. Neither the Lean docstrings, `research/claims-index.json`, nor PR prose
may claim that Base120 or the deepened model improves human or agent
decision-making, or assert empirical validity.

## Reviewer Checklist (Blocking Criteria)

Reviewers MUST block a deepening PR if **any** of the following fails:

1. **Mechanical gates fail:**
   - `lake build <Module>` fails under the pinned `lean-toolchain` or produces
     warnings.
   - `python3 -m unittest discover -s tests` fails.
   - `python3 scripts/seed_lab/admit.py --require-module <Module>` fails
     (including live `#print axioms` verification).
   - `python3 scripts/seed_lab/coverage_check.py`,
     `python3 scripts/docs-layout-check.py --check`,
     `python3 scripts/check_pins.py`, or `python3 scripts/check_license.py`
     fails.
   - External kernel verification (`leanchecker` / `nanoda` / `sokonanoda` /
     arena `kernel`) rejects the module's export.
2. **Tautology or hypothesis-unpacking:** The declared success theorem merely
   projects or restates its own hypothesis, or carries unused hypotheses.
3. **Missing limit or needed-hypothesis witness:** The PR lacks a limit/pitfall
   result, or omits a failure witness for a load-bearing hypothesis of the
   success theorem.
4. **Overstated prose or unlabelled finite examples:** A concrete worked
   example is presented as a general theorem, or `claims-index.json` omits
   conditions present in the Lean statement.
5. **Claim-freeze violation:** The corresponding breadth-wave stub file or its
   `research/base120-*/admitted.json` manifest was altered, or `parent_ids`
   does not link to the stub statement ID.
6. **Unreviewed semantic promotion or empirical claim:** `semantic_review` is
   set to `"accepted"` by the author, or the PR makes empirical decision-benefit
   or novelty claims.

## Reference Pilot and Rollout Notes

The six-model pilot in
[`docs/research/2026-12-23-base120-model-semantics-prior-art.md`](../research/2026-12-23-base120-model-semantics-prior-art.md)
(P15, IN8 with IN6, CO1, DE1, RE1, SY7) illustrates this protocol in practice.
Before opening individual deepening PRs from that pilot, authors must close the
gaps already recorded in Section 4 and Section 6 of that note:

- **CO1:** Add the Lean witness showing `v [] = 0` is needed (Point 5) and
  label two-part worked examples accurately.
- **DE1:** Generalize `root_depends_on_question_order` beyond a single
  two-cause instance (or explicitly scope any finite witnesses).
- **RE1:** Replace `stopped_is_global` with a structural landscape condition
  (e.g., unimodal/single-peak ascent) that does not restate the conclusion
  (Point 3).
- **SY7:** Generalize lock-in to a lead-threshold model and prove both order
  dependence and non-lock-in below threshold.
- **All six models:** Pass live admission, `parent_ids` stub linkage,
  `claims-index.json` allocation, external kernel checks, and independent
  cross-lineage semantic review.
