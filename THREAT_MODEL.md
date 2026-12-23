# hummbl-formalization — Trusted Base & Verification Limits

Version: v0.1.0 · Date: 2026-12-18 · Status: living document.
Graduated from the formalization room's desk draft v0.1.0 on
Reuben's ruling, 2026-12-20.

Modelled on `anthropics/rattle`'s `THREAT_MODEL.md`: one page, plain
about where verification stops. Gaps below are gathered from where
they live — the PR reviews and the room's passes of 2026-12-13/14.
The state snapshot in the draft was live-checked 2026-12-18
(main `a42beec1`); the repo has moved since, and the gap findings
below are living items: a new head does not by itself close a
finding, and closure of any specific finding is not asserted
unless a line says so.

## What a merged exhibit guarantees

Assuming the trusted base below is correct, a statement admitted to
the frozen registry on main has been:

- checked by the Lean kernel at the pinned toolchain, with its
  axioms enumerable via `#print axioms`;
- bound, since #86, to a live declaration — module, declaration
  name, and complete source statement — with a kernel verdict
  required, not merely a build pass.

That is all it guarantees. It does **not** guarantee that the frozen
statement says what its claims-index entry, README line, or PR
description says it says; that the model formalised is the system
deployed; or that an exhibit in an open PR is part of the verified
corpus at all.

## What is trusted

- **The Lean kernel and the pinned toolchain** — Lean v4.34.1,
  Mathlib / PhysLib at v4.34.1, Foundation at `611d57c`. Anything
  compiled off-pin is outside the guarantee until re-verified on
  the pin (see #85, below).
- **The admission machinery** — `scripts/seed_lab/` (`admit.py`,
  `external_check.py`, `statement_identity.py`) is ordinary Python,
  itself unverified. The kernel checks the proofs; these scripts
  decide what counts as the statement, the identity, and the
  admission. A bug there verifies the wrong thing cleanly.
- **The frozen registry and claims index** — `research/claims-index.json`
  and the frozen-statement records are data, maintained by the same
  process that writes the exhibits. Their fidelity to the Lean
  statements is a review obligation, not a theorem.
- **Reviewers** — Copilot and agent reviews inside PRs, and this
  room's passes. The vendor is not the verifier: an author's own
  verification report is a claim, not a check. Historically this
  repo ran with zero GitHub reviews (Dec 9 pass); reviews now exist
  on the exhibit stack, but no exhibit should be treated as
  independently verified on the strength of its author's report.
- **CI, at one remove** — check runs cannot be read through the
  Muse GitHub App in this room (403 / empty returns throughout).
  CI state cited here rests on reviewer reports inside PRs, not on
  a firsthand check-run read. That is a known blind spot, printed
  here rather than smoothed over.

## Where verification stops — known gaps

1. **Statement fidelity is a review obligation, not a proof.**
   The claims index has overstated frozen statements: #81 (two
   claims omitting essential restrictions — bounds/stock,
   matchedOutcome), #83 (two documentation claims inaccurate —
   gate strengthening vs passage transfer; prefix preservation).
   Low severity, same shape: the prose said more than the theorem.
2. **A frozen claim can be false as stated.** #80's fixed-point
   claim is false under order monotonicity alone; it needs bounded
   inflationary ascent (`n ≤ f n ≤ B`). The Lean statement, not the
   surrounding claim, is what was checked — and the claim is what
   travels.
3. **Freeze integrity has had high-severity holes.** #82's frozen
   theorem text omits the request value and the conclusion — a
   different cost claim could pass the identity check; the fix is
   to freeze the complete type and rehash. #84's fencing freeze is
   incomplete, and its exhibit carries a live bug: a stale release
   can remove a newer lease for the same holder. These are open-PR
   findings, not main-branch facts — which is itself the point:
   **an exhibit in an open PR is not verified corpus**, however
   complete its proofs look.
4. **The identity parser's limit was flagged on the PR that exists
   to close it.** #86 (merged 2026-12-14) binds frozen declarations
   and requires kernel verdicts; its last pre-merge review in this
   room's record (head `20b3a733`) carried a standing P1:
   `statement_identity.py`'s `declarations()` is not quotation- or
   scope-aware, so an identity could be satisfied by text that is
   not a live declaration, bypassing the axiom check. Whether the
   merged head closed that P1 is **not verified in this room's
   record** — it is printed here as an open question, not resolved
   by the merge.
5. **Toolchain drift voids the pin's guarantee.** #85's new module
   was compiled live on Lean 4.36.0, not the pinned v4.34.1, and
   its premise is contested: the Ashby import fix runs opposite to
   #60's deliberate move, and main still imports the form #85 calls
   obsolete (verified firsthand 2026-12-13). Until the import
   direction is ruled and the module re-verified on the pin, #85's
   build evidence does not count.
6. **Manifests can record acceptance nobody gave.** #90's manifest
   records semantic acceptance with no independent review, against
   the contract — and #90 sat `mergeable_state: dirty` with a
   conflict besides. A manifest entry is a claim about review, not
   review.
7. **Models are not the systems they model.** The governance
   exhibits (KillSwitch, Delegation, GovernanceGate, FencingLease —
   #82 / #84, open) formalise Init-state transition systems and
   trace properties. A proved exhibit would show the *model*
   behaves; it says nothing by itself about the deployed fleet, the
   bus runtime, or any running agent. Proof ≠ model ≠ reality.
8. **Stubs are not results.** Issue #47 (kernel Millennium stubs)
   and the other open issues (#54, #55) name intended work. A stub
   statement in the tree is a placeholder with a name, not a claim
   that anything has been proved about it — and names travel further
   than caveats.
9. **An approval on the face is not readiness.** #79 carried an
   approval-recommended review while sitting `mergeable_state:
   dirty` on a five-merges-stale base, its 18 PipelineAlgebra
   statements predating #86's identity regime. It was left dirty
   per Reuben's ruling 2026-12-14 ("I'll direct the fix myself").
   Since then the PR has been rebased outside this room — base
   `0e63b421`, head `2b233e58`, updated 2026-12-18, now `blocked`
   not dirty, and still two merges behind main. Whether the
   rebased head re-froze its statements under #86's binding and
   passed full re-verification is **not checked in this room's
   record** — the Dec 13 approval does not transfer to the new
   head, and neither does this page's earlier dirty finding. Both
   directions make the same point: read the head, not the history.

## The discipline this page exists to keep

- Verification artifacts bind to exact source: statement, identity,
  toolchain, head. Anything else is a claim about verification.
- A statement's reach is audited separately from its proof — prose,
  claims-index entries, and manifest records included.
- The trusted remainder is enumerable and printed: axioms via
  `#print axioms`, gaps via this page.
- Merges are Reuben's taps. This page authorises nothing.

## Open questions

- #86's identity-parser P1: closed by the merged head, or standing
  on main? (Needs a firsthand check of the merged code.)
- (Resolved 2026-12-20: this page graduated to the repo root on
  Reuben's ruling.)
