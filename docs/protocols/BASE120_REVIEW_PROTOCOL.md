# Base120 Formalization: Peer Review Protocol

This document establishes the strict acceptance criteria for the Base120
formalization pull requests. It is intended for autonomous peer reviewers
to ensure focused, high-signal reviews.

## Objective

The goal of the current formalization wave is to establish a
**mechanically verified semantic anchor** for all 120 HUMMBL mental
models. We are intentionally establishing *breadth* before *depth*.

## In Scope (Strict Acceptance Criteria)

Reviewers MUST verify the following before approving the pull request:

1. **Compilation:** `lake build HummblFormalization.Base120` elaborates
   every `HummblFormalization/Base120_*.lean` module with no errors.
   The aggregator `HummblFormalization/Base120.lean` must import all of
   them. Root `HummblFormalization.lean` must import the aggregator.
2. **Forbidden Keywords:** The use of `sorry`, `axiom`, or `partial` is
   strictly forbidden. The proofs must be genuinely verified by the Lean
   kernel.
3. **Tracking Schema:** The tracking manifests
   (`research/base120-*/admitted.json`) must strictly conform to
   `seed-lab.admitted.v0.2`. A manifest without a Lean file, or a Lean
   file without a manifest, is a failure.
4. **Hash Integrity:** The SHA-256 hash in the tracking manifest must
   precisely match the raw UTF-8 string of the target theorem.
5. **Mechanical Verification:** Running `python scripts/seed_lab/admit.py`
   must pass, verifying the frozen statements against the codebase.

## Out of Scope (Do Not Block PR)

Reviewers MUST NOT block the pull request for the following reasons:

1. **Epistemological Debate:** Do not debate whether
   `base ≠ transformed` is the "most accurate" or "deepest" way to
   represent a given cognitive model. These definitions are minimal
   structural stubs by design.
2. **Axiomatic Depth:** Do not request additional axioms, definitions, or
   composite proofs. The deepening of specific models (the "Algebra of
   Thought") is reserved for subsequent implementation waves governed by
   [`BASE120_DEEPENING_PROTOCOL.md`](BASE120_DEEPENING_PROTOCOL.md).

## Reviewer Instructions

If the PR meets all "In Scope" criteria, approve the PR with the
following message:

> Mechanical verification complete. Lean 4 compilation passed. Tracking
> schema v0.2 verified. Approved for semantic anchoring.
