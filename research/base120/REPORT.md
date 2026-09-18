# Base120 breadth wave

`semantic_review`: **pending** (author of this integration is not a
second reviewer; #9).

This wave places one Init-only Lean module per Base120 model so each
name has a typed inhabitant. Breadth before depth. Reviewer protocol:
[docs/protocols/BASE120_REVIEW_PROTOCOL.md](../../docs/protocols/BASE120_REVIEW_PROTOCOL.md).

## Object

Families `P`, `IN`, `CO`, `DE`, `RE`, `SY` — 20 modules each, 120 total.
Aggregator: `HummblFormalization/Base120.lean`.

Each module is:

- a two-constructor inductive (`base`, `transformed`)
- `deriving DecidableEq`
- `theorem X_is_defined : XConcept.base ≠ XConcept.transformed`

That constructor inequality is the admitted claim. The comment title
names the heuristic; the theorem does not encode it.

## Checks

- `lake build HummblFormalization.Base120`: elaborates all 120 stubs
- `python scripts/seed_lab/admit.py`: frozen statements + Init-only
  sorry gate; discovers `research/base120-*/admitted.json` and fails
  if Lean and json sets differ
- full-package Mathlib `lake build`: `not_run` (`research/MATHLIB_POLICY.md`)

## Not

Algebra of Thought, model-specific axioms, composite proofs, a shared
`World`, or a claim that a named heuristic is formalized.
