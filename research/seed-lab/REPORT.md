# Seed Lab v0.1 pilot report

Issue: [#5](https://github.com/hummbl-io/hummbl-formalization/issues/5)
Module: `HummblFormalization/SeedLab.lean`
`semantic_review`: **pending** (not admitted as doctrine)

This is a Composition/Decomposition **pilot on labeled binary trees**,
not a formalization of HUMMBL Transformation algebra.

## Candidates (6, not padded)

| Id | Parent | Rule | Formal result | Theorem |
|---|---|---|---|---|
| seed-v0.1-cd-lossless | — | construction-first | proved | `decompose_compose` |
| seed-v0.1-cd-flatten-collision | lossless | counterexample-first | proved | `flatten_collision` |
| seed-v0.1-cd-no-exact-reconstruction | collision | obstruction | **refuted** (exact reconstruction) | `no_exact_reconstruction` |
| seed-v0.1-cd-repair-leafEq | obstruction | weaken equivalence | proved | `reconstruction_up_to_leafEq` |
| seed-v0.1-cd-repair-rightSpine | obstruction | restrict domain | proved | `fromLeaves_flatten_of_rightSpine` |
| seed-v0.1-cd-frontier-preserveShape | obstruction | preserve metadata | unresolved | `Frontier.preserveShape` |

Lineage is frozen in `research/seed-lab/candidates.jsonl`. The refutation
was not rewritten into a weaker success; repairs are separate ids.

## What information each guarantee needs

- **Lossless compose/decompose:** the node. Leaves have no children
  (`decompose (leaf n) = none`).
- **Exact tree recovery from `flatten`:** impossible. `((0,1),2)` and
  `(0,(1,2))` share `[0,1,2]`.
- **Leaf-sequence recovery:** keep the list; drop shape. `fromLeaves`
  builds a right spine. Empty list is `none` (no invented leaf).
- **Identical-tree recovery on a restricted domain:** keep the
  right-spine assumption. `leftAssoc` is a counterexample to
  `isRightSpine`.
- **Identical-tree recovery on all trees:** needs extra shape metadata.
  That is the open frontier.

## Checks

- `lean` 4.34.0-rc2 on `HummblFormalization/SeedLab.lean`: exit 0
- `python scripts/seed_lab/admit.py`: frozen statements, hashes,
  no `sorry`/`axiom`/`partial`/`unsafe` in code; negative tests for
  altered claims, stale hashes, and planted `sorry`
- `lake build HummblFormalization.SeedLab`: exit 0 (Init only; Mathlib
  git pins cloned, not compiled)
- full-package `lake build` (Mathlib oleans for McShea / Ashby–WG): `not_run`

## Costs

- Authoring: one Seed Lab module, contract, admit/generate scripts
- Checking Seed Lab (no Mathlib): seconds on the pinned toolchain
- Cold `lake build` with Mathlib: not measured here (`not_run`)

## Next bounded experiment

Implement `Frontier.preserveShape`: a `Shape` pack/unpack such that
`unpack (pack t) = some t`, as a **new** candidate with parent
`seed-v0.1-cd-no-exact-reconstruction`. Do not edit
`no_exact_reconstruction` in place.

No novelty or model-performance claim is made.
