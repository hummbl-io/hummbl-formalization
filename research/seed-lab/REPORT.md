# Seed Lab v0.1 / issue-wave report

`semantic_review`: **accepted** — `research/semantic-review-2026-09-20.md`
(non-author review; #9 discharged for this wave)

This is a Composition/Decomposition **pilot on labeled binary trees**,
not a formalization of HUMMBL Transformation algebra.

## Candidates

| Id | Parent | Formal result | Theorem |
|---|---|---|---|
| seed-v0.1-cd-lossless | — | proved | `decompose_compose` |
| seed-v0.1-cd-flatten-collision | lossless | proved | `flatten_collision` |
| seed-v0.1-cd-no-exact-reconstruction | collision | **refuted** (exact reconstruction) | `no_exact_reconstruction` |
| seed-v0.1-cd-repair-leafEq | obstruction | proved | `reconstruction_up_to_leafEq` |
| seed-v0.1-cd-repair-rightSpine | obstruction | proved | `fromLeaves_flatten_of_rightSpine` |
| seed-v0.1-cd-frontier-preserveShape | obstruction | unresolved (frozen existential record; inhabited by descendant `unpack_pack`) | `Frontier.preserveShape` |
| seed-v0.1-cd-repair-preserveShape | obstruction | proved | `unpack_pack` |

`no_exact_reconstruction` text/hash is unchanged. `unpack_pack_leftAssoc`
shows the packing repair is not the right-spine repair (`leftAssoc`).

## Transformations (experimental letters)

Not HUMMBL Transformation algebra. No `World → World`.

| Id | Formal result | Theorem |
|---|---|---|
| seed-v0.1-xf-C-after-D | proved | `C_after_D_node01` |
| seed-v0.1-xf-apply-none | proved | `apply_none_of_not_applicable` |
| seed-v0.1-xf-not-applicable-C-tree | proved | `not_applicable_C_tree` |
| seed-v0.1-xf-hooks-noncomm | proved | `hooks_noncomm` (total hooks, **not** C/D) |
| seed-v0.1-xf-frontier-uninterpreted | P,I,R,S unused | `Frontier.uninterpreted` |

C and D are not both applicable on one `Value` (`CD_not_both_applicable`).
Non-commutativity of two defined orders uses `leftHook` / `rightHook`.

## Checks

- `lake build HummblFormalization.SeedLab HummblFormalization.Transformations HummblFormalization.Basic`: exit 0
- `python scripts/seed_lab/admit.py`: frozen statements + Init-only sorry
  gate + claims-index allocation + per-statement axiom manifest
  (`#print axioms` via `lake env lean`, recorded `axioms` fields)
- `python scripts/seed_lab/external_check.py`: lean4export → `leanchecker`
  (independent small checker shipped with the toolchain) **and** `nanoda`
  (independent Rust kernel, ammkrn/nanoda_lib v0.4.17); 4/4 modules pass
  both checkers
- `lake build HummblFormalization.AshbyWissnerGross`: exit 0 (Mathlib
  cache, 2026-09-20); axiom manifest recorded (`Classical.choice` present —
  see `research/ashby-wg/admitted.json`)

No novelty or model-performance claim is made.
