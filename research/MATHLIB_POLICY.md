# Sorry / axiom policy

Issue: #14.

`Main.lean` is a banner. It must not claim “0 sorry.”

## Init-only modules

`HummblFormalization/SeedLab.lean` and
`HummblFormalization/Transformations.lean`:

- Mechanical gate: `scripts/seed_lab/admit.py`
- Forbids `sorry`, `sorryAx`, `axiom`, `partial`, `unsafe`, `native_decide`
  in code (comments stripped first)
- Frozen statement hashes; negative tests for altered claims, stale
  hashes, and planted `sorry`
- Absence of the source token `sorry` is necessary, not the whole audit
  (hashes + forbidden tokens)
- Base120 family files under `HummblFormalization/Base120_*.lean` are
  discovered from `research/base120-*/admitted.json`. A json without
  Lean, or Lean without json, fails admission. Elaboration is the
  Init-only `lake build HummblFormalization.Base120` job, not this
  script.

## Mathlib modules

`HummblFormalization/AshbyWissnerGross.lean` (and anything that imports
Mathlib):

- Command: **not_run** — Lean axiom inspection of the built environment
  (`#print axioms` / environment dump after a full Mathlib `lake build`)
  has not been executed in this clone
- Owner: whoever next runs a full-package build
- Grepping Seed Lab is not an audit of Ashby–WG
- Do not invent a `--no-sorry` flag

## Executable

`lake exe hummbl_formalization` prints a banner. Success is not admission.
