# Sorry / axiom policy

Issue: #14.

`Main.lean` is a banner. It must not claim “0 sorry.”

## Init-only modules

`HummblFormalization/SeedLab.lean`,
`HummblFormalization/Transformations.lean`, and
`HummblFormalization/FieldCarrier.lean`:

- Mechanical gate: `scripts/seed_lab/admit.py`
- Forbids `sorry`, `sorryAx`, `axiom`, `partial`, `unsafe`, `native_decide`
  in code (comments stripped first)
- Frozen statement hashes; negative tests for altered claims, stale
  hashes, and planted `sorry`
- `bibliography_claim_id` must resolve in `research/claims-index.json`
- Axiom manifest: `#print axioms` per frozen statement via `lake env lean`,
  recorded per statement in `admitted.json` (`axioms` field) and
  re-verified on every admit run. `sorryAx` is a forbidden axiom.
- Absence of the source token `sorry` is necessary, not the whole audit
  (hashes + forbidden tokens + axiom manifest)
- Base120 family files under `HummblFormalization/Base120_*.lean` are
  discovered from `research/base120-*/admitted.json`. A json without
  Lean, or Lean without json, fails admission. Elaboration is the
  Init-only `lake build HummblFormalization.Base120` job, not this
  script.

## Mathlib modules

`HummblFormalization/AshbyWissnerGross.lean` (and anything that imports
Mathlib):

- Textual gate + frozen statements + claims index: **enforced** by
  `scripts/seed_lab/admit.py` (`research/ashby-wg/admitted.json`)
- Axiom inspection: **run** (2026-09-20). After `lake exe cache get` +
  `lake build`, `admit.py --write-axioms` recorded per-statement axiom
  sets in `research/ashby-wg/admitted.json`: `Classical.choice` on
  `ashby_law_simple`; `propext + Classical.choice + Quot.sound` on the
  four log/entropy theorems. No `sorryAx`. Re-verified on every admit run.
- External check: `leanchecker` + `nanoda` both pass on the exported
  module (`scripts/seed_lab/external_check.py`).
- Grepping Seed Lab is not an audit of Ashby–WG
- Do not invent a `--no-sorry` flag

## Executable

`lake exe hummbl_formalization` prints a banner. Success is not admission.
