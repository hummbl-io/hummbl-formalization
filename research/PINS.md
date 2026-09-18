# What we actually check

Issue: #15. Phase 1 (this file). Phase 2 (move off `v4.34.0-rc2`) is **not** done.

## Lean

- File: `lean-toolchain`
- String: `leanprover/lean4:v4.34.0-rc2`
- This is a **release candidate**, not `stable`.
- Do not substitute whatever `elan default` resolves to.

## Mathlib (Ashby–WG / any Mathlib import)

- `lake-manifest.json` package `mathlib`
- `rev` (immutable git commit): `8fa28a029a527159ae5c650ac14adf5514169d72`
- `inputRev` is set to that **same commit**, not `master`.
  Previously it was `inputRev: master` (commit-locked, branch-floating).
- Seed Lab and Transformations **do not import Mathlib**. Their check
  does not depend on this rev.

## Seed Lab / Init-only

- Command: `lake build HummblFormalization.SeedLab HummblFormalization.Base120`
- Admission: `python scripts/seed_lab/admit.py`
- Toolchain: the `lean-toolchain` pin above
- Base120: 120 family stubs via `HummblFormalization/Base120.lean`.
  Manifests live in `research/base120-*/admitted.json`.

## Phase 2 (skipped)

Moving Lean to a stable tag requires a reviewed Mathlib re-resolve,
Seed Lab meaning-preserving rebuild, and an explicit lockfile PR.
Not done here. Owner: leave open on #15.
