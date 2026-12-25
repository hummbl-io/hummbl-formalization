# What we actually check

Tracked by issues #15 (closed `COMPLETED` 2026-09-14) and #66. Phase 1 established explicit pin documentation; Phase 2 moved `lean-toolchain` and Mathlib off `v4.34.0-rc2` to stable `v4.34.1` in PR #57 (commit `ddc3995aed3082d3bf7b4bda4dee6ab122472b81`, 2026-10-20).

## Lean

- File: `lean-toolchain`
- String: `leanprover/lean4:v4.34.1`
- Promoted from release candidate `leanprover/lean4:v4.34.0-rc2` in PR #57 (`ddc3995`, 2026-10-20).
- Do not substitute whatever `elan default` or floating `stable` resolves to.

## Mathlib and repo-level packages (Ashby–WG, Physics, Logic/Linguistics)

Pinned in `lakefile.toml` and locked in `lake-manifest.json`:

- `mathlib` (`leanprover-community/mathlib4`): `inputRev: "v4.34.1"`, immutable `rev: "d13f23b723b8a846827a245b89c10fc7d3f11612"` (updated from `8fa28a029a527159ae5c650ac14adf5514169d72` in PR #57, `ddc3995`, 2026-10-20).
- `physlib` (`leanprover-community/physlib`): `inputRev: "v4.34.1"`, immutable `rev: "9b22984adeb0ed3d15e8ccc9cd5aea2c790b5687"` (added in PR #60, `e58dd99`, 2026-10-21).
- `Foundation` (`FormalizedFormalLogic/Foundation`): `inputRev` and `rev`: `"611d57ccebaaac64d77e8a6128a6e1413c40a6e3"` (last commit on the v4.34 line; added in PR #60, `e58dd99`, 2026-10-21).

Mathlib, PhysLib, and Foundation are repo-level package dependencies only. Seed Lab and the Init-only modules below **do not import Mathlib**; their checks do not depend on these revisions.

## Seed Lab / Init-only

- Command: `lake build HummblFormalization.SeedLab HummblFormalization.Transformations HummblFormalization.Basic HummblFormalization.FieldCarrier HummblFormalization.Base120`
  (minimal subset: `lake build HummblFormalization.SeedLab HummblFormalization.Base120`; `HummblFormalization.InversionExhibit` is also Init-only).
- Admission: `python scripts/seed_lab/admit.py`
- Checking toolchain: the `lean-toolchain` pin above (`leanprover/lean4:v4.34.1`).
- Base120: 120 family stubs via `HummblFormalization/Base120.lean`.
  Manifests live in `research/base120-*/admitted.json`.
- Historical admission records: frozen `research/*/admitted.json` manifests retain their original `"toolchain": "leanprover/lean4:v4.34.0-rc2"` admission metadata and frozen statement SHA-256 identities untouched. `scripts/seed_lab/admit.py` re-verifies frozen statement texts, forbidden tokens, claim IDs, and live `#print axioms` under the current `lean-toolchain` (`v4.34.1`) without rewriting historical manifests.

## Phase 2 (completed)

Completed in PR #57 (commit `ddc3995aed3082d3bf7b4bda4dee6ab122472b81`, 2026-10-20): moved `lean-toolchain` from `v4.34.0-rc2` to `v4.34.1`, pinned `mathlib` to `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), regenerated `lake-manifest.json`, and updated the deprecated `Mathlib.Data.Real.Basic` import in `HummblFormalization/AshbyWissnerGross.lean`. `scripts/seed_lab/build_lean4export.sh` pins the corresponding `lean4export` revision (`076e8e57707e813375e8f9da8bf989799ace9680`) for `v4.34.1`. Reconciled here under issue #66 without altering any theorem statement or frozen manifest identity.

## External kernel checkers (CI)

Pinned in `.github/workflows/lean_action_ci.yml` and built via `scripts/seed_lab/build_external_checker.sh` (issue #107). CI fails visibly if any pinned checker cannot be fetched, verified, or built, and `external_check.py --require-checker` refuses silent coverage drops:

- `lean4export` (`leanprover/lean4export`): `076e8e57707e813375e8f9da8bf989799ace9680` (`scripts/seed_lab/build_lean4export.sh`, `v4.34.0` source built with repository `v4.34.1` compiler).
- `nanoda` (`ammkrn/nanoda_lib`): `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (PR #98 `nested_shadow`, 2026-11-30).
- `sokonanoda` (`intgrah/sokonanoda`): `273cf2a279ca21e1800efc2bfa458030eae07bf5` (reviewed 2026-12-21).
- `kernel` (`leanprover/lean-kernel-arena`, `checkers/official`): `c77e7951d2ac3b53f4af23b09ae9722bc16f7f47` (last commit shipping `checkers/official` on Lean `v4.34.1`).
