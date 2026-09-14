# Seed Lab v0.1 preflight

Recorded 2026-09-14 on Anvil (Windows). Unrun checks are labeled `not_run`.

## Checkout

- Branch: `feat/grok-build/seed-lab-v0.1` from `origin/main`
- HEAD: `cadb1d21a8401fe680b850cd1a6a12c945813cca`
  (`docs: reframe repository as HUMMBL Lean 4 home (#6)`)
- Instructions read: `MISSION.md`, `README.md`, `AGENTS.md`, issue #5
- Related work: issue #3 closed (privacy); no other Seed Lab issue
- Unrelated local `main` divergence and untracked carousel file preserved
  off this branch (not in this worktree commit set)

## Toolchain (not upgraded)

- `lean-toolchain`: `leanprover/lean4:v4.34.0-rc2`
- `elan run leanprover/lean4:v4.34.0-rc2 lean --version`:
  Lean 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`
- `lake-manifest.json` mathlib rev (unchanged):
  `8fa28a029a527159ae5c650ac14adf5514169d72` (`inputRev: master`)
- Seed Lab module imports: none (Init only)

## Commands

| Command | Result |
|---|---|
| `elan run leanprover/lean4:v4.34.0-rc2 lean HummblFormalization/SeedLab.lean` | `completed`, exit 0 |
| `python scripts/seed_lab/admit.py` | `completed`, 6 frozen statements |
| `python scripts/seed_lab/generate.py` | `completed`, 6 candidates |
| `elan run leanprover/lean4:v4.34.0-rc2 lake build HummblFormalization.SeedLab` | `completed`, exit 0, `✔ Built HummblFormalization.SeedLab (1.4s)`, 2 jobs. Cloned pinned Mathlib revisions but did not compile Mathlib (SeedLab imports Init only). |
| `lake build` (full package, Mathlib oleans) | `not_run` |
| `lake build HummblFormalization.SeedLab HummblFormalization.Transformations HummblFormalization.Basic` | `completed` (issue-wave) |

## Integration decisions

- New module: `HummblFormalization/SeedLab.lean`
- Imported from `HummblFormalization.lean` so `lake build` / the
  `hummbl_formalization` exe compile it
- No `lake-manifest.json` refresh, no toolchain bump
- No CI workflow change (do not send a generator to the self-hosted runner)
- `Main.lean` banner left unchanged (not a verification receipt)
- `semantic_review`: pending (author of this pilot is not a second reviewer)
