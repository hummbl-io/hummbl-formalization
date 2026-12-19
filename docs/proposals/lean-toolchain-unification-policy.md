# Lean 4 Toolchain Unification Policy (FW-FV-TOOLCHAIN-01)

- **Target Unified Pin:** `leanprover/lean4:v4.36.0` (verified live on Anvil `x86_64-w64-windows-gnu`).
- **Rule 1 (Init-Only Fast Track):** Governance state machines and finite-variety proofs MUST remain zero-Mathlib (`Init` only) with `set_option warningAsError true` and zero `sorry`/`axiom` escapes so CI checks run in <5s without Mathlib `.olean` cache drift.
- **Rule 2 (Mathlib Isolation):** Real-analysis / Mathlib modules (`AshbyWissnerGross.lean`) track a single repo-wide `lean-toolchain` + `lake-manifest.json` pair updated atomically when bumping Mathlib.
- **Rule 3 (No Host Path Splicing):** No repo may depend on host-specific `LEAN_PATH` splices (see `lean4-investigation-20261128` standalone `lakefile.toml`).
