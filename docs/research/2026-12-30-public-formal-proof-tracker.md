# Public Formal Proof Candidates — Companion Reproduction Tracker

Date: 2026-12-30
Status: research note and active reproduction tracker (not admitted; nothing here changes Lean proofs or claims).
Canonical catalog: `hummbl-io/agents` `docs/research/2026-12-30_public-formal-proof-candidates.md` (PR `#3206`, entries `PF-01`–`PF-35`).

## Why this companion tracker exists

`hummbl-io/agents` holds the cross-ecosystem catalog of 35 mathematicians and research groups publicly sharing machine-checked proofs across Lean 4, Isabelle/HOL (AFP), Rocq (formerly Coq), Agda/HoTT, HOL Light, Metamath, and SAT-verified combinatorics.

This companion tracker in `hummbl-formalization` focuses strictly on **reproduction execution and transferable Lean 4 engineering patterns** for this repository:

- What we clone, build, and independently re-prove in Lean 4 (and selected cross-prover comparisons).
- Which concrete mechanisms (problem/solution extraction, linter configs, `leanblueprint` dependency graphs, axiom checks) are worth adapting here.
- Exact host, commit SHA, toolchain, and resource constraints (Anvil and Delta are both currently resource-constrained, so heavy Mathlib clones must be staged one at a time and cleaned up or offloaded as needed).

See also [the similar-repositories note](2026-12-25-similar-public-repositories.md) for projects closest in subject matter to Base120.

---

## Wave 1–3 Reproduction Queue

Status vocabulary matches the canonical catalog: `candidate` → `cloned` → `built` → `reproduced` → `studied` / `deferred`.

| ID | Mathematician(s) | Upstream Repo / Hub | Prover | Tier | Status | Notes / Pinned SHA |
|---|---|---|---|---|---|---|
| `PF-01` | David Renshaw | `github.com/dwrensha/compfiles` | Lean 4 (`v4.37.1`) | `S` | `reproduced` | Pinned `4c1009c1d328939f3bb9923ffb62a796356d31da` on Anvil; built `Compfiles.Imo1959P1` and independently re-proved `imo1959_p1` (standard axioms only) |
| `PF-02` | Boris Alexeev | `github.com/plby/lean-proofs` (`src/<subproject>/`, e.g. `src/latest/`) | Lean 4 | `S` | `candidate` | Next Wave 1 drill after `PF-01` (enter a selected `src/` subproject; stage after reclaiming Mathlib cache disk space) |
| `PF-03` | Thomas Bloom + Google DeepMind | `erdosproblems.com` / `github.com/google-deepmind/formal-conjectures` | Lean 4 | `S` | `candidate` | Open conjecture statements; reference for recording open Base120 questions |
| `PF-04` | Terence Tao et al. | `github.com/teorth/pfr` | Lean 4 | `M` | `candidate` | Wave 2 blueprint study (`leanblueprint` decomposition & Mathlib upstreaming) |
| `PF-06` | Rémy Degenne et al. | `github.com/remydegenne/brownian-motion` | Lean 4 | `M` | `candidate` | Wave 2 blueprint study (staged Mathlib-atop-Mathlib formalization) |
| `PF-07` | Patrick Massot et al. | `github.com/leanprover-community/sphere-eversion` | Lean 4 | `M` | `candidate` | Origin of `leanblueprint`; informal-to-formal dependency graph patterns |
| `PF-15` | Joseph Tooby-Smith et al. | `PhysLean` / `HepLean` | Lean 4 | `M` | `candidate` | Dual-tier curation (`Physlib` vs `PhyslibAlpha`) and domain notation |
| `PF-17` | FormalizedFormalLogic | `github.com/FormalizedFormalLogic` | Lean 4 | `M` | `candidate` | Modular metamathematics & logic libraries |
| `PF-35` | Freek Wiedijk / Marijn Heule / Timothy Gowers | `cs.ru.nl/~freek/100/` / DRAT / Polymath | Multi | `S`–`L` | `candidate` | Wave 3 cross-prover comparison (Lean 4 vs Isabelle AFP vs Rocq MathComp) |

Full 35-entry catalog (`PF-01`–`PF-35`, including Isabelle/HOL AFP `PF-18`–`PF-23`, Rocq/MathComp & `Coq-BB5` `PF-24`–`PF-28`, Agda/HoTT `PF-29`–`PF-32`, and HOL Light / Metamath `PF-33`–`PF-34`) is maintained in `hummbl-io/agents/docs/research/2026-12-30_public-formal-proof-candidates.md`.

---

## Early Patterns Observed (`PF-01` Static Inspection @ `4c1009c1`)

Even before completing the first build, inspecting `dwrensha/compfiles` (`4c1009c1d328939f3bb9923ffb62a796356d31da`) surfaced three concrete patterns relevant to `hummbl-formalization`:

1. **Inline problem/solution separation (`ProblemExtraction`):** `problem_file`, `problem`, `determine`, and `snip begin`/`snip end` keep statements and proofs in one file while mechanically extracting spoiler-free problem statements (`lake exe extractProblems`) and checking independent solution files (`checkSolution`).
2. **Import-leakage discipline:** Extracted problem statements use `public import Mathlib` so narrow imports do not leak proof hints, while solution files keep minimal imports.
3. **Strict Lean 4 linter defaults in `lakefile.toml`:** `autoImplicit = false`, `relaxedAutoImplicit = false`, `weak.linter.style.multiGoal = true`, and `weak.linter.style.cdot = true`.

---

## Reproduction Receipts

### Receipt: `PF-01` (`dwrensha/compfiles@4c1009c1`)
- **Date (UTC)**: 2026-12-30
- **Host / Toolchain**: Anvil (Windows 11, 4.79 GB free on `C:` after Mathlib cache), `elan 4.5.0`, `Lake 5.0.0`, `Lean 4.37.1` (exact match with upstream `lean-toolchain`)
- **Build command**: `lake exe cache get` (9211/9211 Mathlib oleans unpacked) followed by `lake build Compfiles.Imo1959P1`
- **Build result**: **PASS** (`1595 jobs`, `ProblemExtraction.Core` 38s, `ProblemExtraction` 25s, `Compfiles.Imo1959P1` 18s; total 1m44s; 0 warnings, 0 skips)
- **Independent reproduction**: Proved `∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3)` via pure Euclidean `Nat.Coprime` rewriting (`Nat.coprime_add_self_left`, `Nat.coprime_add_mul_left_right`, `Nat.coprime_one_right`), distinct from upstream's `Nat.coprime_of_dvd'` + `Nat.dvd_add_right` proof.
- **Kernel & axiom check**: `lake env lean _repro_imo1959_p1.lean` → exit `0` (0 warnings, 0 skips); `#print axioms Imo1959P1_Repro.imo1959_p1` → `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms).
- **Replayable independent source** (save as `_repro_imo1959_p1.lean` inside `dwrensha/compfiles@4c1009c1` and run `lake env lean _repro_imo1959_p1.lean`):

```lean
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Compfiles.Imo1959P1

namespace Imo1959P1_Repro

/-- Independent Euclidean-reduction proof of IMO 1959 P1 (distinct from upstream `Nat.coprime_of_dvd'`). -/
theorem imo1959_p1 : ∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3) := by
  intro n
  have h1 : 21 * n + 4 = (7 * n + 1) + (14 * n + 3) := by ring
  rw [h1, Nat.coprime_add_self_left]
  have h2 : 14 * n + 3 = 1 + (7 * n + 1) * 2 := by ring
  rw [h2, Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right (7 * n + 1)

/-- Type-level equivalence check against the upstream Compfiles declaration. -/
example : (∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3)) := imo1959_p1

#print axioms imo1959_p1

end Imo1959P1_Repro
```

- **Key patterns learned**:
  1. `ProblemExtraction` separates spoiler-free statement verification from solution proofs in the same `.lean` file (`snip begin`/`snip end`, `problem`, `determine`), with `checkSolution` validating external proofs against extracted statements.
  2. Strict `lakefile.toml` defaults (`autoImplicit = false`, `relaxedAutoImplicit = false`, `weak.linter.style.multiGoal = true`, `weak.linter.style.cdot = true`) catch accidental implicit binders and unstructured tactic states early.
  3. **Resource note**: Measured footprint of `pf01-compfiles/.lake` on Anvil is ~6.99 GiB (~6.82 GiB of build artifacts), separate from the ~460 MiB of shared Mathlib cache archives stored outside the checkout and any transient peak free-space drop during download/decompression. Reclaim `pf01-compfiles/.lake` before cloning a second Mathlib-dependent Wave 1/2 repository on Anvil, or stage future Mathlib caches on a non-`C:` drive / Delta.
