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
| `PF-02` | Boris Alexeev | `github.com/plby/lean-proofs` (`src/latest/`) | Lean 4 (`v4.33.0`) | `S` | `reproduced` | Pinned `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` on Delta; built `ErdosProblems.Erdos399` and independently re-proved `erdos_399` via algebraic factorization (`[propext]` only) |
| `PF-03` | Thomas Bloom + Google DeepMind | `erdosproblems.com` / `github.com/google-deepmind/formal-conjectures` | Lean 4 (`v4.36.0`) | `S` | `reproduced` | Pinned `384a0d0e79b08027ae992a3feda8fa75c794806a` on Delta; built `FormalConjectures.ErdosProblems.«1»` and independently re-proved `erdos_1.variants.weaker` with sharper constant `C = 2/5` (standard axioms only) |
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

---

### Receipt: `PF-02` (`plby/lean-proofs@8822f7dd`)
- **Date (UTC)**: 2026-12-30
- **Host / Toolchain**: Delta (Omarchy Arch Linux, 53G free on `/work` after build), `elan 4.2.4`, `Lake 5.0.0-src+d8b1897`, `Lean 4.33.0` (exact match with `src/latest/lean-toolchain`)
- **Pinned upstream commit**: `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` (`https://github.com/plby/lean-proofs.git`, subproject `src/latest/`)
- **Build command**: `lake exe cache get` (8690/8690 Mathlib `v4.33.0` oleans downloaded & decompressed) followed by `lake build ErdosProblems.Erdos399`
- **Build result**: **PASS** (`8706 jobs`, `ErdosProblems.Erdos399` 32s; total 4m7s including `leanprover/lean4:v4.33.0` install and cache unpack; 0 warnings, 0 skips; upstream `#print axioms Erdos399.erdos_399` → `[propext]`)
- **Independent reproduction**: Proved `∃ (n x y k : ℕ), 1 < x * y ∧ 2 < k ∧ (Nat.factorial n = x ^ k + y ^ k ∨ Nat.factorial n + y ^ k = x ^ k)` via explicit algebraic factorization (`10! = 12^4 * 175`, `36^4 = 12^4 * 3^4`, `175 + 3^4 = 4^4`, `12^4 * 4^4 = 48^4` combined with `Nat.mul_add.symm` and constructive inequality bounds `Nat.le_add_left`), distinct from upstream's `by decide` proof.
- **Kernel & axiom check**: `lake env lean _repro_erdos399.lean` → exit `0` (0 warnings, 0 skips); `#print axioms Erdos399_Repro.erdos_399` → `[propext]` (zero `sorry`, zero `Classical.choice`, zero custom axioms).
- **Replayable independent source** (save as `_repro_erdos399.lean` inside `plby/lean-proofs@8822f7dd/src/latest/` and run `lake env lean _repro_erdos399.lean`):

```lean
import Mathlib.Data.Nat.Factorial.Basic
import ErdosProblems.Erdos399

namespace Erdos399_Repro

/-- Independent algebraic factorization proof of Erdős Problem 399 via
`10! = 12^4 * 175` and `175 + 3^4 = 4^4`, distinct from upstream's `by decide`. -/
theorem erdos_399 :
    ∃ (n x y k : ℕ), 1 < x * y ∧ 2 < k ∧
      (Nat.factorial n = x ^ k + y ^ k ∨ Nat.factorial n + y ^ k = x ^ k) := by
  refine ⟨10, 48, 36, 4, Nat.le_add_left 2 1726, Nat.le_add_left 3 1, Or.inr ?_⟩
  calc
    Nat.factorial 10 + 36 ^ 4
        = 12 ^ 4 * 175 + 12 ^ 4 * 3 ^ 4 := rfl
    _   = 12 ^ 4 * (175 + 3 ^ 4)        := (Nat.mul_add (12 ^ 4) 175 (3 ^ 4)).symm
    _   = 12 ^ 4 * 4 ^ 4                := rfl
    _   = 48 ^ 4                        := rfl

/-- Type-level equivalence check against the upstream `Erdos399.erdos_399` statement. -/
example :
    ∃ (n x y k : ℕ), 1 < x * y ∧ 2 < k ∧
      (Nat.factorial n = x ^ k + y ^ k ∨ Nat.factorial n + y ^ k = x ^ k) :=
  erdos_399

#print axioms erdos_399

end Erdos399_Repro
```

- **Key patterns learned**:
  1. **Multi-version subproject isolation (`src/v4.xx.0/` + `src/latest/`):** Historical proofs remain pinned to their original Lean/Mathlib version while `src/latest/` tracks the current stable Mathlib release without forcing retroactive rewrites across all 45k+ files.
  2. **Idempotent `post_update` dependency patching in `lakefile.lean`:** Uses `git apply --check` / `--reverse --check` inside Lake's `post_update` hook to apply and verify upstream compatibility patches (`patches/*.patch`) automatically across external dependencies (`BoundedGaps`, `AINTLIB`, `leancert`, `Waring`).
  3. **Mathlib-standard linter + elaboration budget:** `src/latest/lakefile.lean` enables `weak.linter.mathlibStandardSet = true`, `relaxedAutoImplicit = false`, and `maxSynthPendingDepth = 3`.
  4. **Resource note:** Measured total footprint of `/work/active/pf02-lean-proofs` on Delta (45,676 repo files + `src/latest/.lake` Mathlib `v4.33.0` cache + cloned deps) is `8.9G`, leaving `53G` free on `/work` (`88%` used).

---

### Receipt: `PF-03` (`google-deepmind/formal-conjectures@384a0d0e`)
- **Date (UTC)**: 2026-12-30
- **Host / Toolchain**: Delta (Omarchy Arch Linux, 49G free on `/work` after build), `elan 4.2.4`, `Lake 5.0.0-src+611c117`, `Lean 4.36.0` (exact match with upstream `lean-toolchain`)
- **Pinned upstream commit**: `384a0d0e79b08027ae992a3feda8fa75c794806a` (`https://github.com/google-deepmind/formal-conjectures.git`, repo root)
- **Build command**: `lake exe cache get` (9117/9117 Mathlib `v4.36.0` oleans downloaded & decompressed) followed by `lake build FormalConjectures/ErdosProblems/1.lean` (note: numeric Lean 4 module segments require file-path syntax or guillemet quoting `FormalConjectures.ErdosProblems.«1»`)
- **Build result**: **PASS** (`18873 jobs`, `FormalConjectures.ErdosProblems.«1»` 25s; build phase 2m51s; 0 warnings, 0 skips)
- **Independent reproduction**: Proved `∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N), N ≠ 0 → C * 2 ^ A.card / A.card < N` (`Erdos1.erdos_1.variants.weaker`) via `Finset.card_image_of_injOn` into `Finset.Icc 0 (A.card * N)` with sharper constant `C = 2/5` and pure `linarith` (distinct from upstream's `Finset.range` + `C = 1/3` + `nlinarith`).
- **Kernel & axiom check**: `lake env lean _repro_erdos1_weaker.lean` → exit `0` (0 warnings, 0 skips); `#print axioms Erdos1_Repro.erdos_1_weaker` → `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms).
- **Replayable independent source** (save as `_repro_erdos1_weaker.lean` inside `google-deepmind/formal-conjectures@384a0d0e` and run `lake env lean _repro_erdos1_weaker.lean`):

```lean
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import FormalConjectures.ErdosProblems.«1»

/-!
# Independent reproduction of `Erdos1.erdos_1.variants.weaker`
-/

namespace Erdos1_Repro

open Erdos1

/-- Independent pigeonhole proof of the `N ≫ 2^n / n` lower bound for sum-distinct sets,
using `Finset.Icc 0 (A.card * N)` + `Finset.card_image_of_injOn` and sharper constant `C = 2/5`
(distinct from upstream's `Finset.range` + `C = 1/3` + `nlinarith`). -/
theorem erdos_1_weaker :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
      N ≠ 0 → C * 2 ^ A.card / A.card < N := by
  refine ⟨2 / 5, by norm_num, fun N A ⟨hsub, hinj⟩ hN => ?_⟩
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · simp [h0]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  · have himg_sub : A.powerset.image (fun S => S.sum id) ⊆ Finset.Icc 0 (A.card * N) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨S, hS, rfl⟩
      have hSA : S ⊆ A := Finset.mem_powerset.mp hS
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
      calc
        S.sum id ≤ S.card * N := by
          simpa [smul_eq_mul] using Finset.sum_le_card_nsmul S id N (fun x hx =>
            (Finset.mem_Icc.mp (hsub (hSA hx))).2)
        _ ≤ A.card * N := Nat.mul_le_mul_right N (Finset.card_le_card hSA)
    have hcard_eq : (A.powerset.image (fun S => S.sum id)).card = 2 ^ A.card := by
      rw [Finset.card_image_of_injOn, Finset.card_powerset]
      intro S₁ hS₁ S₂ hS₂ hEq
      have h := @hinj ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
      exact congrArg Subtype.val h
    have hpigeon : 2 ^ A.card ≤ A.card * N + 1 := by
      calc
        2 ^ A.card = (A.powerset.image (fun S => S.sum id)).card := hcard_eq.symm
        _ ≤ (Finset.Icc 0 (A.card * N)).card := Finset.card_le_card himg_sub
        _ = A.card * N + 1 := by simp
    have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hprod_ge : 1 ≤ A.card * N := Nat.mul_pos hpos hN_pos
    have hbound_nat : 2 ^ A.card ≤ 2 * (A.card * N) := by omega
    have hbound_real : (2 : ℝ) ^ A.card ≤ 2 * ((A.card : ℝ) * (N : ℝ)) := by
      exact_mod_cast hbound_nat
    have hprod_real : (1 : ℝ) ≤ (A.card : ℝ) * (N : ℝ) := by
      exact_mod_cast hprod_ge
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hpos
    rw [div_lt_iff₀ hA_pos]
    linarith

/-- Type-level equivalence check against upstream `Erdos1.erdos_1.variants.weaker`. -/
example :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
      N ≠ 0 → C * 2 ^ A.card / A.card < N :=
  erdos_1_weaker

#print axioms erdos_1_weaker

end Erdos1_Repro
```

- **Key patterns learned**:
  1. **Per-library `warn.sorry` scoping in `lakefile.toml`:** `FormalConjectures` and `FormalConjecturesTest` set `warn.sorry = false` so open conjectures can carry `sorry` without warning noise, while supporting libraries (`FormalConjecturesForMathlib`, `FormalConjecturesUtil`) keep `sorry` warnings enabled.
  2. **Structured metadata attributes (`FormalConjecturesUtil`):** `@[category research solved/open | textbook | test, AMS <codes>, formal_proof using lean4 at "<url>"]` plus custom linters (`CategoryLinter`, `AMSLinter`, `FormalProofLinter`, `StubLinter`, `OpenClassicalLinter`, `ModuleDocstringLinter`) enforce machine-readable conjecture catalogs.
  3. **Resource note:** Measured total footprint of `/work/active/pf03-formal-conjectures` on Delta (including Mathlib `v4.36.0` cache + `FormalConjecturesForMathlib` build) is `8.4G`, leaving `49G` free on `/work` (`89%` used). Check Delta Btrfs pool headroom before expanding additional Mathlib caches.
