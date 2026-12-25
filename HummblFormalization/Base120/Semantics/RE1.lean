import Init
import HummblFormalization.RecursionExhibit

/-!
# Base120 RE1 Semantics — Recursive Improvement (Kaizen)

Deepened formal semantics for Base120 **RE1 (Recursive Improvement / Kaizen)**
following `docs/protocols/BASE120_DEEPENING_PROTOCOL.md` (sitting beside the
untouched breadth-wave stub `HummblFormalization/Base120_RE1.lean`, linked via
`parent_ids: ["base120-re1-defined"]`). Closes the tautology gap recorded in
`docs/research/2026-12-23-base120-model-semantics-prior-art.md` Section 4 and
Section 6 by replacing the pilot's `stopped_is_global` corollary with a
structural single-peak (`UnimodalOnLine`) optimality theorem.

## Binding (Point 1)

* **Public definition** (Base120 registry v1.0.0, <https://hummbl-base120.pages.dev/>,
  checked 2026-12-23): *"Continuously refine process through small, frequent
  enhancements."*
* **Source hashes** (`hummbl-io/base120` commit `98a8c99`):
  - `Base120_Canonical_Model_Registry.yaml` — git blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
  - `base120/operators/re/re1.py` — git blob `71d781fdc2b137995e5496d66f4fcdda8c421e1c`
* **Operator reading:** makes one small measured improvement at a time without
  redesign (step 2, pitfall 1), measures score gain (step 4), and iterates
  (step 5).

## Main results (Points 2–5)

* **Carrier:** `Landscape` (`nbrs : Nat → List Nat`, `score : Nat → Nat`),
  one-step local improvement `improve`, `iter`, `LocalOpt`, and structural
  single-peak condition `UnimodalOnLine L n peak` on `{0, ..., n}`.
* **Success theorems (general, non-tautological):**
  - `kaizen_stops` and `kaizen_stops_via_measure`: under bounded score
    (`∀ x, L.score x ≤ B`), kaizen terminates at a `LocalOpt` within
    `B - L.score x` steps (proved via `RecursionExhibit.measure_converges`,
    with `iter_eq_exhibit_iter` tying local `iter` to `RecursionExhibit.iter`).
  - `unimodal_localOpt_is_peak` and `unimodal_kaizen_reaches_global` (closing
    Section 4/6's tautology gap): on any `UnimodalOnLine L n peak` landscape
    (where scores strictly increase for `x < peak` and strictly decrease for
    `peak < x`, with unit-step line neighbors), every local optimum `x ≤ n`
    equals `peak` and achieves the global maximum across `{0, ..., n}`, and
    starting from any `x ≤ n` kaizen reaches `peak` within `L.score peak - L.score x`
    steps.
* **Needed-hypothesis witnesses:**
  - `ascent_never_stops` (general over all `x : Nat` on unbounded `ascent`):
    dropping the score bound `B` causes kaizen never to terminate.
  - `kaizen_stalls_at_local_peak` (concrete 5-state worked example `twoPeaks`,
    scores `[1, 2, 0, 5, 1]`): dropping unimodality causes kaizen from state 0
    to stall at local peak 1 (score 2), below global peak 3 (score 5).

## What this is NOT (Points 6 & 8)

* `UnimodalOnLine` covers 1D integer line landscapes; continuous optimization,
  multi-dimensional convexity, stochastic measurement noise, and escape moves
  (redesign) are not modelled.
* `kaizen_stalls_at_local_peak` is a concrete 5-state worked finite example.
* **No benefit claim:** these theorems characterize one formal reading of RE1;
  they make no empirical claim that applying Kaizen improves real-world
  processes.
* Init-only (+ `RecursionExhibit`, no Mathlib). No `sorry`, `axiom`, `partial`,
  `unsafe`, or `native_decide`.
-/

namespace HummblFormalization.Base120.Semantics.RE1

open HummblFormalization.RecursionExhibit (StrictlyDecreasingOnNonFixed measure_converges)

structure Landscape where
  nbrs : Nat → List Nat
  score : Nat → Nat

/-- One kaizen step: take the first small neighbor with strictly higher score. -/
def improve (L : Landscape) (x : Nat) : Nat :=
  match (L.nbrs x).find? (fun y => decide (L.score x < L.score y)) with
  | some y => y
  | none => x

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_fixed {f : Nat → Nat} {x : Nat} (hx : f x = x) (n : Nat) :
    iter f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, hx, ih]

theorem exhibit_iter_shift (f : Nat → Nat) (n x : Nat) :
    HummblFormalization.RecursionExhibit.iter f n (f x) =
      f (HummblFormalization.RecursionExhibit.iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show f (HummblFormalization.RecursionExhibit.iter f n (f x)) =
      f (f (HummblFormalization.RecursionExhibit.iter f n x))
    rw [ih x]

/-- Local `iter` agrees identically with `RecursionExhibit.iter`. -/
theorem iter_eq_exhibit_iter (f : Nat → Nat) (n x : Nat) :
    iter f n x = HummblFormalization.RecursionExhibit.iter f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show iter f n (f x) = f (HummblFormalization.RecursionExhibit.iter f n x)
    rw [ih (f x), exhibit_iter_shift f n x]

def LocalOpt (L : Landscape) (x : Nat) : Prop :=
  ∀ y, y ∈ L.nbrs x → L.score y ≤ L.score x

theorem improve_monotone (L : Landscape) (x : Nat) :
    improve L x = x ∨ L.score x < L.score (improve L x) := by
  unfold improve
  split
  · next y hy =>
    right
    have := List.find?_some hy
    simpa using this
  · left; rfl

theorem localOpt_of_fixed (L : Landscape) (x : Nat) (h : improve L x = x) :
    LocalOpt L x := by
  intro y hy
  unfold improve at h
  split at h
  · next z hz =>
    have := List.find?_some hz
    simp only [decide_eq_true_eq] at this
    rw [h] at this
    exact absurd this (Nat.lt_irrefl _)
  · next hnone =>
    have := List.find?_eq_none.mp hnone y hy
    simp only [decide_eq_true_eq] at this
    omega

theorem progress (L : Landscape) : ∀ n x,
    improve L (iter (improve L) n x) = iter (improve L) n x ∨
      L.score x + n ≤ L.score (iter (improve L) n x) := by
  intro n
  induction n with
  | zero => intro x; right; simp [iter]
  | succ n ih =>
    intro x
    show improve L (iter (improve L) n (improve L x)) = iter (improve L) n (improve L x) ∨
      L.score x + (n + 1) ≤ L.score (iter (improve L) n (improve L x))
    rcases improve_monotone L x with hfix | hlt
    · left
      rw [hfix, iter_fixed hfix n, hfix]
    · rcases ih (improve L x) with h | h
      · left; exact h
      · right; omega

/-- Termination (general): with scores bounded by `B`, kaizen stops within `B + 1` steps. -/
theorem kaizen_stops (L : Landscape) (B : Nat) (hB : ∀ x, L.score x ≤ B) (x : Nat) :
    improve L (iter (improve L) (B + 1) x) = iter (improve L) (B + 1) x := by
  rcases progress L (B + 1) x with h | h
  · exact h
  · have := hB (iter (improve L) (B + 1) x)
    omega

theorem improve_decreasing (L : Landscape) (B : Nat) (hB : ∀ x, L.score x ≤ B) :
    StrictlyDecreasingOnNonFixed (improve L) (fun x => B - L.score x) := by
  intro x hmove
  rcases improve_monotone L x with h | h
  · exact absurd h hmove
  · have := hB (improve L x)
    show B - L.score (improve L x) < B - L.score x
    omega

/-- Termination via `RecursionExhibit.measure_converges`: reaches a `LocalOpt`
    within `B - L.score x` steps. -/
theorem kaizen_stops_via_measure (L : Landscape) (B : Nat) (hB : ∀ x, L.score x ≤ B)
    (x : Nat) : ∃ k, k ≤ B - L.score x ∧
      LocalOpt L (HummblFormalization.RecursionExhibit.iter (improve L) k x) := by
  obtain ⟨k, hk, hfix⟩ :=
    measure_converges (improve L) (fun x => B - L.score x) (improve_decreasing L B hB) x
  exact ⟨k, hk, localOpt_of_fixed L _ hfix⟩

/-- Structural single-peak condition on line states `{0, ..., n}`:
    * adjacent states inside `{0, ..., n}` are small-step neighbors;
    * every neighbor of a state in `{0, ..., n}` stays in `{0, ..., n}`;
    * scores strictly rise left of `peak` and strictly fall right of `peak`. -/
structure UnimodalOnLine (L : Landscape) (n peak : Nat) : Prop where
  peak_le : peak ≤ n
  closed : ∀ x, x ≤ n → ∀ y, y ∈ L.nbrs x → y ≤ n
  step_right : ∀ x, x < n → x + 1 ∈ L.nbrs x
  step_left : ∀ x, 0 < x → x ≤ n → x - 1 ∈ L.nbrs x
  rising : ∀ x, x < peak → L.score x < L.score (x + 1)
  falling : ∀ x, peak < x → x ≤ n → L.score x < L.score (x - 1)

private theorem unimodal_le_peak_left {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) :
    ∀ d x, x + d = peak → L.score x ≤ L.score peak
  | 0, x, heq => by rw [Nat.add_zero] at heq; rw [heq]; exact Nat.le_refl _
  | d + 1, x, heq => by
    have hlt : x < peak := by omega
    have hstep : L.score x < L.score (x + 1) := hU.rising x hlt
    have hrest : L.score (x + 1) ≤ L.score peak :=
      unimodal_le_peak_left hU d (x + 1) (by omega)
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hstep hrest)

private theorem unimodal_le_peak_right {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) :
    ∀ d, peak + d ≤ n → L.score (peak + d) ≤ L.score peak
  | 0, _ => Nat.le_refl _
  | d + 1, hle => by
    have hgt : peak < peak + (d + 1) := by omega
    have hstep : L.score (peak + (d + 1)) < L.score (peak + (d + 1) - 1) :=
      hU.falling (peak + (d + 1)) hgt hle
    have hsub : peak + (d + 1) - 1 = peak + d := by omega
    rw [hsub] at hstep
    have hrest : L.score (peak + d) ≤ L.score peak :=
      unimodal_le_peak_right hU d (by omega)
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hstep hrest)

/-- Structural global optimality (general, non-tautological): on a unimodal
    line landscape, every local optimum `x ≤ n` equals `peak` and attains the
    global maximum over `{0, ..., n}`. -/
theorem unimodal_localOpt_is_peak {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) {x : Nat} (hx : x ≤ n) (hopt : LocalOpt L x) :
    x = peak ∧ ∀ y, y ≤ n → L.score y ≤ L.score x := by
  have hxpeak : x = peak := by
    cases Nat.lt_trichotomy x peak with
    | inl hlt =>
      have hmem : x + 1 ∈ L.nbrs x := hU.step_right x (Nat.lt_of_lt_of_le hlt hU.peak_le)
      have hle := hopt (x + 1) hmem
      have hgt := hU.rising x hlt
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le peak) hgt
        have hmem : x - 1 ∈ L.nbrs x := hU.step_left x hpos hx
        have hle := hopt (x - 1) hmem
        have hfall := hU.falling x hgt hx
        omega
  refine ⟨hxpeak, ?_⟩
  rw [hxpeak]
  intro y hy
  by_cases hle : y ≤ peak
  · exact unimodal_le_peak_left hU (peak - y) y (by omega)
  · have heq : peak + (y - peak) = y := by omega
    rw [← heq]
    exact unimodal_le_peak_right hU (y - peak) (by omega)

private theorem improve_stays_in_line {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) {x : Nat} (hx : x ≤ n) :
    improve L x ≤ n := by
  unfold improve
  split
  · next y hy => exact hU.closed x hx y (List.mem_of_find?_eq_some hy)
  · exact hx

private theorem exhibit_iter_stays_in_line {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) :
    ∀ k x, x ≤ n → HummblFormalization.RecursionExhibit.iter (improve L) k x ≤ n
  | 0, _, hx => hx
  | k + 1, x, hx => improve_stays_in_line hU (exhibit_iter_stays_in_line hU k x hx)

/-- Success theorem (general, closing RE1's global-optimality gap): on any
    `UnimodalOnLine L n peak` landscape whose scores outside `{0, ..., n}` do
    not exceed `L.score peak`, kaizen from any `x ≤ n` converges to `peak`
    within `L.score peak - L.score x` steps. -/
theorem unimodal_kaizen_reaches_global {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak)
    (hbound : ∀ z, L.score z ≤ L.score peak)
    {x : Nat} (hx : x ≤ n) :
    ∃ k, k ≤ L.score peak - L.score x ∧
      HummblFormalization.RecursionExhibit.iter (improve L) k x = peak ∧
      ∀ y, y ≤ n → L.score y ≤ L.score (HummblFormalization.RecursionExhibit.iter (improve L) k x) := by
  obtain ⟨k, hk, hopt⟩ := kaizen_stops_via_measure L (L.score peak) hbound x
  have hle : HummblFormalization.RecursionExhibit.iter (improve L) k x ≤ n :=
    exhibit_iter_stays_in_line hU k x hx
  have ⟨hpk, hglob⟩ := unimodal_localOpt_is_peak hU hle hopt
  exact ⟨k, hk, hpk, hglob⟩

/-- Unbounded landscape witnessing necessity of the score bound `B`. -/
def ascent : Landscape where
  nbrs := fun x => [x + 1]
  score := fun x => x

/-- Needed-hypothesis witness (Point 5): without a score bound, kaizen never stops. -/
theorem ascent_never_stops (x : Nat) : improve ascent x ≠ x := by
  intro h
  have := localOpt_of_fixed ascent x h (x + 1) (List.mem_singleton.mpr rfl)
  exact absurd this (by show ¬ (x + 1 ≤ x); omega)

/-- Concrete 5-state two-peak landscape with scores `[1, 2, 0, 5, 1]`. -/
def twoPeaks : Landscape where
  nbrs := fun x => (if x = 0 then [] else [x - 1]) ++ (if x < 4 then [x + 1] else [])
  score := fun x => match x with
    | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 0

/-- Needed-hypothesis witness & concrete 5-state worked example (pitfall 1):
    dropping unimodality causes kaizen from state 0 to stall at local peak 1
    (score 2), below global peak 3 (score 5). -/
theorem kaizen_stalls_at_local_peak :
    iter (improve twoPeaks) 10 0 = 1 ∧ LocalOpt twoPeaks 1 ∧
      twoPeaks.score 1 < twoPeaks.score 3 := by
  refine ⟨by decide, ?_, by decide⟩
  intro y hy
  simp [twoPeaks] at hy
  rcases hy with rfl | rfl <;> decide

end HummblFormalization.Base120.Semantics.RE1
