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
  - Both termination theorems assume `∀ y, L.score y ≤ B`. `kaizen_stops`
    gives a fixed point at iterate `B + 1`. `kaizen_stops_via_measure`
    gives a `LocalOpt` within `B - L.score x` steps using
    `RecursionExhibit.measure_converges`.
  - `unimodal_localOpt_is_peak` and `unimodal_kaizen_reaches_global` (closing
    Section 4/6's tautology gap): on any `UnimodalOnLine L n peak` landscape
    (where scores strictly increase for `x < peak` and strictly decrease for
    `peak < x`, with unit-step line neighbors), every local optimum `x ≤ n`
    equals `peak` and achieves the global maximum across `{0, ..., n}`, and
    starting from any `x ≤ n` kaizen reaches `peak` within `L.score peak - L.score x`
    steps. The neighbor lists must include adjacent states. They can also
    include longer jumps within the line, so the score gap and the distance
    to the peak are different quantities.
* **Needed-hypothesis witnesses:**
  - `ascent_never_stops` (general over all `x : Nat` on unbounded `ascent`):
    this particular landscape has no fixed point.
  - `kaizen_stalls_at_local_peak` (concrete 5-state worked example `twoPeaks`,
    scores `[1, 2, 0, 5, 1]`): starting from 0, iterate 10 equals 1. State 1
    is a local optimum with a lower score than state 3.
  - `closed_needed`, `step_right_needed`, and `step_left_needed` (concrete
    finite witnesses): each isolates one structural field of `UnimodalOnLine`
    (`closed`, `step_right`, `step_left`) while preserving all other fields.

## What this is NOT (Points 6 & 8)

* `UnimodalOnLine` covers 1D integer line landscapes and only requires unit
  steps `x ± 1` to be *present* in `L.nbrs x`; it does not forbid arbitrary
  larger jumps within `{0, ..., n}`, so small-step size enforcement (`re1.py`
  pitfall 1 "skipping to a redesign" and pitfall 3 "improvements too large to
  implement quickly") is not enforced by the carrier.
* Other unformalized `re1.py` aspects: continuous optimization,
  multi-dimensional convexity, measurement absence or noise (pitfall 2),
  non-compounding one-off changes (pitfall 4), and escape moves (redesign).
* `kaizen_stalls_at_local_peak`, `closed_needed`, `step_right_needed`, and
  `step_left_needed` are concrete finite worked examples.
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

/-- Take the first listed neighbor with a strictly higher score, if one exists. -/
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

/-- Given a global score bound B, `RecursionExhibit.measure_converges`
    yields a `LocalOpt` within `B - L.score x` steps. -/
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

private theorem unimodal_score_le_peak {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) {y : Nat} (hy : y ≤ n) :
    L.score y ≤ L.score peak := by
  by_cases hle : y ≤ peak
  · exact unimodal_le_peak_left hU (peak - y) y (by omega)
  · have heq : peak + (y - peak) = y := by omega
    rw [← heq]
    exact unimodal_le_peak_right hU (y - peak) (by omega)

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
  exact unimodal_score_le_peak hU hy

private theorem improve_stays_in_line {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) {x : Nat} (hx : x ≤ n) :
    improve L x ≤ n := by
  unfold improve
  split
  · next y hy => exact hU.closed x hx y (List.mem_of_find?_eq_some hy)
  · exact hx

private theorem unimodal_converges_aux {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak) :
    ∀ d x, x ≤ n → L.score peak - L.score x ≤ d →
      ∃ k, k ≤ d ∧
        HummblFormalization.RecursionExhibit.iter (improve L) k x = peak := by
  intro d
  induction d with
  | zero =>
    intro x hx hd
    have hle := unimodal_score_le_peak hU hx
    have hopt : LocalOpt L x := by
      intro y hy
      have hyn := hU.closed x hx y hy
      have hyp := unimodal_score_le_peak hU hyn
      omega
    exact ⟨0, Nat.le_refl 0, (unimodal_localOpt_is_peak hU hx hopt).1⟩
  | succ d ih =>
    intro x hx hd
    rcases improve_monotone L x with hfix | hlt
    · have hopt := localOpt_of_fixed L x hfix
      exact ⟨0, Nat.zero_le _, (unimodal_localOpt_is_peak hU hx hopt).1⟩
    · have hx' : improve L x ≤ n := improve_stays_in_line hU hx
      have hle' := unimodal_score_le_peak hU hx'
      obtain ⟨k, hk, hpk⟩ := ih (improve L x) hx' (by omega)
      refine ⟨k + 1, by omega, ?_⟩
      show improve L (HummblFormalization.RecursionExhibit.iter (improve L) k x) = peak
      rw [← exhibit_iter_shift (improve L) k x]
      exact hpk

/-- Success theorem (general, closing RE1's global-optimality gap): on any
    `UnimodalOnLine L n peak` landscape (with no external score bound needed,
    since `closed`, `rising`, and `falling` already bound scores on `{0, ..., n}`),
    kaizen from any `x ≤ n` converges to `peak` within `L.score peak - L.score x`
    steps. -/
theorem unimodal_kaizen_reaches_global {L : Landscape} {n peak : Nat}
    (hU : UnimodalOnLine L n peak)
    {x : Nat} (hx : x ≤ n) :
    ∃ k, k ≤ L.score peak - L.score x ∧
      HummblFormalization.RecursionExhibit.iter (improve L) k x = peak ∧
      ∀ y, y ≤ n → L.score y ≤ L.score (HummblFormalization.RecursionExhibit.iter (improve L) k x) := by
  obtain ⟨k, hk, hpk⟩ := unimodal_converges_aux hU (L.score peak - L.score x) x hx (Nat.le_refl _)
  refine ⟨k, hk, hpk, ?_⟩
  rw [hpk]
  intro y hy
  exact unimodal_score_le_peak hU hy

/-- Unbounded landscape witnessing necessity of the score bound `B`. -/
def ascent : Landscape where
  nbrs := fun x => [x + 1]
  score := fun x => x

/-- On the unbounded ascent landscape, no state is fixed by improve. -/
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
    the tenth iterate from 0 is local peak 1, which scores below state 3. -/
theorem kaizen_stalls_at_local_peak :
    iter (improve twoPeaks) 10 0 = 1 ∧ LocalOpt twoPeaks 1 ∧
      twoPeaks.score 1 < twoPeaks.score 3 := by
  refine ⟨by decide, ?_, by decide⟩
  intro y hy
  simp [twoPeaks] at hy
  rcases hy with rfl | rfl <;> decide

/-- Landscape on `{0, 1}` (`peak = 1`) violating only `closed` via escape neighbor `2`. -/
def escapeL : Landscape where
  nbrs := fun x => match x with | 0 => [2, 1] | 1 => [0] | _ => []
  score := fun x => match x with | 0 => 0 | 1 => 1 | 2 => 10 | _ => 0

/-- Needed-hypothesis witness (Point 5): dropping `closed` lets kaizen from `0`
    escape to `2` and stall there instead of reaching `peak = 1`. -/
theorem closed_needed :
    (∀ x, x < 1 → x + 1 ∈ escapeL.nbrs x) ∧
    (∀ x, 0 < x → x ≤ 1 → x - 1 ∈ escapeL.nbrs x) ∧
    (∀ x, x < 1 → escapeL.score x < escapeL.score (x + 1)) ∧
    (∀ x, 1 < x → x ≤ 1 → escapeL.score x < escapeL.score (x - 1)) ∧
    ∀ k, HummblFormalization.RecursionExhibit.iter (improve escapeL) k 0 ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; decide
  · intro x hpos hx
    have hx1 : x = 1 := by omega
    subst hx1; decide
  · intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; decide
  · intro x hgt hx; omega
  · intro k
    cases k with
    | zero => decide
    | succ k =>
      have hstep : improve escapeL 0 = 2 := by decide
      have hfix : improve escapeL 2 = 2 := by decide
      have hiter : ∀ m, HummblFormalization.RecursionExhibit.iter (improve escapeL) m 2 = 2 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          show improve escapeL (HummblFormalization.RecursionExhibit.iter (improve escapeL) m 2) = 2
          rw [ih, hfix]
      show improve escapeL (HummblFormalization.RecursionExhibit.iter (improve escapeL) k 0) ≠ 1
      rw [← exhibit_iter_shift (improve escapeL) k 0, hstep, hiter k]
      decide

/-- Landscape on `{0, 1}` (`peak = 1`) violating only `step_right`. -/
def noRightL : Landscape where
  nbrs := fun x => match x with | 1 => [0] | _ => []
  score := fun x => match x with | 0 => 0 | 1 => 1 | _ => 0

/-- Needed-hypothesis witness (Point 5): dropping `step_right` makes `0` a
    `LocalOpt` on `{0, 1}` even though `0 ≠ peak = 1`. -/
theorem step_right_needed :
    (∀ x, x ≤ 1 → ∀ y, y ∈ noRightL.nbrs x → y ≤ 1) ∧
    (∀ x, 0 < x → x ≤ 1 → x - 1 ∈ noRightL.nbrs x) ∧
    (∀ x, x < 1 → noRightL.score x < noRightL.score (x + 1)) ∧
    (∀ x, 1 < x → x ≤ 1 → noRightL.score x < noRightL.score (x - 1)) ∧
    LocalOpt noRightL 0 ∧ (0 : Nat) ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro x hx y hy
    have h01 : x = 0 ∨ x = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [noRightL] at hy
    subst hy; decide
  · intro x hpos hx
    have hx1 : x = 1 := by omega
    subst hx1; decide
  · intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; decide
  · intro x hgt hx; omega
  · intro y hy; simp [noRightL] at hy

/-- Landscape on `{0, 1}` (`peak = 0`) violating only `step_left`. -/
def noLeftL : Landscape where
  nbrs := fun x => match x with | 0 => [1] | _ => []
  score := fun x => match x with | 0 => 1 | 1 => 0 | _ => 0

/-- Needed-hypothesis witness (Point 5): dropping `step_left` makes `1` a
    `LocalOpt` on `{0, 1}` even though `1 ≠ peak = 0`. -/
theorem step_left_needed :
    (∀ x, x ≤ 1 → ∀ y, y ∈ noLeftL.nbrs x → y ≤ 1) ∧
    (∀ x, x < 1 → x + 1 ∈ noLeftL.nbrs x) ∧
    (∀ x, x < 0 → noLeftL.score x < noLeftL.score (x + 1)) ∧
    (∀ x, 0 < x → x ≤ 1 → noLeftL.score x < noLeftL.score (x - 1)) ∧
    LocalOpt noLeftL 1 ∧ (1 : Nat) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro x hx y hy
    have h01 : x = 0 ∨ x = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [noLeftL] at hy
    subst hy; decide
  · intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; decide
  · intro x hx; omega
  · intro x hpos hx
    have hx1 : x = 1 := by omega
    subst hx1; decide
  · intro y hy; simp [noLeftL] at hy

end HummblFormalization.Base120.Semantics.RE1
