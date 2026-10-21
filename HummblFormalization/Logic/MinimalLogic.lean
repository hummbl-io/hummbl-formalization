import HummblFormalization.Logic.PeirceUnderivable

namespace HummblFormalization.Logic.Minimal

open HummblFormalization.Logic
open HummblFormalization.Logic.Peirce (G3 evalG3 evalG3_sound_strong)

set_option maxHeartbeats 400000

/--
1. evalF: evaluation into G3 where `falsum` is mapped to a constant `f`
   supplied as a parameter. All other connectives are interpreted as in evalG3.
-/
def evalF (f : G3) (v : Nat → G3) : Formula → G3
  | .atom n => v n
  | .truth => G3.one
  | .falsum => f
  | .and p q => min (evalF f v p) (evalF f v q)
  | .imp p q => G3.himp (evalF f v p) (evalF f v q)

/--
2. Strengthened soundness for evalF: for every f, if c ≤ evalF f v ψ for all ψ∈Γ,
   then c ≤ evalF f v φ.
   The proof copies the structure of evalG3_sound_strong; it never depends on
   the value of falsum because Derivation has no rule that mentions falsum.
-/
theorem evalF_sound_strong {Γ : List Formula} {φ : Formula}
    (h : Derivation Γ φ) (f : G3) (v : Nat → G3) (c : G3)
    (hbound : ∀ ψ ∈ Γ, c ≤ evalF f v ψ) : c ≤ evalF f v φ := by
  induction h generalizing c with
  | assumption hmem =>
      exact hbound _ hmem
  | truth =>
      simp [evalF]; exact G3.le_top c
  | andIntro h₁ h₂ ih₁ ih₂ =>
      simp [evalF]
      apply G3.le_min (ih₁ c hbound) (ih₂ c hbound)
  | @andLeft Γ p q h ih =>
      have h_inner : c ≤ evalF f v (.and p q) := ih c hbound
      simp [evalF] at h_inner
      have h_inf_le : min (evalF f v p) (evalF f v q) ≤ evalF f v p := G3.min_le_left _ _
      exact G3.le_trans h_inner h_inf_le
  | @andRight Γ p q h ih =>
      have h_inner : c ≤ evalF f v (.and p q) := ih c hbound
      simp [evalF] at h_inner
      have h_inf_le : min (evalF f v p) (evalF f v q) ≤ evalF f v q := G3.min_le_right _ _
      exact G3.le_trans h_inner h_inf_le
  | @impIntro Γ p q h ih =>
      simp [evalF]
      rw [G3.le_himp_iff]
      have hbound_ext : ∀ ψ ∈ (p :: Γ), min c (evalF f v p) ≤ evalF f v ψ := by
        intro ψ hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact G3.min_le_right _ _
        · have hc : min c (evalF f v p) ≤ c := G3.min_le_left c (evalF f v p)
          have hb := hbound ψ hmem'
          exact G3.le_trans hc hb
      exact ih (min c (evalF f v p)) hbound_ext
  | @modusPonens Γ p q hp hi ihp ihi =>
      have himp_val : c ≤ G3.himp (evalF f v p) (evalF f v q) := by
        simpa [evalF] using ihp c hbound
      have h_adj : min c (evalF f v p) ≤ evalF f v q :=
        (G3.le_himp_iff c (evalF f v p) (evalF f v q)).mp himp_val
      have hp_val : c ≤ evalF f v p := ihi c hbound
      have h_inf_eq : min c (evalF f v p) = c := by
        revert hp_val; generalize evalF f v p = x; cases c <;> cases x <;> decide
      rw [h_inf_eq] at h_adj
      exact h_adj

/--
3. `exfalso` (⊥ → p) is not derivable in minimal logic.
   Countermodel: f = half (falsum is just a constant), v 0 = zero.
   Then evalF half v (.imp .falsum (.atom 0)) = himp(half, zero) = zero ≠ one.
-/
theorem exfalso_not_derivable : ¬ Derivation [] (.imp .falsum (.atom 0)) := by
  intro hderiv
  let f : G3 := .half
  let v : Nat → G3 := λ _ => .zero
  have hound : ∀ ψ ∈ ([] : List Formula), G3.one ≤ evalF f v ψ := by
    intro ψ h; cases h
  have h_result : G3.one ≤ evalF f v (.imp .falsum (.atom 0)) :=
    evalF_sound_strong hderiv f v G3.one hound
  have h_eval : evalF f v (.imp .falsum (.atom 0)) = G3.zero := by
    simp [evalF, v, f]
    decide
  rw [h_eval] at h_result
  have : ¬ (G3.one ≤ G3.zero) := by decide
  exact this h_result

/--
4. Double-negation elimination: ((p → ⊥) → ⊥) → p is not derivable in minimal logic.
   Countermodel: f = one (falsum is logically equivalent to truth),
   v 0 = half.
   Trace:
     evalF one v .falsum = one
     evalF one v (.atom 0) = half
     evalF one v (.imp (.atom 0) .falsum) = himp(half, one) = one
     evalF one v (.imp (.imp (.atom 0) .falsum) .falsum) = himp(one, one) = one
     evalF one v (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0))
       = himp(one, half) = half ≠ one
-/
theorem dne_not_derivable :
    ¬ Derivation [] (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0)) := by
  intro hderiv
  let f : G3 := .one
  let v : Nat → G3 := λ _ => .half
  have hound : ∀ ψ ∈ ([] : List Formula), G3.one ≤ evalF f v ψ := by
    intro ψ h; cases h
  have h_result : G3.one ≤ evalF f v
      (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0)) :=
    evalF_sound_strong hderiv f v G3.one hound
  have h_eval : evalF f v (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0)) = G3.half := by
    simp [evalF, v, f]
    decide
  rw [h_eval] at h_result
  have : ¬ (G3.one ≤ G3.half) := by decide
  exact this h_result

/--
5. Both exfalso and DNE formulas are Boolean-valid.
   Proof by exhaustive cases on the single atom v 0.
-/

theorem exfalso_bool_valid : ∀ v : Nat → Bool, eval v (.imp .falsum (.atom 0)) = true := by
  intro v
  simp [eval]

theorem dne_bool_valid :
    ∀ v : Nat → Bool, eval v (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0)) = true := by
  intro v
  simp [eval]

end HummblFormalization.Logic.Minimal
