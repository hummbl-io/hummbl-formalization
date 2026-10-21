import HummblFormalization.Logic

namespace HummblFormalization.Logic.Peirce

set_option maxHeartbeats 400000

/-
# G3: a three-element Heyting-style truth domain

```
  one
  |
 half
  |
 zero
```

Order: zero < half < one (total order)
Meet: minimum (zero ⊓ half = zero, etc.)
Heyting implication a⇨b = one if a≤b, else b
-/

inductive G3 : Type where
  | zero | half | one
  deriving DecidableEq, Repr

namespace G3

/-- Boolean order: `zero ≤ everything`, `half ≤ half, one`, `one ≤ one`. -/
def ble (a b : G3) : Bool :=
  match a, b with
  | .zero, _ => true
  | .half, .half => true
  | .half, .one => true
  | .one, .one => true
  | _, _ => false

/-- The order is the Boolean one, so it is decidable by construction. -/
instance : LE G3 := ⟨fun a b => ble a b = true⟩

instance (a b : G3) : Decidable (a ≤ b) := inferInstanceAs (Decidable (ble a b = true))

theorem le_refl (a : G3) : a ≤ a := by cases a <;> decide

theorem le_trans {a b c : G3} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  revert hab hbc; cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm {a b : G3} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  revert hab hba; cases a <;> cases b <;> decide

theorem le_top (a : G3) : a ≤ .one := by cases a <;> decide

theorem bot_le (a : G3) : .zero ≤ a := by cases a <;> decide

/-- Meet: minimum under the order. -/
def inf (a b : G3) : G3 :=
  match a, b with
  | .zero, _ => .zero
  | _, .zero => .zero
  | .half, .half => .half
  | .half, .one => .half
  | .one, .half => .half
  | .one, .one => .one

instance : Min G3 := ⟨inf⟩

theorem min_le_left (a b : G3) : min a b ≤ a := by
  cases a <;> cases b <;> decide

theorem min_le_right (a b : G3) : min a b ≤ b := by
  cases a <;> cases b <;> decide

theorem le_min {a b c : G3} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  revert ha hb; cases a <;> cases b <;> cases c <;> decide

/-- Heyting implication: `a ⇨ b = one` if `a ≤ b`, else `b`. -/
def himp (a b : G3) : G3 :=
  if ble a b then .one else b

/-- The Heyting adjunction `c ≤ (b ⇨ d) ↔ min c b ≤ d`, by exhaustion over 27 cases. -/
theorem le_himp_iff (a b c : G3) : a ≤ himp b c ↔ min a b ≤ c := by
  cases a <;> cases b <;> cases c <;> decide
end G3

/--
Evaluation of a Formula into G3: atom values come from the valuation v;
truth ↦ one; falsum ↦ zero; conjunction = min; implication via G3.himp.
-/
def evalG3 (v : Nat → G3) : Formula → G3
  | .atom n => v n
  | .truth => G3.one
  | .falsum => G3.zero
  | .and p q => min (evalG3 v p) (evalG3 v q)
  | .imp p q => G3.himp (evalG3 v p) (evalG3 v q)

section soundness

/--
The strengthened statement for soundness over G3.
If c ≤ evalG3 v ψ for all ψ∈Γ (i.e., c is a lower bound of the context),
then c ≤ evalG3 v φ.

This is the "context as lower bound" version that makes impIntro go through.
The designated-value version (all premises = one → conclusion = one) fails
for impIntro because it is not strong enough as an induction hypothesis.

Strategy for impIntro: We have c ≤ evalG3 v ψ for all ψ∈Γ.
We need c ≤ himp(evalG3 v p, evalG3 v q).
We don't have c ≤ evalG3 v p. But c' = min c (evalG3 v p) is ≤ evalG3 v p
and ≤ c, so c' is a lower bound of the extended context p::Γ.
By IH, min c (evalG3 v p) ≤ evalG3 v q.
By the adjunction (le_himp_iff): c ≤ himp(evalG3 v p, evalG3 v q) ↔
  min c (evalG3 v p) ≤ evalG3 v q. Done.
-/
theorem evalG3_sound_strong {Γ : List Formula} {φ : Formula}
    (h : Derivation Γ φ) (v : Nat → G3) (c : G3)
    (hbound : ∀ ψ ∈ Γ, c ≤ evalG3 v ψ) : c ≤ evalG3 v φ := by
  induction h generalizing c with
  | assumption hmem =>
      exact hbound _ hmem
  | truth =>
      simp [evalG3]; exact G3.le_top c
  | andIntro h₁ h₂ ih₁ ih₂ =>
      simp [evalG3]
      apply G3.le_min (ih₁ c hbound) (ih₂ c hbound)
  | @andLeft Γ p q h ih =>
      have h_inner : c ≤ evalG3 v (.and p q) := ih c hbound
      simp [evalG3] at h_inner
      have h_inf_le : min (evalG3 v p) (evalG3 v q) ≤ evalG3 v p := G3.min_le_left _ _
      exact G3.le_trans h_inner h_inf_le
  | @andRight Γ p q h ih =>
      have h_inner : c ≤ evalG3 v (.and p q) := ih c hbound
      simp [evalG3] at h_inner
      have h_inf_le : min (evalG3 v p) (evalG3 v q) ≤ evalG3 v q := G3.min_le_right _ _
      exact G3.le_trans h_inner h_inf_le
  | @impIntro Γ p q h ih =>
      simp [evalG3]
      -- Goal: c ≤ G3.himp (evalG3 v p) (evalG3 v q)
      -- Use the adjunction: c ≤ himp b d ↔ min c b ≤ d
      rw [G3.le_himp_iff]
      have hbound_ext : ∀ ψ ∈ (p :: Γ), min c (evalG3 v p) ≤ evalG3 v ψ := by
        intro ψ hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact G3.min_le_right _ _
        · have hc : min c (evalG3 v p) ≤ c := G3.min_le_left c (evalG3 v p)
          have hb := hbound ψ hmem'
          exact G3.le_trans hc hb
      exact ih (min c (evalG3 v p)) hbound_ext
  | @modusPonens Γ p q hp hi ihp ihi =>
      have himp_val : c ≤ G3.himp (evalG3 v p) (evalG3 v q) := by
        simpa [evalG3] using ihp c hbound
      have h_adj : min c (evalG3 v p) ≤ evalG3 v q :=
        (G3.le_himp_iff c (evalG3 v p) (evalG3 v q)).mp himp_val
      have hp_val : c ≤ evalG3 v p := ihi c hbound
      -- In G3, if c ≤ x then min c x = c
      have h_inf_eq : min c (evalG3 v p) = c := by
        revert hp_val; generalize evalG3 v p = x; cases c <;> cases x <;> decide
      rw [h_inf_eq] at h_adj
      exact h_adj

/--
Soundness for the designated-value semantics:
if Γ derives φ, and for every ψ∈Γ, evalG3 v ψ = one,
then evalG3 v φ = one.
-/
theorem derivation_sound_G3 {Γ : List Formula} {φ : Formula}
    (h : Derivation Γ φ) (v : Nat → G3) (hgo : ∀ ψ ∈ Γ, evalG3 v ψ = G3.one) :
    evalG3 v φ = G3.one := by
  have hbound : ∀ ψ ∈ Γ, G3.one ≤ evalG3 v ψ := by
    intro ψ hmem
    rw [hgo ψ hmem]
    exact G3.le_refl G3.one
  have h_result : G3.one ≤ evalG3 v φ := evalG3_sound_strong h v G3.one hbound
  generalize evalG3 v φ = x at h_result ⊢
  revert h_result; cases x <;> decide

end soundness

section peirce

/--
Peirce's law in Formula form: ((p → q) → p) → p
-/
def peirce (p q : Formula) : Formula :=
  .imp (.imp (.imp p q) p) p

/--
Counterexample: with p↦half, q↦zero, Peirce's law evaluates to half (not one).
Trace:
  p = half, q = zero
  p → q = himp(half, zero) = zero          (half ≰ zero)
  (p→q) → p = himp(zero, half) = one       (zero ≤ half)
  ((p→q)→p) → p = himp(one, half) = half   (one ≰ half)
Result: half ≠ one.
-/
theorem peirce_counterexample :
    evalG3 (λ n => match n with | 0 => G3.half | _ => G3.zero)
           (peirce (.atom 0) (.atom 1)) ≠ G3.one := by
  decide

/--
The semantic demonstration that Peirce's law fails under some G3 valuation.
-/
theorem peirce_not_valid : ∃ (v : Nat → G3),
    evalG3 v (peirce (.atom 0) (.atom 1)) ≠ G3.one :=
  ⟨_, peirce_counterexample⟩

/--
Peirce's law is not derivable from no assumptions.
Proof: if derivable, soundness gives validity under every G3 valuation;
the counterexample contradicts this.
-/
theorem peirce_not_derivable :
    ¬ Derivation [] (peirce (.atom 0) (.atom 1)) := by
  intro hderiv
  rcases peirce_not_valid with ⟨v, hv⟩
  have hsound := derivation_sound_G3 hderiv v (by
    intro ψ h; cases h)
  exact hv hsound

/--
Peirce's law IS valid under Boolean semantics.
Proof: exhaustive case analysis on the two atoms (four cases total).
-/
theorem peirce_bool_valid :
    ∀ v : Nat → Bool, eval v (peirce (.atom 0) (.atom 1)) = true := by
  intro v
  simp [peirce, eval]
  by_cases h0 : v 0
  · simp [h0]
  · by_cases h1 : v 1
    · simp [h0, h1]
    · simp [h0, h1]

end peirce

end HummblFormalization.Logic.Peirce
