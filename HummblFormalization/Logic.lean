/-
# A small propositional proof system

This module is a kernel-checked logic pilot for HUMMBL formalization.
It separates object-language syntax, derivations, and Boolean semantics.
The soundness theorem is the useful boundary: for every valuation satisfying
the context assumptions, a derivation cannot prove a formula that its
valuation semantics rejects.
-/

import Init

namespace HummblFormalization.Logic

inductive Formula where
  | atom : Nat → Formula
  | truth : Formula
  | falsum : Formula
  | and : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  deriving DecidableEq, Repr

abbrev Valuation := Nat → Bool

def eval : Valuation → Formula → Bool
  | v, .atom n => v n
  | _, .truth => true
  | _, .falsum => false
  | v, .and p q => eval v p && eval v q
  | v, .imp p q => !eval v p || eval v q

def Satisfies (v : Valuation) (Γ : List Formula) : Prop :=
  ∀ φ, φ ∈ Γ → eval v φ = true

inductive Derivation : List Formula → Formula → Prop where
  | assumption {Γ φ} : φ ∈ Γ → Derivation Γ φ
  | truth {Γ} : Derivation Γ .truth
  | andIntro {Γ p q} :
      Derivation Γ p → Derivation Γ q → Derivation Γ (.and p q)
  | andLeft {Γ p q} : Derivation Γ (.and p q) → Derivation Γ p
  | andRight {Γ p q} : Derivation Γ (.and p q) → Derivation Γ q
  | impIntro {Γ p q} : Derivation (p :: Γ) q → Derivation Γ (.imp p q)
  | modusPonens {Γ p q} :
      Derivation Γ (.imp p q) → Derivation Γ p → Derivation Γ q

def ValidUnder (Γ : List Formula) (φ : Formula) : Prop :=
  ∀ v, Satisfies v Γ → eval v φ = true

theorem derivation_sound : ∀ {Γ φ}, Derivation Γ φ → ValidUnder Γ φ := by
  intro Γ φ h
  induction h with
  | assumption hmem =>
      intro v hv
      exact hv _ hmem
  | truth =>
      intro v hv
      rfl
  | andIntro hp hq ihp ihq =>
      intro v hv
      simp [eval, ihp v hv, ihq v hv]
  | @andLeft Γ p q h ih =>
      intro v hv
      have hval := ih v hv
      cases hp : eval v p <;> cases hq : eval v q <;>
        simp [eval, hp, hq] at hval ⊢
  | @andRight Γ p q h ih =>
      intro v hv
      have hval := ih v hv
      cases hp : eval v p <;> cases hq : eval v q <;>
        simp [eval, hp, hq] at hval ⊢
  | @impIntro Γ p q h ih =>
      intro v hv
      by_cases hp : eval v p = true
      · have hv' : Satisfies v (p :: Γ) := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hp
          · exact hv r hr
        have hq : eval v q = true := ih v hv'
        simp [eval, hp, hq]
      · simp [eval, hp]
  | @modusPonens Γ p q hi hp ihi ihp =>
      intro v hv
      have hival : eval v p = false ∨ eval v q = true := by
        simpa [eval] using ihi v hv
      have hpval : eval v p = true := ihp v hv
      rcases hival with hfalse | hq
      · rw [hfalse] at hpval
        cases hpval
      · exact hq

/-- A concrete derivation of `p → p`. -/
theorem identity (p : Formula) : Derivation [] (.imp p p) := by
  apply Derivation.impIntro
  exact Derivation.assumption (by simp)

/-- The semantic identity theorem is obtained from the proof-system soundness theorem. -/
theorem identity_valid (p : Formula) : ValidUnder [] (.imp p p) :=
  derivation_sound (identity p)

end HummblFormalization.Logic
