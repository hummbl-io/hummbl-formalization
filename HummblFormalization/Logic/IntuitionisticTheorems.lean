import HummblFormalization.Logic

/-!
# What the pilot calculus *can* prove

`HummblFormalization.Logic` is minimal logic. `PeirceUnderivable` and `MinimalLogic`
show what it cannot derive: Peirce's law, ex falso, and double-negation elimination.
This module is the positive side. It gives explicit derivations of standard theorems
of minimal logic, each read off as a Boolean tautology through `derivation_sound`.

Task and first draft by a claude-code-dispatched worker (DeepSeek-V4-Pro); the
derivations were rewritten by claude-code as explicit proof terms.
No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Logic.Theorems

/-- Negation in minimal logic: `¬p := p → ⊥`. -/
abbrev neg (p : Formula) : Formula := .imp p .falsum

/-- Use a hypothesis from the context. -/
theorem hyp {Γ : List Formula} {φ : Formula} (h : φ ∈ Γ) : Derivation Γ φ :=
  .assumption h

variable (p q r : Formula)

/-- `p → ¬¬p`. Context after the two introductions: `[¬p, p]`. -/
theorem double_neg_intro : Derivation [] (.imp p (neg (neg p))) :=
  .impIntro (.impIntro (.modusPonens (hyp (φ := neg p) (by simp)) (hyp (φ := p) (by simp))))

/-- Contraposition: `(p → q) → (¬q → ¬p)`. Context: `[p, ¬q, p → q]`. -/
theorem contraposition : Derivation [] (.imp (.imp p q) (.imp (neg q) (neg p))) :=
  .impIntro (.impIntro (.impIntro
    (.modusPonens (hyp (φ := neg q) (by simp))
      (.modusPonens (hyp (φ := .imp p q) (by simp)) (hyp (φ := p) (by simp))))))

/-- Triple negation collapses: `¬¬¬p → ¬p`. -/
theorem triple_neg_elim : Derivation [] (.imp (neg (neg (neg p))) (neg p)) :=
  .impIntro (.impIntro
    (.modusPonens (hyp (φ := neg (neg (neg p))) (by simp))
      (.impIntro (.modusPonens (hyp (φ := neg p) (by simp)) (hyp (φ := p) (by simp))))))

/-- Uncurrying: `(p → q → r) → (p ∧ q → r)`. Context: `[p ∧ q, p → q → r]`. -/
theorem uncurry : Derivation [] (.imp (.imp p (.imp q r)) (.imp (.and p q) r)) :=
  .impIntro (.impIntro
    (.modusPonens
      (.modusPonens (hyp (φ := .imp p (.imp q r)) (by simp))
        (.andLeft (hyp (φ := .and p q) (by simp))))
      (.andRight (hyp (φ := .and p q) (by simp)))))

/-- Conjunction commutes: `p ∧ q → q ∧ p`. -/
theorem and_comm : Derivation [] (.imp (.and p q) (.and q p)) :=
  .impIntro (.andIntro (.andRight (hyp (φ := .and p q) (by simp)))
    (.andLeft (hyp (φ := .and p q) (by simp))))

/-- Hypothetical syllogism: `(p → q) → (q → r) → (p → r)`. Context: `[p, q → r, p → q]`. -/
theorem syllogism : Derivation [] (.imp (.imp p q) (.imp (.imp q r) (.imp p r))) :=
  .impIntro (.impIntro (.impIntro
    (.modusPonens (hyp (φ := .imp q r) (by simp))
      (.modusPonens (hyp (φ := .imp p q) (by simp)) (hyp (φ := p) (by simp))))))
/-! ## Each derivation is a Boolean tautology (by soundness) -/

theorem valid_of_derivation {φ : Formula} (h : Derivation [] φ) (v : Valuation) :
    eval v φ = true :=
  derivation_sound h v (fun _ hψ => by cases hψ)

theorem double_neg_intro_valid (v : Valuation) : eval v (.imp p (neg (neg p))) = true :=
  valid_of_derivation (double_neg_intro p) v

theorem contraposition_valid (v : Valuation) :
    eval v (.imp (.imp p q) (.imp (neg q) (neg p))) = true :=
  valid_of_derivation (contraposition p q) v

theorem syllogism_valid (v : Valuation) :
    eval v (.imp (.imp p q) (.imp (.imp q r) (.imp p r))) = true :=
  valid_of_derivation (syllogism p q r) v

end HummblFormalization.Logic.Theorems
