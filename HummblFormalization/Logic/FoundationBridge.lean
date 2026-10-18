import HummblFormalization.Logic
import Foundation.Propositional.Boolean.Basic

/-!
# Bridge: HUMMBL's propositional pilot → FormalizedFormalLogic/Foundation

`HummblFormalization.Logic` is a small, Init-only propositional calculus with a
proved soundness theorem. This module embeds it into Foundation
(`FormalizedFormalLogic/Foundation`, a broad Lean 4 formalization of mathematical
logic) so that HUMMBL formulas can be read, and later reasoned about, with
Foundation's metatheory.

* `toFFL` translates syntax. Foundation has no primitive `⊤`, so HUMMBL `truth`
  becomes `⊥ → ⊥`. The translation is therefore **not injective**:
  `toFFL_not_injective` records that `truth` and `falsum → falsum` collide.
* `val_toFFL` shows that truth is preserved exactly for the valuation induced by a
  Boolean HUMMBL valuation.
* `derivation_sound_ffl` transports HUMMBL's soundness theorem into Foundation's
  semantics.

No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Logic.FoundationBridge

/-- Foundation's propositional formulas over natural-number atoms. -/
abbrev FFLFormula := FFL.Propositional.Formula ℕ

/-- Translate a HUMMBL formula into Foundation's syntax. -/
def toFFL : Formula → FFLFormula
  | .atom n => .atom n
  | .truth => .imp .falsum .falsum
  | .falsum => .falsum
  | .and p q => .and (toFFL p) (toFFL q)
  | .imp p q => .imp (toFFL p) (toFFL q)

/-- The Foundation (Tarski) valuation induced by a Boolean HUMMBL valuation. -/
def liftVal (v : Valuation) : FFL.Propositional.Tarski.Valuation ℕ := fun n => v n = true

/-- Truth is preserved exactly by the translation. -/
theorem val_toFFL (v : Valuation) (φ : Formula) :
    FFL.Propositional.Formula.val (liftVal v) (toFFL φ) ↔ eval v φ = true := by
  induction φ with
  | atom n => simp [toFFL, liftVal, FFL.Propositional.Formula.val, eval]
  | truth => simp [toFFL, FFL.Propositional.Formula.val, eval]
  | falsum => simp [toFFL, FFL.Propositional.Formula.val, eval]
  | and p q ihp ihq => simp [toFFL, FFL.Propositional.Formula.val, eval, ihp, ihq]
  | imp p q ihp ihq =>
      simp only [toFFL, FFL.Propositional.Formula.val, eval, ihp, ihq]
      cases eval v p <;> cases eval v q <;> simp

/-- HUMMBL's soundness theorem, read in Foundation's semantics: a derivation from `Γ`
yields a formula true under every induced valuation that makes `Γ` true. -/
theorem derivation_sound_ffl {Γ : List Formula} {φ : Formula} (h : Derivation Γ φ)
    (v : Valuation)
    (hv : ∀ ψ ∈ Γ, FFL.Propositional.Formula.val (liftVal v) (toFFL ψ)) :
    FFL.Propositional.Formula.val (liftVal v) (toFFL φ) := by
  rw [val_toFFL]
  exact derivation_sound h v (fun ψ hψ => (val_toFFL v ψ).mp (hv ψ hψ))

/-- The translation identifies `truth` with `falsum → falsum`. -/
theorem toFFL_not_injective : ¬ Function.Injective toFFL := by
  intro hinj
  have h := hinj (a₁ := .truth) (a₂ := .imp .falsum .falsum) rfl
  cases h

end HummblFormalization.Logic.FoundationBridge
