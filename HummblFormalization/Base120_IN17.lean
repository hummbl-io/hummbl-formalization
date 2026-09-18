/-
# Base120 IN17: Counterfactual Negation
-/
import Init

namespace HummblFormalization.Base120.IN17

/-- Formal representation of Counterfactual Negation -/
inductive IN17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN17_is_defined : IN17Concept.base ≠ IN17Concept.transformed := by
  decide

end HummblFormalization.Base120.IN17
