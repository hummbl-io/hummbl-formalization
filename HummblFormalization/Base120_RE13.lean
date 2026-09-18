/-
# Base120 RE13: Gradient Descent Heuristic
-/
import Init

namespace HummblFormalization.Base120.RE13

/-- Formal representation of Gradient Descent Heuristic -/
inductive RE13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE13_is_defined : RE13Concept.base ≠ RE13Concept.transformed := by
  decide

end HummblFormalization.Base120.RE13
