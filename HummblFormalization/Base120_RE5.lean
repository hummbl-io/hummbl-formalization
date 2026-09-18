/-
# Base120 RE5: Fractal Reasoning
-/
import Init

namespace HummblFormalization.Base120.RE5

/-- Formal representation of Fractal Reasoning -/
inductive RE5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE5_is_defined : RE5Concept.base ≠ RE5Concept.transformed := by
  decide

end HummblFormalization.Base120.RE5
