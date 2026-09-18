/-
# Base120 P10: Context Windowing
-/
import Init

namespace HummblFormalization.Base120.P10

/-- Formal representation of Context Windowing -/
inductive P10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P10_is_defined : P10Concept.base ≠ P10Concept.transformed := by
  decide

end HummblFormalization.Base120.P10
