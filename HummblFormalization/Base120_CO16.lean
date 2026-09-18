/-
# Base120 CO16: System Integration Testing
-/
import Init

namespace HummblFormalization.Base120.CO16

/-- Formal representation of System Integration Testing -/
inductive CO16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO16_is_defined : CO16Concept.base ≠ CO16Concept.transformed := by
  decide

end HummblFormalization.Base120.CO16
