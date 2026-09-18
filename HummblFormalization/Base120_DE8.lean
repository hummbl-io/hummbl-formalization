/-
# Base120 DE8: Work Breakdown Structure
-/
import Init

namespace HummblFormalization.Base120.DE8

/-- Formal representation of Work Breakdown Structure -/
inductive DE8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE8_is_defined : DE8Concept.base ≠ DE8Concept.transformed := by
  decide

end HummblFormalization.Base120.DE8
