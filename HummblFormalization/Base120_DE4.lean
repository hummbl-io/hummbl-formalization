/-
# Base120 DE4: Layered Breakdown
-/
import Init

namespace HummblFormalization.Base120.DE4

/-- Formal representation of Layered Breakdown -/
inductive DE4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE4_is_defined : DE4Concept.base ≠ DE4Concept.transformed := by
  decide

end HummblFormalization.Base120.DE4
