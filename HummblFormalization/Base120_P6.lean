/-
# Base120 P6: Point-of-View Anchoring
-/
import Init

namespace HummblFormalization.Base120.P6

/-- Formal representation of Point-of-View Anchoring -/
inductive P6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P6_is_defined : P6Concept.base ≠ P6Concept.transformed := by
  decide

end HummblFormalization.Base120.P6
