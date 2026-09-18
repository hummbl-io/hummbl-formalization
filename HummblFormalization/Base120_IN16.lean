/-
# Base120 IN16: Inverse Optimization
-/
import Init

namespace HummblFormalization.Base120.IN16

/-- Formal representation of Inverse Optimization -/
inductive IN16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN16_is_defined : IN16Concept.base ≠ IN16Concept.transformed := by
  decide

end HummblFormalization.Base120.IN16
