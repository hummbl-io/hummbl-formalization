/-
# Base120 IN10: Red Teaming
-/
import Init

namespace HummblFormalization.Base120.IN10

/-- Formal representation of Red Teaming -/
inductive IN10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN10_is_defined : IN10Concept.base ≠ IN10Concept.transformed := by
  decide

end HummblFormalization.Base120.IN10
