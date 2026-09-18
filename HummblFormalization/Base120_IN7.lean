/-
# Base120 IN7: Boundary Testing
-/
import Init

namespace HummblFormalization.Base120.IN7

/-- Formal representation of Boundary Testing -/
inductive IN7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN7_is_defined : IN7Concept.base ≠ IN7Concept.transformed := by
  decide

end HummblFormalization.Base120.IN7
