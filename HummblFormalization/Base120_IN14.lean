/-
# Base120 IN14: Second-Order Effects (Inverted)
-/
import Init

namespace HummblFormalization.Base120.IN14

/-- Formal representation of Second-Order Effects (Inverted) -/
inductive IN14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN14_is_defined : IN14Concept.base ≠ IN14Concept.transformed := by
  decide

end HummblFormalization.Base120.IN14
