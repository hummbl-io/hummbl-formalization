/-
# Base120 IN5: Negative Space Framing
-/
import Init

namespace HummblFormalization.Base120.IN5

/-- Formal representation of Negative Space Framing -/
inductive IN5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN5_is_defined : IN5Concept.base ≠ IN5Concept.transformed := by
  decide

end HummblFormalization.Base120.IN5
