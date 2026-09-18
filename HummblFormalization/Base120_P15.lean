/-
# Base120 P15: Assumption Surfacing
-/
import Init

namespace HummblFormalization.Base120.P15

/-- Formal representation of Assumption Surfacing -/
inductive P15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P15_is_defined : P15Concept.base ≠ P15Concept.transformed := by
  decide

end HummblFormalization.Base120.P15
