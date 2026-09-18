/-
# Base120 P3: Identity Stack
-/
import Init

namespace HummblFormalization.Base120.P3

/-- Formal representation of Identity Stack -/
inductive P3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P3_is_defined : P3Concept.base ≠ P3Concept.transformed := by
  decide

end HummblFormalization.Base120.P3
