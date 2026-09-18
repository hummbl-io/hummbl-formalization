/-
# Base120 DE17: Orthogonalization
-/
import Init

namespace HummblFormalization.Base120.DE17

/-- Formal representation of Orthogonalization -/
inductive DE17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE17_is_defined : DE17Concept.base ≠ DE17Concept.transformed := by
  decide

end HummblFormalization.Base120.DE17
