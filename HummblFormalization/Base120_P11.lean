/-
# Base120 P11: Role Perspective-Taking
-/
import Init

namespace HummblFormalization.Base120.P11

/-- Formal representation of Role Perspective-Taking -/
inductive P11Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P11_is_defined : P11Concept.base ≠ P11Concept.transformed := by
  decide

end HummblFormalization.Base120.P11
