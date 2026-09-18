/-
# Base120 SY7: Path Dependence
-/
import Init

namespace HummblFormalization.Base120.SY7

/-- Formal representation of Path Dependence -/
inductive SY7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY7_is_defined : SY7Concept.base ≠ SY7Concept.transformed := by
  decide

end HummblFormalization.Base120.SY7
