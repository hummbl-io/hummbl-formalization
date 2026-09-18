/-
# Base120 SY6: Feedback Structure Mapping
-/
import Init

namespace HummblFormalization.Base120.SY6

/-- Formal representation of Feedback Structure Mapping -/
inductive SY6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY6_is_defined : SY6Concept.base ≠ SY6Concept.transformed := by
  decide

end HummblFormalization.Base120.SY6
