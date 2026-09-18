/-
# Base120 SY2: System Boundaries
-/
import Init

namespace HummblFormalization.Base120.SY2

/-- Formal representation of System Boundaries -/
inductive SY2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY2_is_defined : SY2Concept.base ≠ SY2Concept.transformed := by
  decide

end HummblFormalization.Base120.SY2
