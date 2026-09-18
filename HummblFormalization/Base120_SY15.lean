/-
# Base120 SY15: Multi-Scale Alignment
-/
import Init

namespace HummblFormalization.Base120.SY15

/-- Formal representation of Multi-Scale Alignment -/
inductive SY15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY15_is_defined : SY15Concept.base ≠ SY15Concept.transformed := by
  decide

end HummblFormalization.Base120.SY15
