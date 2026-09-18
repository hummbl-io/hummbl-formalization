/-
# Base120 SY13: Incentive Architecture
-/
import Init

namespace HummblFormalization.Base120.SY13

/-- Formal representation of Incentive Architecture -/
inductive SY13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY13_is_defined : SY13Concept.base ≠ SY13Concept.transformed := by
  decide

end HummblFormalization.Base120.SY13
