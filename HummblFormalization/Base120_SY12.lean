/-
# Base120 SY12: Protocol/Interface Standards
-/
import Init

namespace HummblFormalization.Base120.SY12

/-- Formal representation of Protocol/Interface Standards -/
inductive SY12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY12_is_defined : SY12Concept.base ≠ SY12Concept.transformed := by
  decide

end HummblFormalization.Base120.SY12
