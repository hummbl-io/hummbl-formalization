/-
# Base120 SY16: Ecosystem Strategy
-/
import Init

namespace HummblFormalization.Base120.SY16

/-- Formal representation of Ecosystem Strategy -/
inductive SY16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY16_is_defined : SY16Concept.base ≠ SY16Concept.transformed := by
  decide

end HummblFormalization.Base120.SY16
