/-
# Base120 SY18: Measurement & Telemetry
-/
import Init

namespace HummblFormalization.Base120.SY18

/-- Formal representation of Measurement & Telemetry -/
inductive SY18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY18_is_defined : SY18Concept.base ≠ SY18Concept.transformed := by
  decide

end HummblFormalization.Base120.SY18
