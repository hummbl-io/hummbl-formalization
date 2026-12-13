/-
# Base120 SY18: Measurement & Telemetry

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY18

/-- Stub for Measurement & Telemetry: two distinct constructors only. -/
inductive SY18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY18_is_defined : SY18Concept.base ≠ SY18Concept.transformed := by
  decide

end HummblFormalization.Base120.SY18
