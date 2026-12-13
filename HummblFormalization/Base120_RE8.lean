/-
# Base120 RE8: Bootstrapping

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE8

/-- Stub for Bootstrapping: two distinct constructors only. -/
inductive RE8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE8_is_defined : RE8Concept.base ≠ RE8Concept.transformed := by
  decide

end HummblFormalization.Base120.RE8
