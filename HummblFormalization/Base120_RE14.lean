/-
# Base120 RE14: Spiral Learning

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE14

/-- Stub for Spiral Learning: two distinct constructors only. -/
inductive RE14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE14_is_defined : RE14Concept.base ≠ RE14Concept.transformed := by
  decide

end HummblFormalization.Base120.RE14
