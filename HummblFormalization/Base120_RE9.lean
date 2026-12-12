/-
# Base120 RE9: Iterative Prototyping

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE9

/-- Stub for Iterative Prototyping: two distinct constructors only. -/
inductive RE9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE9_is_defined : RE9Concept.base ≠ RE9Concept.transformed := by
  decide

end HummblFormalization.Base120.RE9
