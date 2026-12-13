/-
# Base120 RE6: Recursive Framing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE6

/-- Stub for Recursive Framing: two distinct constructors only. -/
inductive RE6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE6_is_defined : RE6Concept.base ≠ RE6Concept.transformed := by
  decide

end HummblFormalization.Base120.RE6
