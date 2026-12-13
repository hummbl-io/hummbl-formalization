/-
# Base120 RE2: Feedback Loops

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE2

/-- Stub for Feedback Loops: two distinct constructors only. -/
inductive RE2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE2_is_defined : RE2Concept.base ≠ RE2Concept.transformed := by
  decide

end HummblFormalization.Base120.RE2
