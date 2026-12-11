/-
# Base120 DE8: Work Breakdown Structure

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE8

/-- Stub for Work Breakdown Structure: two distinct constructors only. -/
inductive DE8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE8_is_defined : DE8Concept.base ≠ DE8Concept.transformed := by
  decide

end HummblFormalization.Base120.DE8
