/-
# Base120 DE1: Root Cause Analysis (5 Whys)

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE1

/-- Stub for Root Cause Analysis (5 Whys): two distinct constructors only. -/
inductive DE1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE1_is_defined : DE1Concept.base ≠ DE1Concept.transformed := by
  decide

end HummblFormalization.Base120.DE1
