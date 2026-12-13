/-
# Base120 IN4: Contra-Logic

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN4

/-- Stub for Contra-Logic: two distinct constructors only. -/
inductive IN4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN4_is_defined : IN4Concept.base ≠ IN4Concept.transformed := by
  decide

end HummblFormalization.Base120.IN4
