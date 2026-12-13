/-
# Base120 DE14: Variable Control & Isolation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE14

/-- Stub for Variable Control & Isolation: two distinct constructors only. -/
inductive DE14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE14_is_defined : DE14Concept.base ≠ DE14Concept.transformed := by
  decide

end HummblFormalization.Base120.DE14
