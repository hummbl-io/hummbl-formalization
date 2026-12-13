/-
# Base120 CO8: Layered Abstraction

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.CO8

/-- Stub for Layered Abstraction: two distinct constructors only. -/
inductive CO8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO8_is_defined : CO8Concept.base ≠ CO8Concept.transformed := by
  decide

end HummblFormalization.Base120.CO8
