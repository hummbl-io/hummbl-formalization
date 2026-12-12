/-
# Base120 CO14: Platformization

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.CO14

/-- Stub for Platformization: two distinct constructors only. -/
inductive CO14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO14_is_defined : CO14Concept.base ≠ CO14Concept.transformed := by
  decide

end HummblFormalization.Base120.CO14
