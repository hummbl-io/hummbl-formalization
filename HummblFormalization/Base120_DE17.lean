/-
# Base120 DE17: Orthogonalization

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE17

/-- Stub for Orthogonalization: two distinct constructors only. -/
inductive DE17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE17_is_defined : DE17Concept.base ≠ DE17Concept.transformed := by
  decide

end HummblFormalization.Base120.DE17
