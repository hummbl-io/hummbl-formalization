/-
# Base120 DE3: Modularization

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE3

/-- Stub for Modularization: two distinct constructors only. -/
inductive DE3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE3_is_defined : DE3Concept.base ≠ DE3Concept.transformed := by
  decide

end HummblFormalization.Base120.DE3
