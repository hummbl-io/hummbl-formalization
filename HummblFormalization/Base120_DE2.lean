/-
# Base120 DE2: Factorization

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE2

/-- Stub for Factorization: two distinct constructors only. -/
inductive DE2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE2_is_defined : DE2Concept.base ≠ DE2Concept.transformed := by
  decide

end HummblFormalization.Base120.DE2
