/-
# Base120 DE6: Taxonomy/Classification

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE6

/-- Stub for Taxonomy/Classification: two distinct constructors only. -/
inductive DE6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE6_is_defined : DE6Concept.base ≠ DE6Concept.transformed := by
  decide

end HummblFormalization.Base120.DE6
