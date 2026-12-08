/-
# Base120 IN20: Antigoals & Anti-Patterns Catalog

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN20

/-- Stub for Antigoals & Anti-Patterns Catalog: two distinct constructors only. -/
inductive IN20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN20_is_defined : IN20Concept.base ≠ IN20Concept.transformed := by
  decide

end HummblFormalization.Base120.IN20
