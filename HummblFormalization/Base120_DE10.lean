/-
# Base120 DE10: Abstraction Laddering

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE10

/-- Stub for Abstraction Laddering: two distinct constructors only. -/
inductive DE10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE10_is_defined : DE10Concept.base ≠ DE10Concept.transformed := by
  decide

end HummblFormalization.Base120.DE10
