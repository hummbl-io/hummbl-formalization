/-
# Base120 IN12: Failure First Design

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN12

/-- Stub for Failure First Design: two distinct constructors only. -/
inductive IN12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN12_is_defined : IN12Concept.base ≠ IN12Concept.transformed := by
  decide

end HummblFormalization.Base120.IN12
