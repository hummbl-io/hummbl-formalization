/-
# Base120 IN11: Devil's Advocate Protocol

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN11

/-- Stub for Devil's Advocate Protocol: two distinct constructors only. -/
inductive IN11Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN11_is_defined : IN11Concept.base ≠ IN11Concept.transformed := by
  decide

end HummblFormalization.Base120.IN11
