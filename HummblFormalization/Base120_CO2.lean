/-
# Base120 CO2: Chunking

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.CO2

/-- Stub for Chunking: two distinct constructors only. -/
inductive CO2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO2_is_defined : CO2Concept.base ≠ CO2Concept.transformed := by
  decide

end HummblFormalization.Base120.CO2
