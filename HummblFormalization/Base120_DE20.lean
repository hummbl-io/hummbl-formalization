/-
# Base120 DE20: Partition-and-Conquer

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE20

/-- Stub for Partition-and-Conquer: two distinct constructors only. -/
inductive DE20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE20_is_defined : DE20Concept.base ≠ DE20Concept.transformed := by
  decide

end HummblFormalization.Base120.DE20
