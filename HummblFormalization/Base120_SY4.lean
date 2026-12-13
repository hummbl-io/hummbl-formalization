/-
# Base120 SY4: Requisite Variety

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY4

/-- Stub for Requisite Variety: two distinct constructors only. -/
inductive SY4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY4_is_defined : SY4Concept.base ≠ SY4Concept.transformed := by
  decide

end HummblFormalization.Base120.SY4
