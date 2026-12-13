/-
# Base120 RE19: Auto-Refactor

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE19

/-- Stub for Auto-Refactor: two distinct constructors only. -/
inductive RE19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE19_is_defined : RE19Concept.base ≠ RE19Concept.transformed := by
  decide

end HummblFormalization.Base120.RE19
