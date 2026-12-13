/-
# Base120 RE18: Anti-Catastrophic Forgetting

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE18

/-- Stub for Anti-Catastrophic Forgetting: two distinct constructors only. -/
inductive RE18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE18_is_defined : RE18Concept.base ≠ RE18Concept.transformed := by
  decide

end HummblFormalization.Base120.RE18
