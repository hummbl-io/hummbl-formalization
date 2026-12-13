/-
# Base120 SY19: Meta-Model Selection

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY19

/-- Stub for Meta-Model Selection: two distinct constructors only. -/
inductive SY19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY19_is_defined : SY19Concept.base ≠ SY19Concept.transformed := by
  decide

end HummblFormalization.Base120.SY19
