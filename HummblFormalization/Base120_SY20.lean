/-
# Base120 SY20: Systems-of-Systems Coordination

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY20

/-- Stub for Systems-of-Systems Coordination: two distinct constructors only. -/
inductive SY20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY20_is_defined : SY20Concept.base ≠ SY20Concept.transformed := by
  decide

end HummblFormalization.Base120.SY20
