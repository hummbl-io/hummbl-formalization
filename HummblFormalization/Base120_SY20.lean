/-
# Base120 SY20: Systems-of-Systems Coordination
-/
import Init

namespace HummblFormalization.Base120.SY20

/-- Formal representation of Systems-of-Systems Coordination -/
inductive SY20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY20_is_defined : SY20Concept.base ≠ SY20Concept.transformed := by
  decide

end HummblFormalization.Base120.SY20
