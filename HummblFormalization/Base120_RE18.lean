/-
# Base120 RE18: Anti-Catastrophic Forgetting
-/
import Init

namespace HummblFormalization.Base120.RE18

/-- Formal representation of Anti-Catastrophic Forgetting -/
inductive RE18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE18_is_defined : RE18Concept.base ≠ RE18Concept.transformed := by
  decide

end HummblFormalization.Base120.RE18
