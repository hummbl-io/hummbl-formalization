/-
# Base120 RE19: Auto-Refactor
-/
import Init

namespace HummblFormalization.Base120.RE19

/-- Formal representation of Auto-Refactor -/
inductive RE19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE19_is_defined : RE19Concept.base ≠ RE19Concept.transformed := by
  decide

end HummblFormalization.Base120.RE19
