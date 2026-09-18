/-
# Base120 RE9: Iterative Prototyping
-/
import Init

namespace HummblFormalization.Base120.RE9

/-- Formal representation of Iterative Prototyping -/
inductive RE9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE9_is_defined : RE9Concept.base ≠ RE9Concept.transformed := by
  decide

end HummblFormalization.Base120.RE9
