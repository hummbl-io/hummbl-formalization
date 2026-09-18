/-
# Base120 RE14: Spiral Learning
-/
import Init

namespace HummblFormalization.Base120.RE14

/-- Formal representation of Spiral Learning -/
inductive RE14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE14_is_defined : RE14Concept.base ≠ RE14Concept.transformed := by
  decide

end HummblFormalization.Base120.RE14
