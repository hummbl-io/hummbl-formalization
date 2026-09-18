/-
# Base120 RE4: Nested Narratives
-/
import Init

namespace HummblFormalization.Base120.RE4

/-- Formal representation of Nested Narratives -/
inductive RE4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE4_is_defined : RE4Concept.base ≠ RE4Concept.transformed := by
  decide

end HummblFormalization.Base120.RE4
