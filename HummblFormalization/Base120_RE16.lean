/-
# Base120 RE16: Retrospective -> Prospective Loop
-/
import Init

namespace HummblFormalization.Base120.RE16

/-- Formal representation of Retrospective -> Prospective Loop -/
inductive RE16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE16_is_defined : RE16Concept.base ≠ RE16Concept.transformed := by
  decide

end HummblFormalization.Base120.RE16
