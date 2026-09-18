/-
# Base120 RE8: Bootstrapping
-/
import Init

namespace HummblFormalization.Base120.RE8

/-- Formal representation of Bootstrapping -/
inductive RE8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE8_is_defined : RE8Concept.base ≠ RE8Concept.transformed := by
  decide

end HummblFormalization.Base120.RE8
