/-
# Base120 RE17: Versioning & Diff
-/
import Init

namespace HummblFormalization.Base120.RE17

/-- Formal representation of Versioning & Diff -/
inductive RE17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE17_is_defined : RE17Concept.base ≠ RE17Concept.transformed := by
  decide

end HummblFormalization.Base120.RE17
