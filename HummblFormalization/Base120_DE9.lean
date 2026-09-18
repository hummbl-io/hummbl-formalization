/-
# Base120 DE9: Signal Separation
-/
import Init

namespace HummblFormalization.Base120.DE9

/-- Formal representation of Signal Separation -/
inductive DE9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE9_is_defined : DE9Concept.base ≠ DE9Concept.transformed := by
  decide

end HummblFormalization.Base120.DE9
