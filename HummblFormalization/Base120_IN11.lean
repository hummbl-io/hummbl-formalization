/-
# Base120 IN11: Devil's Advocate Protocol
-/
import Init

namespace HummblFormalization.Base120.IN11

/-- Formal representation of Devil's Advocate Protocol -/
inductive IN11Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN11_is_defined : IN11Concept.base ≠ IN11Concept.transformed := by
  decide

end HummblFormalization.Base120.IN11
