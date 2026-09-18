/-
# Base120 SY4: Requisite Variety
-/
import Init

namespace HummblFormalization.Base120.SY4

/-- Formal representation of Requisite Variety -/
inductive SY4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY4_is_defined : SY4Concept.base ≠ SY4Concept.transformed := by
  decide

end HummblFormalization.Base120.SY4
