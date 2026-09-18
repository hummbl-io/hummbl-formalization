/-
# Base120 SY19: Meta-Model Selection
-/
import Init

namespace HummblFormalization.Base120.SY19

/-- Formal representation of Meta-Model Selection -/
inductive SY19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY19_is_defined : SY19Concept.base ≠ SY19Concept.transformed := by
  decide

end HummblFormalization.Base120.SY19
