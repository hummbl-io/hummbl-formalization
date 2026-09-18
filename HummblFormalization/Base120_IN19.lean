/-
# Base120 IN19: Harm Minimization (Via Negativa)
-/
import Init

namespace HummblFormalization.Base120.IN19

/-- Formal representation of Harm Minimization (Via Negativa) -/
inductive IN19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN19_is_defined : IN19Concept.base ≠ IN19Concept.transformed := by
  decide

end HummblFormalization.Base120.IN19
