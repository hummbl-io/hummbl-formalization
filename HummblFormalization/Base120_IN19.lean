/-
# Base120 IN19: Harm Minimization (Via Negativa)

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN19

/-- Stub for Harm Minimization (Via Negativa): two distinct constructors only. -/
inductive IN19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN19_is_defined : IN19Concept.base ≠ IN19Concept.transformed := by
  decide

end HummblFormalization.Base120.IN19
