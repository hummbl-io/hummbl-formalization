"""Check DE5 beyond the frozen statements against the actual module source."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryDE5

open HummblFormalization.Base120.Semantics.DE5

-- The empty product has only one point. No coordinate is needed.
example {A B : Type} (f : Point 0 A → B) (keep : Mask 0) (fill : Point 0 A) :
    Recovers f keep fill := by
  apply (recovers_iff_stable f keep fill).mpr
  intro i
  exact Fin.elim0 i

-- The arbitrary fill in the theorem really can be changed.
example {n : Nat} {A B : Type} (f : Point n A → B) (k : Mask n)
    (a b : Point n A) (h : Recovers f k a) : Recovers f k b :=
  (recovers_iff_stable f k b).mpr ((recovers_iff_stable f k a).mp h)

-- On a restricted diagonal domain, either coordinate recovers the first.
-- Their empty intersection loses the ability to distinguish the two points.
example :
    (∀ b : Bool, (bits b b) 0 = b ∧ (bits b b) 1 = b) ∧
    project (bits false false) (bits true true) (bits false false) =
      project (bits false false) (bits true true) (bits true true) ∧
    (bits true true) 0 ≠ (bits false false) 0 := by
  refine ⟨fun b => ⟨rfl, rfl⟩, ?_, by decide⟩
  funext i
  simp [project, bits]

end BoundaryDE5
"""


class DE5Boundaries(BoundaryProofs):
    model = "DE5"

    def test_live_proofs(self):
        self.check_lean(PROBES)
