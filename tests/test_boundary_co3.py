"""Check CO3 beyond the frozen statements against the actual module source."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryCO3

open HummblFormalization.Base120.Semantics.CO3

-- If the complete chain separates inputs, the first stage must separate them.
example {A B C D : Type} (f : A → B) (g : B → C) (h : C → D)
    (ok : separates (chain (chain f g) h)) : separates f := by
  exact ((exact_criterion f g).mp ((exact_criterion (chain f g) h).mp ok).1).1

-- A decoder can fail outside the image yet undo the pipeline on every input.
example (x : Nat) :
    chain Nat.succ Nat.pred (chain Nat.succ Nat.pred x) = x ∧
      Nat.succ (Nat.pred 0) ≠ 0 := by
  refine ⟨reverse_stages Nat.succ Nat.pred Nat.pred Nat.succ
    (fun _ => rfl) ?_ x, by decide⟩
  rintro _ ⟨u, rfl⟩
  rfl

end BoundaryCO3
"""


class CO3Boundaries(BoundaryProofs):
    model = "CO3"

    def test_live_proofs(self):
        self.check_lean(PROBES)
