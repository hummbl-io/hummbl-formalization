"""What guarantees a root? These Lean examples stay outside the admission ledger."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryDE1

open HummblFormalization.Base120.Semantics.DE1

-- No ranking can allow an event to list itself as a cause.
private def selfLink : CauseMap := fun e => [e]

example (e : Nat) : why selfLink e = e ∧ ¬ IsRoot selfLink e := by
  simp [why, selfLink, IsRoot]

example (rank : Nat → Nat) : ¬ Ranked selfLink rank := by
  intro h
  exact Nat.lt_irrefl _ (h 0 0 (by decide))

-- No return to an earlier event, yet no root at any finite depth.
private def ray : CauseMap := fun e => [e + 1]

private theorem ray_steps (e k : Nat) : iter (why ray) k e = e + k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    simp [iter, why, ray, ih]
    omega

example (e k : Nat) (hk : 0 < k) : iter (why ray) k e ≠ e := by
  rw [ray_steps]
  omega

private theorem ray_no_root (e k : Nat) : ¬ IsRoot ray (iter (why ray) k e) := by
  simp [IsRoot, ray]

example (rank : Nat → Nat) : ¬ Ranked ray rank := by
  intro h
  exact ray_no_root 0 (rank 0) (why_reaches_root ray rank h (rank 0) 0 (Nat.le_refl _))

-- The starting rank is sufficient even when it overestimates the depth.
example : Ranked chain (fun e => e + 4) ∧ IsRoot chain (iter (why chain) 1 1) := by
  constructor
  · intro e c hc
    exact Nat.add_lt_add_right (chain_ranked e c hc) 4
  · decide

-- Reversing the lists can change the selected cause while preserving the rank bound.
example (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank)
    (n e : Nat) (hn : rank e ≤ n) : IsRoot causes (iter (whyLast causes) n e) := by
  let rev : CauseMap := fun x => (causes x).reverse
  have hr : Ranked rev rank := by
    intro x c hc
    exact h x c (by simpa [rev] using hc)
  have hroot := why_reaches_root rev rank hr n e hn
  change (causes (iter (whyLast causes) n e)).reverse = [] at hroot
  simpa [IsRoot] using hroot

end BoundaryDE1
"""


class DE1Boundaries(BoundaryProofs):
    model = "DE1"
    dependencies = ("RecursionExhibit",)

    def test_live_proofs(self):
        self.check_lean(PROBES)
