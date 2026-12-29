"""When is every possible future forced? Test examples stay outside the admission ledger."""

from itertools import combinations, product

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundarySY7

open HummblFormalization.Base120.Semantics.SY7

-- One dissenter detects failure of universal lock-in. The positive
-- direction for A is the admitted theorem.
example (inc : Bool) (k a b : Nat) :
    (∀ ps : Arrivals, run inc k ps (a, b) = (a + ps.length, b)) ↔
      inc = true ∧ 0 < k ∧ b + k ≤ a := by
  constructor
  · intro allA
    have h := allA [false]
    cases inc <;> simp [run, step, choose] at h ⊢
    exact h
  · rintro ⟨rfl, hk, ha⟩ ps
    exact lock_in_threshold k hk ps a b ha

-- B is tested separately because choose checks A first.
example (inc : Bool) (k a b : Nat) :
    (∀ ps : Arrivals, run inc k ps (a, b) = (a, b + ps.length)) ↔
      inc = true ∧ 0 < k ∧ a + k ≤ b := by
  constructor
  · intro allB
    have h := allB [true]
    cases inc <;> simp [run, step, choose] at h ⊢
    omega
  · rintro ⟨rfl, hk, hb⟩ ps
    induction ps generalizing b with
    | nil => rfl
    | cons p ps ih =>
      have h : ¬ b + k ≤ a := by omega
      have hs : step true k (a, b) p = (a, b + 1) := by
        simp [step, choose, hk, h, hb]
      change run true k ps (step true k (a, b) p) = _
      rw [hs, ih (b + 1) (by omega), List.length_cons]
      congr 1 <;> omega

end BoundarySY7
"""


class SY7Boundaries(BoundaryProofs):
    model = "SY7"

    def test_live_proofs(self):
        self.check_lean(PROBES)

    def test_all_orders_of_the_five_adopters(self):
        # Predict counts from the first threshold crossing in the raw
        # preferences, independently of the step-by-step adoption rule.
        checks = []
        for positions in combinations(range(5), 2):
            order = [i in positions for i in range(5)]
            for enabled, k in product((False, True), range(6)):
                a = 2
                if enabled and k:
                    for n in range(1, 6):
                        lead = 2 * sum(order[:n]) - n
                        if abs(lead) >= k:
                            a = sum(order[:n]) + (5 - n if lead > 0 else 0)
                            break
                checks.append(
                    f"example : run {str(enabled).lower()} {k} {str(order).lower()} "
                    f"(0, 0) = ({a}, {5 - a}) := by decide"
                )
        self.assertEqual(len(checks), 120)
        self.check_lean("open HummblFormalization.Base120.Semantics.SY7\n" + "\n".join(checks))
