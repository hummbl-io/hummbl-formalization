"""How long can a first-improvement path be? Test examples stay outside the admission ledger."""

from itertools import permutations, product

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryRE1

open HummblFormalization.Base120.Semantics.RE1

-- Even a bound on the score of one later iterate suffices for this run.
example (L : Landscape) (x d : Nat)
    (h : L.score (iter (improve L) (d + 1) x) ≤ L.score x + d) :
    improve L (iter (improve L) d x) = iter (improve L) d x := by
  have hs : iter (improve L) (d + 1) x = improve L (iter (improve L) d x) := by
    rw [iter_eq_exhibit_iter, iter_eq_exhibit_iter,
      HummblFormalization.RecursionExhibit.iter_succ]
  rw [hs] at h
  rcases progress L d x with hf | hg
  · exact hf
  · rcases improve_monotone L (iter (improve L) d x) with hf | hm
    · exact hf
    · omega

-- Same scores and same neighbors. Only their order at zero changes.
private def route (direct : Bool) : Landscape where
  nbrs := fun
    | 0 => if direct then [1, 3] else [3, 1]
    | 1 => [0, 2]
    | 2 => [1, 3]
    | _ => [2]
  score := fun
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | _ => 1

private theorem route_unimodal (direct : Bool) :
    UnimodalOnLine (route direct) 3 1 := by
  constructor
  · decide
  · intro x hx y hy
    have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;>
      cases direct <;> simp [route] at hy <;> omega
  · intro x hx
    have h : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases h with rfl | rfl | rfl <;> cases direct <;> decide
  · intro x hpos hx
    have h : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases h with rfl | rfl | rfl <;> simp [route]
  · intro x hx
    have h : x = 0 := by omega
    subst x
    simp [route]
  · intro x hgt hx
    have h : x = 2 ∨ x = 3 := by omega
    rcases h with rfl | rfl <;> simp [route]

-- The detour uses the entire score gap. The shortcut takes one step.
example :
    UnimodalOnLine (route false) 3 1 ∧ UnimodalOnLine (route true) 3 1 ∧
    iter (improve (route false)) 1 0 = 3 ∧
    iter (improve (route false)) 2 0 = 2 ∧
    iter (improve (route false)) 3 0 = 1 ∧
    (route false).score 1 - (route false).score 0 = 3 ∧
    iter (improve (route true)) 1 0 = 1 :=
  ⟨route_unimodal false, route_unimodal true,
    by decide, by decide, by decide, by decide, by decide⟩

-- The required step count can exceed the starting distance.
example :
    ¬ (∀ (L : Landscape) (n peak x : Nat),
      UnimodalOnLine L n peak → x ≤ n →
      ∃ k, k ≤ (peak - x) + (x - peak) ∧ iter (improve L) k x = peak) := by
  intro h
  obtain ⟨k, hk, hit⟩ := h (route false) 3 1 0 (route_unimodal false) (by decide)
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl <;> revert hit <;> decide

end BoundaryRE1
"""


class RE1Boundaries(BoundaryProofs):
    model = "RE1"
    dependencies = (
        "RecursionExhibit",
    )

    def test_live_proofs(self):
        self.check_lean(PROBES)

    def test_four_state_paths(self):
        # Every permutation of 0..3 with a single peak. The graphs include
        # all orders of distinct non-self neighbors with both line steps
        # where available. Even unused neighbor orders count separately.
        states = range(4)
        choices = []
        for x in states:
            required = {y for y in states if abs(y - x) == 1}
            others = [y for y in states if y != x]
            choices.append([
                row for size in range(1, 4) for row in permutations(others, size)
                if required.issubset(row)
            ])

        runs = over_distance = adjacent = detours = 0
        for scores in permutations(states):
            peak = scores.index(3)
            if any((scores[i] < scores[i + 1]) != (i < peak) for i in range(3)):
                continue
            for graph in product(*choices):
                for start in states:
                    x, steps = start, 0
                    while x != peak:
                        x = next(y for y in graph[x] if scores[y] > scores[x])
                        steps += 1
                    self.assertLessEqual(steps, scores[peak] - scores[start])
                    distance = abs(start - peak)
                    runs += 1
                    over_distance += steps > distance
                    adjacent += distance == 1
                    detours += distance == 1 and steps == 3

        self.assertEqual((runs, over_distance), (247808, 24064))
        self.assertEqual((adjacent, detours), (108416, 2688))
