"""Check P10 beyond the frozen statements against the actual module source."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryP10

open HummblFormalization.Base120.Semantics.P10

-- A split at either endpoint is harmless, even with duplicates.
example :
    select (earlier sample 2) [atTick 2, atTick 2, atTick 5] = [] ∧
    select (later sample 2) [atTick 2, atTick 2, atTick 5] = [atTick 2, atTick 2] ∧
    select (later sample 5) [atTick 5] = [] := by decide

-- Splitting cannot re-admit an excluded variable through either child.
example (w : Window) (cut : Nat) (xs : List Event) (e : Event)
    (h : w.inScope e.variableId = false) :
    e ∉ select (earlier w cut) xs ∧ e ∉ select (later w cut) xs := by
  simp [selected_iff, earlier, later, h]

-- Reapplying a fixed window preserves the full list, including its order.
example (w : Window) (xs : List Event) : select w (select w xs) = select w xs := by
  simp [select, List.filter_filter]

end BoundaryP10
"""


class P10Boundaries(BoundaryProofs):
    model = "P10"

    def test_live_proofs(self):
        self.check_lean(PROBES)
