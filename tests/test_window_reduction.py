"""Composition checks on the current P10 and DE5 sources and their shared study."""

import json

from boundary_lean import BoundaryProofs
from scripts.seed_lab import admit

PROBES = """
namespace WindowTests
open HummblFormalization.Base120.Semantics
open HummblFormalization.Base120.Composition.WindowReduction

def a : Row 2 Bool := (P10.atTick 2, DE5.bits false false)
def b : Row 2 Bool := (P10.atTick 3, DE5.bits false true)
def q := examplePlan (DE5.bits true true)

-- A masked-out coordinate at an excluded site cannot spoil recovery.
def bySite : Plan 2 Bool Bool := { q with mask := fun e => DE5.bits true (e.site == 0) }

example (cut : Nat) : Recoverable bySite (fun xs => tagged cut (view bySite xs)) := by
  rw [tagged_iff]
  intro e he
  have site : e.site = 0 := by
    simp [bySite, q, examplePlan, P10.sample, P10.keep] at he
    exact he.1.2
  intro i hi
  simp [bySite, site, DE5.bits] at hi

-- One side empty permits a nonconstant target. Both endpoints work.
example : Recoverable q (fun xs => split 2 (view q xs)) ∧
    Recoverable q (fun xs => split 5 (view q xs)) ∧ readout q a ≠ readout q b := by
  refine ⟨(split_iff _ _).mpr ⟨full_mask_loses_order.1, ?_⟩,
    (split_iff _ _).mpr ⟨full_mask_loses_order.1, ?_⟩, by decide⟩
  · intro x _ hx _ ex _
    simp [accepted, q, examplePlan, P10.sample, P10.keep] at hx
    simp [early] at ex
    exact (Nat.not_lt_of_ge (of_decide_eq_true hx.1.1).1 ex).elim
  · intro _ y _ hy _ ey
    simp [accepted, q, examplePlan, P10.sample, P10.keep] at hy
    simp [early] at ey
    exact (Nat.not_lt_of_ge ey (of_decide_eq_true hy.1.1).2).elim

-- Violating either endpoint lets a child include an excluded row.
example :
    let xs := [(P10.atTick 1, DE5.bits false true)]
    (split 1 (view q xs)).2.length ≠ (view { q with window := P10.later q.window 1 } xs).length := by
  decide

example :
    let xs := [(P10.atTick 5, DE5.bits false true)]
    (split 6 (view q xs)).1.length ≠ (view { q with window := P10.earlier q.window 6 } xs).length := by
  decide

-- A constant target permits both nonempty sides even when no coordinates survive.
def unitPlan : Plan 0 Bool Nat := ⟨P10.sample, fun _ _ => false, fun _ _ => false, fun _ _ => 7⟩

example : Recoverable unitPlan (fun xs => split 3 (view unitPlan xs)) := by
  apply (two_sides_iff unitPlan 3 ⟨(P10.atTick 2, fun _ => false), rfl, rfl⟩
    ⟨(P10.atTick 3, fun _ => false), rfl, rfl⟩).mpr
  exact ⟨7, fun _ _ => rfl⟩

-- Reject an out-of-scope record and retain repeated rows in their input order.
def mixed := [b, (⟨2,0,0⟩, DE5.bits true true), a, b, a]

example : (tagged 3 (view q mixed)).1 = [false,true,false,true] ∧
    answer q mixed = [true,false,true,false] ∧
    answer q (weave (tagged 3 (view q mixed)).1 (split 3 (view q mixed)).1
      (split 3 (view q mixed)).2) = answer q mixed := by decide

-- A first-side marker alone is insufficient even with known counts.
example : ¬ Recoverable q
    (fun xs => ((xs.map (early 3)).head?, split 3 (view q xs))) := by
  intro ok
  have same := signal_separates q 3 a b rfl rfl rfl rfl (by decide)
    (fun xs => (xs.map (early 3)).head?) ok [true,false,true] [true,true,false] rfl rfl rfl
  exact absurd same (by decide)

end WindowTests
"""


class WindowReductionTests(BoundaryProofs):
    model = "WindowReduction"
    category = "Composition"
    dependencies = ("Base120/Semantics/P10", "Base120/Semantics/DE5")

    def test_live_proofs(self):
        self.check_lean(PROBES)

    def test_joint_lineage(self):
        path = admit.ROOT / "research" / "composition-p10-de5" / "admitted.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(data["module"], "HummblFormalization/Base120/Composition/WindowReduction.lean")
        self.assertEqual(data["imports"], ["HummblFormalization." + name.replace("/", ".")
                                          for name in self.dependencies])
        parents = []
        for code in ("p10", "de5"):
            stub = path.parents[1] / f"base120-{code}" / "admitted.json"
            parents.append(json.loads(stub.read_text(encoding="utf-8"))["statements"][0]["id"])
        self.assertTrue(data["statements"])
        for row in data["statements"]:
            self.assertCountEqual(row["parent_ids"], parents)
            self.assertTrue(row["id"].startswith("base120.composition.p10-de5."))
