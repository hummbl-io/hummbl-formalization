import Init

/-!
# P10 · Context Windowing

The registry defines P10 as “Define explicit boundaries in time, space, and scope
for analysis or action”. Sources in hummbl-io/base120 at
`0893dbb616731d4f3435de9d658fe99a13c7e487` are
`Base120_Canonical_Model_Registry.yaml` (blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`)
and `base120/operators/p/p10.py` (blob `194a553ffb9e95b4adff71ad349270ef5130b1c1`).

Steps 1–4 become an explicit time span, a site test, a variable test and a
rejected list. Step 5 motivates subdividing a span without changing the other
two tests. The narrow-window and omitted-variable risks (pitfalls 2–3)
appear as concrete examples. Parent record `base120-p10-defined` is unchanged.

## Result

For any list, splitting at a cut between the endpoints preserves the total
number selected. The lower child excludes the cut and the upper child owns it
when it precedes the end. Each inequality on the cut has a one-event failure
witness. Counts include repeated observations.

## What this is not

Time uses natural ticks at a fixed resolution. Sites and variables are codes.
We assume neither time-sorted input nor distinct records. The count identity
does not guarantee that concatenating the two lists preserves order.
No rule chooses an appropriate window, justifies exclusions, schedules a
revision, detects bias or identifies causes. Empirical adequacy remains open.
-/

namespace HummblFormalization.Base120.Semantics.P10

structure Event where
  tick : Nat
  site : Nat
  variableId : Nat
  deriving DecidableEq

structure Window where
  start : Nat
  stop : Nat
  inSite : Nat → Bool
  inScope : Nat → Bool

def keep (w : Window) (e : Event) : Bool :=
  decide (w.start ≤ e.tick ∧ e.tick < w.stop) && w.inSite e.site && w.inScope e.variableId

def select (w : Window) (xs : List Event) := xs.filter (keep w)

def rejected (w : Window) (xs : List Event) := xs.filter (fun e => !keep w e)

def earlier (w : Window) (cut : Nat) := { w with stop := cut }

def later (w : Window) (cut : Nat) := { w with start := cut }

theorem selected_iff (e : Event) (w : Window) (xs : List Event) :
    e ∈ select w xs ↔ e ∈ xs ∧ (w.start ≤ e.tick ∧ e.tick < w.stop) ∧
      w.inSite e.site = true ∧ w.inScope e.variableId = true := by
  simp [select, keep, and_assoc]

theorem account_all (w : Window) (xs : List Event) :
    (select w xs).length + (rejected w xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold select rejected at *
    cases h : keep w e <;> simp [h] <;> omega

theorem split_count (w : Window) (cut : Nat) (xs : List Event)
    (lo : w.start ≤ cut) (hi : cut ≤ w.stop) :
    (select (earlier w cut) xs).length + (select (later w cut) xs).length =
      (select w xs).length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold select at *
    by_cases h : e.tick < cut
    · have hl : keep (earlier w cut) e = keep w e := by
        simp [earlier, keep, h, show e.tick < w.stop by omega]
      have hr : keep (later w cut) e = false := by
        simp [later, keep, show ¬ cut ≤ e.tick by omega]
      cases he : keep w e <;> simp [hl, hr, he, ih] <;> omega
    · have hl : keep (earlier w cut) e = false := by
        simp [earlier, keep, h]
      have hr : keep (later w cut) e = keep w e := by
        simp [later, keep, show cut ≤ e.tick by omega, show w.start ≤ e.tick by omega]
      cases he : keep w e <;> simp [hl, hr, he, ih] <;> omega

def sample : Window := ⟨2, 5, fun s => s == 0, fun v => v == 1⟩

def atTick (t : Nat) : Event := ⟨t, 0, 1⟩

theorem cut_too_early :
    1 ≤ sample.stop ∧ ¬ sample.start ≤ 1 ∧
    (select (earlier sample 1) [atTick 1]).length +
      (select (later sample 1) [atTick 1]).length ≠ (select sample [atTick 1]).length := by
  decide

theorem cut_too_late :
    sample.start ≤ 6 ∧ ¬ 6 ≤ sample.stop ∧
    (select (earlier sample 6) [atTick 5]).length +
      (select (later sample 6) [atTick 5]).length ≠ (select sample [atTick 5]).length := by
  decide

theorem order_can_change :
    select (earlier sample 3) [atTick 3, atTick 2] ++
      select (later sample 3) [atTick 3, atTick 2] ≠ select sample [atTick 3, atTick 2] := by
  decide

theorem excluded_records :
    rejected sample [atTick 2, ⟨3, 1, 1⟩, ⟨4, 0, 0⟩, atTick 5] =
      [⟨3, 1, 1⟩, ⟨4, 0, 0⟩, atTick 5] := by
  decide

end HummblFormalization.Base120.Semantics.P10
