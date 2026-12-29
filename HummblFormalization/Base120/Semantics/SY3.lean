import Init

/-!
# Base120 SY3 — Stocks & Flows

## Binding

* Registry definition (SY3) — “Distinguish accumulations from rates of change affecting them”.
* Source revision in `hummbl-io/base120` — `0893dbb616731d4f3435de9d658fe99a13c7e487`.
  * `Base120_Canonical_Model_Registry.yaml` — blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`.
  * `base120/operators/sy/sy3.py` — blob `15e8c73fc09dea7068bf52156833fa76bf33e74c`.
* Steps 1–3 distinguish the stored amount from the changes in each direction.
  Pitfalls 1–2 motivate separating a level from a rate and checking when a
  changed flow can affect the level. Parent statement `base120-sy3-defined`.

## Scope and results

One nonnegative integer stock evolves over a finite ordered list of unit
periods. Each period credits supply first, then drains at most the available
stock. Excess demand expires. The balance using actual drains holds for every
history. Replacing drains by requests works exactly when every request can
be met on arrival. Equivalently, supply plus opening stock covers cumulative
requests at every prefix. A general two-period family witnesses failure when
supply comes late, even when totals match. A separate finite example shows
that identical final flows alone do not determine the ending level.

## What this is not

The flows are deterministic integer amounts per unit period. There are no
continuous rates, variable durations, random shocks, backorders or interacting
stocks. Timing here means sequencing supply and demand, with no separate
response-delay mechanism. Steps 4–5 and pitfalls 3–4 about selecting a
decisive stock and targeting an intervention remain outside this model.
All empirical questions remain open.
-/

namespace HummblFormalization.Base120.Semantics.SY3

structure Flow where
  supply : Nat
  request : Nat

def nextStock (s : Nat) (f : Flow) : Nat :=
  (s + f.supply) - f.request

def stock (s : Nat) : List Flow → Nat
  | [] => s
  | f :: fs => stock (nextStock s f) fs

def incoming : List Flow → Nat
  | [] => 0
  | f :: fs => f.supply + incoming fs

def requested : List Flow → Nat
  | [] => 0
  | f :: fs => f.request + requested fs

def drained (s : Nat) : List Flow → Nat
  | [] => 0
  | f :: fs => min f.request (s + f.supply) + drained (nextStock s f) fs

def Feasible (s : Nat) : List Flow → Prop
  | [] => True
  | f :: fs => f.request ≤ s + f.supply ∧ Feasible (nextStock s f) fs

/-- General accounting identity for the amount actually removed. -/
theorem actual_balance (s : Nat) (fs : List Flow) :
    stock s fs + drained s fs = s + incoming fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have tail := ih (nextStock s f)
    simp only [stock, drained, incoming, nextStock] at *
    omega

/-- General upper bound on actual drains. -/
theorem drained_le_requested (s : Nat) (fs : List Flow) :
    drained s fs ≤ requested fs := by
  induction fs generalizing s with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    exact Nat.add_le_add (Nat.min_le_left _ _) (ih (nextStock s f))

/-- General criterion for meeting all requests. Spare supply cannot serve past demand. -/
theorem drained_eq_iff (s : Nat) (fs : List Flow) :
    drained s fs = requested fs ↔ Feasible s fs := by
  induction fs generalizing s with
  | nil => simp [drained, requested, Feasible]
  | cons f fs ih =>
    have bound := drained_le_requested (nextStock s f) fs
    rw [drained, requested, Feasible, ← ih]
    omega

/-- General success criterion and converse. -/
theorem requested_balance_iff (s : Nat) (fs : List Flow) :
    stock s fs + requested fs = s + incoming fs ↔ Feasible s fs := by
  rw [← drained_eq_iff]
  have balance := actual_balance s fs
  omega

/-- General feasibility test using cumulative inputs alone. -/
theorem feasible_iff_prefix (s : Nat) (fs : List Flow) :
    Feasible s fs ↔
      ∀ pre post : List Flow, fs = pre ++ post → requested pre ≤ s + incoming pre := by
  induction fs generalizing s with
  | nil =>
    constructor
    · intro _ pre post heq
      cases pre with
      | nil => exact Nat.zero_le _
      | cons f pre => cases heq
    · intro _
      exact True.intro
  | cons f fs ih =>
    rw [Feasible, ih]
    constructor
    · rintro ⟨head, tail⟩ pre post heq
      cases pre with
      | nil => exact Nat.zero_le _
      | cons g pre =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have h := tail pre post rfl
        simp only [requested, incoming, nextStock] at *
        omega
    · intro covers
      have head := covers [f] fs rfl
      simp only [requested, incoming] at head
      constructor
      · omega
      · intro pre post heq
        have h := covers (f :: pre) post (by rw [heq, List.cons_append])
        simp only [requested, incoming, nextStock] at *
        omega

def late (n : Nat) : List Flow := [⟨0, n⟩, ⟨n, 0⟩]
def early (n : Nat) : List Flow := [⟨n, 0⟩, ⟨0, n⟩]

/-- General limit and feasibility witness for every positive amount. -/
theorem late_balance_fails (n : Nat) :
    ¬ (stock 0 (late (n + 1)) + requested (late (n + 1)) =
       0 + incoming (late (n + 1))) := by
  simp [stock, nextStock, requested, incoming, late]

/-- General two-period example. Both schedules request exactly the amount supplied. -/
theorem timing_matters (n : Nat) :
    incoming (late n) = n ∧ requested (late n) = n ∧
    incoming (early n) = n ∧ requested (early n) = n ∧
    stock 0 (late n) = n ∧ stock 0 (early n) = 0 := by
  simp [stock, nextStock, requested, incoming, late, early]

/-- Concrete example. The same quiet final period follows different first periods. -/
theorem same_final_flow :
    stock 0 [⟨3, 0⟩, ⟨0, 0⟩] ≠ stock 0 [⟨1, 0⟩, ⟨0, 0⟩] := by
  decide

end HummblFormalization.Base120.Semantics.SY3
