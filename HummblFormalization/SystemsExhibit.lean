import Init

/-!
# Systems exhibit — stocks & flows, boundaries, feedback stability, and Ashby requisite variety

Deepening exhibit for the Base120 **SY** (Systems) family. Formalizes four
canonical systems-engineering structures without Mathlib or classical axioms:
conservative internal transfers over finite stock compartments, open-system
boundary flux balance, negative-feedback homeostatic convergence versus runaway
positive-feedback divergence, and a constructive finite-pigeonhole proof of
Ashby's Law of Requisite Variety.

## Main results

1. **Stocks & flows conservation (`SY3`)**: `addStock` and `subStock` obey
   exact total-stock accounting (`totalStock_addStock`, `totalStock_subStock`);
   any valid internal `transfer` between compartments conserves `totalStock`
   exactly (`totalStock_transfer_eq`), and conservation lifts across arbitrary
   multi-step internal transfer traces (`totalStock_trace_conserved`).
2. **System boundaries & open flux balance (`SY2`)**: when both `inIdx` and
   `outIdx` are in bounds and `outAmt` does not exceed the stock at `outIdx`
   after inflow, `applyOpenFlow` satisfies the exact stock-balance equation
   `totalStock (applyOpenFlow xs fl) + fl.outAmt = totalStock xs + fl.inAmt`
   (`openFlow_balance`), yields steady state whenever inflow equals outflow
   (`steady_state_of_balanced_flux`), and exhibits a concrete boundary-leak
   violation (`boundary_leak_breaks_conservation`).
3. **Feedback structure & homeostasis (`SY6`, `SY8`)**:
   * Negative-feedback `homeostat target` leaves `target` fixed
     (`homeostat_fixed_at_target`), strictly decreases `dist target x` by `1`
     off equilibrium (`homeostat_strictly_reduces_dist`), reaches `target` in
     exact `dist target x` steps (`homeostat_converges`), and persists there
     for all subsequent steps (`homeostat_persists_after_convergence`).
   * Positive-feedback `amplify (x := x + x + 1)` strictly increases on every
     step (`amplify_strict_increase`), has no fixed point
     (`amplify_no_fixed_point`), and escapes every finite bound `B`
     (`amplify_escapes_bound`).
4. **Constructive Ashby's Law of Requisite Variety (`SY4`)**: if system
   dynamics `outcome : Fin (m + 1) → Fin m → O` is disturbance-injective for
   each fixed regulator state (so `m + 1` disturbances cannot be collapsed by
   fewer than `m + 1` distinct regulator states), then no regulator control law
   `ctrl : Fin (m + 1) → Fin m` can hold all disturbances to a single target
   outcome (`ashby_requisite_variety_obstruction`), contrasted with a matching-
   variety constructive control witness (`ashby_sufficient_variety_witness`).

## What this is NOT

* Not the full Base120 SY1–SY20 cognitive heuristic catalog or a `World → World`
  algebra.
* Not continuous-time ODE/PDE control theory, stochastic thermodynamics, or
  empirical governance telemetry.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.SystemsExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helpers
-------------------------------------------------------------------------------

private theorem nat_lt_or_eq_or_gt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inr (Or.inl rfl)
    | succ b' => exact Or.inl (Nat.zero_lt_succ b')
  | succ a' ih =>
    cases b with
    | zero => exact Or.inr (Or.inr (Nat.zero_lt_succ a'))
    | succ b' =>
      cases ih b' with
      | inl h => exact Or.inl (Nat.succ_lt_succ h)
      | inr h =>
        cases h with
        | inl heq => exact Or.inr (Or.inl (congrArg Nat.succ heq))
        | inr hgt => exact Or.inr (Or.inr (Nat.succ_lt_succ hgt))

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => exact Nat.sub_zero a
  | succ b' ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero b' h)
    | succ a' =>
      have h' : b' ≤ a' := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub a' b']
      exact congrArg Nat.succ (ih h')

private theorem nat_sub_one_lt {a n : Nat} (hpos : 0 < a) (hlt : a < n + 1) : a - 1 < n := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 hpos)
  | succ a' => exact Nat.lt_of_succ_lt_succ hlt

private theorem nat_eq_of_sub_one_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (heq : a - 1 = b - 1) : a = b := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ a' =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hb)
    | succ b' => exact congrArg Nat.succ heq

private theorem nat_lt_of_lt_of_lt_sub_one {a v b : Nat} (hav : a < v) (hvb : v < b) :
    a < b - 1 := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero v hvb)
  | succ b' =>
    exact Nat.lt_of_lt_of_le hav (Nat.le_of_lt_succ hvb)

private theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a' h)
    | succ b' =>
      rw [Nat.succ_sub_succ_eq_sub a' b']
      exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_succ_sub_of_le {a b : Nat} (h : b ≤ a) : (a + 1) - b = (a - b) + 1 := by
  induction b generalizing a with
  | zero => rfl
  | succ b' ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero b' h)
    | succ a' =>
      rw [Nat.succ_sub_succ_eq_sub (a' + 1) b', Nat.succ_sub_succ_eq_sub a' b']
      exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c' ih => exact ih (Nat.succ.inj h)

private theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero => exact h
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero (a' + 1) h)
    | succ b' =>
      rw [Nat.succ_sub_succ_eq_sub b' a']
      exact ih (Nat.lt_of_succ_lt_succ h)

-------------------------------------------------------------------------------
-- 1. Stocks & flows conservation over finite compartments (SY3)
-------------------------------------------------------------------------------

/-- Total stock across all compartments. -/
def totalStock : List Nat → Nat
  | [] => 0
  | x :: xs => x + totalStock xs

/-- Read the stock of compartment `i` (`0` if out of bounds). -/
def getStock : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getStock xs i

/-- Add `amt` to compartment `i` (no-op if out of bounds). -/
def addStock : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, amt => (x + amt) :: xs
  | x :: xs, i + 1, amt => x :: addStock xs i amt

/-- Subtract `amt` from compartment `i` (truncated Nat subtraction; no-op if out of bounds). -/
def subStock : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, amt => (x - amt) :: xs
  | x :: xs, i + 1, amt => x :: subStock xs i amt

/-- Internal conservative transfer moving `amt` from compartment `src` to `dst`. -/
def transfer (xs : List Nat) (src dst amt : Nat) : List Nat :=
  addStock (subStock xs src amt) dst amt

theorem addStock_length (xs : List Nat) (i amt : Nat) :
    (addStock xs i amt).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact congrArg Nat.succ (ih i')

theorem subStock_length (xs : List Nat) (i amt : Nat) :
    (subStock xs i amt).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact congrArg Nat.succ (ih i')

theorem totalStock_addStock (xs : List Nat) (i amt : Nat) (hi : i < xs.length) :
    totalStock (addStock xs i amt) = totalStock xs + amt := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    cases i with
    | zero =>
      change (x + amt) + totalStock xs = (x + totalStock xs) + amt
      exact Nat.add_right_comm x amt (totalStock xs)
    | succ i' =>
      change x + totalStock (addStock xs i' amt) = (x + totalStock xs) + amt
      rw [ih i' (Nat.lt_of_succ_lt_succ hi), Nat.add_assoc]

theorem totalStock_subStock (xs : List Nat) (i amt : Nat)
    (hi : i < xs.length) (hle : amt ≤ getStock xs i) :
    totalStock (subStock xs i amt) + amt = totalStock xs := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    cases i with
    | zero =>
      change ((x - amt) + totalStock xs) + amt = x + totalStock xs
      have hle' : amt ≤ x := hle
      rw [Nat.add_right_comm (x - amt) (totalStock xs) amt, nat_sub_add_cancel hle']
    | succ i' =>
      change (x + totalStock (subStock xs i' amt)) + amt = x + totalStock xs
      rw [Nat.add_assoc, ih i' (Nat.lt_of_succ_lt_succ hi) hle]

/-- Exact internal stock conservation: a valid internal transfer between any
    in-bounds compartments preserves `totalStock` identically. -/
theorem totalStock_transfer_eq (xs : List Nat) (src dst amt : Nat)
    (hsrc : src < xs.length) (hdst : dst < xs.length)
    (hle : amt ≤ getStock xs src) :
    totalStock (transfer xs src dst amt) = totalStock xs := by
  unfold transfer
  have hdst' : dst < (subStock xs src amt).length := by
    rw [subStock_length]
    exact hdst
  rw [totalStock_addStock (subStock xs src amt) dst amt hdst']
  exact totalStock_subStock xs src amt hsrc hle

/-- A single internal transfer directive `(src, dst, amt)`. -/
structure TransferOp where
  src : Nat
  dst : Nat
  amt : Nat

/-- Inductive validity predicate for a sequential trace of internal transfers. -/
def ValidTrace : List Nat → List TransferOp → Prop
  | _, [] => True
  | xs, op :: ops =>
    op.src < xs.length ∧
    op.dst < xs.length ∧
    op.amt ≤ getStock xs op.src ∧
    ValidTrace (transfer xs op.src op.dst op.amt) ops

/-- Execute a sequential trace of internal transfers. -/
def runTrace : List Nat → List TransferOp → List Nat
  | xs, [] => xs
  | xs, op :: ops => runTrace (transfer xs op.src op.dst op.amt) ops

/-- Multi-step conservation: `totalStock` is invariant across every valid trace
    of arbitrary length. -/
theorem totalStock_trace_conserved (ops : List TransferOp) (xs : List Nat)
    (hvalid : ValidTrace xs ops) :
    totalStock (runTrace xs ops) = totalStock xs := by
  induction ops generalizing xs with
  | nil => rfl
  | cons op ops ih =>
    rcases hvalid with ⟨hsrc, hdst, hle, hrest⟩
    have hstep : totalStock (transfer xs op.src op.dst op.amt) = totalStock xs :=
      totalStock_transfer_eq xs op.src op.dst op.amt hsrc hdst hle
    exact Eq.trans (ih (transfer xs op.src op.dst op.amt) hrest) hstep

-------------------------------------------------------------------------------
-- 2. System boundaries & open-system flux accounting (SY2)
-------------------------------------------------------------------------------

/-- Open-system boundary step with an explicit external inflow and outflow. -/
structure OpenFlow where
  inIdx : Nat
  inAmt : Nat
  outIdx : Nat
  outAmt : Nat

/-- Apply an open boundary step: inject `inAmt` at `inIdx`, then withdraw `outAmt` at `outIdx`. -/
def applyOpenFlow (xs : List Nat) (fl : OpenFlow) : List Nat :=
  subStock (addStock xs fl.inIdx fl.inAmt) fl.outIdx fl.outAmt

/-- Exact open-system stock-balance equation (`Stock' + Outflow = Stock + Inflow`)
    when both flow indices are in bounds and outflow does not exceed the
    withdrawal compartment's stock after inflow. -/
theorem openFlow_balance (xs : List Nat) (fl : OpenFlow)
    (hin : fl.inIdx < xs.length) (hout : fl.outIdx < xs.length)
    (hle : fl.outAmt ≤ getStock (addStock xs fl.inIdx fl.inAmt) fl.outIdx) :
    totalStock (applyOpenFlow xs fl) + fl.outAmt = totalStock xs + fl.inAmt := by
  unfold applyOpenFlow
  have hout' : fl.outIdx < (addStock xs fl.inIdx fl.inAmt).length := by
    rw [addStock_length]
    exact hout
  rw [totalStock_subStock (addStock xs fl.inIdx fl.inAmt) fl.outIdx fl.outAmt hout' hle]
  exact totalStock_addStock xs fl.inIdx fl.inAmt hin

/-- Dynamic equilibrium (steady state): when both flow indices are in bounds,
    outflow does not exceed the withdrawal compartment's stock after inflow,
    and boundary inflow equals outflow, total stock is preserved. -/
theorem steady_state_of_balanced_flux (xs : List Nat) (fl : OpenFlow)
    (hin : fl.inIdx < xs.length) (hout : fl.outIdx < xs.length)
    (hle : fl.outAmt ≤ getStock (addStock xs fl.inIdx fl.inAmt) fl.outIdx)
    (hbal : fl.inAmt = fl.outAmt) :
    totalStock (applyOpenFlow xs fl) = totalStock xs := by
  have h := openFlow_balance xs fl hin hout hle
  rw [hbal] at h
  exact nat_add_right_cancel h

/-- Boundary-leak exhibit: withdrawing stock without matching inflow breaks conservation. -/
theorem boundary_leak_breaks_conservation :
    totalStock (applyOpenFlow [5] ⟨0, 0, 0, 1⟩) < totalStock [5] :=
  Nat.lt_succ_self 4

-------------------------------------------------------------------------------
-- 3. Feedback loops: homeostatic convergence vs runaway positive feedback (SY6, SY8)
-------------------------------------------------------------------------------

/-- Symmetric discrete distance between two natural numbers. -/
def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- Fuel-indexed iteration of a state transition map. -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterStep f n (f x)

/-- Negative-feedback discrete thermostat moving one unit toward `target` per step. -/
def homeostat (target x : Nat) : Nat :=
  if x < target then x + 1
  else if target < x then x - 1
  else x

theorem dist_self (x : Nat) : dist x x = 0 := by
  unfold dist
  rw [Nat.sub_self]

theorem eq_of_dist_zero {a b : Nat} (h : dist a b = 0) : a = b := by
  cases nat_lt_or_eq_or_gt a b with
  | inl hlt =>
    have hsub : 0 < b - a := nat_sub_pos_of_lt hlt
    have hle : b - a ≤ dist a b := Nat.le_add_left (b - a) (a - b)
    rw [h] at hle
    exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hsub hle))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hsub : 0 < a - b := nat_sub_pos_of_lt hgt
      have hle : a - b ≤ dist a b := Nat.le_add_right (a - b) (b - a)
      rw [h] at hle
      exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hsub hle))

theorem homeostat_fixed_at_target (target : Nat) :
    homeostat target target = target := by
  unfold homeostat
  split
  · rename_i h; exact False.elim (Nat.lt_irrefl target h)
  · rfl

/-- Off equilibrium, each homeostat step reduces `dist target x` by exactly `1`. -/
theorem homeostat_strictly_reduces_dist (target x : Nat) (hne : x ≠ target) :
    dist target (homeostat target x) + 1 = dist target x := by
  unfold homeostat dist
  split
  · rename_i hlt
    have hle1 : x + 1 ≤ target := hlt
    have hle2 : x ≤ target := Nat.le_of_lt hlt
    rw [nat_sub_eq_zero_of_le hle1, nat_sub_eq_zero_of_le hle2, Nat.add_zero, Nat.add_zero]
    cases target with
    | zero => exact False.elim (Nat.not_lt_zero x hlt)
    | succ t' =>
      have hxle : x ≤ t' := Nat.le_of_succ_le_succ hlt
      rw [Nat.succ_sub_succ_eq_sub t' x, nat_succ_sub_of_le hxle]
  · rename_i hnl
    split
    · rename_i hgt
      cases x with
      | zero => exact False.elim (Nat.not_lt_zero target hgt)
      | succ x' =>
        have htle : target ≤ x' := Nat.le_of_succ_le_succ hgt
        have htle' : target ≤ x' + 1 := Nat.le_of_lt hgt
        change ((target - x') + (x' - target)) + 1 = (target - (x' + 1)) + ((x' + 1) - target)
        rw [nat_sub_eq_zero_of_le htle, nat_sub_eq_zero_of_le htle', Nat.zero_add, Nat.zero_add]
        exact Eq.symm (nat_succ_sub_of_le htle)
    · rename_i hng
      cases nat_lt_or_eq_or_gt x target with
      | inl h => exact False.elim (hnl h)
      | inr hrest =>
        cases hrest with
        | inl heq => exact False.elim (hne heq)
        | inr h => exact False.elim (hng h)

private theorem homeostat_converges_aux (target : Nat) :
    ∀ (d x : Nat), dist target x = d → iterStep (homeostat target) d x = target
  | 0, x, hd => eq_of_dist_zero hd |> Eq.symm
  | d + 1, x, hd => by
    have hne : x ≠ target := by
      intro heq
      rw [heq, dist_self] at hd
      exact Nat.noConfusion hd
    have hred : dist target (homeostat target x) + 1 = d + 1 := by
      rw [← hd]
      exact homeostat_strictly_reduces_dist target x hne
    have hnext : dist target (homeostat target x) = d := Nat.succ.inj hred
    exact homeostat_converges_aux target d (homeostat target x) hnext

/-- Exact homeostatic convergence: starting from any `x`, the thermostat reaches
    `target` in `dist target x` steps. -/
theorem homeostat_converges (target x : Nat) :
    iterStep (homeostat target) (dist target x) x = target :=
  homeostat_converges_aux target (dist target x) x rfl

private theorem iterStep_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterStep f (m + n) x = iterStep f n (iterStep f m x) := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m' ih =>
    rw [Nat.succ_add]
    exact ih (f x)

private theorem iterStep_fixed {α : Type} (f : α → α) {y : α} (hfix : f y = y) :
    ∀ k : Nat, iterStep f k y = y
  | 0 => rfl
  | k + 1 => by
    change iterStep f k (f y) = y
    rw [hfix]
    exact iterStep_fixed f hfix k

/-- Dynamic equilibrium persistence: once `homeostat target` reaches `target`,
    it remains at `target` for all subsequent steps. -/
theorem homeostat_persists_after_convergence (target x k : Nat) :
    iterStep (homeostat target) (dist target x + k) x = target := by
  rw [iterStep_add, homeostat_converges]
  exact iterStep_fixed (homeostat target) (homeostat_fixed_at_target target) k

/-- Runaway positive-feedback amplifier `x ↦ 2x + 1`. -/
def amplify (x : Nat) : Nat := x + x + 1

theorem amplify_strict_increase (x : Nat) : x < amplify x := by
  unfold amplify
  exact Nat.lt_succ_of_le (Nat.le_add_right x x)

theorem amplify_no_fixed_point (x : Nat) : amplify x ≠ x := by
  intro h
  have hlt : x < amplify x := amplify_strict_increase x
  rw [h] at hlt
  exact Nat.lt_irrefl x hlt

theorem amplify_iter_ge_add (n x : Nat) : x + n ≤ iterStep amplify n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl x
  | succ n' ih =>
    have hstep : x + 1 ≤ amplify x := amplify_strict_increase x
    have h1 : (x + 1) + n' ≤ amplify x + n' := Nat.add_le_add_right hstep n'
    have h2 : amplify x + n' ≤ iterStep amplify n' (amplify x) := ih (amplify x)
    have heq : x + (n' + 1) = (x + 1) + n' := by
      rw [Nat.add_assoc, Nat.add_comm 1 n', ← Nat.add_assoc]
    rw [heq]
    exact Nat.le_trans h1 h2

/-- Positive-feedback divergence: `amplify` escapes every finite ceiling `B`. -/
theorem amplify_escapes_bound (B x : Nat) :
    B < iterStep amplify (B + 1) x := by
  have h1 : B + 1 ≤ x + (B + 1) := Nat.le_add_left (B + 1) x
  have h2 : x + (B + 1) ≤ iterStep amplify (B + 1) x := amplify_iter_ge_add (B + 1) x
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_trans h1 h2)

-------------------------------------------------------------------------------
-- 4. Constructive Ashby's Law of Requisite Variety (SY4)
-------------------------------------------------------------------------------

private def punch {n : Nat} (v y : Fin (n + 1)) (hne : y ≠ v) : Fin n :=
  if hlt : y.val < v.val then
    ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.isLt)⟩
  else
    have hgt : v.val < y.val := by
      cases nat_lt_or_eq_or_gt y.val v.val with
      | inl h => exact False.elim (hlt h)
      | inr h =>
        cases h with
        | inl heq => exact False.elim (hne (Fin.ext heq))
        | inr hgt => exact hgt
    have hpos : 0 < y.val := Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt
    ⟨y.val - 1, nat_sub_one_lt hpos y.isLt⟩

private theorem punch_injective {n : Nat} (v : Fin (n + 1))
    {y₁ y₂ : Fin (n + 1)} (h₁ : y₁ ≠ v) (h₂ : y₂ ≠ v)
    (heq : punch v y₁ h₁ = punch v y₂ h₂) : y₁ = y₂ := by
  have hval : (punch v y₁ h₁).val = (punch v y₂ h₂).val := congrArg Fin.val heq
  unfold punch at hval
  split at hval
  · rename_i hlt₁
    split at hval
    · exact Fin.ext hval
    · rename_i hlt₂
      have hgt₂ : v.val < y₂.val := by
        cases nat_lt_or_eq_or_gt y₂.val v.val with
        | inl h => exact False.elim (hlt₂ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₂ (Fin.ext he))
          | inr hgt => exact hgt
      have hcontra : y₁.val < y₂.val - 1 := nat_lt_of_lt_of_lt_sub_one hlt₁ hgt₂
      rw [hval] at hcontra
      exact False.elim (Nat.lt_irrefl _ hcontra)
  · rename_i hlt₁
    split at hval
    · rename_i hlt₂
      have hgt₁ : v.val < y₁.val := by
        cases nat_lt_or_eq_or_gt y₁.val v.val with
        | inl h => exact False.elim (hlt₁ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₁ (Fin.ext he))
          | inr hgt => exact hgt
      have hcontra : y₂.val < y₁.val - 1 := nat_lt_of_lt_of_lt_sub_one hlt₂ hgt₁
      rw [← hval] at hcontra
      exact False.elim (Nat.lt_irrefl _ hcontra)
    · rename_i hlt₂
      have hgt₁ : v.val < y₁.val := by
        cases nat_lt_or_eq_or_gt y₁.val v.val with
        | inl h => exact False.elim (hlt₁ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₁ (Fin.ext he))
          | inr hgt => exact hgt
      have hgt₂ : v.val < y₂.val := by
        cases nat_lt_or_eq_or_gt y₂.val v.val with
        | inl h => exact False.elim (hlt₂ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₂ (Fin.ext he))
          | inr hgt => exact hgt
      have hpos₁ : 0 < y₁.val := Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt₁
      have hpos₂ : 0 < y₂.val := Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt₂
      exact Fin.ext (nat_eq_of_sub_one_eq hpos₁ hpos₂ hval)

private def finEmbed {n : Nat} (i : Fin (n + 1)) : Fin (n + 2) :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (n + 1))⟩

private def finTop (n : Nat) : Fin (n + 2) :=
  ⟨n + 1, Nat.lt_succ_self (n + 1)⟩

private theorem finEmbed_ne_top {n : Nat} (i : Fin (n + 1)) :
    finEmbed i ≠ finTop n := by
  intro heq
  have hv : i.val = n + 1 := congrArg (Fin.val : Fin (n + 2) → Nat) heq
  have hlt : i.val < n + 1 := i.isLt
  rw [hv] at hlt
  exact Nat.lt_irrefl (n + 1) hlt

private theorem finEmbed_injective {n : Nat} {i j : Fin (n + 1)}
    (h : finEmbed i = finEmbed j) : i = j :=
  Fin.ext (congrArg (Fin.val : Fin (n + 2) → Nat) h)

private theorem findMatch {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) :
    ∀ (k : Nat), k ≤ n + 1 →
    (∃ i : Fin (n + 1), f (finEmbed i) = f (finTop n)) ∨
    (∀ i : Fin (n + 1), i.val < k → f (finEmbed i) ≠ f (finTop n))
  | 0, _ => Or.inr (fun i hlt => False.elim (Nat.not_lt_zero i.val hlt))
  | k + 1, hk =>
    let idx : Fin (n + 1) := ⟨k, hk⟩
    if hEq : f (finEmbed idx) = f (finTop n) then
      Or.inl ⟨idx, hEq⟩
    else
      match findMatch f k (Nat.le_of_lt hk) with
      | Or.inl found => Or.inl found
      | Or.inr hprev =>
        Or.inr (fun i hlt =>
          match nat_lt_or_eq_or_gt i.val k with
          | Or.inl hlt' => hprev i hlt'
          | Or.inr (Or.inl heq) =>
            have hidx : i = idx := Fin.ext heq
            fun hfi => hEq (Eq.trans (congrArg (fun j => f (finEmbed j)) (Eq.symm hidx)) hfi)
          | Or.inr (Or.inr hgt) =>
            False.elim (Nat.not_le_of_gt hgt (Nat.le_of_lt_succ hlt)))

private theorem finite_pigeonhole :
    ∀ (m : Nat) (f : Fin (m + 1) → Fin m),
      ∃ d₁ d₂ : Fin (m + 1), d₁ ≠ d₂ ∧ f d₁ = f d₂
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f =>
    match findMatch f (m + 1) (Nat.le_refl (m + 1)) with
    | Or.inl ⟨i, hEq⟩ => ⟨finEmbed i, finTop m, finEmbed_ne_top i, hEq⟩
    | Or.inr hneAll =>
      let hne : ∀ i : Fin (m + 1), f (finEmbed i) ≠ f (finTop m) :=
        fun i => hneAll i i.isLt
      let g : Fin (m + 1) → Fin m :=
        fun i => punch (f (finTop m)) (f (finEmbed i)) (hne i)
      match finite_pigeonhole m g with
      | ⟨x, y, hxy, hgx⟩ =>
        have hfx : f (finEmbed x) = f (finEmbed y) :=
          punch_injective (f (finTop m)) (hne x) (hne y) hgx
        ⟨finEmbed x, finEmbed y, fun he => hxy (finEmbed_injective he), hfx⟩

/-- Constructive finite Ashby's Law of Requisite Variety: when a disturbance-injective
    system faces `m + 1` disturbances under a regulator with only `m` states, no
    control law `ctrl : Fin (m + 1) → Fin m` can collapse all disturbances to a
    single target outcome. -/
theorem ashby_requisite_variety_obstruction
    {O : Type} (m : Nat)
    (outcome : Fin (m + 1) → Fin m → O)
    (hinj : ∀ (r : Fin m) (d₁ d₂ : Fin (m + 1)), outcome d₁ r = outcome d₂ r → d₁ = d₂)
    (ctrl : Fin (m + 1) → Fin m)
    (target : O) :
    ¬ (∀ d : Fin (m + 1), outcome d (ctrl d) = target) := by
  intro hall
  rcases finite_pigeonhole m ctrl with ⟨d₁, d₂, hne, hctrl⟩
  have h1 : outcome d₁ (ctrl d₁) = target := hall d₁
  have h2 : outcome d₂ (ctrl d₂) = target := hall d₂
  rw [← hctrl] at h2
  have heq : outcome d₁ (ctrl d₁) = outcome d₂ (ctrl d₁) := Eq.trans h1 (Eq.symm h2)
  exact hne (hinj (ctrl d₁) d₁ d₂ heq)

/-- Matching-variety dynamics where regulator `r` neutralizes disturbance `d` iff `d = r`. -/
def matchedOutcome (m : Nat) (d r : Fin (m + 1)) : Nat :=
  if d = r then 0 else d.val + 1

theorem matchedOutcome_disturbance_injective (m : Nat) (r : Fin (m + 1))
    (d₁ d₂ : Fin (m + 1)) (h : matchedOutcome m d₁ r = matchedOutcome m d₂ r) :
    d₁ = d₂ := by
  unfold matchedOutcome at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2; exact Eq.trans h1 (Eq.symm h2)
    · exact False.elim (Nat.noConfusion h)
  · split at h
    · exact False.elim (Nat.noConfusion h)
    · exact Fin.ext (Nat.succ.inj h)

/-- Matching variety suffices: when the regulator has `m + 1` states matching
    `m + 1` disturbances, the identity regulator holds every disturbance to
    target outcome `0`. -/
theorem ashby_sufficient_variety_witness (m : Nat) :
    ∃ (ctrl : Fin (m + 1) → Fin (m + 1)),
      (∀ (r : Fin (m + 1)) (d₁ d₂ : Fin (m + 1)),
        matchedOutcome m d₁ r = matchedOutcome m d₂ r → d₁ = d₂) ∧
      (∀ d : Fin (m + 1), matchedOutcome m d (ctrl d) = 0) := by
  refine ⟨id, matchedOutcome_disturbance_injective m, ?_⟩
  intro d
  unfold matchedOutcome
  split
  · rfl
  · rename_i hne; exact False.elim (hne rfl)

end HummblFormalization.SystemsExhibit
