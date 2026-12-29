import Init

/-!
# Base120 RE10 — Compounding Cycles

## Binding

The registry defines RE10 as “Design systems where gains reinforce future gains exponentially”.
Source for both files is hummbl-io/base120 at commit
`0893dbb616731d4f3435de9d658fe99a13c7e487`.

* `Base120_Canonical_Model_Registry.yaml` — blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`.
* `base120/operators/re/re10.py` — blob `8f00d9c2c7417fd6eb20127fa9133f77f0cffdcb`.

The parent statement is `base120-re10-defined`. Steps 1–3 ask how the
gain is produced, how to distinguish the process from adding a fixed
amount, and which rate applies. Here the rate counts extra units per
current unit per cycle. The comparison process repeats the first gain.
Steps 2 and 5 and pitfalls 1–2 motivate checking when these processes
first differ. A single gain cannot distinguish their paths.

## General results

The closed form gives the exponential factor. The first premium and
the step identity show how a lead appears and accumulates. The strict
comparison holds exactly for a positive seed, a positive rate and at
least two completed cycles. Each missing hypothesis has a general
failure theorem covering the whole corresponding boundary.

## What this is not

Counts, rates and cycle numbers are natural numbers. Updates are
deterministic with a constant rate and full reinvestment. Fractional
rates, losses, saturation and observation error lie outside this model.
The operator's rate design in step 4, perceptible delay in step 5 and
pitfalls 3–4 about patience and practical relevance remain open.
The starting amount and the first update alone cannot distinguish these two rules.
All empirical questions remain open.
-/

namespace HummblFormalization.Base120.Semantics.RE10

/-- Each cycle adds the gain on the full current amount. -/
def reinvest (seed rate : Nat) : Nat → Nat
  | 0 => seed
  | n + 1 => reinvest seed rate n + reinvest seed rate n * rate

/-- Every cycle adds the same gain on the original seed. -/
def linear (seed rate n : Nat) : Nat := seed + n * (seed * rate)

theorem reinvest_closed (seed rate n : Nat) :
    reinvest seed rate n = seed * (1 + rate) ^ n := by
  induction n with
  | zero => simp [reinvest]
  | succ n ih =>
    rw [reinvest, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]

theorem seed_le_reinvest (seed rate n : Nat) :
    seed ≤ reinvest seed rate n := by
  induction n with
  | zero => exact Nat.le_refl seed
  | succ n ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Cross sums retain the difference without truncating a negative lead. -/
theorem premium_step (seed rate n : Nat) :
    reinvest seed rate (n + 1) + linear seed rate n =
      reinvest seed rate n + linear seed rate (n + 1) +
        (reinvest seed rate n - seed) * rate := by
  have h := seed_le_reinvest seed rate n
  have split := congrArg (fun x => x * rate) (Nat.sub_add_cancel h)
  simp only [Nat.add_mul] at split
  rw [reinvest, linear, linear, Nat.succ_mul]
  omega

theorem first_premium (seed rate : Nat) :
    reinvest seed rate 2 = linear seed rate 2 + seed * rate * rate := by
  simp [reinvest, linear, Nat.add_mul, Nat.two_mul, Nat.add_assoc]

theorem strict_after_two (seed rate n : Nat)
    (hs : 0 < seed) (hr : 0 < rate) (hn : 2 ≤ n) :
    linear seed rate n < reinvest seed rate n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have prev := ih h
      have step := premium_step seed rate n
      omega
    · have e : n = 1 := by omega
      subst n
      rw [first_premium]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hs hr) hr)

theorem zero_seed_never_ahead (rate n : Nat) :
    ¬ linear 0 rate n < reinvest 0 rate n := by
  simp [reinvest_closed, linear]

theorem zero_rate_never_ahead (seed n : Nat) :
    ¬ linear seed 0 n < reinvest seed 0 n := by
  simp [reinvest_closed, linear]

theorem early_paths_equal (seed rate n : Nat) (hn : n ≤ 1) :
    reinvest seed rate n = linear seed rate n := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl <;> simp [reinvest, linear]

theorem strict_iff (seed rate n : Nat) :
    linear seed rate n < reinvest seed rate n ↔ 0 < seed ∧ 0 < rate ∧ 2 ≤ n := by
  constructor
  · intro ahead
    refine ⟨?_, ?_, ?_⟩
    · cases seed with
      | zero => exact False.elim (zero_seed_never_ahead rate n ahead)
      | succ => omega
    · cases rate with
      | zero => exact False.elim (zero_rate_never_ahead seed n ahead)
      | succ => omega
    · by_cases h : n ≤ 1
      · have tie := early_paths_equal seed rate n h
        omega
      · omega
  · rintro ⟨hs, hr, hn⟩
    exact strict_after_two seed rate n hs hr hn

end HummblFormalization.Base120.Semantics.RE10
