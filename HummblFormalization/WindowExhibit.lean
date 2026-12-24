import Init

/-!
# Window exhibit — which time windows hold an event

Models the aligned time windows of a stream query. Window `k` starts at
`k * slide` and lasts `size`, so windows overlap when `slide < size`. Times,
sizes and slides are natural numbers and no window starts before 0.

## Main results

Results 1 to 4 need a positive slide; the order in result 4 does not.

1. **Exact bounds**: the windows holding a time `t` are exactly those numbered
   from `firstWindow` to `lastWindow` (`holds_iff_between`), and with
   `slide ≤ size` the first of them does hold `t` (`first_window_holds`).
2. **Starting at the nearest slot is wrong**: when a window spans at least two
   slides and `slide ≤ t`, the window before the nearest slot also holds `t`
   (`window_before_nearest_holds`).
3. **Tumbling windows**: with `slide = size` every time is in exactly one window
   (`tumbling_unique`).
4. **Complete search**: `occupied` lists a window if and only if it holds some
   event (`mem_occupied_iff`), in increasing order without repeats
   (`occupied_increasing`).

## What this is NOT

* Not a model of late or out-of-order arrival, watermarks, or time before 0.
* Not a claim that any query engine compiles from this model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.WindowExhibit

-------------------------------------------------------------------------------
-- 1. Windows that hold one time
-------------------------------------------------------------------------------

/-- Window `k` holds time `t`: it has started and has not yet ended. -/
def Holds (size slide k t : Nat) : Prop :=
  k * slide ≤ t ∧ t < k * slide + size

instance (size slide k t : Nat) : Decidable (Holds size slide k t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of the first window that can hold `t`. -/
def firstWindow (size slide t : Nat) : Nat :=
  if t < size then 0 else (t - size) / slide + 1

/-- Number of the last window that can hold `t`: the nearest slot at or before it. -/
def lastWindow (slide t : Nat) : Nat :=
  t / slide

theorem holds_iff_between (size slide k t : Nat) (hs : 0 < slide) :
    Holds size slide k t ↔ firstWindow size slide t ≤ k ∧ k ≤ lastWindow slide t := by
  unfold Holds firstWindow lastWindow
  rw [Nat.le_div_iff_mul_le hs]
  split
  · omega
  · rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hs]
    omega

theorem first_window_holds (size slide t : Nat) (hs : 0 < slide) (hle : slide ≤ size) :
    Holds size slide (firstWindow size slide t) t := by
  rw [holds_iff_between size slide _ t hs]
  refine ⟨Nat.le_refl _, ?_⟩
  unfold firstWindow lastWindow
  rw [Nat.le_div_iff_mul_le hs]
  split
  · omega
  · have h := Nat.div_mul_le_self (t - size) slide
    rw [Nat.add_mul]
    omega

theorem window_before_nearest_holds (size slide t : Nat) (hs : 0 < slide)
    (hspan : 2 * slide ≤ size) (ht : slide ≤ t) :
    Holds size slide (lastWindow slide t - 1) t := by
  unfold Holds lastWindow
  have hq : 1 ≤ t / slide := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hlow := Nat.div_mul_le_self t slide
  have hhigh := Nat.lt_div_mul_add (a := t) hs
  rw [Nat.sub_mul]
  have hone : 1 * slide ≤ t / slide * slide := Nat.mul_le_mul_right slide hq
  omega

theorem tumbling_unique (size k t : Nat) (hz : 0 < size) :
    Holds size size k t ↔ k = t / size := by
  unfold Holds
  constructor
  · intro h
    have hle : k ≤ t / size := (Nat.le_div_iff_mul_le hz).mpr h.1
    have hlt : t / size < k + 1 :=
      (Nat.div_lt_iff_lt_mul hz).mpr (by rw [Nat.add_mul]; omega)
    omega
  · intro h
    rw [h]
    exact ⟨Nat.div_mul_le_self t size, Nat.lt_div_mul_add hz⟩

-------------------------------------------------------------------------------
-- 2. Search over a list of event times
-------------------------------------------------------------------------------

/-- Smallest of `t` and `ts`. -/
def earliest (t : Nat) : List Nat → Nat
  | [] => t
  | x :: xs => min x (earliest t xs)

/-- Largest of `t` and `ts`. -/
def latest (t : Nat) : List Nat → Nat
  | [] => t
  | x :: xs => max x (latest t xs)

/-- Windows that hold at least one of the event times, searched between the first
window of the earliest event and the last window of the latest one. -/
def occupied (size slide : Nat) : List Nat → List Nat
  | [] => []
  | t :: ts =>
    let lo := firstWindow size slide (earliest t ts)
    let hi := lastWindow slide (latest t ts)
    (List.range' lo (hi + 1 - lo)).filter fun k =>
      (t :: ts).any fun x => decide (Holds size slide k x)

/-- Number of events a window holds. -/
def countIn (size slide k : Nat) (ts : List Nat) : Nat :=
  (ts.filter fun x => decide (Holds size slide k x)).length

private theorem earliest_le (t : Nat) (ts : List Nat) :
    ∀ x ∈ t :: ts, earliest t ts ≤ x := by
  induction ts with
  | nil => intro x hx; simp at hx; simp [earliest, hx]
  | cons y ys ih =>
    intro x hx
    have ht := ih t (by simp)
    simp only [List.mem_cons] at hx
    unfold earliest
    rcases hx with h | h | h
    · omega
    · omega
    · have := ih x (by simp [h])
      omega

private theorem le_latest (t : Nat) (ts : List Nat) :
    ∀ x ∈ t :: ts, x ≤ latest t ts := by
  induction ts with
  | nil => intro x hx; simp at hx; simp [latest, hx]
  | cons y ys ih =>
    intro x hx
    have ht := ih t (by simp)
    simp only [List.mem_cons] at hx
    unfold latest
    rcases hx with h | h | h
    · omega
    · omega
    · have := ih x (by simp [h])
      omega

theorem firstWindow_mono (size slide a b : Nat) (h : a ≤ b) :
    firstWindow size slide a ≤ firstWindow size slide b := by
  unfold firstWindow
  split
  · exact Nat.zero_le _
  · split
    · omega
    · exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

theorem mem_occupied_iff (size slide k : Nat) (ts : List Nat) (hs : 0 < slide) :
    k ∈ occupied size slide ts ↔ ∃ t ∈ ts, Holds size slide k t := by
  cases ts with
  | nil => simp [occupied]
  | cons t rest =>
    simp only [occupied, List.mem_filter, List.any_eq_true, decide_eq_true_eq, List.mem_range'_1]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨x, hx, hk⟩ := h
      have hb := (holds_iff_between size slide k x hs).mp hk
      have hlo := firstWindow_mono size slide _ _ (earliest_le t rest x hx)
      have hhi : lastWindow slide x ≤ lastWindow slide (latest t rest) :=
        Nat.div_le_div_right (le_latest t rest x hx)
      omega

theorem occupied_increasing (size slide : Nat) (ts : List Nat) :
    (occupied size slide ts).Pairwise (· < ·) := by
  cases ts with
  | nil => exact List.Pairwise.nil
  | cons t rest => exact List.Pairwise.filter _ List.pairwise_lt_range'

theorem occupied_count_pos (size slide k : Nat) (ts : List Nat) (hs : 0 < slide)
    (h : k ∈ occupied size slide ts) : 0 < countIn size slide k ts := by
  obtain ⟨t, ht, hk⟩ := (mem_occupied_iff size slide k ts hs).mp h
  unfold countIn
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, by simpa using hk⟩)

end HummblFormalization.WindowExhibit
