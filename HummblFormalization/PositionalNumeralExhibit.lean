import Init

/-!
# Positional numeral exhibit — writing numbers in a base and reading them back

Models numbers written as lists of digits in base `b`, most significant digit
first. `digits` writes a number and `value` reads a digit list. The base is a
parameter; the consumer that prompted this exhibit uses base 120.

This is about numerals. It is unrelated to the `Base120_*` modules, which are
about the 120 mental models.

## Main results

1. **Round trip**: reading what `digits` writes gives the number back
   (`value_digits`), so two numbers never share a spelling (`digits_injective`).
2. **Canonical form**: `digits` writes at least one digit, every digit is below
   the base, and there is no leading zero except in zero itself
   (`digits_canonical`).
3. **Uniqueness**: a canonical digit list is the one that `digits` writes for its
   value (`digits_value`).
4. **Arithmetic**: `add` and `mul` on digit lists agree with `+` and `*` on the
   values (`value_add`, `value_mul`).

## What this is NOT

* Not a model of fixed-width integers: numbers here never overflow.
* Not a rule for invalid input. `value` accepts any list; what a program should do
  with an empty list or a digit outside the base is a separate decision.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.PositionalNumeralExhibit

/-- Digits of `n` in base `b + 2`, most significant first. Bases below 2 do not
exist, so the parameter is offset. -/
def digits (b n : Nat) : List Nat :=
  if n < b + 2 then [n] else digits b (n / (b + 2)) ++ [n % (b + 2)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- Value of a digit list in base `b + 2`. -/
def value (b : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * (b + 2) + d) 0

/-- At least one digit, all below the base, and no leading zero except in `[0]`. -/
def Canonical (b : Nat) (ds : List Nat) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < b + 2) ∧ (ds.head? = some 0 → ds = [0])

/-- Sum of two digit lists, written canonically. -/
def add (b : Nat) (xs ys : List Nat) : List Nat :=
  digits b (value b xs + value b ys)

/-- Product of two digit lists, written canonically. -/
def mul (b : Nat) (xs ys : List Nat) : List Nat :=
  digits b (value b xs * value b ys)

private theorem value_append_digit (b : Nat) (ds : List Nat) (d : Nat) :
    value b (ds ++ [d]) = value b ds * (b + 2) + d := by
  simp [value, List.foldl_append]

theorem value_digits (b n : Nat) : value b (digits b n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digits
    split
    · simp [value]
    · have hlt : n / (b + 2) < n := Nat.div_lt_self (by omega) (by omega)
      rw [value_append_digit, ih _ hlt]
      exact Nat.div_add_mod' n (b + 2)

theorem digits_injective (b m n : Nat) (h : digits b m = digits b n) : m = n := by
  rw [← value_digits b m, h, value_digits]

theorem digits_canonical (b n : Nat) : Canonical b (digits b n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digits
    split
    · next h =>
      refine ⟨by simp, by simpa using h, ?_⟩
      intro h0
      simpa using h0
    · next h =>
      have hlt : n / (b + 2) < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨hne, hall, hlead⟩ := ih _ hlt
      refine ⟨by simp, ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hall d hd
        · simp only [List.mem_singleton] at hd
          rw [hd]
          exact Nat.mod_lt _ (by omega)
      · intro h0
        obtain ⟨d, rest, hd⟩ := List.exists_cons_of_ne_nil hne
        have hhead : (digits b (n / (b + 2))).head? = some 0 := by
          rw [hd] at h0 ⊢
          simpa using h0
        have hz := value_digits b (n / (b + 2))
        rw [hlead hhead] at hz
        have hpos : 1 ≤ n / (b + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        simp [value] at hz
        omega

private theorem value_pos (b : Nat) (ds : List Nat) (d : Nat) (hd : 0 < d) :
    0 < value b (d :: ds) := by
  have grow : ∀ (xs : List Nat) (acc : Nat), 0 < acc →
      0 < xs.foldl (fun acc d => acc * (b + 2) + d) acc := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      intro acc h
      exact ih _ (Nat.add_pos_left (Nat.mul_pos h (by omega)) x)
  unfold value
  simp only [List.foldl_cons]
  exact grow ds _ (by omega)

theorem digits_value (b : Nat) (ds : List Nat) (h : Canonical b ds) : digits b (value b ds) = ds := by
  -- Peel digits off the end, keeping what is left canonical.
  induction hn : ds.length using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    obtain ⟨hne, hall, hlead⟩ := h
    have hsplit := List.dropLast_concat_getLast hne
    have hlast : ds.getLast hne < b + 2 := hall _ (List.getLast_mem hne)
    by_cases hinit : ds.dropLast = []
    · rw [hinit] at hsplit
      rw [← hsplit]
      unfold digits
      simp [value, hlast]
    · obtain ⟨d, rest, hd⟩ := List.exists_cons_of_ne_nil hinit
      have hds : ds = d :: (rest ++ [ds.getLast hne]) := by
        rw [← List.cons_append, ← hd]; exact hsplit.symm
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · have hone := congrArg List.length (hlead (by rw [hds, h0]; rfl))
          have hmore := congrArg List.length hd
          simp only [List.length_dropLast, List.length_cons, List.length_nil] at hone hmore
          omega
        · exact h0
      have hcan : Canonical b ds.dropLast := by
        refine ⟨hinit, fun x hx => hall x ((List.dropLast_sublist ds).subset hx), ?_⟩
        intro h0
        rw [hd] at h0
        simp at h0
        omega
      have hlen : ds.dropLast.length < n := by
        have := List.length_pos_iff.mpr hne
        rw [List.length_dropLast]
        omega
      have hrec := ih _ hlen ds.dropLast hcan rfl
      have hpos : 0 < value b ds.dropLast := by rw [hd]; exact value_pos b rest d hdpos
      have hval : value b ds = value b ds.dropLast * (b + 2) + ds.getLast hne := by
        rw [← value_append_digit, hsplit]
      have hbig : b + 2 ≤ value b ds.dropLast * (b + 2) := Nat.le_mul_of_pos_left _ hpos
      rw [hval]
      unfold digits
      rw [ite_eq_right (by omega)]
      have hq : (value b ds.dropLast * (b + 2) + ds.getLast hne) / (b + 2) = value b ds.dropLast := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlast, Nat.add_zero]
      have hr : (value b ds.dropLast * (b + 2) + ds.getLast hne) % (b + 2) = ds.getLast hne := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
      rw [hq, hr, hrec, hsplit]

theorem value_add (b : Nat) (xs ys : List Nat) :
    value b (add b xs ys) = value b xs + value b ys :=
  value_digits b _

theorem value_mul (b : Nat) (xs ys : List Nat) :
    value b (mul b xs ys) = value b xs * value b ys :=
  value_digits b _

end HummblFormalization.PositionalNumeralExhibit
