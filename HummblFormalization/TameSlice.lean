/-
# Tame slice — closed arithmetic receipts

Gate 1 freezes calculations a wicked-problem track can hand to a machine.
The frame of the track stays open. These theorems check arithmetic that
was already stated.

`corrected` is formula (26) of arXiv:2105.08384 on `Rat`:

  (s - a) * q / (((1 - b) * p) - a * q - (p - q) * s)

The paper uses that formula only inside the window 0 < s - a < 1 - a - b.

`corrected_unbiased` shows that when p = q and q is nonzero the formula
equals (s - a) / (1 - a - b). No extra hypothesis that 1 - a - b is
nonzero is required. In Lean 4, rational division by zero is zero, so if
that denominator is zero both sides are zero together. The cancel step is
`mul_div_mul_cancel_right`, and `Rat.inv` sends zero to zero.

`figure2_value` evaluates the general formula at a = 1/20, b = 3/20,
p = 4/5, q = 3/50, s = 1/5 and obtains 9/529, and shows that this s sits
in the open window. s = 1/5 is a chosen rational inside 0.05 < s < 0.85.
It is not a readout from a figure. 9/529 is the Figure 2 evaluation
(p and q differ). 

`unbiased_value` evaluates the p = q simplification at the same a, b, and
s and obtains 3/16.

`reynolds_value` checks

  (1226/1000) * 10 * 1000 / (1796 / 10^8) = 306500000000/449.

The factors 1226/1000 and 1796/10^8 are Wolfram's rounded dry-air density
(kg/m^3) and viscosity (Pa·s) at 15 °C and 1 atm. The theorem checks that
rational arithmetic. It does not check the air model. 10 m/s and 1000 m
are the chosen speed and length.

Wolfram's 20-digit report of the imaginary part of the first nontrivial
Riemann zero is Im(rho_1) = 14.134725141734693790. The Riemann hypothesis
stays open. This module states that report and proves no digit of it.

Init only. No Mathlib. No sorry, axiom, partial, or unsafe.
`#print axioms` on each admitted theorem reports propext, Classical.choice,
and Quot.sound. This file declares none of them.
-/

import Init

namespace HummblFormalization.TameSlice

open Rat

theorem rat_div_divInt (a b : Int) : (a : Rat) / (b : Rat) = a /. b :=
  (divInt_eq_div a b).symm

theorem rat_int_divInt (n : Int) : (n : Rat) = n /. 1 := by
  rw [← num_divInt_den (n : Rat)]
  rfl

theorem sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem mul_div_mul_cancel_right (x y c : Rat) (hc : c ≠ 0) :
    (x * c) / (y * c) = x / y := by
  rw [div_def, div_def]
  rw [Rat.inv_mul_rev y c]
  calc
    (x * c) * (c⁻¹ * y⁻¹) = x * (c * (c⁻¹ * y⁻¹)) := Rat.mul_assoc x c (c⁻¹ * y⁻¹)
    _ = x * ((c * c⁻¹) * y⁻¹) := by rw [← Rat.mul_assoc c c⁻¹ y⁻¹]
    _ = x * (1 * y⁻¹) := by rw [Rat.mul_inv_cancel _ hc]
    _ = x * y⁻¹ := by rw [Rat.one_mul]

theorem divInt_div_divInt (n₁ n₂ d₁ d₂ : Int) :
    (n₁ /. d₁) / (n₂ /. d₂) = (n₁ * d₂) /. (d₁ * n₂) := by
  rw [div_def, inv_divInt, divInt_mul_divInt]

theorem divInt_pos {n d : Int} (hn : 0 < n) (hd : 0 < d) : 0 < n /. d := by
  have hd0 : d ≠ 0 := Int.ne_of_gt hd
  have hle : 0 ≤ n /. d := divInt_nonneg (Int.le_of_lt hn) (Int.le_of_lt hd)
  have hne : n /. d ≠ 0 := by
    intro h
    have h0 : n /. d = 0 /. 1 := h.trans (zero_divInt 1).symm
    have hcross : n * 1 = 0 * d := (divInt_eq_divInt_iff hd0 (by decide)).1 h0
    rw [Int.mul_one, Int.zero_mul] at hcross
    exact Int.ne_of_gt hn hcross
  exact (Rat.lt_iff_le_and_ne).2 ⟨hle, Ne.symm hne⟩

theorem divInt_lt {n₁ d₁ n₂ d₂ : Int}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h : n₁ * d₂ < n₂ * d₁) :
    n₁ /. d₁ < n₂ /. d₂ := by
  rw [Rat.lt_iff_sub_pos]
  rw [divInt_sub_divInt n₂ n₁ (Int.ne_of_gt hd₂) (Int.ne_of_gt hd₁)]
  refine divInt_pos ?_ ?_
  · rw [Int.sub_pos]
    exact h
  · exact Int.mul_pos hd₂ hd₁

def corrected (s a b p q : Rat) : Rat :=
  ((s - a) * q) / (((1 - b) * p) - a * q - (p - q) * s)

theorem corrected_unbiased
    (s a b p q : Rat) (hpq : p = q) (hq : q ≠ 0) :
    corrected s a b p q = (s - a) / (1 - a - b) := by
  rw [hpq]
  unfold corrected
  have htail : (1 - b) * q - a * q - (q - q) * s = ((1 - b) - a) * q := by
    have h0 : (q - q) * s = 0 := by rw [Rat.sub_self, Rat.zero_mul]
    rw [h0, Rat.sub_eq_add_neg, neg_zero, Rat.add_zero, ← sub_mul]
  have horder : (1 - b) - a = 1 - a - b := by
    calc
      (1 - b) - a = 1 + (-b + -a) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
      _ = 1 + (-a + -b) := by rw [Rat.add_comm (-b)]
      _ = (1 + -a) + -b := by rw [← Rat.add_assoc]
      _ = 1 - a - b := by rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
  rw [htail, horder]
  exact mul_div_mul_cancel_right (s - a) (1 - a - b) q hq

theorem figure2_value :
    corrected (1 / 5) (1 / 20) (3 / 20) (4 / 5) (3 / 50) = 9 / 529 ∧
      0 < (1 / 5 : Rat) - 1 / 20 ∧
      (1 / 5 : Rat) - 1 / 20 < 1 - 1 / 20 - 3 / 20 := by
  have hs : (1 / 5 : Rat) = 1 /. 5 := rat_div_divInt 1 5
  have ha : (1 / 20 : Rat) = 1 /. 20 := rat_div_divInt 1 20
  have hb : (3 / 20 : Rat) = 3 /. 20 := rat_div_divInt 3 20
  have hp : (4 / 5 : Rat) = 4 /. 5 := rat_div_divInt 4 5
  have hq : (3 / 50 : Rat) = 3 /. 50 := rat_div_divInt 3 50
  have hone : (1 : Rat) = 1 /. 1 := rat_int_divInt 1
  have h9 : (9 / 529 : Rat) = 9 /. 529 := rat_div_divInt 9 529
  have hsma : (1 / 5 : Rat) - 1 / 20 = (1 * 20 - 1 * 5) /. (5 * 20) := by
    rw [hs, ha]
    exact divInt_sub_divInt 1 1 (by decide) (by decide)
  have h1a : (1 : Rat) - 1 / 20 = (1 * 20 - 1 * 1) /. (1 * 20) := by
    rw [ha, hone]
    exact divInt_sub_divInt 1 1 (by decide) (by decide)
  have hwindow : (1 : Rat) - 1 / 20 - 3 / 20 =
      ((1 * 20 - 1 * 1) * 20 - 3 * (1 * 20)) /. ((1 * 20) * 20) := by
    rw [h1a, hb]
    exact divInt_sub_divInt (1 * 20 - 1 * 1) 3 (by decide) (by decide)
  refine And.intro ?eq (And.intro ?pos ?lt)
  · unfold corrected
    have hnum : ((1 / 5 : Rat) - 1 / 20) * (3 / 50) =
        ((1 * 20 - 1 * 5) * 3) /. ((5 * 20) * 50) := by
      rw [hsma, hq]
      exact divInt_mul_divInt (1 * 20 - 1 * 5) 3
    have h1b : (1 : Rat) - 3 / 20 = (1 * 20 - 3 * 1) /. (1 * 20) := by
      rw [hb, hone]
      exact divInt_sub_divInt 1 3 (by decide) (by decide)
    have h1bp : ((1 : Rat) - 3 / 20) * (4 / 5) =
        ((1 * 20 - 3 * 1) * 4) /. ((1 * 20) * 5) := by
      rw [h1b, hp]
      exact divInt_mul_divInt (1 * 20 - 3 * 1) 4
    have haq : (1 / 20 : Rat) * (3 / 50) = (1 * 3) /. (20 * 50) := by
      rw [ha, hq]
      exact divInt_mul_divInt 1 3
    have hleft : ((1 : Rat) - 3 / 20) * (4 / 5) - (1 / 20) * (3 / 50) =
        (((1 * 20 - 3 * 1) * 4) * (20 * 50) - (1 * 3) * ((1 * 20) * 5)) /.
          (((1 * 20) * 5) * (20 * 50)) := by
      rw [h1bp, haq]
      exact divInt_sub_divInt ((1 * 20 - 3 * 1) * 4) (1 * 3) (by decide) (by decide)
    have hpq : (4 / 5 : Rat) - 3 / 50 = (4 * 50 - 3 * 5) /. (5 * 50) := by
      rw [hp, hq]
      exact divInt_sub_divInt 4 3 (by decide) (by decide)
    have hpqs : ((4 / 5 : Rat) - 3 / 50) * (1 / 5) =
        ((4 * 50 - 3 * 5) * 1) /. ((5 * 50) * 5) := by
      rw [hpq, hs]
      exact divInt_mul_divInt (4 * 50 - 3 * 5) 1
    have hden :
        ((1 : Rat) - 3 / 20) * (4 / 5) - (1 / 20) * (3 / 50) -
            ((4 / 5) - 3 / 50) * (1 / 5) =
          ((((1 * 20 - 3 * 1) * 4) * (20 * 50) - (1 * 3) * ((1 * 20) * 5)) *
                ((5 * 50) * 5) -
              ((4 * 50 - 3 * 5) * 1) * (((1 * 20) * 5) * (20 * 50))) /.
            ((((1 * 20) * 5) * (20 * 50)) * ((5 * 50) * 5)) := by
      rw [hleft, hpqs]
      exact divInt_sub_divInt
        (((1 * 20 - 3 * 1) * 4) * (20 * 50) - (1 * 3) * ((1 * 20) * 5))
        ((4 * 50 - 3 * 5) * 1) (by decide) (by decide)
    rw [hnum, hden, divInt_div_divInt, h9]
    rw [divInt_eq_divInt_iff (by decide) (by decide)]
    decide
  · rw [hsma]
    exact divInt_pos (by decide) (by decide)
  · rw [hsma, hwindow]
    exact divInt_lt (by decide) (by decide) (by decide)

theorem unbiased_value :
    ((1 / 5 : Rat) - 1 / 20) / (1 - 1 / 20 - 3 / 20) = 3 / 16 := by
  have hs : (1 / 5 : Rat) = 1 /. 5 := rat_div_divInt 1 5
  have ha : (1 / 20 : Rat) = 1 /. 20 := rat_div_divInt 1 20
  have hb : (3 / 20 : Rat) = 3 /. 20 := rat_div_divInt 3 20
  have hone : (1 : Rat) = 1 /. 1 := rat_int_divInt 1
  have h3 : (3 / 16 : Rat) = 3 /. 16 := rat_div_divInt 3 16
  have hsma : (1 / 5 : Rat) - 1 / 20 = (1 * 20 - 1 * 5) /. (5 * 20) := by
    rw [hs, ha]
    exact divInt_sub_divInt 1 1 (by decide) (by decide)
  have h1a : (1 : Rat) - 1 / 20 = (1 * 20 - 1 * 1) /. (1 * 20) := by
    rw [ha, hone]
    exact divInt_sub_divInt 1 1 (by decide) (by decide)
  have hwindow : (1 : Rat) - 1 / 20 - 3 / 20 =
      ((1 * 20 - 1 * 1) * 20 - 3 * (1 * 20)) /. ((1 * 20) * 20) := by
    rw [h1a, hb]
    exact divInt_sub_divInt (1 * 20 - 1 * 1) 3 (by decide) (by decide)
  rw [hsma, hwindow, divInt_div_divInt, h3]
  rw [divInt_eq_divInt_iff (by decide) (by decide)]
  decide

theorem reynolds_value :
    ((1226 : Rat) / 1000) * 10 * 1000 / ((1796 : Rat) / (10 ^ 8))
      = 306500000000 / 449 := by
  have h1226 : ((1226 : Rat) / 1000) = 1226 /. 1000 := rat_div_divInt 1226 1000
  have h10 : (10 : Rat) = 10 /. 1 := rat_int_divInt 10
  have h1000 : (1000 : Rat) = 1000 /. 1 := rat_int_divInt 1000
  have h1796 : (1796 : Rat) = 1796 /. 1 := rat_int_divInt 1796
  have htarget : ((306500000000 : Rat) / 449) = 306500000000 /. 449 :=
    rat_div_divInt 306500000000 449
  have hpow : (10 : Rat) ^ 8 = ((10 : Int) ^ 8) /. 1 := by
    rw [← num_divInt_den ((10 : Rat) ^ 8)]
    have hn : ((10 : Rat) ^ 8).num = (10 : Int) ^ 8 := by
      rw [num_pow]
      rfl
    have hd : ((10 : Rat) ^ 8).den = 1 := by
      rw [den_pow]
      decide
    rw [hn, hd]
    rfl
  have hstep : ((1226 : Rat) / 1000) * 10 = (1226 * 10) /. (1000 * 1) := by
    rw [h1226, h10]
    exact divInt_mul_divInt 1226 10
  have hnum : ((1226 : Rat) / 1000) * 10 * 1000 =
      ((1226 * 10) * 1000) /. ((1000 * 1) * 1) := by
    rw [hstep, h1000]
    exact divInt_mul_divInt (1226 * 10) 1000
  have hden : (1796 : Rat) / (10 ^ 8) = 1796 /. ((10 : Int) ^ 8) := by
    rw [h1796, hpow, divInt_div_divInt]
    rw [divInt_eq_divInt_iff (by decide) (by decide)]
    decide
  rw [hnum, hden, divInt_div_divInt, htarget]
  rw [divInt_eq_divInt_iff (by decide) (by decide)]
  decide

end HummblFormalization.TameSlice
