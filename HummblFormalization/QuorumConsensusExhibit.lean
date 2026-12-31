import Init

/-!
# Quorum consensus exhibit — constructive inclusion-exclusion, majority intersection, and BFT safety

Formalization exhibit for HUMMBL multi-agent quorum governance and Byzantine
fault-tolerant agreement (`MISSION.md`: "governance *when stated as theorems*").
Models a finite electorate `vs : List α` with boolean quorum membership
predicates `p q : α → Bool` and an honesty predicate `honest : α → Bool`.

## Main results

1. **Exact finite counting & inclusion-exclusion**: `countTrue p vs` never
   exceeds `vs.length` (`countTrue_le_length`), partitions cleanly with its
   boolean negation (`countTrue_complement`), is monotone under pointwise
   implication (`countTrue_mono`), and satisfies exact finite
   inclusion-exclusion (`countTrue_inclusion_exclusion`), yielding the overlap
   lower bound `countTrue p vs + countTrue q vs ≤ countTrue (p ∧ q) vs +
   vs.length` (`countTrue_inter_lower_bound`).
2. **Constructive witness extraction**: any strictly positive count yields an
   explicit member `v ∈ vs` satisfying the predicate
   (`exists_true_of_countTrue_pos`).
3. **Majority quorum intersection & agreement safety**: any two quorums whose
   sizes sum strictly above `vs.length` constructively share a member
   (`quorum_intersection`); hence any two strict majorities (`vs.length < 2 *
   |p|` and `vs.length < 2 * |q|`) share a voter (`strict_majority_intersection`),
   ruling out conflicting disjoint majorities (`no_conflicting_majorities`) and
   simultaneous yes/no majorities on a single ballot (`no_yes_and_no_majority`).
4. **Byzantine fault-tolerant (BFT) supermajority safety**: decomposing any
   quorum into honest vs faulty voters (`countTrue_le_honest_add_faulty`),
   whenever faulty voters satisfy `3 * f < n` and two quorums each exceed two
   thirds (`2 * n < 3 * |p|` and `2 * n < 3 * |q|`), they constructively share
   at least one **honest** voter (`bft_supermajority_honest_intersection`).
   Consequently, if honest voters never equivocate across two proposals, no
   Byzantine coalition of size `f < n / 3` can certify conflicting
   supermajorities (`bft_no_conflicting_supermajorities`).

## What this is NOT

* Not an asynchronous network protocol (Paxos/Raft/PBFT/HotStuff), view-change
  liveness proof, or cryptographic threshold-signature scheme.
* Not a claim about unbounded or infinite voter sets.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.QuorumConsensusExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom boolean & arithmetic helpers
-------------------------------------------------------------------------------

/-- Structural boolean negation, zero axioms. -/
def bNot : Bool → Bool
  | true => false
  | false => true

/-- Structural boolean conjunction, zero axioms. -/
def bAnd : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

/-- Structural boolean disjunction, zero axioms. -/
def bOr : Bool → Bool → Bool
  | true, true => true
  | true, false => true
  | false, true => true
  | false, false => false

/-- Indicator `1` for `true`, `0` for `false`. -/
def boolToNat : Bool → Nat
  | true => 1
  | false => 0

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c' ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  induction c with
  | zero => exact h
  | succ c' ih => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem nat_lt_of_mul_three_lt {a b : Nat} (h : 3 * a < 3 * b) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ b' => exact Nat.zero_lt_succ b'
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ b' =>
      have h1 : 3 * a' + 3 < 3 * b' + 3 := h
      exact Nat.succ_lt_succ (ih (nat_lt_of_add_lt_add_right h1))

private theorem nat_lt_of_mul_two_lt {a b : Nat} (h : 2 * a < 2 * b) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ b' => exact Nat.zero_lt_succ b'
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ b' =>
      have h1 : 2 * a' + 2 < 2 * b' + 2 := h
      exact Nat.succ_lt_succ (ih (nat_lt_of_add_lt_add_right h1))

private theorem mul_two_eq_add (a : Nat) : 2 * a = a + a := by
  induction a with
  | zero => rfl
  | succ a' ih =>
    change 2 * a' + 2 = (a' + 1) + (a' + 1)
    rw [ih, Nat.add_assoc a' 1 (a' + 1), Nat.add_comm 1 (a' + 1),
        ← Nat.add_assoc a' (a' + 1) 1, ← Nat.add_assoc a' a' 1, Nat.add_assoc (a' + a') 1 1]

private theorem mul_three_add (a b : Nat) : 3 * (a + b) = 3 * a + 3 * b := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    change 3 * (a + b') + 3 = 3 * a + (3 * b' + 3)
    rw [ih, Nat.add_assoc]

private theorem three_plus_one_mul (n : Nat) : 3 * n + n = 4 * n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change (3 * n' + 3) + (n' + 1) = 4 * n' + 4
    rw [Nat.add_assoc (3 * n') 3 (n' + 1), Nat.add_comm 3 (n' + 1),
        ← Nat.add_assoc (3 * n') (n' + 1) 3, ← Nat.add_assoc (3 * n') n' 1,
        ih, Nat.add_assoc (4 * n') 1 3]

private theorem two_mul_add_two_mul (n : Nat) : 2 * n + 2 * n = 4 * n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change (2 * n' + 2) + (2 * n' + 2) = 4 * n' + 4
    rw [Nat.add_assoc (2 * n') 2 (2 * n' + 2), Nat.add_comm 2 (2 * n' + 2),
        ← Nat.add_assoc (2 * n') (2 * n' + 2) 2, ← Nat.add_assoc (2 * n') (2 * n') 2,
        ih, Nat.add_assoc (4 * n') 2 2]

-------------------------------------------------------------------------------
-- 1. Finite electorate counting & inclusion-exclusion
-------------------------------------------------------------------------------

/-- Count voters in `vs` satisfying boolean predicate `p`. -/
def countTrue {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => boolToNat (p x) + countTrue p xs

theorem countTrue_const_false {α : Type} (vs : List α) :
    countTrue (fun _ => false) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons _ tl ih =>
    change 0 + countTrue (fun _ => false) tl = 0
    rw [Nat.zero_add]
    exact ih

theorem countTrue_const_true {α : Type} (vs : List α) :
    countTrue (fun _ => true) vs = vs.length := by
  induction vs with
  | nil => rfl
  | cons _ tl ih =>
    change 1 + countTrue (fun _ => true) tl = tl.length + 1
    rw [ih, Nat.add_comm]

theorem countTrue_le_length {α : Type} (p : α → Bool) (vs : List α) :
    countTrue p vs ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    change boolToNat (p x) + countTrue p tl ≤ tl.length + 1
    cases p x with
    | false =>
      change 0 + countTrue p tl ≤ tl.length + 1
      rw [Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_succ tl.length)
    | true =>
      change 1 + countTrue p tl ≤ tl.length + 1
      rw [Nat.add_comm 1 (countTrue p tl)]
      exact Nat.succ_le_succ ih

theorem countTrue_complement {α : Type} (p : α → Bool) (vs : List α) :
    countTrue p vs + countTrue (fun x => bNot (p x)) vs = vs.length := by
  induction vs with
  | nil => rfl
  | cons x tl ih =>
    change (boolToNat (p x) + countTrue p tl) +
        (boolToNat (bNot (p x)) + countTrue (fun y => bNot (p y)) tl) = tl.length + 1
    cases p x with
    | true =>
      change (1 + countTrue p tl) + (0 + countTrue (fun y => bNot (p y)) tl) = tl.length + 1
      rw [Nat.zero_add, Nat.add_comm 1 (countTrue p tl), Nat.add_assoc,
          Nat.add_comm 1 (countTrue (fun y => bNot (p y)) tl), ← Nat.add_assoc, ih]
    | false =>
      change (0 + countTrue p tl) + (1 + countTrue (fun y => bNot (p y)) tl) = tl.length + 1
      rw [Nat.zero_add, Nat.add_comm 1 (countTrue (fun y => bNot (p y)) tl), ← Nat.add_assoc, ih]

theorem countTrue_mono {α : Type} (p q : α → Bool) (vs : List α)
    (himp : ∀ v, v ∈ vs → p v = true → q v = true) :
    countTrue p vs ≤ countTrue q vs := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    have ihtl : countTrue p tl ≤ countTrue q tl :=
      ih (fun v hv hp => himp v (List.Mem.tail x hv) hp)
    change boolToNat (p x) + countTrue p tl ≤ boolToNat (q x) + countTrue q tl
    cases hp : p x with
    | false =>
      change 0 + countTrue p tl ≤ boolToNat (q x) + countTrue q tl
      rw [Nat.zero_add]
      exact Nat.le_trans ihtl (Nat.le_add_left (countTrue q tl) (boolToNat (q x)))
    | true =>
      have hq : q x = true := himp x (List.Mem.head tl) hp
      rw [hq]
      change 1 + countTrue p tl ≤ 1 + countTrue q tl
      exact Nat.add_le_add_left ihtl 1

/-- Exact finite inclusion-exclusion identity: `|p ∧ q| + |p ∨ q| = |p| + |q|`. -/
theorem countTrue_inclusion_exclusion {α : Type} (p q : α → Bool) (vs : List α) :
    countTrue (fun x => bAnd (p x) (q x)) vs + countTrue (fun x => bOr (p x) (q x)) vs =
    countTrue p vs + countTrue q vs := by
  induction vs with
  | nil => rfl
  | cons x tl ih =>
    change (boolToNat (bAnd (p x) (q x)) + countTrue (fun y => bAnd (p y) (q y)) tl) +
        (boolToNat (bOr (p x) (q x)) + countTrue (fun y => bOr (p y) (q y)) tl) =
        (boolToNat (p x) + countTrue p tl) + (boolToNat (q x) + countTrue q tl)
    cases p x <;> cases q x
    · -- false, false
      change (0 + countTrue (fun y => bAnd (p y) (q y)) tl) +
          (0 + countTrue (fun y => bOr (p y) (q y)) tl) =
          (0 + countTrue p tl) + (0 + countTrue q tl)
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add]
      exact ih
    · -- false, true
      change (0 + countTrue (fun y => bAnd (p y) (q y)) tl) +
          (1 + countTrue (fun y => bOr (p y) (q y)) tl) =
          (0 + countTrue p tl) + (1 + countTrue q tl)
      rw [Nat.zero_add, Nat.zero_add,
          Nat.add_comm 1 (countTrue (fun y => bOr (p y) (q y)) tl),
          Nat.add_comm 1 (countTrue q tl),
          ← Nat.add_assoc, ← Nat.add_assoc, ih]
    · -- true, false
      change (0 + countTrue (fun y => bAnd (p y) (q y)) tl) +
          (1 + countTrue (fun y => bOr (p y) (q y)) tl) =
          (1 + countTrue p tl) + (0 + countTrue q tl)
      rw [Nat.zero_add, Nat.zero_add,
          Nat.add_comm 1 (countTrue (fun y => bOr (p y) (q y)) tl),
          Nat.add_comm 1 (countTrue p tl),
          ← Nat.add_assoc, Nat.add_assoc (countTrue p tl) 1 (countTrue q tl),
          Nat.add_comm 1 (countTrue q tl), ← Nat.add_assoc, ih]
    · -- true, true
      change (1 + countTrue (fun y => bAnd (p y) (q y)) tl) +
          (1 + countTrue (fun y => bOr (p y) (q y)) tl) =
          (1 + countTrue p tl) + (1 + countTrue q tl)
      rw [Nat.add_comm 1 (countTrue (fun y => bAnd (p y) (q y)) tl),
          Nat.add_comm 1 (countTrue (fun y => bOr (p y) (q y)) tl),
          Nat.add_comm 1 (countTrue p tl),
          Nat.add_comm 1 (countTrue q tl),
          Nat.add_assoc (countTrue (fun y => bAnd (p y) (q y)) tl) 1 _,
          Nat.add_comm 1 (countTrue (fun y => bOr (p y) (q y)) tl + 1),
          ← Nat.add_assoc, ← Nat.add_assoc,
          Nat.add_assoc (countTrue p tl) 1 _,
          Nat.add_comm 1 (countTrue q tl + 1),
          ← Nat.add_assoc, ← Nat.add_assoc, ih]

/-- Intersection lower bound: `|p| + |q| ≤ |p ∧ q| + n`. -/
theorem countTrue_inter_lower_bound {α : Type} (p q : α → Bool) (vs : List α) :
    countTrue p vs + countTrue q vs ≤
    countTrue (fun x => bAnd (p x) (q x)) vs + vs.length := by
  rw [← countTrue_inclusion_exclusion p q vs]
  exact Nat.add_le_add_left (countTrue_le_length (fun x => bOr (p x) (q x)) vs) _

/-- Constructive witness extraction: a positive count yields an explicit voter in `vs`. -/
theorem exists_true_of_countTrue_pos {α : Type} (p : α → Bool) (vs : List α)
    (hpos : 0 < countTrue p vs) :
    ∃ v, v ∈ vs ∧ p v = true := by
  induction vs with
  | nil => exact False.elim (Nat.lt_irrefl 0 hpos)
  | cons x tl ih =>
    cases hp : p x with
    | true => exact ⟨x, List.Mem.head tl, hp⟩
    | false =>
      change 0 < boolToNat (p x) + countTrue p tl at hpos
      rw [hp] at hpos
      change 0 < 0 + countTrue p tl at hpos
      rw [Nat.zero_add] at hpos
      cases ih hpos with
      | intro v hv => exact ⟨v, List.Mem.tail x hv.1, hv.2⟩

-------------------------------------------------------------------------------
-- 2. Majority quorum intersection & agreement safety
-------------------------------------------------------------------------------

private theorem bAnd_eq_true_iff (a b : Bool) : bAnd a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- General quorum intersection: if `|p| + |q| > n`, `p` and `q` constructively share a voter. -/
theorem quorum_intersection {α : Type} (p q : α → Bool) (vs : List α)
    (hsum : vs.length < countTrue p vs + countTrue q vs) :
    ∃ v, v ∈ vs ∧ p v = true ∧ q v = true := by
  have hbound := countTrue_inter_lower_bound p q vs
  have hlt : 0 + vs.length < countTrue (fun x => bAnd (p x) (q x)) vs + vs.length := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le hsum hbound
  have hpos : 0 < countTrue (fun x => bAnd (p x) (q x)) vs :=
    nat_lt_of_add_lt_add_right hlt
  cases exists_true_of_countTrue_pos (fun x => bAnd (p x) (q x)) vs hpos with
  | intro v hv =>
    exact ⟨v, hv.1, (bAnd_eq_true_iff (p v) (q v)).mp hv.2⟩

/-- Strict majority intersection: any two strict majorities (`2 * |p| > n`, `2 * |q| > n`)
    constructively share at least one voter. -/
theorem strict_majority_intersection {α : Type} (p q : α → Bool) (vs : List α)
    (hp : vs.length < 2 * countTrue p vs)
    (hq : vs.length < 2 * countTrue q vs) :
    ∃ v, v ∈ vs ∧ p v = true ∧ q v = true := by
  have hsum2 : 2 * vs.length < 2 * (countTrue p vs + countTrue q vs) := by
    rw [mul_two_eq_add vs.length, mul_two_eq_add (countTrue p vs + countTrue q vs)]
    have hp' : vs.length < countTrue p vs + countTrue p vs := by
      rw [← mul_two_eq_add]; exact hp
    have hq' : vs.length < countTrue q vs + countTrue q vs := by
      rw [← mul_two_eq_add]; exact hq
    have hadd : vs.length + vs.length <
        (countTrue p vs + countTrue p vs) + (countTrue q vs + countTrue q vs) :=
      Nat.add_lt_add hp' hq'
    have hrearr : (countTrue p vs + countTrue p vs) + (countTrue q vs + countTrue q vs) =
        (countTrue p vs + countTrue q vs) + (countTrue p vs + countTrue q vs) := by
      rw [Nat.add_assoc (countTrue p vs) (countTrue p vs) _,
          ← Nat.add_assoc (countTrue p vs) (countTrue q vs) (countTrue q vs),
          Nat.add_comm (countTrue p vs) (countTrue q vs),
          Nat.add_assoc (countTrue q vs) (countTrue p vs) (countTrue q vs),
          ← Nat.add_assoc (countTrue p vs) (countTrue q vs) _,
          Nat.add_comm (countTrue q vs) (countTrue p vs)]
    rw [hrearr] at hadd
    exact hadd
  exact quorum_intersection p q vs (nat_lt_of_mul_two_lt hsum2)

/-- Agreement safety: two mutually exclusive proposals cannot both hold strict majorities. -/
theorem no_conflicting_majorities {α : Type} (p q : α → Bool) (vs : List α)
    (hdisj : ∀ v, v ∈ vs → ¬(p v = true ∧ q v = true))
    (hp : vs.length < 2 * countTrue p vs)
    (hq : vs.length < 2 * countTrue q vs) : False := by
  cases strict_majority_intersection p q vs hp hq with
  | intro v hv => exact hdisj v hv.1 hv.2

/-- A single binary ballot cannot simultaneously achieve a strict majority of `true` and `false`. -/
theorem no_yes_and_no_majority {α : Type} (vote : α → Bool) (vs : List α)
    (hyes : vs.length < 2 * countTrue vote vs)
    (hno : vs.length < 2 * countTrue (fun x => bNot (vote x)) vs) : False :=
  no_conflicting_majorities vote (fun x => bNot (vote x)) vs
    (fun v _ h => by
      have h1 := h.1
      have h2 := h.2
      rw [h1] at h2
      exact Bool.noConfusion h2)
    hyes hno

-------------------------------------------------------------------------------
-- 3. Byzantine fault-tolerant (BFT) supermajority safety
-------------------------------------------------------------------------------

/-- Honest/faulty decomposition: `|r| ≤ |r ∧ honest| + |¬honest|`. -/
theorem countTrue_le_honest_add_faulty {α : Type} (r honest : α → Bool) (vs : List α) :
    countTrue r vs ≤
    countTrue (fun x => bAnd (r x) (honest x)) vs +
      countTrue (fun x => bNot (honest x)) vs := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    change boolToNat (r x) + countTrue r tl ≤
      (boolToNat (bAnd (r x) (honest x)) + countTrue (fun y => bAnd (r y) (honest y)) tl) +
      (boolToNat (bNot (honest x)) + countTrue (fun y => bNot (honest y)) tl)
    cases r x <;> cases honest x
    · -- false, false
      change 0 + countTrue r tl ≤
        (0 + countTrue (fun y => bAnd (r y) (honest y)) tl) +
        (1 + countTrue (fun y => bNot (honest y)) tl)
      rw [Nat.zero_add, Nat.zero_add,
          Nat.add_comm 1 (countTrue (fun y => bNot (honest y)) tl), ← Nat.add_assoc]
      exact Nat.le_trans ih (Nat.le_succ _)
    · -- false, true
      change 0 + countTrue r tl ≤
        (0 + countTrue (fun y => bAnd (r y) (honest y)) tl) +
        (0 + countTrue (fun y => bNot (honest y)) tl)
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
      exact ih
    · -- true, false
      change 1 + countTrue r tl ≤
        (0 + countTrue (fun y => bAnd (r y) (honest y)) tl) +
        (1 + countTrue (fun y => bNot (honest y)) tl)
      rw [Nat.zero_add, Nat.add_comm 1 (countTrue r tl),
          Nat.add_comm 1 (countTrue (fun y => bNot (honest y)) tl), ← Nat.add_assoc]
      exact Nat.succ_le_succ ih
    · -- true, true
      change 1 + countTrue r tl ≤
        (1 + countTrue (fun y => bAnd (r y) (honest y)) tl) +
        (0 + countTrue (fun y => bNot (honest y)) tl)
      rw [Nat.zero_add, Nat.add_comm 1 (countTrue r tl),
          Nat.add_comm 1 (countTrue (fun y => bAnd (r y) (honest y)) tl),
          Nat.add_assoc (countTrue (fun y => bAnd (r y) (honest y)) tl) 1 _,
          Nat.add_comm 1 (countTrue (fun y => bNot (honest y)) tl), ← Nat.add_assoc]
      exact Nat.succ_le_succ ih

/-- General BFT honest intersection: if `|p| + |q| > n + f`, then `p` and `q`
    constructively share at least one honest voter. -/
theorem bft_quorum_honest_intersection {α : Type} (p q honest : α → Bool) (vs : List α)
    (hsum : vs.length + countTrue (fun x => bNot (honest x)) vs <
      countTrue p vs + countTrue q vs) :
    ∃ v, v ∈ vs ∧ p v = true ∧ q v = true ∧ honest v = true := by
  have h1 := countTrue_inter_lower_bound p q vs
  have h2 := countTrue_le_honest_add_faulty (fun x => bAnd (p x) (q x)) honest vs
  have hstep1 : countTrue (fun x => bNot (honest x)) vs + vs.length <
      countTrue (fun x => bAnd (p x) (q x)) vs + vs.length := by
    rw [Nat.add_comm (countTrue (fun x => bNot (honest x)) vs) vs.length]
    exact Nat.lt_of_lt_of_le hsum h1
  have hgtf : countTrue (fun x => bNot (honest x)) vs <
      countTrue (fun x => bAnd (p x) (q x)) vs :=
    nat_lt_of_add_lt_add_right hstep1
  have hpos_add : 0 + countTrue (fun x => bNot (honest x)) vs <
      countTrue (fun x => bAnd (bAnd (p x) (q x)) (honest x)) vs +
        countTrue (fun x => bNot (honest x)) vs := by
    rw [Nat.zero_add]
    exact Nat.lt_of_lt_of_le hgtf h2
  have hpos : 0 < countTrue (fun x => bAnd (bAnd (p x) (q x)) (honest x)) vs :=
    nat_lt_of_add_lt_add_right hpos_add
  cases exists_true_of_countTrue_pos (fun x => bAnd (bAnd (p x) (q x)) (honest x)) vs hpos with
  | intro v hv =>
    have houter := (bAnd_eq_true_iff (bAnd (p v) (q v)) (honest v)).mp hv.2
    have hinner := (bAnd_eq_true_iff (p v) (q v)).mp houter.1
    exact ⟨v, hv.1, hinner.1, hinner.2, houter.2⟩

/-- Classic BFT supermajority theorem: when faulty voters satisfy `3 * f < n`,
    any two strict `> 2n/3` supermajorities constructively share at least one
    honest voter. -/
theorem bft_supermajority_honest_intersection {α : Type} (p q honest : α → Bool) (vs : List α)
    (hfault : 3 * countTrue (fun x => bNot (honest x)) vs < vs.length)
    (hp : 2 * vs.length < 3 * countTrue p vs)
    (hq : 2 * vs.length < 3 * countTrue q vs) :
    ∃ v, v ∈ vs ∧ p v = true ∧ q v = true ∧ honest v = true := by
  have h1 : 3 * (vs.length + countTrue (fun x => bNot (honest x)) vs) < 4 * vs.length := by
    rw [mul_three_add, ← three_plus_one_mul vs.length]
    exact Nat.add_lt_add_left hfault (3 * vs.length)
  have h2 : 4 * vs.length < 3 * (countTrue p vs + countTrue q vs) := by
    rw [mul_three_add, ← two_mul_add_two_mul vs.length]
    exact Nat.add_lt_add hp hq
  have h3 : 3 * (vs.length + countTrue (fun x => bNot (honest x)) vs) <
      3 * (countTrue p vs + countTrue q vs) :=
    Nat.lt_trans h1 h2
  exact bft_quorum_honest_intersection p q honest vs (nat_lt_of_mul_three_lt h3)

/-- BFT agreement safety: under `3 * f < n`, if honest voters never vote for
    both `p` and `q`, no Byzantine coalition can certify conflicting `> 2n/3`
    supermajorities. -/
theorem bft_no_conflicting_supermajorities {α : Type} (p q honest : α → Bool) (vs : List α)
    (hhonest : ∀ v, v ∈ vs → honest v = true → ¬(p v = true ∧ q v = true))
    (hfault : 3 * countTrue (fun x => bNot (honest x)) vs < vs.length)
    (hp : 2 * vs.length < 3 * countTrue p vs)
    (hq : 2 * vs.length < 3 * countTrue q vs) : False := by
  cases bft_supermajority_honest_intersection p q honest vs hfault hp hq with
  | intro v hv =>
    exact hhonest v hv.1 hv.2.2.2 ⟨hv.2.1, hv.2.2.1⟩

end HummblFormalization.QuorumConsensusExhibit
