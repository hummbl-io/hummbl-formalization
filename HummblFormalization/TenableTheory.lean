import HummblFormalization.Tenable

/-!
# Tenable Theory — general decagon coverage, cardinality bounds, and minimal bullseyes

Extends `HummblFormalization.Tenable` (the HUAOMP × MTSMU Rittel–Webber decagon
thesis) from the concrete two-lens toy pair `[alpha, beta]` to arbitrary finite
perspective lists `Ps : List Perspective`.

## Main results

1. **Blindspot & coverage algebra**:
   * `covered_add_blindspots`: `(covered Ps).length + (blindspots Ps).length = 10`.
   * `tenable_iff_blindspots_empty` and `tenable_iff_covered_eq_10`.
   * `singleton_tenable_iff_coverCount_eq_10` and `singleton_untenable_iff_coverCount_le_9`.
   * `append_tenable_iff_covers_blindspots`: `Tenable (Ps ++ Qs) ↔ HeldUnder (blindspots Ps) Qs`.
   * `blindspot_strict_shrink_iff`: adding a lens `q` strictly reduces the blindspot
     count iff `q` covers at least one current blindspot of `Ps`.
2. **Pigeonhole coverage-cardinality lower bounds**:
   * `tenable_totalCover_ge_10`: every ten-able list satisfies `10 ≤ totalCover Ps`.
   * `tenable_cardinality_lower_bound`: if `Tenable Ps` and every lens covers at
     most `k` Rittel–Webber properties, then `10 ≤ k * Ps.length`.
   * Sharp corollaries: `bullseye_length_ge_2`, `tenable_cap3_length_ge_4`,
     `tenable_cap2_length_ge_5`, `tenable_cap1_length_ge_10`.
3. **Irredundant covers (`MinimalBullseye`) & Carathéodory upper bound**:
   * `irredundant_iff_unique_witness`: a ten-able list is irredundant iff every
     member exclusively covers at least one Rittel–Webber property missed by all
     other members.
   * `irredundant_length_le_10`: every irredundant ten-able list has length `≤ 10`.
   * `minimalBullseye_bounds`: every `MinimalBullseye Ps` satisfies
     `2 ≤ Ps.length ∧ Ps.length ≤ 10`.
4. **Constructive greedy pruning (`prune`) & sharp endpoint witnesses**:
   * From any `Tenable Ps`, `prune Ps` extracts an irredundant ten-able sublist
     with `(prune Ps).length ≤ Ps.length` and `(prune Ps).length ≤ 10`
     (`prune_tenable`, `prune_irredundant`, `prune_subset`, `prune_length_le`).
   * `prune_bullseye_is_minimal`: pruning any `Bullseye` yields a `MinimalBullseye`.
   * `witness_has_minimal`: every `TenAbleWitness` contains a `MinimalBullseye`
     sublist of length in `[2, 10]`.
   * Both bounds are tight: `pair_minimalBullseye` attains length `2` and
     `decagon_singleton_minimalBullseye` attains length `10`.

## What this is NOT

* Not an empirical receipt that real HUAOMP lenses cover an actual wicked problem
  under MTSMU (`TenAbleWitness` remains the formal spec; instantiation for real
  problems requires empirical evidence outside Lean).
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.TenableTheory

open HummblFormalization.Tenable

-------------------------------------------------------------------------------
-- Local zero-axiom list & boolean helpers
-------------------------------------------------------------------------------

private theorem bool_or_assoc (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_not_eq_false_iff (b : Bool) : (!b) = false ↔ b = true := by
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private theorem bool_not_eq_true_iff (b : Bool) : (!b) = true ↔ b = false := by
  cases b with
  | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => exact congrArg (List.cons x) ih

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => exact congrArg (List.cons x) ih

private theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
    dsimp only [List.nil_append, List.length]
    exact (Nat.zero_add ys.length).symm
  | cons x rest ih =>
    dsimp only [List.cons_append, List.length]
    rw [ih, Nat.succ_add]

private theorem list_mem_append_left {α : Type} {x : α} {xs : List α} (ys : List α)
    (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction h with
  | head => exact List.Mem.head _
  | tail y _ ih => exact List.Mem.tail y ih

private theorem list_mem_append_right {α : Type} {x : α} (xs : List α) {ys : List α}
    (h : x ∈ ys) : x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons y _ ih => exact List.Mem.tail y ih

private theorem list_mem_append_iff {α : Type} {x : α} {xs ys : List α} :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  constructor
  · intro h
    induction xs with
    | nil => exact Or.inr h
    | cons a rest ih =>
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ hrest =>
        cases ih hrest with
        | inl hl => exact Or.inl (List.Mem.tail a hl)
        | inr hr => exact Or.inr hr
  · intro h
    cases h with
    | inl hl => exact list_mem_append_left ys hl
    | inr hr => exact list_mem_append_right xs hr

private theorem list_any_append {α : Type} (xs ys : List α) (f : α → Bool) :
    (xs ++ ys).any f = (xs.any f || ys.any f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [List.cons_append, List.any]
    rw [ih, bool_or_assoc]

private theorem list_any_true_iff {α : Type} (xs : List α) (f : α → Bool) :
    xs.any f = true ↔ ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_, hm, _⟩; cases hm
  | cons a rest ih =>
    dsimp only [List.any]
    cases hfa : f a with
    | true =>
      exact ⟨fun _ => ⟨a, List.Mem.head _, hfa⟩, fun _ => rfl⟩
    | false =>
      constructor
      · intro h
        obtain ⟨x, hx, hfx⟩ := ih.mp h
        exact ⟨x, List.Mem.tail a hx, hfx⟩
      · rintro ⟨x, hx, hfx⟩
        cases hx with
        | head => rw [hfa] at hfx; cases hfx
        | tail _ hrest => exact ih.mpr ⟨x, hrest, hfx⟩

private theorem list_any_false_iff {α : Type} (xs : List α) (f : α → Bool) :
    xs.any f = false ↔ ∀ x ∈ xs, f x = false := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ hm; cases hm
    · intro _; rfl
  | cons a rest ih =>
    dsimp only [List.any]
    cases hfa : f a with
    | true =>
      constructor
      · intro h; cases h
      · intro hall; exact Bool.noConfusion (hfa.symm.trans (hall a (List.Mem.head _)))
    | false =>
      constructor
      · intro h x hx
        cases hx with
        | head => exact hfa
        | tail _ hrest => exact ih.mp h x hrest
      · intro hall
        exact ih.mpr (fun x hx => hall x (List.Mem.tail a hx))

private theorem list_all_true_iff {α : Type} (xs : List α) (f : α → Bool) :
    xs.all f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ hm; cases hm
    · intro _; rfl
  | cons a rest ih =>
    dsimp only [List.all]
    cases hfa : f a with
    | false =>
      constructor
      · intro h; cases h
      · intro hall; exact Bool.noConfusion ((hall a (List.Mem.head _)).symm.trans hfa)
    | true =>
      constructor
      · intro h x hx
        cases hx with
        | head => exact hfa
        | tail _ hrest => exact ih.mp h x hrest
      · intro hall
        exact ih.mpr (fun x hx => hall x (List.Mem.tail a hx))

private theorem list_filter_mem_iff {α : Type} (xs : List α) (f : α → Bool) (x : α) :
    x ∈ xs.filter f ↔ x ∈ xs ∧ f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  | cons a rest ih =>
    dsimp only [List.filter]
    cases hfa : f a with
    | true =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _, hfa⟩
        | tail _ hrest =>
          obtain ⟨hmem, hfx⟩ := ih.mp hrest
          exact ⟨List.Mem.tail a hmem, hfx⟩
      · rintro ⟨hmem, hfx⟩
        cases hmem with
        | head => exact List.Mem.head _
        | tail _ hrest => exact List.Mem.tail a (ih.mpr ⟨hrest, hfx⟩)
    | false =>
      constructor
      · intro h
        obtain ⟨hmem, hfx⟩ := ih.mp h
        exact ⟨List.Mem.tail a hmem, hfx⟩
      · rintro ⟨hmem, hfx⟩
        cases hmem with
        | head => rw [hfa] at hfx; cases hfx
        | tail _ hrest => exact ih.mpr ⟨hrest, hfx⟩

private theorem list_filter_nil_iff {α : Type} (xs : List α) (f : α → Bool) :
    xs.filter f = [] ↔ ∀ x ∈ xs, f x = false := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ hm; cases hm
    · intro _; rfl
  | cons a rest ih =>
    dsimp only [List.filter]
    cases hfa : f a with
    | true =>
      constructor
      · intro h; cases h
      · intro hall; exact Bool.noConfusion (hfa.symm.trans (hall a (List.Mem.head _)))
    | false =>
      constructor
      · intro h x hx
        cases hx with
        | head => exact hfa
        | tail _ hrest => exact ih.mp h x hrest
      · intro hall
        exact ih.mpr (fun x hx => hall x (List.Mem.tail a hx))

private theorem list_filter_complement_length {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter (fun x => !f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [List.filter]
    cases hfa : f a with
    | true =>
      dsimp only [Bool.not_true, List.length]
      rw [Nat.succ_add]
      exact congrArg Nat.succ ih
    | false =>
      dsimp only [Bool.not_false, List.length]
      exact congrArg Nat.succ ih

private theorem list_filter_or_length_le {α : Type} (xs : List α) (f g : α → Bool) :
    (xs.filter (fun x => f x || g x)).length ≤
      (xs.filter f).length + (xs.filter g).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    dsimp only [List.filter]
    cases f a <;> cases g a
    · exact ih
    · dsimp only [List.length]
      exact Nat.succ_le_succ ih
    · dsimp only [List.length]
      rw [Nat.succ_add]
      exact Nat.succ_le_succ ih
    · dsimp only [List.length]
      rw [Nat.succ_add]
      exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_succ _))

private theorem list_filter_mono_length {α : Type} (xs : List α) (f g : α → Bool)
    (himp : ∀ x ∈ xs, f x = true → g x = true) :
    (xs.filter f).length ≤ (xs.filter g).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have ih' := ih (fun x hx hfx => himp x (List.Mem.tail a hx) hfx)
    dsimp only [List.filter]
    cases hfa : f a with
    | false =>
      cases g a
      · exact ih'
      · exact Nat.le_trans ih' (Nat.le_succ _)
    | true =>
      have hga : g a = true := himp a (List.Mem.head _) hfa
      rw [hga]
      exact Nat.succ_le_succ ih'

private theorem list_filter_strict_lt_of_witness {α : Type} (xs : List α) (f g : α → Bool)
    (himp : ∀ x ∈ xs, f x = true → g x = true)
    (hw : ∃ w ∈ xs, f w = false ∧ g w = true) :
    (xs.filter f).length < (xs.filter g).length := by
  induction xs with
  | nil =>
    obtain ⟨_, hm, _⟩ := hw
    exact nomatch hm
  | cons a rest ih =>
    have himp' : ∀ x ∈ rest, f x = true → g x = true :=
      fun x hx hfx => himp x (List.Mem.tail a hx) hfx
    obtain ⟨w, hwmem, hfw, hgw⟩ := hw
    dsimp only [List.filter]
    cases hwmem with
    | head =>
      rw [hfw, hgw]
      exact Nat.succ_le_succ (list_filter_mono_length rest f g himp')
    | tail _ hrest =>
      have hlt := ih himp' ⟨w, hrest, hfw, hgw⟩
      cases hfa : f a with
      | false =>
        cases g a
        · exact hlt
        · exact Nat.lt_trans hlt (Nat.lt_succ_self _)
      | true =>
        have hga : g a = true := himp a (List.Mem.head _) hfa
        rw [hga]
        exact Nat.succ_le_succ hlt

private theorem list_filter_congr {α : Type} (xs : List α) (f g : α → Bool)
    (heq : ∀ x ∈ xs, f x = g x) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [List.filter]
    rw [heq a (List.Mem.head _)]
    cases g a
    · exact ih (fun x hx => heq x (List.Mem.tail a hx))
    · exact congrArg (List.cons a) (ih (fun x hx => heq x (List.Mem.tail a hx)))

private theorem list_append_cons_ne_nil {α : Type} (xs ys : List α) (x : α) :
    xs ++ x :: ys ≠ [] := by
  cases xs with
  | nil => intro h; cases h
  | cons _ _ => intro h; cases h

private theorem list_split_snoc {α : Type} (kept a b : List α) (p q : α)
    (h : kept ++ [p] = a ++ q :: b) :
    (b = [] ∧ a = kept ∧ q = p) ∨
    ∃ b' : List α, b = b' ++ [p] ∧ kept = a ++ q :: b' := by
  induction a generalizing kept with
  | nil =>
    cases kept with
    | nil =>
      injection h with hqp hbnil
      exact Or.inl ⟨hbnil.symm, rfl, hqp.symm⟩
    | cons k ks =>
      injection h with hkq hrest
      exact Or.inr ⟨ks, hrest.symm, congrArg (fun x => x :: ks) hkq⟩
  | cons a₀ as ih =>
    cases kept with
    | nil =>
      injection h with _ hnil
      exact False.elim (list_append_cons_ne_nil as b q hnil.symm)
    | cons k ks =>
      injection h with hka hrest
      cases ih ks hrest with
      | inl h1 =>
        obtain ⟨hb, ha, hq⟩ := h1
        exact Or.inl ⟨hb, by rw [← hka, ha], hq⟩
      | inr h2 =>
        obtain ⟨b', hb', hks⟩ := h2
        exact Or.inr ⟨b', hb', by rw [hka, hks]; rfl⟩

private theorem tenableOf_eq_true_iff (Ps : List Perspective) :
    tenableOf Ps = true ↔ Tenable Ps :=
  list_all_true_iff RittelWebber.all (fun r => Ps.any (fun p => p.covers r))

private theorem tenableOf_eq_false_iff (Ps : List Perspective) :
    tenableOf Ps = false ↔ ¬ Tenable Ps := by
  cases h : tenableOf Ps with
  | false =>
    exact ⟨fun _ ht => Bool.noConfusion (h.symm.trans ((tenableOf_eq_true_iff Ps).mpr ht)),
      fun _ => rfl⟩
  | true =>
    exact ⟨fun hc => Bool.noConfusion hc,
      fun hnt => False.elim (hnt ((tenableOf_eq_true_iff Ps).mp h))⟩

private theorem tenable_of_subset {Ps Qs : List Perspective}
    (hsub : ∀ p ∈ Ps, p ∈ Qs) (ht : Tenable Ps) : Tenable Qs := by
  intro r hr
  obtain ⟨p, hp, hcov⟩ := (list_any_true_iff Ps (fun p => p.covers r)).mp (ht r hr)
  exact (list_any_true_iff Qs (fun p => p.covers r)).mpr ⟨p, hsub p hp, hcov⟩

-------------------------------------------------------------------------------
-- Section 1: Blindspot & coverage algebra
-------------------------------------------------------------------------------

/-- Boolean coverage predicate for a perspective list `Ps` on property `r`. -/
def coveredBy (Ps : List Perspective) (r : RittelWebber) : Bool :=
  Ps.any (fun p => p.covers r)

/-- All Rittel–Webber properties NOT covered by `Ps`. -/
def blindspots (Ps : List Perspective) : List RittelWebber :=
  RittelWebber.all.filter (fun r => !coveredBy Ps r)

/-- All Rittel–Webber properties covered by `Ps`. -/
def covered (Ps : List Perspective) : List RittelWebber :=
  RittelWebber.all.filter (coveredBy Ps)

/-- Number of Rittel–Webber properties covered by a single perspective `p`. -/
def coverCount (p : Perspective) : Nat :=
  (RittelWebber.all.filter p.covers).length

/-- Sum of individual coverage counts across a list of perspectives. -/
def totalCover : List Perspective → Nat
  | [] => 0
  | p :: rest => coverCount p + totalCover rest

/-- Covered plus blindspot counts sum to 10 (by `RittelWebber.all_length`). -/
theorem covered_add_blindspots (Ps : List Perspective) :
    (covered Ps).length + (blindspots Ps).length = 10 :=
  list_filter_complement_length RittelWebber.all (coveredBy Ps)

theorem coverCount_le_10 (p : Perspective) : coverCount p ≤ 10 := by
  have h := list_filter_complement_length RittelWebber.all p.covers
  have hle : (RittelWebber.all.filter p.covers).length ≤
      (RittelWebber.all.filter p.covers).length +
      (RittelWebber.all.filter (fun r => !p.covers r)).length :=
    Nat.le_add_right _ _
  rw [h] at hle
  exact hle

/-- A perspective set is ten-able iff it has zero blindspots. -/
theorem tenable_iff_blindspots_empty (Ps : List Perspective) :
    Tenable Ps ↔ blindspots Ps = [] := by
  constructor
  · intro ht
    exact (list_filter_nil_iff RittelWebber.all (fun r => !coveredBy Ps r)).mpr
      (fun r hr => (bool_not_eq_false_iff (coveredBy Ps r)).mpr (ht r hr))
  · intro hnil r hr
    have hnot := (list_filter_nil_iff RittelWebber.all (fun r => !coveredBy Ps r)).mp hnil r hr
    exact (bool_not_eq_false_iff (coveredBy Ps r)).mp hnot

private theorem nat_add_eq_left_zero {a b : Nat} (h : a + b = a) : b = 0 := by
  induction a with
  | zero =>
    rw [Nat.zero_add] at h
    exact h
  | succ a' ih =>
    rw [Nat.succ_add] at h
    injection h with h'
    exact ih h'

/-- A perspective set is ten-able iff all 10 Rittel–Webber properties are covered. -/
theorem tenable_iff_covered_eq_10 (Ps : List Perspective) :
    Tenable Ps ↔ (covered Ps).length = 10 := by
  constructor
  · intro ht
    have hnil : blindspots Ps = [] := (tenable_iff_blindspots_empty Ps).mp ht
    have hsum := covered_add_blindspots Ps
    rw [hnil] at hsum
    exact hsum
  · intro h10
    have hsum := covered_add_blindspots Ps
    rw [h10] at hsum
    have hb0 : (blindspots Ps).length = 0 := nat_add_eq_left_zero hsum
    have hnil : blindspots Ps = [] := by
      cases hb : blindspots Ps with
      | nil => rfl
      | cons _ _ =>
        rw [hb] at hb0
        cases hb0
    exact (tenable_iff_blindspots_empty Ps).mpr hnil

/-- A singleton lens is ten-able iff its `coverCount` equals 10. -/
theorem singleton_tenable_iff_coverCount_eq_10 (p : Perspective) :
    Tenable [p] ↔ coverCount p = 10 := by
  have heq : covered [p] = RittelWebber.all.filter p.covers :=
    list_filter_congr RittelWebber.all (coveredBy [p]) p.covers
      (fun r _ => by
        dsimp only [coveredBy, List.any]
        cases p.covers r <;> rfl)
  have hlen : (covered [p]).length = coverCount p := congrArg List.length heq
  rw [← hlen]
  exact tenable_iff_covered_eq_10 [p]

private theorem nat_lt_or_eq_of_le {a b : Nat} (h : a ≤ b) : a < b ∨ a = b := by
  induction h with
  | refl => exact Or.inr rfl
  | @step m hm _ => exact Or.inl (Nat.succ_le_succ hm)

/-- A singleton lens is individually insufficient iff it covers at most 9 properties. -/
theorem singleton_untenable_iff_coverCount_le_9 (p : Perspective) :
    ¬ Tenable [p] ↔ coverCount p ≤ 9 := by
  constructor
  · intro hnt
    have hne : coverCount p ≠ 10 :=
      fun h10 => hnt ((singleton_tenable_iff_coverCount_eq_10 p).mpr h10)
    cases nat_lt_or_eq_of_le (coverCount_le_10 p) with
    | inl hlt => exact Nat.le_of_succ_le_succ hlt
    | inr heq => exact False.elim (hne heq)
  · intro hle9 ht
    have h10 : coverCount p = 10 := (singleton_tenable_iff_coverCount_eq_10 p).mp ht
    rw [h10] at hle9
    exact Nat.lt_irrefl 9 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 9) hle9)

/-- Complementary team closure: appending `Qs` to `Ps` yields a ten-able set
    iff `Qs` covers every blindspot of `Ps`. -/
theorem append_tenable_iff_covers_blindspots (Ps Qs : List Perspective) :
    Tenable (Ps ++ Qs) ↔ HeldUnder (blindspots Ps) Qs := by
  constructor
  · intro ht r hr
    obtain ⟨hrall, hnot⟩ :=
      (list_filter_mem_iff RittelWebber.all (fun x => !coveredBy Ps x) r).mp hr
    have hfp : coveredBy Ps r = false := (bool_not_eq_true_iff _).mp hnot
    have hcomb : (Ps ++ Qs).any (fun p => p.covers r) = true := ht r hrall
    rw [list_any_append] at hcomb
    change (coveredBy Ps r || Qs.any (fun p => p.covers r)) = true at hcomb
    rw [hfp] at hcomb
    exact hcomb
  · intro hq r hr
    rw [list_any_append]
    change (coveredBy Ps r || Qs.any (fun p => p.covers r)) = true
    cases hp : coveredBy Ps r with
    | true => rfl
    | false =>
      have hmem : r ∈ blindspots Ps :=
        (list_filter_mem_iff RittelWebber.all (fun x => !coveredBy Ps x) r).mpr
          ⟨hr, (bool_not_eq_true_iff _).mpr hp⟩
      exact hq r hmem

/-- Adding a lens `q` never increases the blindspot count. -/
theorem blindspot_le_cons (q : Perspective) (Ps : List Perspective) :
    (blindspots (q :: Ps)).length ≤ (blindspots Ps).length := by
  apply list_filter_mono_length
  intro r _ hnot
  have hf : coveredBy (q :: Ps) r = false := (bool_not_eq_true_iff _).mp hnot
  dsimp only [coveredBy, List.any] at hf
  cases hqr : q.covers r with
  | true =>
    rw [hqr] at hf
    cases hf
  | false =>
    rw [hqr] at hf
    exact (bool_not_eq_true_iff _).mpr hf

/-- Marginal value of adding a lens: `q` strictly shrinks `blindspots Ps` iff
    `q` covers at least one existing blindspot of `Ps`. -/
theorem blindspot_strict_shrink_iff (q : Perspective) (Ps : List Perspective) :
    (blindspots (q :: Ps)).length < (blindspots Ps).length ↔
      ∃ r ∈ blindspots Ps, q.covers r = true := by
  constructor
  · intro hlt
    cases hcov : (blindspots Ps).any (fun r => q.covers r) with
    | true =>
      exact (list_any_true_iff (blindspots Ps) (fun r => q.covers r)).mp hcov
    | false =>
      have hall := (list_any_false_iff (blindspots Ps) (fun r => q.covers r)).mp hcov
      have hle : (blindspots Ps).length ≤ (blindspots (q :: Ps)).length := by
        apply list_filter_mono_length
        intro r hrall hnot
        have hmem : r ∈ blindspots Ps :=
          (list_filter_mem_iff RittelWebber.all (fun x => !coveredBy Ps x) r).mpr ⟨hrall, hnot⟩
        have hqfalse : q.covers r = false := hall r hmem
        have hpfalse : coveredBy Ps r = false := (bool_not_eq_true_iff _).mp hnot
        have hqps : coveredBy (q :: Ps) r = false := by
          dsimp only [coveredBy, List.any]
          rw [hqfalse]
          exact hpfalse
        exact (bool_not_eq_true_iff _).mpr hqps
      exact False.elim (Nat.not_lt_of_ge hle hlt)
  · rintro ⟨w, hwmem, hqw⟩
    obtain ⟨hwall, hwnot⟩ :=
      (list_filter_mem_iff RittelWebber.all (fun x => !coveredBy Ps x) w).mp hwmem
    apply list_filter_strict_lt_of_witness
    · intro r _ hnot
      have hf : coveredBy (q :: Ps) r = false := (bool_not_eq_true_iff _).mp hnot
      dsimp only [coveredBy, List.any] at hf
      cases hqr : q.covers r with
      | true => rw [hqr] at hf; cases hf
      | false =>
        rw [hqr] at hf
        exact (bool_not_eq_true_iff _).mpr hf
    · refine ⟨w, hwall, ?_, hwnot⟩
      have hqps : coveredBy (q :: Ps) w = true := by
        dsimp only [coveredBy, List.any]
        rw [hqw]
        rfl
      exact (bool_not_eq_false_iff _).mpr hqps

-------------------------------------------------------------------------------
-- Section 2: Pigeonhole coverage-cardinality lower bounds
-------------------------------------------------------------------------------

private theorem covered_le_totalCover (Ps : List Perspective) :
    (covered Ps).length ≤ totalCover Ps := by
  induction Ps with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    have hstep : (covered (p :: rest)).length ≤ coverCount p + (covered rest).length :=
      list_filter_or_length_le RittelWebber.all p.covers (coveredBy rest)
    exact Nat.le_trans hstep (Nat.add_le_add_left ih (coverCount p))

private theorem totalCover_le_cap_mul_len (k : Nat) (Ps : List Perspective)
    (hcap : ∀ p ∈ Ps, coverCount p ≤ k) :
    totalCover Ps ≤ k * Ps.length := by
  induction Ps with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    have hp : coverCount p ≤ k := hcap p (List.Mem.head _)
    have hrest : totalCover rest ≤ k * rest.length :=
      ih (fun q hq => hcap q (List.Mem.tail p hq))
    dsimp only [totalCover, List.length]
    rw [Nat.mul_succ, Nat.add_comm (k * rest.length) k]
    exact Nat.add_le_add hp hrest

/-- Every ten-able lens list has total individual coverage sum at least 10. -/
theorem tenable_totalCover_ge_10 (Ps : List Perspective) (ht : Tenable Ps) :
    10 ≤ totalCover Ps := by
  have h10 : (covered Ps).length = 10 := (tenable_iff_covered_eq_10 Ps).mp ht
  rw [← h10]
  exact covered_le_totalCover Ps

/-- Pigeonhole cardinality lower bound: if `Tenable Ps` and every lens in `Ps`
    covers at most `k` Rittel–Webber properties, then `10 ≤ k * Ps.length`. -/
theorem tenable_cardinality_lower_bound (k : Nat) (Ps : List Perspective)
    (ht : Tenable Ps) (hcap : ∀ p ∈ Ps, coverCount p ≤ k) :
    10 ≤ k * Ps.length :=
  Nat.le_trans (tenable_totalCover_ge_10 Ps ht) (totalCover_le_cap_mul_len k Ps hcap)

/-- Every `Bullseye` contains at least 2 lenses. -/
theorem bullseye_length_ge_2 (Ps : List Perspective) (hb : Bullseye Ps) :
    2 ≤ Ps.length := by
  have hcap : ∀ p ∈ Ps, coverCount p ≤ 9 :=
    fun p hp => (singleton_untenable_iff_coverCount_le_9 p).mp (hb.2 p hp)
  have hbound : 10 ≤ 9 * Ps.length := tenable_cardinality_lower_bound 9 Ps hb.1 hcap
  cases Ps with
  | nil => cases hbound
  | cons _ rest =>
    cases rest with
    | nil =>
      exact False.elim (Nat.not_succ_le_self 9 hbound)
    | cons _ _ =>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

/-- If every lens covers at most 3 properties, any ten-able set needs at least 4 lenses. -/
theorem tenable_cap3_length_ge_4 (Ps : List Perspective)
    (ht : Tenable Ps) (hcap : ∀ p ∈ Ps, coverCount p ≤ 3) :
    4 ≤ Ps.length := by
  have hbound : 10 ≤ 3 * Ps.length := tenable_cardinality_lower_bound 3 Ps ht hcap
  match Ps with
  | [] => cases hbound
  | [_] => exact False.elim (Nat.not_le_of_gt (by decide : 3 * 1 < 10) hbound)
  | [_, _] => exact False.elim (Nat.not_le_of_gt (by decide : 3 * 2 < 10) hbound)
  | [_, _, _] => exact False.elim (Nat.not_le_of_gt (by decide : 3 * 3 < 10) hbound)
  | _ :: _ :: _ :: _ :: _ =>
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-- If every lens covers at most 2 properties, any ten-able set needs at least 5 lenses. -/
theorem tenable_cap2_length_ge_5 (Ps : List Perspective)
    (ht : Tenable Ps) (hcap : ∀ p ∈ Ps, coverCount p ≤ 2) :
    5 ≤ Ps.length := by
  have hbound : 10 ≤ 2 * Ps.length := tenable_cardinality_lower_bound 2 Ps ht hcap
  match Ps with
  | [] => cases hbound
  | [_] => exact False.elim (Nat.not_le_of_gt (by decide : 2 * 1 < 10) hbound)
  | [_, _] => exact False.elim (Nat.not_le_of_gt (by decide : 2 * 2 < 10) hbound)
  | [_, _, _] => exact False.elim (Nat.not_le_of_gt (by decide : 2 * 3 < 10) hbound)
  | [_, _, _, _] => exact False.elim (Nat.not_le_of_gt (by decide : 2 * 4 < 10) hbound)
  | _ :: _ :: _ :: _ :: _ :: _ =>
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))

/-- If every lens covers at most 1 property, any ten-able set needs at least 10 lenses. -/
theorem tenable_cap1_length_ge_10 (Ps : List Perspective)
    (ht : Tenable Ps) (hcap : ∀ p ∈ Ps, coverCount p ≤ 1) :
    10 ≤ Ps.length := by
  have hbound : 10 ≤ 1 * Ps.length := tenable_cardinality_lower_bound 1 Ps ht hcap
  rw [Nat.one_mul] at hbound
  exact hbound

-------------------------------------------------------------------------------
-- Section 3: Irredundant covers (MinimalBullseye) & <= 10 upper bound
-------------------------------------------------------------------------------

/-- Every member of `Ps` is load-bearing: removing any single element breaks
    tenability. Stated by list splitting so no `DecidableEq Perspective` is
    needed. -/
def Irredundant (Ps : List Perspective) : Prop :=
  ∀ (pre post : List Perspective) (p : Perspective),
    Ps = pre ++ p :: post → ¬ Tenable (pre ++ post)

/-- A **Minimal Bullseye**: a `Bullseye` in which every lens is load-bearing. -/
def MinimalBullseye (Ps : List Perspective) : Prop :=
  Bullseye Ps ∧ Irredundant Ps

private theorem exists_blindspot_of_not_tenable {Ps : List Perspective}
    (hnt : ¬ Tenable Ps) : ∃ r : RittelWebber, coveredBy Ps r = false := by
  cases hb : blindspots Ps with
  | nil => exact False.elim (hnt ((tenable_iff_blindspots_empty Ps).mpr hb))
  | cons w _ =>
    have hmem : w ∈ blindspots Ps := by
      rw [hb]
      exact List.Mem.head _
    obtain ⟨_, hnot⟩ :=
      (list_filter_mem_iff RittelWebber.all (fun x => !coveredBy Ps x) w).mp hmem
    exact ⟨w, (bool_not_eq_true_iff _).mp hnot⟩

/-- Load-bearing witness characterization: a ten-able list `Ps` is irredundant
    (removing any occurrence `p` via split `Ps = pre ++ p :: post` breaks
    tenability) iff every such `p` exclusively covers at least one
    Rittel–Webber property not covered by `pre ++ post`. -/
theorem irredundant_iff_unique_witness (Ps : List Perspective) (ht : Tenable Ps) :
    Irredundant Ps ↔
      ∀ (pre post : List Perspective) (p : Perspective),
        Ps = pre ++ p :: post →
        ∃ r : RittelWebber, p.covers r = true ∧ coveredBy (pre ++ post) r = false := by
  constructor
  · intro hirr pre post p hsplit
    have hnt : ¬ Tenable (pre ++ post) := hirr pre post p hsplit
    obtain ⟨r, hrf⟩ := exists_blindspot_of_not_tenable hnt
    have hcov : coveredBy (pre ++ p :: post) r = true := by
      rw [← hsplit]
      exact ht r (RittelWebber.all_complete r)
    have hsplit_any : coveredBy (pre ++ p :: post) r =
        (coveredBy pre r || (p.covers r || coveredBy post r)) := by
      dsimp only [coveredBy]
      rw [list_any_append]
      rfl
    have hrest_any : coveredBy (pre ++ post) r = (coveredBy pre r || coveredBy post r) :=
      list_any_append pre post (fun q => q.covers r)
    have hrf' := hrf
    rw [hsplit_any] at hcov
    rw [hrest_any] at hrf'
    cases hpre : coveredBy pre r <;> cases hpost : coveredBy post r <;> cases hp : p.covers r
    · rw [hpre, hpost, hp] at hcov; cases hcov
    · exact ⟨r, hp, hrf⟩
    · rw [hpre, hpost] at hrf'; cases hrf'
    · rw [hpre, hpost] at hrf'; cases hrf'
    · rw [hpre] at hrf'; cases hrf'
    · rw [hpre] at hrf'; cases hrf'
    · rw [hpre] at hrf'; cases hrf'
    · rw [hpre] at hrf'; cases hrf'
  · intro hw pre post p hsplit ht_rest
    obtain ⟨r, _, hrf⟩ := hw pre post p hsplit
    have htrue : coveredBy (pre ++ post) r = true := ht_rest r (RittelWebber.all_complete r)
    rw [hrf] at htrue
    cases htrue

private theorem irredundant_suffix_le_blindspots :
    ∀ (rem pre : List Perspective),
      Tenable (pre ++ rem) →
      (∀ (a b : List Perspective) (p : Perspective),
        rem = a ++ p :: b → ¬ Tenable ((pre ++ a) ++ b)) →
      rem.length ≤ (blindspots pre).length
  | [], _, _, _ => Nat.zero_le _
  | p :: rest, pre, ht, hload => by
    have hnt : ¬ Tenable (pre ++ rest) := by
      have h0 := hload [] rest p rfl
      rw [list_append_nil] at h0
      exact h0
    obtain ⟨r, hrf⟩ := exists_blindspot_of_not_tenable hnt
    have hcov : coveredBy (pre ++ p :: rest) r = true := ht r (RittelWebber.all_complete r)
    have hpre_false : coveredBy pre r = false := by
      have happ : coveredBy (pre ++ rest) r = (coveredBy pre r || coveredBy rest r) :=
        list_any_append pre rest (fun q => q.covers r)
      rw [happ] at hrf
      cases hpre : coveredBy pre r with
      | false => rfl
      | true => rw [hpre] at hrf; cases hrf
    have hp_true : p.covers r = true := by
      have happ : coveredBy (pre ++ p :: rest) r =
          (coveredBy pre r || (p.covers r || coveredBy rest r)) := by
        dsimp only [coveredBy]
        rw [list_any_append]
        rfl
      have hrest_false : coveredBy rest r = false := by
        have h2 : coveredBy (pre ++ rest) r = (coveredBy pre r || coveredBy rest r) :=
          list_any_append pre rest (fun q => q.covers r)
        rw [h2, hpre_false] at hrf
        exact hrf
      rw [happ, hpre_false, hrest_false] at hcov
      cases hp : p.covers r with
      | true => rfl
      | false => rw [hp] at hcov; cases hcov
    have hshrink : (blindspots (pre ++ [p])).length < (blindspots pre).length := by
      apply list_filter_strict_lt_of_witness
      · intro x _ hnot
        have hf : coveredBy (pre ++ [p]) x = false := (bool_not_eq_true_iff _).mp hnot
        have happ : coveredBy (pre ++ [p]) x = (coveredBy pre x || coveredBy [p] x) :=
          list_any_append pre [p] (fun q => q.covers x)
        rw [happ] at hf
        cases hpx : coveredBy pre x with
        | false => rfl
        | true => rw [hpx] at hf; cases hf
      · refine ⟨r, RittelWebber.all_complete r, ?_, (bool_not_eq_true_iff _).mpr hpre_false⟩
        have hcovp : coveredBy (pre ++ [p]) r = true := by
          have happ : coveredBy (pre ++ [p]) r = (coveredBy pre r || (p.covers r || false)) :=
            list_any_append pre [p] (fun q => q.covers r)
          rw [happ, hp_true]
          cases coveredBy pre r <;> rfl
        exact (bool_not_eq_false_iff _).mpr hcovp
    have ht' : Tenable ((pre ++ [p]) ++ rest) := by
      rw [list_append_assoc]
      exact ht
    have hload' : ∀ (a b : List Perspective) (q : Perspective),
        rest = a ++ q :: b → ¬ Tenable (((pre ++ [p]) ++ a) ++ b) := by
      intro a b q hrest
      have h0 := hload (p :: a) b q (congrArg (List.cons p) hrest)
      have hassoc : (pre ++ p :: a) ++ b = ((pre ++ [p]) ++ a) ++ b := by
        rw [list_append_assoc pre [p] a]
        rfl
      rw [← hassoc]
      exact h0
    have ih : rest.length ≤ (blindspots (pre ++ [p])).length :=
      irredundant_suffix_le_blindspots rest (pre ++ [p]) ht' hload'
    exact Nat.le_trans (Nat.succ_le_succ ih) hshrink

/-- Carathéodory upper bound on the decagon: every irredundant ten-able list
    contains at most 10 perspectives. -/
theorem irredundant_length_le_10 (Ps : List Perspective)
    (ht : Tenable Ps) (hirr : Irredundant Ps) : Ps.length ≤ 10 := by
  have h := irredundant_suffix_le_blindspots Ps [] ht
    (fun a b p hsplit => hirr a b p hsplit)
  exact h

/-- Exact cardinality sandwich for `MinimalBullseye`: between 2 and 10 lenses. -/
theorem minimalBullseye_bounds (Ps : List Perspective) (hm : MinimalBullseye Ps) :
    2 ≤ Ps.length ∧ Ps.length ≤ 10 :=
  ⟨bullseye_length_ge_2 Ps hm.1, irredundant_length_le_10 Ps hm.1.1 hm.2⟩

-------------------------------------------------------------------------------
-- Section 4: Constructive greedy pruning & sharp endpoint witnesses
-------------------------------------------------------------------------------

/-- Greedily drop redundant lenses while preserving tenability. -/
def pruneAux (kept : List Perspective) : List Perspective → List Perspective
  | [] => kept
  | p :: rest =>
    if tenableOf (kept ++ rest) then pruneAux kept rest
    else pruneAux (kept ++ [p]) rest

/-- Extract an irredundant ten-able sublist from `Ps`. -/
def prune (Ps : List Perspective) : List Perspective :=
  pruneAux [] Ps

private theorem pruneAux_subset :
    ∀ (rem kept : List Perspective) (q : Perspective),
      q ∈ pruneAux kept rem → q ∈ kept ++ rem
  | [], kept, q, hq => by
    rw [list_append_nil]
    exact hq
  | p :: rest, kept, q, hq => by
    dsimp only [pruneAux] at hq
    cases hcheck : tenableOf (kept ++ rest) with
    | true =>
      rw [hcheck] at hq
      have hmem := pruneAux_subset rest kept q hq
      cases list_mem_append_iff.mp hmem with
      | inl hl => exact list_mem_append_left (p :: rest) hl
      | inr hr => exact list_mem_append_right kept (List.Mem.tail p hr)
    | false =>
      rw [hcheck] at hq
      have hmem := pruneAux_subset rest (kept ++ [p]) q hq
      rw [list_append_assoc] at hmem
      exact hmem

private theorem pruneAux_length_le :
    ∀ (rem kept : List Perspective),
      (pruneAux kept rem).length ≤ kept.length + rem.length
  | [], kept => Nat.le_refl kept.length
  | p :: rest, kept => by
    dsimp only [pruneAux]
    cases hcheck : tenableOf (kept ++ rest) with
    | true =>
      dsimp only [List.length]
      exact Nat.le_trans (pruneAux_length_le rest kept) (Nat.le_succ _)
    | false =>
      have h1 := pruneAux_length_le rest (kept ++ [p])
      rw [list_length_append] at h1
      dsimp only [List.length] at h1 ⊢
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length] at h1
      exact h1

private theorem pruneAux_tenable_and_irredundant :
    ∀ (rem kept : List Perspective),
      Tenable (kept ++ rem) →
      (∀ (a b : List Perspective) (q : Perspective),
        kept = a ++ q :: b → ¬ Tenable ((a ++ b) ++ rem)) →
      Tenable (pruneAux kept rem) ∧ Irredundant (pruneAux kept rem)
  | [], kept, ht, hinv => by
    rw [list_append_nil] at ht
    refine ⟨ht, ?_⟩
    intro a b q hsplit
    have h0 := hinv a b q hsplit
    rw [list_append_nil] at h0
    exact h0
  | p :: rest, kept, ht, hinv => by
    dsimp only [pruneAux]
    cases hcheck : tenableOf (kept ++ rest) with
    | true =>
      have ht_rest : Tenable (kept ++ rest) := (tenableOf_eq_true_iff _).mp hcheck
      refine pruneAux_tenable_and_irredundant rest kept ht_rest ?_
      intro a b q hsplit ht_ab
      have hsub : ∀ x ∈ (a ++ b) ++ rest, x ∈ (a ++ b) ++ (p :: rest) := by
        intro x hx
        cases list_mem_append_iff.mp hx with
        | inl hl => exact list_mem_append_left (p :: rest) hl
        | inr hr => exact list_mem_append_right (a ++ b) (List.Mem.tail p hr)
      exact hinv a b q hsplit (tenable_of_subset hsub ht_ab)
    | false =>
      have hnt_rest : ¬ Tenable (kept ++ rest) := (tenableOf_eq_false_iff _).mp hcheck
      have ht' : Tenable ((kept ++ [p]) ++ rest) := by
        rw [list_append_assoc]
        exact ht
      refine pruneAux_tenable_and_irredundant rest (kept ++ [p]) ht' ?_
      intro a b q hsplit
      cases list_split_snoc kept a b p q hsplit with
      | inl hlast =>
        obtain ⟨rfl, rfl, rfl⟩ := hlast
        rw [list_append_nil]
        exact hnt_rest
      | inr hmid =>
        obtain ⟨b', rfl, hkept⟩ := hmid
        have h0 := hinv a b' q hkept
        have heq : (a ++ (b' ++ [p])) ++ rest = (a ++ b') ++ p :: rest := by
          rw [← list_append_assoc a b' [p], list_append_assoc (a ++ b') [p] rest]
          rfl
        rw [heq]
        exact h0

/-- Pruning preserves tenability. -/
theorem prune_tenable (Ps : List Perspective) (ht : Tenable Ps) :
    Tenable (prune Ps) :=
  (pruneAux_tenable_and_irredundant Ps [] ht (fun a _ _ h => by
    cases a with
    | nil => cases h
    | cons _ _ => cases h)).1

/-- Pruning always yields an irredundant list when the input is ten-able. -/
theorem prune_irredundant (Ps : List Perspective) (ht : Tenable Ps) :
    Irredundant (prune Ps) :=
  (pruneAux_tenable_and_irredundant Ps [] ht (fun a _ _ h => by
    cases a with
    | nil => cases h
    | cons _ _ => cases h)).2

/-- Every lens retained by `prune` belongs to the original list `Ps`. -/
theorem prune_subset (Ps : List Perspective) :
    ∀ q ∈ prune Ps, q ∈ Ps :=
  fun q hq => pruneAux_subset Ps [] q hq

/-- Pruning never increases list length. -/
theorem prune_length_le (Ps : List Perspective) :
    (prune Ps).length ≤ Ps.length := by
  have h := pruneAux_length_le Ps []
  dsimp only [List.length] at h
  rw [Nat.zero_add] at h
  exact h

/-- Pruning any ten-able list yields length at most 10. -/
theorem prune_length_le_10 (Ps : List Perspective) (ht : Tenable Ps) :
    (prune Ps).length ≤ 10 :=
  irredundant_length_le_10 (prune Ps) (prune_tenable Ps ht) (prune_irredundant Ps ht)

/-- Pruning any `Bullseye` produces a `MinimalBullseye`. -/
theorem prune_bullseye_is_minimal (Ps : List Perspective) (hb : Bullseye Ps) :
    MinimalBullseye (prune Ps) :=
  ⟨⟨prune_tenable Ps hb.1, fun q hq => hb.2 q (prune_subset Ps q hq)⟩,
   prune_irredundant Ps hb.1⟩

/-- Every `TenAbleWitness` contains a `MinimalBullseye` sublist of length in `[2, 10]`. -/
theorem witness_has_minimal (w : TenAbleWitness) :
    ∃ Qs : List Perspective,
      MinimalBullseye Qs ∧ (∀ q ∈ Qs, q ∈ w.lenses) ∧
      2 ≤ Qs.length ∧ Qs.length ≤ 10 := by
  have hm : MinimalBullseye (prune w.lenses) := prune_bullseye_is_minimal w.lenses w.evidence
  have hb := minimalBullseye_bounds (prune w.lenses) hm
  exact ⟨prune w.lenses, hm, prune_subset w.lenses, hb.1, hb.2⟩

-------------------------------------------------------------------------------
-- Sharpness witnesses for both bounds (2 and 10)
-------------------------------------------------------------------------------

/-- Lower bound `2` is sharp: `[alpha, beta]` is a `MinimalBullseye` of length 2. -/
theorem pair_minimalBullseye :
    MinimalBullseye [alpha, beta] ∧ [alpha, beta].length = 2 := by
  have hten : Tenable [alpha, beta] := (tenableOf_eq_true_iff [alpha, beta]).mp (by decide)
  have hna : ¬ Tenable [alpha] := (tenableOf_eq_false_iff [alpha]).mp (by decide)
  have hnb : ¬ Tenable [beta] := (tenableOf_eq_false_iff [beta]).mp (by decide)
  have hbull : Bullseye [alpha, beta] := by
    refine ⟨hten, ?_⟩
    intro q hq
    cases hq with
    | head => exact hna
    | tail _ hq' =>
      cases hq' with
      | head => exact hnb
      | tail _ hq'' => cases hq''
  refine ⟨⟨hbull, ?_⟩, rfl⟩
  intro pre post p hsplit
  cases pre with
  | nil =>
    injection hsplit with _ h2
    rw [← h2]
    exact hnb
  | cons a rest =>
    cases rest with
    | nil =>
      injection hsplit with h1 h2
      injection h2 with _ h3
      rw [← h1, ← h3]
      exact hna
    | cons _ tail =>
      injection hsplit with _ h2
      injection h2 with _ h3
      exact False.elim (list_append_cons_ne_nil tail post p h3.symm)

/-- A specialist perspective covering only the single Rittel–Webber property `r`. -/
def specialist (r : RittelWebber) : Perspective where
  name := "specialist"
  covers := fun x => decide (x = r)

/-- The 10-lens specialist decagon: one lens per Rittel–Webber property. -/
def singletonLenses : List Perspective :=
  RittelWebber.all.map specialist

private theorem specialist_coverCount (r : RittelWebber) :
    coverCount (specialist r) = 1 := by
  cases r <;> decide

private theorem singletonLenses_tenable : Tenable singletonLenses :=
  (tenableOf_eq_true_iff singletonLenses).mp (by decide)

private theorem singletonLenses_each_untenable :
    ∀ q ∈ singletonLenses, ¬ Tenable [q] := by
  intro q hq
  dsimp only [singletonLenses, RittelWebber.all, List.map] at hq
  repeat (cases hq with
    | head =>
      exact (singleton_untenable_iff_coverCount_le_9 _).mpr
        (by rw [specialist_coverCount]; exact Nat.succ_le_succ (Nat.zero_le 8))
    | tail _ hq => ?_)
  cases hq

/-- Upper bound `10` is sharp: `singletonLenses` is a `MinimalBullseye` of length 10. -/
theorem decagon_singleton_minimalBullseye :
    MinimalBullseye singletonLenses ∧ singletonLenses.length = 10 := by
  refine ⟨⟨⟨singletonLenses_tenable, singletonLenses_each_untenable⟩, ?_⟩, rfl⟩
  intro pre post p hsplit ht_rest
  have hcap : ∀ q ∈ pre ++ post, coverCount q ≤ 1 := by
    intro q hq
    have hmem : q ∈ singletonLenses := by
      rw [hsplit]
      cases list_mem_append_iff.mp hq with
      | inl hl => exact list_mem_append_left (p :: post) hl
      | inr hr => exact list_mem_append_right pre (List.Mem.tail p hr)
    dsimp only [singletonLenses, RittelWebber.all, List.map] at hmem
    repeat (cases hmem with
      | head => rw [specialist_coverCount]; exact Nat.le_refl 1
      | tail _ hmem => ?_)
    cases hmem
  have hge10 : 10 ≤ (pre ++ post).length := tenable_cap1_length_ge_10 (pre ++ post) ht_rest hcap
  have hlen10 : (pre ++ p :: post).length = 10 := by
    rw [← hsplit]
    rfl
  rw [list_length_append] at hlen10 hge10
  dsimp only [List.length] at hlen10
  have hlt : pre.length + post.length < 10 := by
    rw [← hlen10]
    exact Nat.lt_succ_self (pre.length + post.length)
  exact Nat.not_le_of_gt hlt hge10

end HummblFormalization.TenableTheory
