import Init

/-!
# Recursion exhibit — fuel-indexed iteration, fixed-point convergence, and oscillation

Deepening exhibit for the Base120 **RE** (Recursion) family. Formalizes
deterministic discrete iteration (`iter f n x`) without `partial`, `sorry`, or
external dependencies, separating convergent processes (ranking-measure
contraction and bounded inflationary ascent) from non-convergent oscillators.
Iteration algebra and convergence uniqueness hold over arbitrary types `α`;
constructive measure convergence and executable search (`findFix`) assume
`[DecidableEq α]` to decide fixed points without classical axioms.

## Main results

1. **Iteration algebra**: `iter_succ_inner`, `iter_add`, `iter_comm`, and
   invariant preservation (`iter_preserves_invariant`).
2. **Fixed-point persistence and uniqueness**: once `f y = y`, all subsequent
   iterates equal `y` (`fixed_persists`, `converges_persists`); any two
   convergent runs from the same seed `x` at arbitrary step counts `m, n`
   agree on their limit (`converges_unique`).
3. **Constructive measure-guided convergence**: if a ranking measure
   `μ : α → Nat` strictly decreases on every non-fixed step, iteration reaches
   a fixed point in `≤ μ x` steps (`measure_converges`) and stabilizes at step
   `μ x` (`measure_stabilizes_at_bound`).
4. **Executable minimal-step search (`findFix`)**: total fuel-bounded fixed-point
   search proved sound with exact step minimality (`findFix_sound`), complete
   (`findFix_complete`), exact on failure (`findFix_none_iff`), and monotone in
   fuel (`findFix_mono`).
5. **Bounded inflationary ascent** requires `n ≤ f n ≤ B` for every `n ≤ B`.
   From any `x ≤ B`, iteration reaches a fixed point in at most `B - x` steps
   (`bounded_monotone_converges`, `bounded_monotone_stabilizes`).
6. **Concrete contraction vs oscillation separation**:
   * `halve` (floor division by 2, characterized by `halve_spec`) satisfies
     strict measure decrease and converges to its unique fixed point `0` in
     `≤ n` steps (`halve_converges_to_zero`).
   * `toggle (b := !b)` has period 2 (`toggle_period_two`), never reaches a
     fixed point (`toggle_never_converges`), fails `findFix` for every fuel
     budget (`toggle_findFix_none`), and admits no strictly decreasing ranking
     measure (`toggle_no_decreasing_measure`).

## What this is NOT

* Not the full Base120 RE1–RE20 cognitive heuristic catalog or a `World → World`
  algebra.
* Not general recursive program semantics, stochastic convergence, or
  transfinite fixed-point theory (Knaster–Tarski on infinite lattices).
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.RecursionExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helpers
-------------------------------------------------------------------------------

private theorem nat_le_total (m n : Nat) : m ≤ n ∨ n ≤ m := by
  induction m generalizing n with
  | zero => exact Or.inl (Nat.zero_le n)
  | succ m' ih =>
    cases n with
    | zero => exact Or.inr (Nat.zero_le (m' + 1))
    | succ n' =>
      cases ih n' with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

private theorem nat_sub_add_of_le {k m : Nat} (h : k ≤ m) : (m - k) + k = m := by
  induction k generalizing m with
  | zero => exact Nat.sub_zero m
  | succ k' ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero k' h)
    | succ m' =>
      have h' : k' ≤ m' := Nat.le_of_succ_le_succ h
      have hsub : (m' + 1) - (k' + 1) = m' - k' := Nat.succ_sub_succ_eq_sub m' k'
      rw [hsub]
      exact congrArg Nat.succ (ih h')

private theorem nat_le_of_lt_succ {a b : Nat} (h : a < b + 1) : a ≤ b :=
  Nat.le_of_succ_le_succ h

private theorem nat_lt_or_eq_of_le {a b : Nat} (h : a ≤ b) : a < b ∨ a = b := by
  induction h with
  | refl => exact Or.inr rfl
  | @step m hle _ => exact Or.inl (Nat.succ_le_succ hle)

private theorem nat_succ_sub {a b : Nat} (h : b ≤ a) : (a + 1) - b = (a - b) + 1 := by
  induction b generalizing a with
  | zero => rfl
  | succ b' ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero b' h)
    | succ a' =>
      have h' : b' ≤ a' := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub (a' + 1) b', Nat.succ_sub_succ_eq_sub a' b']
      exact ih h'

private theorem nat_sub_lt_sub_left {B a b : Nat} (hab : a < b) (hb : b ≤ B) :
    B - b < B - a := by
  induction hb with
  | refl =>
    have h1 : b - b = 0 := Nat.sub_self b
    rw [h1]
    have h3 : (b - a) + a = b := nat_sub_add_of_le (Nat.le_of_lt hab)
    cases hba : b - a with
    | zero =>
      rw [hba, Nat.zero_add] at h3
      rw [h3] at hab
      exact False.elim (Nat.lt_irrefl b hab)
    | succ d => exact Nat.succ_le_succ (Nat.zero_le d)
  | @step m hbm ih =>
    have hle_am : a ≤ m := Nat.le_of_lt (Nat.lt_of_lt_of_le hab hbm)
    have h1 : (m + 1) - b = (m - b) + 1 := nat_succ_sub hbm
    have h2 : (m + 1) - a = (m - a) + 1 := nat_succ_sub hle_am
    rw [h1, h2]
    exact Nat.succ_le_succ ih

-------------------------------------------------------------------------------
-- Section 1: Fuel-indexed iteration algebra
-------------------------------------------------------------------------------

/-- Apply `f` exactly `n` times to `x`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

/-- Applying `f` before `n` iterations equals applying `f` after `n` iterations. -/
theorem iter_succ_inner {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

/-- Iteration composition law: `iter f (m + n) x = iter f m (iter f n x)`. -/
theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change f (iter f (m + k) x) = iter f m (f (iter f k x))
    rw [ih, ← iter_succ_inner]
    rfl

/-- Iterates of a single operator commute across step counts. -/
theorem iter_comm {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f m (iter f n x) = iter f n (iter f m x) := by
  rw [← iter_add, ← iter_add, Nat.add_comm]

/-- Any predicate preserved by one step of `f` is preserved by all finite iterates. -/
theorem iter_preserves_invariant {α : Type} {P : α → Prop} (f : α → α)
    (hinv : ∀ y, P y → P (f y)) (n : Nat) {x : α} (hx : P x) :
    P (iter f n x) := by
  induction n with
  | zero => exact hx
  | succ k ih => exact hinv _ ih

-------------------------------------------------------------------------------
-- Section 2: Fixed-point persistence and convergence uniqueness
-------------------------------------------------------------------------------

/-- `x` is a fixed point of `f`. -/
def IsFixedPoint {α : Type} (f : α → α) (x : α) : Prop := f x = x

/-- `f` converges from seed `x` to fixed point `y` within `k` steps. -/
def ConvergesAt {α : Type} (f : α → α) (x : α) (k : Nat) (y : α) : Prop :=
  iter f k x = y ∧ IsFixedPoint f y

/-- Once `x` is a fixed point, every finite iterate remains at `x`. -/
theorem fixed_persists {α : Type} (f : α → α) {x : α}
    (hfix : IsFixedPoint f x) (n : Nat) : iter f n x = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change f (iter f k x) = x
    rw [ih]
    exact hfix

/-- Once iteration converges at step `k` to `y`, every later step `m ≥ k` stays at `y`. -/
theorem converges_persists {α : Type} {f : α → α} {x y : α} {k : Nat}
    (hc : ConvergesAt f x k y) (m : Nat) (hge : k ≤ m) :
    iter f m x = y := by
  rw [← nat_sub_add_of_le hge, iter_add, hc.1]
  exact fixed_persists f hc.2 (m - k)

/-- Uniqueness of eventual fixed points: if `f` converges from `x` to `y₁` at
    step `m` and to `y₂` at step `n`, then `y₁ = y₂`. -/
theorem converges_unique {α : Type} {f : α → α} {x y₁ y₂ : α} {m n : Nat}
    (h₁ : ConvergesAt f x m y₁) (h₂ : ConvergesAt f x n y₂) : y₁ = y₂ := by
  cases nat_le_total m n with
  | inl hle =>
    have hEq : iter f n x = y₁ := converges_persists h₁ n hle
    exact hEq.symm.trans h₂.1
  | inr hle =>
    have hEq : iter f m x = y₂ := converges_persists h₂ m hle
    exact h₁.1.symm.trans hEq

-------------------------------------------------------------------------------
-- Section 3: Constructive measure-guided convergence
-------------------------------------------------------------------------------

/-- A ranking measure `μ : α → Nat` strictly decreases on every non-fixed step of `f`. -/
def StrictlyDecreasingOnNonFixed {α : Type} (f : α → α) (μ : α → Nat) : Prop :=
  ∀ x : α, f x ≠ x → μ (f x) < μ x

/-- Bounded induction core: if `μ x ≤ b` under a strictly decreasing measure,
    iteration reaches a fixed point within `≤ b` steps. -/
theorem measure_converges_bound {α : Type} [DecidableEq α]
    (f : α → α) (μ : α → Nat)
    (hdec : StrictlyDecreasingOnNonFixed f μ) :
    ∀ (b : Nat) (x : α), μ x ≤ b →
      ∃ k : Nat, k ≤ b ∧ IsFixedPoint f (iter f k x) := by
  intro b
  induction b with
  | zero =>
    intro x hle
    cases decEq (f x) x with
    | isTrue hfix => exact ⟨0, Nat.le_refl 0, hfix⟩
    | isFalse hne =>
      have hlt : μ (f x) < 0 := Nat.lt_of_lt_of_le (hdec x hne) hle
      exact False.elim (Nat.not_lt_zero _ hlt)
  | succ b' ih =>
    intro x hle
    cases decEq (f x) x with
    | isTrue hfix => exact ⟨0, Nat.zero_le (b' + 1), hfix⟩
    | isFalse hne =>
      have hlt : μ (f x) < b' + 1 := Nat.lt_of_lt_of_le (hdec x hne) hle
      obtain ⟨k', hk', hfix'⟩ := ih (f x) (nat_le_of_lt_succ hlt)
      refine ⟨k' + 1, Nat.succ_le_succ hk', ?_⟩
      rw [iter_succ_inner]
      exact hfix'

/-- Constructive termination under a ranking measure: `f` reaches a fixed point
    from `x` in at most `μ x` steps. -/
theorem measure_converges {α : Type} [DecidableEq α]
    (f : α → α) (μ : α → Nat)
    (hdec : StrictlyDecreasingOnNonFixed f μ) (x : α) :
    ∃ k : Nat, k ≤ μ x ∧ IsFixedPoint f (iter f k x) :=
  measure_converges_bound f μ hdec (μ x) x (Nat.le_refl (μ x))

/-- Running for exactly `μ x` steps already yields a fixed point of `f`. -/
theorem measure_stabilizes_at_bound {α : Type} [DecidableEq α]
    (f : α → α) (μ : α → Nat)
    (hdec : StrictlyDecreasingOnNonFixed f μ) (x : α) :
    IsFixedPoint f (iter f (μ x) x) := by
  obtain ⟨k, hle, hfix⟩ := measure_converges f μ hdec x
  have hEq : iter f (μ x) x = iter f k x := converges_persists ⟨rfl, hfix⟩ (μ x) hle
  rw [hEq]
  exact hfix

-------------------------------------------------------------------------------
-- Section 4: Computable minimal-step fixed-point finder (findFix)
-------------------------------------------------------------------------------

/-- Fuel-indexed search helper tracking elapsed step count `step`. -/
def findFixAux {α : Type} [DecidableEq α] (f : α → α) :
    Nat → Nat → α → Option (Nat × α)
  | 0, step, cur =>
    if f cur = cur then some (step, cur) else none
  | fuel + 1, step, cur =>
    if f cur = cur then some (step, cur)
    else findFixAux f fuel (step + 1) (f cur)

/-- Search up to `fuel` transitions from `x` for the earliest fixed point.
    Returns `some (k, y)` with `k ≤ fuel`, or `none` if no fixed point occurs
    within `fuel` steps. -/
def findFix {α : Type} [DecidableEq α] (f : α → α) (fuel : Nat) (x : α) :
    Option (Nat × α) :=
  findFixAux f fuel 0 x

private theorem findFixAux_sound {α : Type} [DecidableEq α]
    (f : α → α) (x : α) :
    ∀ (fuel step : Nat) {k : Nat} {y : α},
      (∀ j : Nat, j < step → ¬ IsFixedPoint f (iter f j x)) →
      findFixAux f fuel step (iter f step x) = some (k, y) →
      k ≤ step + fuel ∧ ConvergesAt f x k y ∧
      ∀ j : Nat, j < k → ¬ IsFixedPoint f (iter f j x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step k y hprev hres
    dsimp only [findFixAux] at hres
    cases decEq (f (iter f step x)) (iter f step x) with
    | isTrue hfix =>
      rw [if_pos_aux hfix] at hres
      cases hres
      exact ⟨Nat.le_refl step, ⟨rfl, hfix⟩, hprev⟩
    | isFalse hne =>
      rw [if_neg_aux hne] at hres
      cases hres
  | succ fuel' ih =>
    intro step k y hprev hres
    dsimp only [findFixAux] at hres
    cases decEq (f (iter f step x)) (iter f step x) with
    | isTrue hfix =>
      rw [if_pos_aux hfix] at hres
      cases hres
      exact ⟨Nat.le_add_right step (fuel' + 1), ⟨rfl, hfix⟩, hprev⟩
    | isFalse hne =>
      rw [if_neg_aux hne] at hres
      have hprev' : ∀ j : Nat, j < step + 1 → ¬ IsFixedPoint f (iter f j x) := by
        intro j hj
        cases nat_lt_or_eq_of_le (nat_le_of_lt_succ hj) with
        | inl hlt => exact hprev j hlt
        | inr heq =>
          rw [heq]
          exact hne
      have hrec := ih (step + 1) hprev' hres
      have hbound : step + 1 + fuel' = step + (fuel' + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 fuel']
      rw [hbound] at hrec
      exact hrec
where
  if_pos_aux {β : Type} {c : Prop} [d : Decidable c] (hc : c) (t e : β) :
      (if c then t else e) = t := by
    cases d with
    | isTrue _ => rfl
    | isFalse hnc => exact False.elim (hnc hc)
  if_neg_aux {β : Type} {c : Prop} [d : Decidable c] (hnc : ¬ c) (t e : β) :
      (if c then t else e) = e := by
    cases d with
    | isTrue hc => exact False.elim (hnc hc)
    | isFalse _ => rfl

/-- Soundness and exact step minimality of `findFix`: if `findFix f fuel x = some (k, y)`,
    then `k ≤ fuel`, `iter f k x = y`, `f y = y`, and no earlier step `j < k` is fixed. -/
theorem findFix_sound {α : Type} [DecidableEq α]
    (f : α → α) (fuel : Nat) (x : α) {k : Nat} {y : α}
    (h : findFix f fuel x = some (k, y)) :
    k ≤ fuel ∧ ConvergesAt f x k y ∧
    ∀ j : Nat, j < k → ¬ IsFixedPoint f (iter f j x) := by
  have hres := findFixAux_sound f x fuel 0 (fun j hj => False.elim (Nat.not_lt_zero j hj)) h
  rw [Nat.zero_add] at hres
  exact hres

private theorem findFixAux_complete {α : Type} [DecidableEq α]
    (f : α → α) :
    ∀ (fuel step : Nat) (cur : α) {m : Nat},
      m ≤ fuel → IsFixedPoint f (iter f m cur) →
      ∃ d : Nat, d ≤ m ∧ findFixAux f fuel step cur = some (step + d, iter f m cur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step cur m hle hfix
    cases m with
    | zero =>
      dsimp only [findFixAux]
      have hcur : f cur = cur := hfix
      have heq : (if f cur = cur then some (step, cur) else none) = some (step, cur) :=
        ite_true_of hcur
      exact ⟨0, Nat.le_refl 0, heq⟩
    | succ m' => exact False.elim (Nat.not_succ_le_zero m' hle)
  | succ fuel' ih =>
    intro step cur m hle hfix
    dsimp only [findFixAux]
    cases decEq (f cur) cur with
    | isTrue hcur =>
      have heq :
          (if f cur = cur then some (step, cur) else findFixAux f fuel' (step + 1) (f cur)) =
          some (step, cur) := ite_true_of hcur
      have hpers : iter f m cur = cur := fixed_persists f hcur m
      rw [hpers]
      exact ⟨0, Nat.zero_le m, heq⟩
    | isFalse hne =>
      cases m with
      | zero => exact False.elim (hne hfix)
      | succ m' =>
        have heq :
            (if f cur = cur then some (step, cur) else findFixAux f fuel' (step + 1) (f cur)) =
            findFixAux f fuel' (step + 1) (f cur) := ite_false_of hne
        have hfix' : IsFixedPoint f (iter f m' (f cur)) := by
          rw [← iter_succ_inner]
          exact hfix
        obtain ⟨d', hd', hres⟩ := ih (step + 1) (f cur) (Nat.le_of_succ_le_succ hle) hfix'
        refine ⟨d' + 1, Nat.succ_le_succ hd', ?_⟩
        rw [heq, hres, iter_succ_inner]
        have hstep : step + 1 + d' = step + (d' + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 d']
        rw [hstep]
where
  ite_true_of {β : Type} {c : Prop} [d : Decidable c] (hc : c) {t e : β} :
      (if c then t else e) = t := by
    cases d with
    | isTrue _ => rfl
    | isFalse hnc => exact False.elim (hnc hc)
  ite_false_of {β : Type} {c : Prop} [d : Decidable c] (hnc : ¬ c) {t e : β} :
      (if c then t else e) = e := by
    cases d with
    | isTrue hc => exact False.elim (hnc hc)
    | isFalse _ => rfl

/-- Completeness of `findFix`: if a fixed point occurs at step `m ≤ fuel`, then
    `findFix f fuel x` succeeds at some minimal step `k ≤ m` with the same value
    `iter f m x`. -/
theorem findFix_complete {α : Type} [DecidableEq α]
    (f : α → α) (fuel : Nat) (x : α) {m : Nat}
    (hle : m ≤ fuel) (hfix : IsFixedPoint f (iter f m x)) :
    ∃ k : Nat, k ≤ m ∧ findFix f fuel x = some (k, iter f m x) := by
  obtain ⟨d, hd, hres⟩ := findFixAux_complete f fuel 0 x hle hfix
  rw [Nat.zero_add] at hres
  exact ⟨d, hd, hres⟩

/-- Exact characterization of `findFix` returning `none`: no step `k ≤ fuel` is
    a fixed point of `f`. -/
theorem findFix_none_iff {α : Type} [DecidableEq α]
    (f : α → α) (fuel : Nat) (x : α) :
    findFix f fuel x = none ↔ ∀ k : Nat, k ≤ fuel → ¬ IsFixedPoint f (iter f k x) := by
  constructor
  · intro hnone k hle hfix
    obtain ⟨j, _, hsome⟩ := findFix_complete f fuel x hle hfix
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases hres : findFix f fuel x with
    | none => rfl
    | some p =>
      obtain ⟨k, y⟩ := p
      obtain ⟨hle, ⟨heq, hfix⟩, _⟩ := findFix_sound f fuel x hres
      rw [← heq] at hfix
      exact False.elim (hno k hle hfix)

/-- Fuel monotonicity: increasing fuel never changes an already-found result of
    `findFix`. -/
theorem findFix_mono {α : Type} [DecidableEq α]
    (f : α → α) {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂) (x : α)
    {r : Nat × α} (h : findFix f fuel₁ x = some r) :
    findFix f fuel₂ x = some r := by
  obtain ⟨k₁, y₁⟩ := r
  obtain ⟨hk₁, ⟨heq₁, hfix₁⟩, hmin₁⟩ := findFix_sound f fuel₁ x h
  have hfix_iter : IsFixedPoint f (iter f k₁ x) := by
    rw [heq₁]
    exact hfix₁
  obtain ⟨k₂, hk₂_le, hsome₂⟩ :=
    findFix_complete f fuel₂ x (Nat.le_trans hk₁ hle) hfix_iter
  rw [heq₁] at hsome₂
  obtain ⟨_, ⟨heq₂, hfix₂⟩, _⟩ := findFix_sound f fuel₂ x hsome₂
  cases nat_lt_or_eq_of_le hk₂_le with
  | inl hlt =>
    rw [← heq₂] at hfix₂
    exact False.elim (hmin₁ k₂ hlt hfix₂)
  | inr heqk =>
    rw [heqk] at hsome₂
    exact hsome₂

/-- End-to-end constructive guarantee: under any strictly decreasing ranking
    measure `μ`, `findFix f (μ x) x` finds the exact minimal fixed point within
    budget `μ x`. -/
theorem measure_findFix_succeeds {α : Type} [DecidableEq α]
    (f : α → α) (μ : α → Nat)
    (hdec : StrictlyDecreasingOnNonFixed f μ) (x : α) :
    ∃ k y, k ≤ μ x ∧ findFix f (μ x) x = some (k, y) ∧
      ConvergesAt f x k y ∧ ∀ j : Nat, j < k → ¬ IsFixedPoint f (iter f j x) := by
  obtain ⟨m, hm, hfix⟩ := measure_converges f μ hdec x
  obtain ⟨k, _, hsome⟩ := findFix_complete f (μ x) x hm hfix
  obtain ⟨hk, hconv, hmin⟩ := findFix_sound f (μ x) x hsome
  exact ⟨k, iter f m x, hk, hsome, hconv, hmin⟩

-------------------------------------------------------------------------------
-- Section 5: Bounded inflationary ascent on natural numbers
-------------------------------------------------------------------------------

/-- Each input `n ≤ B` satisfies `n ≤ f n ≤ B`. No order preservation is required. -/
def BoundedMonotone (B : Nat) (f : Nat → Nat) : Prop :=
  ∀ n : Nat, n ≤ B → n ≤ f n ∧ f n ≤ B

private theorem bounded_monotone_bound (B : Nat) (f : Nat → Nat)
    (hm : BoundedMonotone B f) :
    ∀ (d x : Nat), x ≤ B → B - x ≤ d →
      ∃ k : Nat, k ≤ d ∧ IsFixedPoint f (iter f k x) := by
  intro d
  induction d with
  | zero =>
    intro x hx hsub
    cases decEq (f x) x with
    | isTrue hfix => exact ⟨0, Nat.le_refl 0, hfix⟩
    | isFalse hne =>
      obtain ⟨hge, hleB⟩ := hm x hx
      cases nat_lt_or_eq_of_le hge with
      | inr heq => exact False.elim (hne heq.symm)
      | inl hlt =>
        have hdec : B - f x < B - x := nat_sub_lt_sub_left hlt hleB
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hdec hsub))
  | succ d' ih =>
    intro x hx hsub
    cases decEq (f x) x with
    | isTrue hfix => exact ⟨0, Nat.zero_le (d' + 1), hfix⟩
    | isFalse hne =>
      obtain ⟨hge, hleB⟩ := hm x hx
      cases nat_lt_or_eq_of_le hge with
      | inr heq => exact False.elim (hne heq.symm)
      | inl hlt =>
        have hdec : B - f x < B - x := nat_sub_lt_sub_left hlt hleB
        have hsub' : B - f x ≤ d' := nat_le_of_lt_succ (Nat.lt_of_lt_of_le hdec hsub)
        obtain ⟨k', hk', hfix'⟩ := ih (f x) hleB hsub'
        refine ⟨k' + 1, Nat.succ_le_succ hk', ?_⟩
        rw [iter_succ_inner]
        exact hfix'

/-- If `n ≤ f n ≤ B` for every `n ≤ B`, iteration from any `x ≤ B` reaches
    a fixed point in at most `B - x` steps. -/
theorem bounded_monotone_converges (B : Nat) (f : Nat → Nat)
    (hm : BoundedMonotone B f) (x : Nat) (hx : x ≤ B) :
    ∃ k : Nat, k ≤ B - x ∧ IsFixedPoint f (iter f k x) :=
  bounded_monotone_bound B f hm (B - x) x hx (Nat.le_refl (B - x))

/-- Under bounded inflationary ascent from `x ≤ B`, step `B - x` is a fixed point. -/
theorem bounded_monotone_stabilizes (B : Nat) (f : Nat → Nat)
    (hm : BoundedMonotone B f) (x : Nat) (hx : x ≤ B) :
    IsFixedPoint f (iter f (B - x) x) := by
  obtain ⟨k, hle, hfix⟩ := bounded_monotone_converges B f hm x hx
  have hEq : iter f (B - x) x = iter f k x := converges_persists ⟨rfl, hfix⟩ (B - x) hle
  rw [hEq]
  exact hfix

-------------------------------------------------------------------------------
-- Section 6: Concrete witnesses — contraction vs period-2 oscillation
-------------------------------------------------------------------------------

/-- Structural halving contraction on `Nat` (floor division by 2). -/
def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halve n + 1

/-- Exact floor-division-by-2 specification of `halve`. -/
theorem halve_spec (n : Nat) : 2 * halve n ≤ n ∧ n ≤ 2 * halve n + 1 := by
  match n with
  | 0 => exact ⟨Nat.le_refl 0, Nat.zero_le 1⟩
  | 1 => exact ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  | k + 2 =>
    obtain ⟨hl, hu⟩ := halve_spec k
    have hmul : 2 * (halve k + 1) = 2 * halve k + 2 := Nat.mul_add 2 (halve k) 1
    dsimp only [halve]
    rw [hmul]
    exact ⟨Nat.add_le_add_right hl 2, by
      have hcomm : 2 * halve k + 2 + 1 = (2 * halve k + 1) + 2 := by
        rw [Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc]
      rw [hcomm]
      exact Nat.add_le_add_right hu 2⟩

private theorem halve_lt_self : ∀ m : Nat, halve (m + 1) < m + 1
  | 0 => Nat.succ_le_succ (Nat.zero_le 0)
  | 1 => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0))
  | k + 2 =>
    have ih : halve (k + 1) < k + 1 := halve_lt_self k
    Nat.lt_trans (Nat.succ_lt_succ ih) (Nat.lt_succ_self (k + 2))

theorem halve_fixed_iff (n : Nat) : IsFixedPoint halve n ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ m =>
      have h' : halve (m + 1) = m + 1 := h
      have hlt : halve (m + 1) < m + 1 := halve_lt_self m
      rw [h'] at hlt
      exact False.elim (Nat.lt_irrefl (m + 1) hlt)
  · intro h
    rw [h]
    rfl

theorem halve_decreasing : StrictlyDecreasingOnNonFixed halve (fun n => n) := by
  intro n hne
  cases n with
  | zero => exact False.elim (hne rfl)
  | succ m => exact halve_lt_self m

/-- Halving converges to its unique fixed point `0` within `n` steps. -/
theorem halve_converges_to_zero (n : Nat) : iter halve n n = 0 :=
  (halve_fixed_iff (iter halve n n)).mp
    (measure_stabilizes_at_bound halve (fun m => m) halve_decreasing n)

/-- Two-state non-terminating oscillator on `Bool`. -/
def toggle (b : Bool) : Bool := !b

theorem toggle_no_fixed_point (b : Bool) : ¬ IsFixedPoint toggle b := by
  cases b <;> intro h <;> cases h

theorem toggle_involutive (b : Bool) : toggle (toggle b) = b := by
  cases b <;> rfl

/-- Exact period-2 oscillation of `toggle`. -/
theorem toggle_period_two (n : Nat) (b : Bool) :
    iter toggle (n + 2) b = iter toggle n b :=
  toggle_involutive (iter toggle n b)

/-- `toggle` never reaches a fixed point at any finite iteration count. -/
theorem toggle_never_converges (k : Nat) (b : Bool) :
    ¬ IsFixedPoint toggle (iter toggle k b) :=
  toggle_no_fixed_point (iter toggle k b)

/-- `findFix` returns `none` on `toggle` for every fuel budget `fuel`. -/
theorem toggle_findFix_none (fuel : Nat) (b : Bool) :
    findFix toggle fuel b = none :=
  (findFix_none_iff toggle fuel b).mpr (fun k _ => toggle_never_converges k b)

/-- No strictly decreasing ranking measure exists for `toggle`. -/
theorem toggle_no_decreasing_measure :
    ¬ ∃ μ : Bool → Nat, StrictlyDecreasingOnNonFixed toggle μ := by
  rintro ⟨μ, hdec⟩
  obtain ⟨k, _, hfix⟩ := measure_converges toggle μ hdec false
  exact toggle_never_converges k false hfix

end HummblFormalization.RecursionExhibit
