import Init

/-!
# Base120 DE5 semantics — Dimensional Reduction

## Binding

Registry definition for DE5: "Focus on most informative variables while discarding noise or redundancy"
at `hummbl-io/base120` commit `0893dbb616731d4f3435de9d658fe99a13c7e487`.

* `Base120_Canonical_Model_Registry.yaml` blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
* `base120/operators/de/de5.py` blob `ee0e8ee9962c5d48be067e90bda91972dd64b25a`
* Parent: `base120-de5-defined`. The original structural result remains separate.

Steps 1 and 3–5 become a finite list of coordinate positions, a selection mask
and a check that a specified outcome can still be computed. For step 2 the
test is exact sensitivity across all contexts. A single outcome-changing
pair forces retention of a coordinate when only that coordinate differs.
The general theorem proves the converse by changing one position at a time.
The two-bit examples address interaction and inadequate checks (pitfalls 1
and 3). One witness shows a failure of exact preservation when the
sensitivity condition is removed.

## What this is not

The domain is the full product of n copies of a single type, including n = 0.
Reduction fills omitted positions from a fixed vector. It preserves the shape
of the input and conveys no omitted values. The target is deterministic and
specified in advance. The result concerns exact equality on all inputs.
There is no distribution, statistical ranking, approximate prediction,
treatment of correlations on a restricted dataset (pitfall 2), choice of
target (pitfall 4) or practical rule for ending a search. Empirical questions
remain open.
-/

namespace HummblFormalization.Base120.Semantics.DE5

abbrev Point (n : Nat) (A : Type) := Fin n → A
abbrev Mask (n : Nat) := Fin n → Bool

variable {n : Nat} {A B : Type}

def project (keep : Mask n) (fill x : Point n A) : Point n A :=
  fun i => if keep i then x i else fill i

def Recovers (f : Point n A → B) (keep : Mask n) (fill : Point n A) : Prop :=
  ∃ decode : Point n A → B, ∀ x, decode (project keep fill x) = f x

/-- Test an omitted position in every context, allowing its value alone to vary. -/
def Stable (f : Point n A → B) (keep : Mask n) : Prop :=
  ∀ i, keep i = false → ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y

/-- General success. Change the omitted coordinates one at a time. -/
theorem project_preserves (f : Point n A → B) (keep : Mask n) (fill : Point n A)
    (h : Stable f keep) (x : Point n A) : f (project keep fill x) = f x := by
  let stage : Nat → Point n A := fun k j => if j.val < k then project keep fill x j else x j
  have step : ∀ k, k ≤ n → f (stage k) = f x := by
    intro k
    induction k with
    | zero => intro _; simp [stage]
    | succ k ih =>
      intro bound
      let i : Fin n := ⟨k, bound⟩
      have other : ∀ j, j ≠ i → stage (k+1) j = stage k j := by
        intro j hj
        have ne : j.val ≠ k := fun e => hj (Fin.ext e)
        have eq : j.val < k + 1 ↔ j.val < k := by omega
        simp only [stage, eq]
      refine Eq.trans ?_ (ih (by omega))
      cases hi : keep i with
      | false => exact h i hi _ _ other
      | true =>
        apply congrArg f
        funext j
        by_cases hji : j = i
        · subst j
          simp [stage, project, hi, show i.val = k from rfl]
        · exact other j hji
  have last : stage n = project keep fill x := by
    funext j
    simp [stage, j.isLt]
  rw [← last]
  exact step n (Nat.le_refl n)

/-- General characterization. An arbitrary decoder cannot bypass sensitivity. -/
theorem recovers_iff_stable (f : Point n A → B) (keep : Mask n) (fill : Point n A) :
    Recovers f keep fill ↔ Stable f keep := by
  constructor
  · rintro ⟨decode, correct⟩ i hi x y same
    have eq : project keep fill x = project keep fill y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [project, hi]
      · simp only [project, same j hj]
    rw [← correct x, ← correct y, eq]
  · exact fun h => ⟨f, project_preserves f keep fill h⟩

/-- General consequence. Two sufficient masks may be intersected on a full product. -/
theorem intersection_recovers (f : Point n A → B) (left right : Mask n)
    (a b c : Point n A) (hl : Recovers f left a) (hr : Recovers f right b) :
    Recovers f (fun i => left i && right i) c := by
  apply (recovers_iff_stable _ _ _).mpr
  intro i hi
  cases h : left i with
  | false => exact (recovers_iff_stable _ _ _).mp hl i h
  | true => exact (recovers_iff_stable _ _ _).mp hr i (by simpa [h] using hi)

/-- General limit. Any collision across two outcomes defeats every decoder. -/
theorem collision_blocks_recovery (f : Point n A → B) (keep : Mask n) (fill x y : Point n A)
    (same : project keep fill x = project keep fill y) (diff : f x ≠ f y) :
    ¬ Recovers f keep fill := by
  rintro ⟨decode, correct⟩
  exact diff ((correct x).symm.trans ((congrArg decode same).trans (correct y)))

def bits (a b : Bool) : Point 2 Bool := fun i => if i.val = 0 then a else b
def parity (x : Point 2 Bool) : Bool := x 0 != x 1
def joint (x : Point 2 Bool) : Bool := x 0 && x 1

/-- Concrete two-bit example. Neither coordinate separately determines parity. -/
theorem parity_both_outcomes (b : Bool) :
    parity (bits b b) = false ∧ parity (bits b (!b)) = true ∧
    parity (bits (!b) b) = true := by
  cases b <;> decide

/-- Concrete two-bit criterion for preserving parity, for every fill. -/
theorem parity_needs_both (keep : Mask 2) (fill : Point 2 Bool) :
    Recovers parity keep fill ↔ keep 0 = true ∧ keep 1 = true := by
  rw [recovers_iff_stable]
  constructor
  · intro h
    constructor
    · cases e : keep 0 with
      | true => rfl
      | false =>
        have bad := h 0 e (bits false false) (bits true false) (by
          intro j hj
          have eq : j = 1 := by omega
          subst j
          rfl)
        exact absurd bad (by decide)
    · cases e : keep 1 with
      | true => rfl
      | false =>
        have bad := h 1 e (bits false false) (bits false true) (by
          intro j hj
          have eq : j = 0 := by omega
          subst j
          rfl)
        exact absurd bad (by decide)
  · rintro ⟨h0,h1⟩ i hi
    have eq : i = 0 ∨ i = 1 := by omega
    rcases eq with h | h <;> subst i <;> simp_all

/-- Concrete limit. Without stability, even applying the original target can fail. -/
theorem dropping_sensitive_fails :
    ¬ Stable parity (bits true false) ∧
    parity (project (bits true false) (bits false false) (bits false true)) ≠
      parity (bits false true) := by
  constructor
  · intro stable
    exact absurd (project_preserves parity (bits true false) (bits false false)
      stable (bits false true)) (by decide)
  · decide

/-- Concrete limits for removing either recovery premise in the intersection rule. -/
theorem intersection_needs_both :
    ∃ (l r : Mask 2) (fill : Point 2 Bool),
      Recovers parity l fill ∧ ¬ Recovers parity r fill ∧
      ¬ Recovers parity (fun i => l i && r i) fill ∧
      ¬ Recovers parity (fun i => r i && l i) fill := by
  refine ⟨bits true true, bits true false, bits false false, ?_⟩
  simp only [parity_needs_both]
  decide

/-- Concrete limit. Checks at the all-false input miss an interaction. -/
theorem baseline_misses_joint (fill : Point 2 Bool) :
    joint (bits false false) = joint (bits true false) ∧
    joint (bits false false) = joint (bits false true) ∧
    ¬ Recovers joint (fun _ => false) fill := by
  refine ⟨rfl, rfl, collision_blocks_recovery _ _ _ (bits false false) (bits true true) ?_ ?_⟩
  · funext i
    rfl
  · decide

end HummblFormalization.Base120.Semantics.DE5
