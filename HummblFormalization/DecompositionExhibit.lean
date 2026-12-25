import Init

/-!
# Decomposition exhibit — partition-and-conquer, orthogonal factorization, and coupling obstructions

Deepening exhibit for the Base120 **DE** (Decomposition) family. Formalizes
decidable list partitioning (`splitBy`) with exact length, membership,
disjointness, concatenation homomorphism, and divide-and-conquer sum
conservation laws; orthogonal coordinate factorization (`Factorizable`) on
product spaces with coordinate-local commutation and constraint isolation; and
constructive coupling refutations separating factorizable systems from
entangled maps.

## Main results

1. **Partition-and-conquer on lists (`DE20`)**: `splitBy p xs` preserves total
   length (`splitBy_length_add`), separates elements cleanly (`splitBy_fst_sound`,
   `splitBy_snd_sound`, `splitBy_mem_fst_iff`, `splitBy_mem_snd_iff`,
   `splitBy_disjoint`, `splitBy_complete`), distributes over list append
   (`splitBy_append`), matches exact predicate counts
   (`splitBy_fst_length_eq_count`), and conserves sums across halves
   (`listSum_splitBy_add`).
2. **Orthogonal factorization & commutation (`DE2`, `DE3`, `DE17`)**:
   `Factorizable` contains identity and coordinate pairs, is closed under
   composition (`factorizable_comp`), decomposes into sequential independent
   coordinate updates (`factorizable_eq_seq_local`), satisfies coordinate
   commutation (`mapFst_mapSnd_comm`), and guarantees cross-coordinate
   independence (`factorizable_fst_indep`, `factorizable_snd_indep`).
3. **Constraint isolation (`DE12`)**: predicates depending only on coordinate 1
   are invariant under arbitrary `mapSnd` updates
   (`constraint_isolated_under_mapSnd`), symmetrically for coordinate 2
   (`constraint_isolated_under_mapFst`), and local verification on coordinate 1
   lifts to any factorizable global map (`factorizable_preserves_isolated_fst`).
4. **Coupling obstructions (refutations)**:
   * `coupledSwap` and `xorCoupled` on `Bool × Bool` are proved non-factorizable
     (`coupledSwap_not_factorizable`, `xorCoupled_not_factorizable`).
   * `coupledSwap` breaks first-coordinate constraint isolation
     (`coupledSwap_breaks_isolation`).

## What this is NOT

* Not the full Base120 DE1–DE20 cognitive heuristic catalog or a `World → World`
  algebra.
* Not general algebraic matrix factorization, graph treewidth decomposition, or
  empirical work-breakdown structure estimation.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.DecompositionExhibit

-------------------------------------------------------------------------------
-- 1. Decidable list partitioning & divide-and-conquer conservation (DE20)
-------------------------------------------------------------------------------

/-- Partition a list into elements satisfying `p` and elements failing `p`,
    preserving relative order within each half. -/
def splitBy {α : Type} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    let res := splitBy p xs
    match p x with
    | true => (x :: res.1, res.2)
    | false => (res.1, x :: res.2)

/-- Structural sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Structural count of elements satisfying Boolean predicate `p`. -/
def listCount {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + listCount p xs

/-- Inductive universal predicate over list elements. -/
def AllHold {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ AllHold P xs

theorem splitBy_length_add {α : Type} (p : α → Bool) (xs : List α) :
    (splitBy p xs).1.length + (splitBy p xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold splitBy
    cases hpx : p x with
    | true =>
      change ((splitBy p xs).1.length + 1) + (splitBy p xs).2.length = xs.length + 1
      rw [Nat.add_right_comm, ih]
    | false =>
      change (splitBy p xs).1.length + ((splitBy p xs).2.length + 1) = xs.length + 1
      rw [← Nat.add_assoc, ih]

theorem splitBy_fst_sound {α : Type} (p : α → Bool) (xs : List α) :
    AllHold (fun x => p x = true) (splitBy p xs).1 := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold splitBy
    cases hpx : p x with
    | true => exact ⟨hpx, ih⟩
    | false => exact ih

theorem splitBy_snd_sound {α : Type} (p : α → Bool) (xs : List α) :
    AllHold (fun x => p x = false) (splitBy p xs).2 := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold splitBy
    cases hpx : p x with
    | true => exact ih
    | false => exact ⟨hpx, ih⟩

theorem splitBy_mem_fst_iff {α : Type} (p : α → Bool) (xs : List α) (y : α) :
    y ∈ (splitBy p xs).1 ↔ y ∈ xs ∧ p y = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨h, _⟩; cases h
  | cons x xs ih =>
    unfold splitBy
    cases hpx : p x with
    | true =>
      constructor
      · intro hmem
        cases hmem with
        | head => exact ⟨List.Mem.head xs, hpx⟩
        | tail _ htail =>
          have ⟨hm, hp⟩ := ih.mp htail
          exact ⟨List.Mem.tail x hm, hp⟩
      · intro ⟨hmem, hpy⟩
        cases hmem with
        | head => exact List.Mem.head _
        | tail _ htail => exact List.Mem.tail x (ih.mpr ⟨htail, hpy⟩)
    | false =>
      constructor
      · intro hmem
        have ⟨hm, hp⟩ := ih.mp hmem
        exact ⟨List.Mem.tail x hm, hp⟩
      · intro ⟨hmem, hpy⟩
        cases hmem with
        | head =>
          rw [hpx] at hpy
          exact Bool.noConfusion hpy
        | tail _ htail => exact ih.mpr ⟨htail, hpy⟩

theorem splitBy_mem_snd_iff {α : Type} (p : α → Bool) (xs : List α) (y : α) :
    y ∈ (splitBy p xs).2 ↔ y ∈ xs ∧ p y = false := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨h, _⟩; cases h
  | cons x xs ih =>
    unfold splitBy
    cases hpx : p x with
    | true =>
      constructor
      · intro hmem
        have ⟨hm, hp⟩ := ih.mp hmem
        exact ⟨List.Mem.tail x hm, hp⟩
      · intro ⟨hmem, hpy⟩
        cases hmem with
        | head =>
          rw [hpx] at hpy
          exact Bool.noConfusion hpy
        | tail _ htail => exact ih.mpr ⟨htail, hpy⟩
    | false =>
      constructor
      · intro hmem
        cases hmem with
        | head => exact ⟨List.Mem.head xs, hpx⟩
        | tail _ htail =>
          have ⟨hm, hp⟩ := ih.mp htail
          exact ⟨List.Mem.tail x hm, hp⟩
      · intro ⟨hmem, hpy⟩
        cases hmem with
        | head => exact List.Mem.head _
        | tail _ htail => exact List.Mem.tail x (ih.mpr ⟨htail, hpy⟩)

theorem splitBy_disjoint {α : Type} (p : α → Bool) (xs : List α) (y : α) :
    ¬ (y ∈ (splitBy p xs).1 ∧ y ∈ (splitBy p xs).2) := by
  intro ⟨h1, h2⟩
  have ht : p y = true := ((splitBy_mem_fst_iff p xs y).mp h1).2
  have hf : p y = false := ((splitBy_mem_snd_iff p xs y).mp h2).2
  rw [ht] at hf
  exact Bool.noConfusion hf

theorem splitBy_complete {α : Type} (p : α → Bool) (xs : List α) (y : α)
    (hy : y ∈ xs) :
    y ∈ (splitBy p xs).1 ∨ y ∈ (splitBy p xs).2 := by
  cases hpy : p y with
  | true => exact Or.inl ((splitBy_mem_fst_iff p xs y).mpr ⟨hy, hpy⟩)
  | false => exact Or.inr ((splitBy_mem_snd_iff p xs y).mpr ⟨hy, hpy⟩)

theorem splitBy_append {α : Type} (p : α → Bool) (xs ys : List α) :
    splitBy p (xs ++ ys) =
    ((splitBy p xs).1 ++ (splitBy p ys).1, (splitBy p xs).2 ++ (splitBy p ys).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (let res := splitBy p (xs ++ ys);
      match p x with | true => (x :: res.1, res.2) | false => (res.1, x :: res.2)) =
      ((let res := splitBy p xs;
        match p x with | true => (x :: res.1, res.2) | false => (res.1, x :: res.2)).1 ++ (splitBy p ys).1,
       (let res := splitBy p xs;
        match p x with | true => (x :: res.1, res.2) | false => (res.1, x :: res.2)).2 ++ (splitBy p ys).2)
    rw [ih]
    cases p x <;> rfl

theorem splitBy_fst_length_eq_count {α : Type} (p : α → Bool) (xs : List α) :
    (splitBy p xs).1.length = listCount p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold splitBy listCount
    cases p x with
    | true =>
      change (splitBy p xs).1.length + 1 = 1 + listCount p xs
      rw [ih, Nat.add_comm]
    | false =>
      change (splitBy p xs).1.length = 0 + listCount p xs
      rw [Nat.zero_add, ih]

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => exact Eq.symm (Nat.zero_add (listSum ys))
  | cons x xs ih =>
    change x + listSum (xs ++ ys) = (x + listSum xs) + listSum ys
    rw [ih, Nat.add_assoc]

/-- Divide-and-conquer sum conservation: summing both halves of `splitBy p xs`
    recovers `listSum xs` exactly. -/
theorem listSum_splitBy_add (p : Nat → Bool) (xs : List Nat) :
    listSum (splitBy p xs).1 + listSum (splitBy p xs).2 = listSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change listSum (let res := splitBy p xs;
        match p x with | true => (x :: res.1, res.2) | false => (res.1, x :: res.2)).1 +
      listSum (let res := splitBy p xs;
        match p x with | true => (x :: res.1, res.2) | false => (res.1, x :: res.2)).2 =
      x + listSum xs
    cases p x with
    | true =>
      change (x + listSum (splitBy p xs).1) + listSum (splitBy p xs).2 = x + listSum xs
      rw [Nat.add_assoc, ih]
    | false =>
      change listSum (splitBy p xs).1 + (x + listSum (splitBy p xs).2) = x + listSum xs
      rw [Nat.add_left_comm, ih]

-------------------------------------------------------------------------------
-- 2. Orthogonal product factorization & coordinate commutation (DE2, DE3, DE17)
-------------------------------------------------------------------------------

/-- A product map `F` is factorizable when each output coordinate depends solely
    on its matching input coordinate. -/
def Factorizable {A B C D : Type} (F : A × B → C × D) : Prop :=
  ∃ (f₁ : A → C) (f₂ : B → D), ∀ a b, F (a, b) = (f₁ a, f₂ b)

/-- Coordinate-local update acting only on the first component. -/
def mapFst {A B C : Type} (f : A → C) (p : A × B) : C × B :=
  (f p.1, p.2)

/-- Coordinate-local update acting only on the second component. -/
def mapSnd {A B D : Type} (g : B → D) (p : A × B) : A × D :=
  (p.1, g p.2)

theorem factorizable_id {A B : Type} :
    Factorizable (id : A × B → A × B) :=
  ⟨id, id, fun _ _ => rfl⟩

theorem factorizable_pair {A B C D : Type} (f₁ : A → C) (f₂ : B → D) :
    Factorizable (fun p : A × B => (f₁ p.1, f₂ p.2)) :=
  ⟨f₁, f₂, fun _ _ => rfl⟩

theorem factorizable_comp {A₁ B₁ A₂ B₂ A₃ B₃ : Type}
    {F : A₁ × B₁ → A₂ × B₂} {G : A₂ × B₂ → A₃ × B₃}
    (hF : Factorizable F) (hG : Factorizable G) :
    Factorizable (fun p => G (F p)) := by
  rcases hF with ⟨f₁, f₂, hf⟩
  rcases hG with ⟨g₁, g₂, hg⟩
  refine ⟨fun a => g₁ (f₁ a), fun b => g₂ (f₂ b), ?_⟩
  intro a b
  change G (F (a, b)) = (g₁ (f₁ a), g₂ (f₂ b))
  rw [hf a b, hg (f₁ a) (f₂ b)]

/-- Orthogonal coordinate-local updates commute for every product state. -/
theorem mapFst_mapSnd_comm {A B C D : Type} (f : A → C) (g : B → D) (p : A × B) :
    mapFst f (mapSnd g p) = mapSnd g (mapFst f p) :=
  rfl

/-- Every factorizable map decomposes into sequential independent coordinate updates. -/
theorem factorizable_eq_seq_local {A B C D : Type} {F : A × B → C × D}
    (hF : Factorizable F) :
    ∃ (f₁ : A → C) (f₂ : B → D), ∀ p, F p = mapSnd f₂ (mapFst f₁ p) := by
  rcases hF with ⟨f₁, f₂, hf⟩
  refine ⟨f₁, f₂, ?_⟩
  intro ⟨a, b⟩
  exact hf a b

theorem factorizable_fst_indep {A B C D : Type} {F : A × B → C × D}
    (hF : Factorizable F) (a : A) (b₁ b₂ : B) :
    (F (a, b₁)).1 = (F (a, b₂)).1 := by
  rcases hF with ⟨f₁, f₂, hf⟩
  rw [hf a b₁, hf a b₂]

theorem factorizable_snd_indep {A B C D : Type} {F : A × B → C × D}
    (hF : Factorizable F) (a₁ a₂ : A) (b : B) :
    (F (a₁, b)).2 = (F (a₂, b)).2 := by
  rcases hF with ⟨f₁, f₂, hf⟩
  rw [hf a₁ b, hf a₂ b]

-------------------------------------------------------------------------------
-- 3. Constraint isolation (DE12)
-------------------------------------------------------------------------------

/-- Predicate depending solely on the first coordinate of a product state. -/
def DependsOnlyFst {A B : Type} (P : A × B → Prop) : Prop :=
  ∀ a b₁ b₂, P (a, b₁) → P (a, b₂)

/-- Predicate depending solely on the second coordinate of a product state. -/
def DependsOnlySnd {A B : Type} (P : A × B → Prop) : Prop :=
  ∀ a₁ a₂ b, P (a₁, b) → P (a₂, b)

theorem constraint_isolated_under_mapSnd {A B : Type} {P : A × B → Prop}
    (hiso : DependsOnlyFst P) (g : B → B) (p : A × B) (hp : P p) :
    P (mapSnd g p) := by
  cases p with
  | mk a b => exact hiso a b (g b) hp

theorem constraint_isolated_under_mapFst {A B : Type} {P : A × B → Prop}
    (hiso : DependsOnlySnd P) (f : A → A) (p : A × B) (hp : P p) :
    P (mapFst f p) := by
  cases p with
  | mk a b => exact hiso a (f a) b hp

/-- Local verification lifts across orthogonal decomposition: if `F` is
    factorizable and `P` depends only on coordinate 1, checking the coordinate-1
    update suffices to guarantee `P (F p)`. -/
theorem factorizable_preserves_isolated_fst {A B : Type}
    {F : A × B → A × B} {P : A × B → Prop}
    (hF : Factorizable F) (hiso : DependsOnlyFst P)
    (hlocal : ∀ a b, P (a, b) → P ((F (a, b)).1, b))
    (p : A × B) (hp : P p) :
    P (F p) := by
  cases p with
  | mk a b =>
    have h1 : P ((F (a, b)).1, b) := hlocal a b hp
    rcases hF with ⟨f₁, f₂, hf⟩
    rw [hf a b] at h1 ⊢
    exact hiso (f₁ a) b (f₂ b) h1

-------------------------------------------------------------------------------
-- 4. Concrete coupling obstructions (refutations)
-------------------------------------------------------------------------------

/-- Coupled coordinate swap on `Bool × Bool`. -/
def coupledSwap (p : Bool × Bool) : Bool × Bool :=
  (p.2, p.1)

/-- Half-coupled XOR map on `Bool × Bool`: preserves coordinate 1 but couples
    coordinate 2 to coordinate 1. -/
def xorCoupled (p : Bool × Bool) : Bool × Bool :=
  (p.1, xor p.1 p.2)

theorem coupledSwap_not_factorizable : ¬ Factorizable coupledSwap := by
  intro hF
  have h := factorizable_fst_indep hF false false true
  exact Bool.noConfusion h

theorem xorCoupled_not_factorizable : ¬ Factorizable xorCoupled := by
  intro hF
  have h := factorizable_snd_indep hF false true false
  exact Bool.noConfusion h

/-- Coupling breaks constraint isolation: there exists a first-coordinate
    predicate satisfied by `p` that `coupledSwap` violates. -/
theorem coupledSwap_breaks_isolation :
    ∃ (P : Bool × Bool → Prop) (p : Bool × Bool),
      DependsOnlyFst P ∧ P p ∧ ¬ P (coupledSwap p) := by
  refine ⟨fun q => q.1 = true, (true, false), ?_, rfl, ?_⟩
  · intro _ _ _ h; exact h
  · intro h; exact Bool.noConfusion h

end HummblFormalization.DecompositionExhibit
