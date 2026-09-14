/-
# Seed Lab v0.1 — Composition / Decomposition on labeled binary trees

Primary mission: make HUMMBL checkable in Lean 4. This module is one
experiment under that mission. It is **not** a formalization of every
HUMMBL meaning of Composition or Decomposition, and it does not
introduce a shared `World` carrier.

Admitted core (Init only, no Mathlib, no `sorry`, no `axiom`, no
`partial` / `unsafe`):

1. Lossless recovery: `decompose ∘ compose = some`
2. Flattening collision on distinct shapes
3. Refutation: no `r : List Nat → Tree` recovers every tree from `flatten`
4. Repair (weaken equivalence): `fromLeaves` recovers the leaf sequence
5. Repair (restrict domain): `fromLeaves` recovers the tree on right spines

Open frontier (proposition records, not `sorry`):

- Shape-metadata packing that recovers the identical tree
-/

namespace HummblFormalization.SeedLab

/-- Labeled binary tree. Every tree has at least one leaf. -/
inductive Tree where
  | leaf : Nat → Tree
  | node : Tree → Tree → Tree
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Composition of two trees: construct a node. Not `World → World`. -/
def compose (parts : Tree × Tree) : Tree :=
  .node parts.1 parts.2

/-- Decomposition: ordered children, or `none` for a leaf. -/
def decompose : Tree → Option (Tree × Tree)
  | .leaf _ => none
  | .node l r => some (l, r)

/-- Total flattening to the left-to-right leaf sequence. -/
def flatten : Tree → List Nat
  | .leaf n => [n]
  | .node l r => flatten l ++ flatten r

/-- Reconstruct a **right spine** from a leaf list.
    Empty list is failure; we do not invent a leaf for it. -/
def fromLeaves : List Nat → Option Tree
  | [] => none
  | n :: [] => some (.leaf n)
  | n :: ns => (fromLeaves ns).map (Tree.node (.leaf n))

@[simp] theorem fromLeaves_nil : fromLeaves [] = none := rfl

@[simp] theorem fromLeaves_singleton (n : Nat) :
    fromLeaves [n] = some (.leaf n) := rfl

@[simp] theorem fromLeaves_cons_cons (n m : Nat) (ms : List Nat) :
    fromLeaves (n :: m :: ms) =
      (fromLeaves (m :: ms)).map (Tree.node (.leaf n)) := rfl

/-- Same leaf sequence. Named observational equivalence; not tree equality. -/
def leafEq (s t : Tree) : Prop :=
  flatten s = flatten t

/-- Right spine: every left child is a leaf. -/
def isRightSpine : Tree → Prop
  | .leaf _ => True
  | .node l r => (∃ n, l = .leaf n) ∧ isRightSpine r

/-! ## Witnesses (nontrivial inhabitance) -/

/-- `((0, 1), 2)` -/
def leftAssoc : Tree :=
  .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

/-- `(0, (1, 2))` -/
def rightAssoc : Tree :=
  .node (.leaf 0) (.node (.leaf 1) (.leaf 2))

def nontrivialParts : Tree × Tree :=
  (.node (.leaf 0) (.leaf 1), .node (.leaf 2) (.leaf 3))

/-! ## A. Lossless compose / decompose -/

/-- `decompose (compose parts) = some parts`. -/
theorem decompose_compose (parts : Tree × Tree) :
    decompose (compose parts) = some parts := by
  cases parts
  rfl

theorem decompose_compose_leaves :
    decompose (compose (.leaf 0, .leaf 1)) = some (.leaf 0, .leaf 1) :=
  decompose_compose _

theorem decompose_compose_nontrivial :
    decompose (compose nontrivialParts) = some nontrivialParts :=
  decompose_compose _

theorem decompose_leaf (n : Nat) : decompose (.leaf n) = none :=
  rfl

/-! ## B. Flattening collision and exact-reconstruction obstruction -/

theorem flatten_leftAssoc : flatten leftAssoc = [0, 1, 2] := by
  simp [flatten, leftAssoc]

theorem flatten_rightAssoc : flatten rightAssoc = [0, 1, 2] := by
  simp [flatten, rightAssoc]

theorem leftAssoc_ne_rightAssoc : leftAssoc ≠ rightAssoc := by
  decide

/-- Distinct shapes, same leaf list. First-class collision, not a failed proof. -/
theorem flatten_collision :
    flatten leftAssoc = flatten rightAssoc ∧ leftAssoc ≠ rightAssoc :=
  ⟨by simp [flatten, leftAssoc, rightAssoc], leftAssoc_ne_rightAssoc⟩

theorem flatten_ne_nil : ∀ t : Tree, flatten t ≠ [] := by
  intro t
  induction t with
  | leaf n => simp [flatten]
  | node l r ihl _ihr =>
    simp only [flatten]
    intro h
    cases hfl : flatten l with
    | nil =>
      exact ihl hfl
    | cons hd tl =>
      simp [hfl] at h

/-- There is no reconstruction `r : List Nat → Tree` with `r (flatten t) = t`
    for every tree `t`. This is a refutation of exact reconstruction.
    Do not weaken this statement in place. -/
theorem no_exact_reconstruction :
    ¬ ∃ r : List Nat → Tree, ∀ t : Tree, r (flatten t) = t := by
  rintro ⟨r, hr⟩
  have hflat : flatten leftAssoc = flatten rightAssoc :=
    flatten_collision.left
  have heq : leftAssoc = rightAssoc := by
    calc
      leftAssoc = r (flatten leftAssoc) := (hr leftAssoc).symm
      _ = r (flatten rightAssoc) := by rw [hflat]
      _ = rightAssoc := hr rightAssoc
  exact leftAssoc_ne_rightAssoc heq

/-! ## C. Repair: weaken required equivalence (leaf sequence) -/

theorem fromLeaves_isSome :
    ∀ xs : List Nat, xs ≠ [] → (fromLeaves xs).isSome := by
  intro xs hxs
  match xs with
  | [] => exact (hxs rfl).elim
  | n :: ns =>
    induction ns generalizing n with
    | nil => simp
    | cons m ms ih =>
      have htail : (fromLeaves (m :: ms)).isSome :=
        ih m (by intro h; cases h)
      simpa using htail

theorem flatten_of_fromLeaves {xs : List Nat} {t : Tree}
    (h : fromLeaves xs = some t) : flatten t = xs := by
  induction xs generalizing t with
  | nil =>
    simp at h
  | cons n ns ih =>
    cases ns with
    | nil =>
      have ht : t = .leaf n := by
        simp at h
        exact h.symm
      simp [ht, flatten]
    | cons m ms =>
      cases hfl : fromLeaves (m :: ms) with
      | none =>
        simp [hfl] at h
      | some t' =>
        have ht : t = .node (.leaf n) t' := by
          simp [hfl] at h
          exact h.symm
        have htail : flatten t' = m :: ms := ih hfl
        simp [ht, flatten, htail]

/-- Weakened reconstruction: recover the leaf sequence, not the tree.
    Distinct from `no_exact_reconstruction`, which remains a refutation. -/
theorem reconstruction_up_to_leafEq (t : Tree) :
    ∃ t' : Tree, fromLeaves (flatten t) = some t' ∧ leafEq t t' := by
  have hs : (fromLeaves (flatten t)).isSome :=
    fromLeaves_isSome (flatten t) (flatten_ne_nil t)
  match h : fromLeaves (flatten t) with
  | none =>
    simp [h] at hs
  | some t' =>
    refine ⟨t', rfl, ?_⟩
    simp [leafEq]
    exact (flatten_of_fromLeaves h).symm

/-! ## C. Repair: restrict domain to right spines -/

theorem isRightSpine_rightAssoc : isRightSpine rightAssoc :=
  ⟨⟨0, rfl⟩, ⟨⟨1, rfl⟩, trivial⟩⟩

theorem not_isRightSpine_leftAssoc : ¬ isRightSpine leftAssoc := by
  intro h
  rcases h.left with ⟨n, hn⟩
  cases hn

theorem fromLeaves_flatten_of_rightSpine :
    ∀ t : Tree, isRightSpine t → fromLeaves (flatten t) = some t := by
  intro t
  induction t with
  | leaf n =>
    intro _
    simp [flatten]
  | node l r _ihl ihr =>
    intro h
    cases l with
    | leaf n =>
      have hr : isRightSpine r := h.right
      have hfr : fromLeaves (flatten r) = some r := ihr hr
      have hne : flatten r ≠ [] := flatten_ne_nil r
      cases hxs : flatten r with
      | nil => exact (hne hxs).elim
      | cons m ms =>
        have hfr' : fromLeaves (m :: ms) = some r := by
          simpa [hxs] using hfr
        simp [flatten, hxs, hfr']
    | node ll lr =>
      rcases h.left with ⟨n, hn⟩
      cases hn

/-! ## Frontier (unproved records — not `sorry`) -/

/-- Pack shape metadata with the leaf list so identical-tree recovery
    is possible. Not proved in v0.1. Changing this statement is a new
    candidate, not an in-place edit of `no_exact_reconstruction`. -/
def Frontier.preserveShape : Prop :=
  ∃ (Shape : Type)
    (pack : Tree → Shape × List Nat)
    (unpack : Shape × List Nat → Option Tree),
    ∀ t : Tree, unpack (pack t) = some t

end HummblFormalization.SeedLab
