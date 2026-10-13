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
5. Repair (restrict domain): `fromLeaves` recovers the tree on right spines;
   `flatten` is injective there. Dual: `fromLeavesLeft` on left spines.
6. Repair (preserve metadata): `unpack (pack t) = some t` (not a right spine)

Open frontier (proposition records, not `sorry`):

- Other packings / Shape choices are new candidates, not in-place edits
  of `no_exact_reconstruction`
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

/-- Corollary of the right-spine repair: `flatten` is injective there. -/
theorem flatten_injective_on_rightSpine
    {s t : Tree} (hs : isRightSpine s) (ht : isRightSpine t)
    (hflat : flatten s = flatten t) : s = t := by
  have hs' : fromLeaves (flatten s) = some s :=
    fromLeaves_flatten_of_rightSpine s hs
  have ht' : fromLeaves (flatten t) = some t :=
    fromLeaves_flatten_of_rightSpine t ht
  have hsome : some s = some t := by
    calc
      some s = fromLeaves (flatten s) := hs'.symm
      _ = fromLeaves (flatten t) := by rw [hflat]
      _ = some t := ht'
  injection hsome

/-! ## C. Repair: restrict domain to left spines (#46)

    Dual of `fromLeaves`. Parent of this candidate is
    `no_exact_reconstruction`; this is not an in-place weaken. -/

/-- Left spine: every right child is a leaf. -/
def isLeftSpine : Tree → Prop
  | .leaf _ => True
  | .node l r => isLeftSpine l ∧ ∃ n, r = .leaf n

/-- Reconstruct a **left spine** from a leaf list. Empty list is failure.
    Defined as a left fold: `[n₁,…,nₖ]` ↦ `node (…node (node (leaf n₁) (leaf n₂))…) (leaf nₖ)`. -/
def fromLeavesLeft : List Nat → Option Tree
  | [] => none
  | n :: ns => some (ns.foldl (fun t m => .node t (.leaf m)) (.leaf n))

theorem isLeftSpine_leftAssoc : isLeftSpine leftAssoc :=
  ⟨⟨trivial, ⟨1, rfl⟩⟩, ⟨2, rfl⟩⟩

theorem not_isLeftSpine_rightAssoc : ¬ isLeftSpine rightAssoc := by
  intro h
  rcases h.right with ⟨n, hn⟩
  cases hn

theorem fromLeavesLeft_snoc {xs : List Nat} {t : Tree} {n : Nat}
    (h : fromLeavesLeft xs = some t) :
    fromLeavesLeft (xs ++ [n]) = some (.node t (.leaf n)) := by
  cases xs with
  | nil => simp [fromLeavesLeft] at h
  | cons x ys =>
    simp only [fromLeavesLeft, List.cons_append, Option.some.injEq] at h ⊢
    rw [List.foldl_append]
    simp [List.foldl, h]

theorem fromLeavesLeft_flatten_of_leftSpine :
    ∀ t : Tree, isLeftSpine t → fromLeavesLeft (flatten t) = some t := by
  intro t
  induction t with
  | leaf n =>
    intro _
    simp [flatten, fromLeavesLeft]
  | node l r ihl _ihr =>
    intro h
    rcases h.right with ⟨n, hn⟩
    cases hn
    have hl : fromLeavesLeft (flatten l) = some l := ihl h.left
    have hne : flatten l ≠ [] := flatten_ne_nil l
    have hsnoc : flatten (.node l (.leaf n)) = flatten l ++ [n] := by
      simp [flatten]
    rw [hsnoc]
    simpa using fromLeavesLeft_snoc (t := l) (n := n) hl

theorem flatten_injective_on_leftSpine
    {s t : Tree} (hs : isLeftSpine s) (ht : isLeftSpine t)
    (hflat : flatten s = flatten t) : s = t := by
  have hs' : fromLeavesLeft (flatten s) = some s :=
    fromLeavesLeft_flatten_of_leftSpine s hs
  have ht' : fromLeavesLeft (flatten t) = some t :=
    fromLeavesLeft_flatten_of_leftSpine t ht
  have hsome : some s = some t := by
    calc
      some s = fromLeavesLeft (flatten s) := hs'.symm
      _ = fromLeavesLeft (flatten t) := by rw [hflat]
      _ = some t := ht'
  injection hsome

/-- Distinct from the right-spine repair: `leftAssoc` is not a right spine. -/
theorem fromLeavesLeft_flatten_leftAssoc :
    fromLeavesLeft (flatten leftAssoc) = some leftAssoc ∧
      ¬ isRightSpine leftAssoc :=
  ⟨fromLeavesLeft_flatten_of_leftSpine leftAssoc isLeftSpine_leftAssoc,
    not_isRightSpine_leftAssoc⟩

/-! ## C. Repair: preserve shape metadata (new candidate; refutation unchanged) -/

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving BEq, DecidableEq, Repr

def shapeOf : Tree → Shape
  | .leaf _ => .leaf
  | .node l r => .node (shapeOf l) (shapeOf r)

def shapeLeaves : Shape → Nat
  | .leaf => 1
  | .node l r => shapeLeaves l + shapeLeaves r

def pack (t : Tree) : Shape × List Nat :=
  (shapeOf t, flatten t)

/-- Recurse on `Shape`, not on the pair (pairs have no `brecOn`). -/
def unpackShape : Shape → List Nat → Option Tree
  | .leaf, xs =>
    match xs with
    | [n] => some (.leaf n)
    | _ => none
  | .node sl sr, xs =>
    let n := shapeLeaves sl
    if n ≤ xs.length then
      match unpackShape sl (xs.take n), unpackShape sr (xs.drop n) with
      | some l, some r => some (.node l r)
      | _, _ => none
    else
      none

def unpack (p : Shape × List Nat) : Option Tree :=
  unpackShape p.1 p.2

theorem flatten_length : ∀ t : Tree, (flatten t).length = shapeLeaves (shapeOf t) := by
  intro t
  induction t with
  | leaf n => simp [flatten, shapeLeaves, shapeOf]
  | node l r ihl ihr =>
    simp [flatten, shapeLeaves, shapeOf, ihl, ihr, List.length_append]

theorem unpackShape_shapeOf :
    ∀ t : Tree, unpackShape (shapeOf t) (flatten t) = some t := by
  intro t
  induction t with
  | leaf n =>
    rfl
  | node l r ihl ihr =>
    have hle : shapeLeaves (shapeOf l) ≤ (flatten l ++ flatten r).length := by
      rw [List.length_append, (flatten_length l).symm]
      exact Nat.le_add_right _ _
    have htake :
        (flatten l ++ flatten r).take (shapeLeaves (shapeOf l)) = flatten l := by
      rw [(flatten_length l).symm]
      exact List.take_left
    have hdrop :
        (flatten l ++ flatten r).drop (shapeLeaves (shapeOf l)) = flatten r := by
      rw [(flatten_length l).symm]
      exact List.drop_left
    have hle' :
        shapeLeaves (shapeOf l) ≤ (flatten l).length + (flatten r).length := by
      simpa [List.length_append] using hle
    simp [shapeOf, flatten, unpackShape, hle', htake, hdrop, ihl, ihr]

theorem unpack_pack : ∀ t : Tree, unpack (pack t) = some t := by
  intro t
  simpa [unpack, pack] using unpackShape_shapeOf t

/-- Distinct from the right-spine repair: `leftAssoc` is not a right spine. -/
theorem unpack_pack_leftAssoc :
    unpack (pack leftAssoc) = some leftAssoc ∧ ¬ isRightSpine leftAssoc :=
  ⟨unpack_pack leftAssoc, not_isRightSpine_leftAssoc⟩

/-! ## Frontier (unproved records — not `sorry`) -/

/-- Pack shape metadata with the leaf list so identical-tree recovery
    is possible. Not proved in v0.1. Changing this statement is a new
    candidate, not an in-place edit of `no_exact_reconstruction`. -/
def Frontier.preserveShape : Prop :=
  ∃ (Shape : Type)
    (pack : Tree → Shape × List Nat)
    (unpack : Shape × List Nat → Option Tree),
    ∀ t : Tree, unpack (pack t) = some t

theorem preserveShape_inhabited : Frontier.preserveShape :=
  ⟨Shape, pack, unpack, unpack_pack⟩

end HummblFormalization.SeedLab
