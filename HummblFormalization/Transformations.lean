/-
# Experimental Transformation letters — not HUMMBL algebra

Init-only adapter. Constructors named C, D, P, I, R, S are **letters**,
not a proof that Perspective, Inversion, Recursion, or Systems are
formalized. There is no shared `World → World`.

Checked fact: `C` on a pair is `compose`; `D` on a node recovers the
pair (`C` after `D` on a node tree).

Open: P, I, R, S have no interpretation here (`Frontier.uninterpreted`).

Applicability: a letter is not an experiment until the value sort
matches. Naming an operator is not admission.
-/

import HummblFormalization.SeedLab

namespace HummblFormalization.Transformations

open HummblFormalization.SeedLab

inductive Op where
  | C | D | P | I | R | S
  deriving BEq, DecidableEq, Repr

inductive Value where
  | tree : Tree → Value
  | pair : Tree → Tree → Value
  | list : List Nat → Value
  deriving BEq, DecidableEq, Repr

/-- Sort match only. `D` on a leaf is applicable and still returns `none`
    (decompose of a leaf). `C` on a tree is not applicable. -/
def applicable : Op → Value → Bool
  | .C, .pair _ _ => true
  | .D, .tree _ => true
  | _, _ => false

def apply? : Op → Value → Option Value
  | .C, .pair l r => some (.tree (compose (l, r)))
  | .D, .tree t =>
    match decompose t with
    | some (l, r) => some (.pair l r)
    | none => none
  | _, _ => none

/-! ## Applicability gate (#16) -/

theorem apply_none_of_not_applicable
    (op : Op) (v : Value) (h : applicable op v = false) :
    apply? op v = none := by
  cases op <;> cases v <;> simp [applicable, apply?] at h ⊢

theorem applicable_C_pair (l r : Tree) :
    applicable .C (.pair l r) = true := rfl

theorem not_applicable_C_tree (t : Tree) :
    applicable .C (.tree t) = false := rfl

theorem apply_C_on_tree_none (t : Tree) :
    apply? .C (.tree t) = none := rfl

theorem apply_P_none (v : Value) : apply? .P v = none := by
  cases v <;> rfl

/-! ## Checked fact (#12): C after D on a node -/

def node01 : Tree := .node (.leaf 0) (.leaf 1)

theorem C_after_D_node01 :
    (apply? .D (.tree node01)).bind (apply? .C) = some (.tree node01) :=
  rfl

theorem D_of_leaf_none (n : Nat) :
    apply? .D (.tree (.leaf n)) = none :=
  rfl

/-! ## Non-commutativity of two total Tree maps (#17)

    These are not HUMMBL C/D. They are two total hooks used only to
    inhabit “both orders defined and unequal.” C/D themselves are not
    both applicable on one `Value`. -/

def leftHook (t : Tree) : Tree := .node (.leaf 0) t
def rightHook (t : Tree) : Tree := .node t (.leaf 1)

theorem hooks_noncomm (t : Tree) :
    leftHook (rightHook t) ≠ rightHook (leftHook t) := by
  intro h
  injection h with hL hR
  cases hL

theorem CD_not_both_applicable (v : Value) :
    ¬ (applicable .C v = true ∧ applicable .D v = true) := by
  cases v <;> simp [applicable]

/-! ## Frontier -/

/-- P, I, R, S have no interpretation in this module. -/
def Frontier.uninterpreted : Prop :=
  ∀ v : Value, apply? .P v = none ∧ apply? .I v = none ∧
    apply? .R v = none ∧ apply? .S v = none

theorem uninterpreted_holds : Frontier.uninterpreted := by
  intro v
  cases v <;> simp [apply?]

end HummblFormalization.Transformations
