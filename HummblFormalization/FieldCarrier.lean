/-
# Finite-grid field carrier — Gyre exhibit only, not World

Experimental Seed Lab adapter (#18). Init only. Not Systems in full,
not Navier–Stokes, not Riemann, not a shared `World`, not a proof that
Gyre or the Eddy room is formalized. Gyre is an external exhibit;
Lean is the check.

Compose analogue is `overlay`, total only when widths and heights
match. Holes stay `none`. Mismatched shapes stay `none`. No invented
cell or vector.
-/

namespace HummblFormalization.FieldCarrier

/-- Finite grid of optional integer vectors. Parameters are the shape. -/
structure Grid (w h : Nat) where
  get : Fin w → Fin h → Option (Int × Int)

def sample {w h : Nat} (g : Grid w h) (x : Fin w) (y : Fin h) :
    Option (Int × Int) :=
  g.get x y

/-- Later field wins on a cell when it has `some`; otherwise keep earlier.
    `none` if widths or heights differ. -/
def overlay {w₁ h₁ w₂ h₂ : Nat} (a : Grid w₁ h₁) (b : Grid w₂ h₂) :
    Option (Grid w₁ h₁) :=
  if hw : w₁ = w₂ then
    if hh : h₁ = h₂ then
      some ⟨fun x y =>
        match b.get (hw ▸ x) (hh ▸ y) with
        | some v => some v
        | none => a.get x y⟩
    else
      none
  else
    none

def fill (w h : Nat) (v : Int × Int) : Grid w h :=
  ⟨fun _ _ => some v⟩

def holeTL : Grid 2 2 :=
  ⟨fun x y =>
    if x.val == 0 && y.val == 0 then none else some (1, 1)⟩

/-! ## Checked fact: equal-shape overlay is `some` and prefers `b` -/

theorem overlay_same_shape_isSome :
    (overlay (fill 2 2 (1, 1)) (fill 2 2 (2, 2))).isSome := by
  simp [overlay, fill, Option.isSome]

theorem overlay_prefers_b :
    ∃ g : Grid 2 2,
      overlay (fill 2 2 (1, 1)) (fill 2 2 (2, 2)) = some g ∧
        sample g (0 : Fin 2) (0 : Fin 2) = some (2, 2) := by
  simp [overlay, fill, sample]

theorem overlay_keeps_a_on_hole :
    ∃ g : Grid 2 2,
      overlay (fill 2 2 (3, 3)) holeTL = some g ∧
        sample g (0 : Fin 2) (0 : Fin 2) = some (3, 3) := by
  simp [overlay, fill, holeTL, sample]

/-! ## Mismatch is `none` -/

theorem overlay_mismatch_none :
    overlay (fill 2 2 (0, 0)) (fill 2 3 (0, 0)) = none := by
  simp [overlay]

/-! ## Frontier (not `sorry`): flatten-to-list reconstruction -/

/-- Row-major samples, discarding which `Fin` cell they came from only
    insofar as order is fixed. Used by the open question, not as a
    proved obstruction in this candidate. -/
def rowMajor {w h : Nat} (g : Grid w h) : List (Option (Int × Int)) :=
  List.flatten ((List.finRange w).map fun x =>
    (List.finRange h).map fun y => g.get x y)

/-- Open: there is no reconstruction of every `Grid 2 2` from `rowMajor`.
    Distinct from the tree `no_exact_reconstruction` (do not edit that). -/
def Frontier.noGridFromRowMajor : Prop :=
  ¬ ∃ r : List (Option (Int × Int)) → Grid 2 2,
    ∀ g : Grid 2 2, r (rowMajor g) = g

end HummblFormalization.FieldCarrier
