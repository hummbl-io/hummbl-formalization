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

/-- Every cell `none`. Unit for later-wins overlay. Not an empty canvas theorem. -/
def holes (w h : Nat) : Grid w h :=
  ⟨fun _ _ => none⟩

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

theorem overlay_later_not_comm :
    overlay (fill 2 2 (1, 1)) (fill 2 2 (2, 2)) ≠
      overlay (fill 2 2 (2, 2)) (fill 2 2 (1, 1)) := by
  intro h
  simp [overlay, fill] at h
  have hs := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  cases hs

/-! ## Frontier record (hash frozen — do not edit the Prop) -/

/-- Row-major samples. Order of `Fin` is kept; this is not tree `flatten`. -/
def rowMajor {w h : Nat} (g : Grid w h) : List (Option (Int × Int)) :=
  List.flatten ((List.finRange w).map fun x =>
    (List.finRange h).map fun y => g.get x y)

/-- Open record from #18. A reconstruction, if it exists, is a new candidate. -/
def Frontier.noGridFromRowMajor : Prop :=
  ¬ ∃ r : List (Option (Int × Int)) → Grid 2 2,
    ∀ g : Grid 2 2, r (rowMajor g) = g

/-! ## #21: reconstruction exists (refutes the obstruction, new id) -/

def ofRowMajor : List (Option (Int × Int)) → Option (Grid 2 2)
  | [a00, a01, a10, a11] =>
    some ⟨fun x y =>
      match x.val, y.val with
      | 0, 0 => a00
      | 0, 1 => a01
      | 1, 0 => a10
      | 1, 1 => a11
      | _, _ => none⟩
  | _ => none

/-- Default only off the image of `rowMajor`. -/
def recon (xs : List (Option (Int × Int))) : Grid 2 2 :=
  match ofRowMajor xs with
  | some g => g
  | none => fill 2 2 (0, 0)

theorem ofRowMajor_nil : ofRowMajor [] = none := rfl

theorem ofRowMajor_singleton (a : Option (Int × Int)) :
    ofRowMajor [a] = none := rfl

theorem grid22_ext (g₁ g₂ : Grid 2 2)
    (h : ∀ x y : Fin 2, g₁.get x y = g₂.get x y) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
  funext x y
  exact h x y

theorem fin2_cases (x : Fin 2) : x.val = 0 ∨ x.val = 1 := by
  have : x.val < 2 := x.isLt
  omega

theorem recon_rowMajor (g : Grid 2 2) : recon (rowMajor g) = g := by
  have hrm : rowMajor g = [g.get 0 0, g.get 0 1, g.get 1 0, g.get 1 1] := by
    simp [rowMajor, List.finRange, List.flatten]
  simp [recon, ofRowMajor, hrm]
  apply grid22_ext
  intro x y
  have hx := fin2_cases x
  have hy := fin2_cases y
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hx' : x = (0 : Fin 2) := Fin.ext hx
    have hy' : y = (0 : Fin 2) := Fin.ext hy
    simp [hx', hy']
  · have hx' : x = (0 : Fin 2) := Fin.ext hx
    have hy' : y = (1 : Fin 2) := Fin.ext hy
    simp [hx', hy']
  · have hx' : x = (1 : Fin 2) := Fin.ext hx
    have hy' : y = (0 : Fin 2) := Fin.ext hy
    simp [hx', hy']
  · have hx' : x = (1 : Fin 2) := Fin.ext hx
    have hy' : y = (1 : Fin 2) := Fin.ext hy
    simp [hx', hy']

/-- Ordered samples keep cells. This is `¬ Frontier.noGridFromRowMajor`.
    The frontier `def` text is unchanged. -/
theorem rowMajor_has_recon : ¬ Frontier.noGridFromRowMajor := by
  intro h
  exact h ⟨recon, recon_rowMajor⟩

/-! ## #23: bag-of-samples collision (forget Fin order) -/

/-- Total preorder for sorting samples. `none` sorts first. -/
def leCell : Option (Int × Int) → Option (Int × Int) → Bool
  | none, none => true
  | none, some _ => true
  | some _, none => false
  | some (a, b), some (c, d) => decide (a < c ∨ (a = c ∧ b ≤ d))

def bag (g : Grid 2 2) : List (Option (Int × Int)) :=
  (rowMajor g).mergeSort leCell

def gAB : Grid 2 2 :=
  ⟨fun x y =>
    match x.val, y.val with
    | 0, 0 => some (1, 0)
    | 0, 1 => some (2, 0)
    | 1, 0 => some (3, 0)
    | 1, 1 => some (4, 0)
    | _, _ => none⟩

def gBA : Grid 2 2 :=
  ⟨fun x y =>
    match x.val, y.val with
    | 0, 0 => some (2, 0)
    | 0, 1 => some (1, 0)
    | 1, 0 => some (3, 0)
    | 1, 1 => some (4, 0)
    | _, _ => none⟩

theorem gAB_ne_gBA : gAB ≠ gBA := by
  intro h
  have hs := congrFun (congrFun (congrArg Grid.get h) (0 : Fin 2)) (0 : Fin 2)
  simp [gAB, gBA] at hs

theorem bag_gAB_eq_gBA : bag gAB = bag gBA := by
  simp [bag, rowMajor, gAB, gBA, List.finRange, List.flatten, List.mergeSort, leCell]

theorem bag_collision : bag gAB = bag gBA ∧ gAB ≠ gBA :=
  ⟨bag_gAB_eq_gBA, gAB_ne_gBA⟩

/-- Forgetting cell order, exact reconstruction is impossible.
    Distinct from `recon_rowMajor` (ordered samples). -/
theorem no_recon_from_bag :
    ¬ ∃ r : List (Option (Int × Int)) → Grid 2 2,
      ∀ g : Grid 2 2, r (bag g) = g := by
  rintro ⟨r, hr⟩
  have heq : gAB = gBA := by
    calc
      gAB = r (bag gAB) := (hr gAB).symm
      _ = r (bag gBA) := by rw [bag_gAB_eq_gBA]
      _ = gBA := hr gBA
  exact gAB_ne_gBA heq

/-! ## #25: later-wins overlay is associative on equal 2×2 shapes -/

theorem overlay_22_isSome (a b : Grid 2 2) : (overlay a b).isSome := by
  simp [overlay]

theorem overlay_sample (a b : Grid 2 2) {g : Grid 2 2}
    (h : overlay a b = some g) (x y : Fin 2) :
    sample g x y =
      match sample b x y with
      | some v => some v
      | none => sample a x y := by
  simp [overlay] at h
  subst g
  simp [sample]

theorem overlay_assoc (a b c : Grid 2 2) :
    (overlay a b).bind (fun ab => overlay ab c) =
      (overlay b c).bind (fun bc => overlay a bc) := by
  cases hab : overlay a b with
  | none =>
    have : (overlay a b).isSome := overlay_22_isSome a b
    simp [hab] at this
  | some ab =>
    cases hbc : overlay b c with
    | none =>
      have : (overlay b c).isSome := overlay_22_isSome b c
      simp [hbc] at this
    | some bc =>
      cases h1 : overlay ab c with
      | none =>
        have : (overlay ab c).isSome := overlay_22_isSome ab c
        simp [h1] at this
      | some g1 =>
        cases h2 : overlay a bc with
        | none =>
          have : (overlay a bc).isSome := overlay_22_isSome a bc
          simp [h2] at this
        | some g2 =>
          have heq : g1 = g2 := by
            apply grid22_ext
            intro x y
            have s1 := overlay_sample ab c h1 x y
            have s2 := overlay_sample a bc h2 x y
            have sab := overlay_sample a b hab x y
            have sbc := overlay_sample b c hbc x y
            change sample g1 x y = sample g2 x y
            rw [s1, s2, sab, sbc]
            cases sample c x y <;> cases sample b x y <;> cases sample a x y <;> rfl
          simp [h1, h2, heq]

/-! ## #27: all-holes grid is the overlay unit -/

theorem overlay_holes_right (a : Grid 2 2) :
    overlay a (holes 2 2) = some a := by
  simp [overlay, holes]

theorem overlay_holes_left (a : Grid 2 2) :
    overlay (holes 2 2) a = some a := by
  simp [overlay, holes]
  congr 1
  funext x y
  cases a.get x y <;> rfl

/-! ## #29: overlay is idempotent on Grid 2 2 -/

theorem overlay_idem (a : Grid 2 2) : overlay a a = some a := by
  simp [overlay]
  congr 1
  funext x y
  cases a.get x y <;> rfl

/-! ## #31: holes is the unique overlay unit -/

theorem overlay_left_unit_unique (e : Grid 2 2)
    (h : ∀ a : Grid 2 2, overlay e a = some a) :
    e = holes 2 2 := by
  have h1 := h (holes 2 2)
  have h2 := overlay_holes_right e
  rw [h2] at h1
  injection h1

theorem overlay_right_unit_unique (e : Grid 2 2)
    (h : ∀ a : Grid 2 2, overlay a e = some a) :
    e = holes 2 2 := by
  have h1 := h (holes 2 2)
  have h2 := overlay_holes_left e
  rw [h2] at h1
  injection h1

/-! ## #33: strict overlay is none on cell conflict -/

def cellConflict (a b : Grid 2 2) (x y : Fin 2) : Bool :=
  match a.get x y, b.get x y with
  | some va, some vb => decide (va ≠ vb)
  | _, _ => false

def hasConflict (a b : Grid 2 2) : Bool :=
  cellConflict a b 0 0 || cellConflict a b 0 1 ||
    cellConflict a b 1 0 || cellConflict a b 1 1

/-- Same shape 2×2 only. `none` if any cell has two different `some`s.
    Otherwise same as `overlay`. Shape mismatch stays on `overlay`. -/
def strictOverlay (a b : Grid 2 2) : Option (Grid 2 2) :=
  if hasConflict a b then none else overlay a b

theorem strictOverlay_conflict :
    strictOverlay (fill 2 2 (1, 1)) (fill 2 2 (2, 2)) = none := by
  simp [strictOverlay, hasConflict, cellConflict, fill]

theorem strictOverlay_no_conflict (a b : Grid 2 2)
    (h : hasConflict a b = false) :
    strictOverlay a b = overlay a b := by
  simp [strictOverlay, h]

theorem strictOverlay_holes (a : Grid 2 2) :
    strictOverlay a (holes 2 2) = overlay a (holes 2 2) := by
  simp [strictOverlay, hasConflict, cellConflict, holes]

/-! ## #35: strictOverlay unit and idempotence -/

theorem strictOverlay_holes_right (a : Grid 2 2) :
    strictOverlay a (holes 2 2) = some a := by
  rw [strictOverlay_holes, overlay_holes_right]

theorem hasConflict_holes_left (a : Grid 2 2) :
    hasConflict (holes 2 2) a = false := by
  simp [hasConflict, cellConflict, holes]

theorem strictOverlay_holes_left (a : Grid 2 2) :
    strictOverlay (holes 2 2) a = some a := by
  rw [strictOverlay_no_conflict (h := hasConflict_holes_left a), overlay_holes_left]

theorem cellConflict_self (a : Grid 2 2) (x y : Fin 2) :
    cellConflict a a x y = false := by
  simp [cellConflict]
  cases a.get x y <;> simp

theorem hasConflict_self (a : Grid 2 2) : hasConflict a a = false := by
  simp [hasConflict, cellConflict_self]

theorem strictOverlay_idem (a : Grid 2 2) :
    strictOverlay a a = some a := by
  rw [strictOverlay_no_conflict (h := hasConflict_self a), overlay_idem]

/-! ## #37: holes is the unique strictOverlay unit -/

theorem strictOverlay_left_unit_unique (e : Grid 2 2)
    (h : ∀ a : Grid 2 2, strictOverlay e a = some a) :
    e = holes 2 2 := by
  have h1 := h (holes 2 2)
  have h2 := strictOverlay_holes_right e
  rw [h2] at h1
  injection h1

theorem strictOverlay_right_unit_unique (e : Grid 2 2)
    (h : ∀ a : Grid 2 2, strictOverlay a e = some a) :
    e = holes 2 2 := by
  have h1 := h (holes 2 2)
  have h2 := strictOverlay_holes_left e
  rw [h2] at h1
  injection h1

end HummblFormalization.FieldCarrier
