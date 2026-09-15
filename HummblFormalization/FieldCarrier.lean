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

/-! ## #39: strictOverlay is associative on Grid 2 2 -/

theorem hasConflict_false_cell (a b : Grid 2 2)
    (h : hasConflict a b = false) (x y : Fin 2) :
    cellConflict a b x y = false := by
  simp [hasConflict, Bool.or_eq_false_iff] at h
  have hx := fin2_cases x
  have hy := fin2_cases y
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simp [show x = (0 : Fin 2) from Fin.ext hx,
      show y = (0 : Fin 2) from Fin.ext hy]
    exact h.1.1.1
  · simp [show x = (0 : Fin 2) from Fin.ext hx,
      show y = (1 : Fin 2) from Fin.ext hy]
    exact h.1.1.2
  · simp [show x = (1 : Fin 2) from Fin.ext hx,
      show y = (0 : Fin 2) from Fin.ext hy]
    exact h.1.2
  · simp [show x = (1 : Fin 2) from Fin.ext hx,
      show y = (1 : Fin 2) from Fin.ext hy]
    exact h.2

theorem cellConflict_false_eq (a b : Grid 2 2) (x y : Fin 2)
    (h : cellConflict a b x y = false)
    {va vb : Int × Int}
    (ha : a.get x y = some va) (hb : b.get x y = some vb) : va = vb := by
  simp [cellConflict, ha, hb] at h
  exact h

theorem overlay_get (a b : Grid 2 2) {g : Grid 2 2}
    (h : overlay a b = some g) (x y : Fin 2) :
    g.get x y =
      match b.get x y with
      | some v => some v
      | none => a.get x y := by
  have hs := overlay_sample a b h x y
  simpa [sample] using hs

theorem cellConflict_compose (a b c : Grid 2 2) {ab bc : Grid 2 2}
    (habO : overlay a b = some ab) (hbcO : overlay b c = some bc)
    (nab : hasConflict a b = false) (nbc : hasConflict b c = false)
    (x y : Fin 2) :
    cellConflict ab c x y = cellConflict a bc x y := by
  have nabxy := hasConflict_false_cell a b nab x y
  have nbcxy := hasConflict_false_cell b c nbc x y
  have habg := overlay_get a b habO x y
  have hbcg := overlay_get b c hbcO x y
  cases ha : a.get x y with
  | none =>
    cases hb : b.get x y with
    | none =>
      simp [cellConflict, habg, hbcg, ha, hb]
    | some vb =>
      simp [cellConflict, habg, hbcg, ha, hb]
      cases hc : c.get x y with
      | none => simp
      | some vc =>
        have heq := cellConflict_false_eq b c x y nbcxy hb hc
        simp [heq]
  | some va =>
    cases hb : b.get x y with
    | none =>
      simp [cellConflict, habg, hbcg, ha, hb]
      cases c.get x y <;> simp
    | some vb =>
      have hAB := cellConflict_false_eq a b x y nabxy ha hb
      simp [cellConflict, habg, hbcg, ha, hb, hAB]
      cases hc : c.get x y with
      | none => simp
      | some vc =>
        have hBC := cellConflict_false_eq b c x y nbcxy hb hc
        simp [hBC]

theorem hasConflict_compose (a b c : Grid 2 2) {ab bc : Grid 2 2}
    (habO : overlay a b = some ab) (hbcO : overlay b c = some bc)
    (nab : hasConflict a b = false) (nbc : hasConflict b c = false) :
    hasConflict ab c = hasConflict a bc := by
  simp [hasConflict,
    cellConflict_compose a b c habO hbcO nab nbc (0 : Fin 2) (0 : Fin 2),
    cellConflict_compose a b c habO hbcO nab nbc (0 : Fin 2) (1 : Fin 2),
    cellConflict_compose a b c habO hbcO nab nbc (1 : Fin 2) (0 : Fin 2),
    cellConflict_compose a b c habO hbcO nab nbc (1 : Fin 2) (1 : Fin 2)]

theorem cellConflict_ab_to_a_bc (a b c : Grid 2 2) {bc : Grid 2 2}
    (hbcO : overlay b c = some bc)
    (nbc : hasConflict b c = false) (x y : Fin 2)
    (h : cellConflict a b x y = true) :
    cellConflict a bc x y = true := by
  have nbcxy := hasConflict_false_cell b c nbc x y
  have hbcg := overlay_get b c hbcO x y
  simp [cellConflict] at h ⊢
  cases ha : a.get x y with
  | none => simp [ha] at h
  | some va =>
    cases hb : b.get x y with
    | none => simp [ha, hb] at h
    | some vb =>
      simp [ha, hb] at h
      simp [hbcg, hb, ha]
      cases hc : c.get x y with
      | none => simp [h]
      | some vc =>
        have heq := cellConflict_false_eq b c x y nbcxy hb hc
        simp [hc, heq]
        exact (heq ▸ h)

theorem hasConflict_of_cell (a b : Grid 2 2) {x y : Fin 2}
    (h : cellConflict a b x y = true) : hasConflict a b = true := by
  rcases x with ⟨xv, xh⟩
  rcases y with ⟨yv, yh⟩
  have hx : xv = 0 ∨ xv = 1 := by omega
  have hy : yv = 0 ∨ yv = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · subst xv; subst yv
    simp [hasConflict]
    exact Or.inl (Or.inl (Or.inl h))
  · subst xv; subst yv
    simp [hasConflict]
    exact Or.inl (Or.inl (Or.inr h))
  · subst xv; subst yv
    simp [hasConflict]
    exact Or.inl (Or.inr h)
  · subst xv; subst yv
    simp [hasConflict]
    exact Or.inr h

theorem hasConflict_true_cell (a b : Grid 2 2) (h : hasConflict a b = true) :
    cellConflict a b 0 0 = true ∨ cellConflict a b 0 1 = true ∨
      cellConflict a b 1 0 = true ∨ cellConflict a b 1 1 = true := by
  simp only [hasConflict] at h
  simp [Bool.or_eq_true] at h
  rcases h with h | h
  · rcases h with h | h
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem hasConflict_ab_implies_a_bc (a b c : Grid 2 2) {bc : Grid 2 2}
    (hbcO : overlay b c = some bc)
    (hab : hasConflict a b = true) (nbc : hasConflict b c = false) :
    hasConflict a bc = true := by
  rcases hasConflict_true_cell a b hab with h | h | h | h
  · exact hasConflict_of_cell (h := cellConflict_ab_to_a_bc a b c hbcO nbc 0 0 h)
  · exact hasConflict_of_cell (h := cellConflict_ab_to_a_bc a b c hbcO nbc 0 1 h)
  · exact hasConflict_of_cell (h := cellConflict_ab_to_a_bc a b c hbcO nbc 1 0 h)
  · exact hasConflict_of_cell (h := cellConflict_ab_to_a_bc a b c hbcO nbc 1 1 h)

theorem hasConflict_bc_implies_ab_c (a b c : Grid 2 2) {ab : Grid 2 2}
    (habO : overlay a b = some ab)
    (hbc : hasConflict b c = true) (nab : hasConflict a b = false) :
    hasConflict ab c = true := by
  -- dual: at a b-c conflict cell, b is some, so ab.get is b (later b)
  have hx := hasConflict_true_cell b c hbc
  have lift (x y : Fin 2) (h : cellConflict b c x y = true) :
      cellConflict ab c x y = true := by
    have nabxy := hasConflict_false_cell a b nab x y
    have habg := overlay_get a b habO x y
    simp [cellConflict] at h ⊢
    cases hb : b.get x y with
    | none => simp [hb] at h
    | some vb =>
      cases hc : c.get x y with
      | none => simp [hb, hc] at h
      | some vc =>
        simp [hb, hc] at h
        simp [habg, hb]
        cases ha : a.get x y with
        | none => simp [h]
        | some va =>
          have heq := cellConflict_false_eq a b x y nabxy ha hb
          exact h
  rcases hx with h | h | h | h
  · exact hasConflict_of_cell (h := lift 0 0 h)
  · exact hasConflict_of_cell (h := lift 0 1 h)
  · exact hasConflict_of_cell (h := lift 1 0 h)
  · exact hasConflict_of_cell (h := lift 1 1 h)

theorem strictOverlay_assoc (a b c : Grid 2 2) :
    (strictOverlay a b).bind (fun ab => strictOverlay ab c) =
      (strictOverlay b c).bind (fun bc => strictOverlay a bc) := by
  cases hab : hasConflict a b <;> cases hbc : hasConflict b c
  · -- both false: reduce to overlay_assoc
    have habO := overlay_22_isSome a b
    have hbcO := overlay_22_isSome b c
    cases h1 : overlay a b with
    | none => simp [h1] at habO
    | some ab =>
      cases h2 : overlay b c with
      | none => simp [h2] at hbcO
      | some bc =>
        have hcc := hasConflict_compose a b c h1 h2 hab hbc
        simp [strictOverlay, hab, hbc, h1, h2]
        cases h3 : hasConflict ab c
        · have : hasConflict a bc = false := by
            rw [← hcc, h3]
          simp [this]
          have ha := overlay_assoc a b c
          simp [h1, h2] at ha
          exact ha
        · have : hasConflict a bc = true := by
            rw [← hcc, h3]
          simp [this]
  · -- a,b ok; b,c conflict → both none
    simp [strictOverlay, hab, hbc]
    cases h1 : overlay a b with
    | none =>
      have := overlay_22_isSome a b
      simp [h1] at this
    | some ab =>
      have : hasConflict ab c = true :=
        hasConflict_bc_implies_ab_c a b c h1 hbc hab
      simp [this]
  · -- a,b conflict; b,c ok → both none
    simp [strictOverlay, hab, hbc]
    cases h2 : overlay b c with
    | none =>
      have := overlay_22_isSome b c
      simp [h2] at this
    | some bc =>
      have : hasConflict a bc = true :=
        hasConflict_ab_implies_a_bc a b c h2 hab hbc
      simp [this]
  · -- both conflict
    simp [strictOverlay, hab, hbc]

end HummblFormalization.FieldCarrier
