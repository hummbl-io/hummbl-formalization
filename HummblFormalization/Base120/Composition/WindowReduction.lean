import HummblFormalization.Base120.Semantics.P10
import HummblFormalization.Base120.Semantics.DE5

/-!
# P10 × DE5 · What survives a split?

Registry definitions at `hummbl-io/base120` commit
`0893dbb616731d4f3435de9d658fe99a13c7e487`,
`Base120_Canonical_Model_Registry.yaml` blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`.

* P10, “Define explicit boundaries in time, space, and scope for analysis or action”.
  `base120/operators/p/p10.py` blob `194a553ffb9e95b4adff71ad349270ef5130b1c1`.
  Steps 1–5 motivate selection and subdivision with unchanged site and scope.
* DE5, “Focus on most informative variables while discarding noise or redundancy”.
  `base120/operators/de/de5.py` blob `ee0e8ee9962c5d48be067e90bda91972dd64b25a`.
  Steps 1–5 motivate exact preservation of a specified target under reduction.
  P10's exclusion risk and DE5's interaction risk meet here. A valid cut
  preserves counts, but the two child lists can lose the order of outcomes.

Joint study of `base120-p10-defined` and `base120-de5-defined`. For all finite
lists, exact recovery of the selected target sequence from masked rows requires
stability at every accepted event. Splitting adds a second requirement unless
we remember how to interleave the children. If each child can receive a row,
untagged recovery for every input forces the accepted target to be constant. The two-bit witnesses at the end
are concrete examples.

## What this is not

The clock, site and variable code remain visible. They determine acceptance,
the mask and a fixed fill. Each event permits every vector in the full product.
Targets are deterministic. Lists may repeat rows and need not be time-sorted.
A split partitions already selected rows at any tick. Its interpretation as
two P10 subwindows uses an in-bounds cut. Recovery concerns target values in
input order, with no access to excluded rows. No approximation, choice of
scope, causal inference, ranking of features or stopping rule is modeled.
The order result concerns information, with no claim about storage optimality
or empirical performance. All empirical questions remain open.
-/

namespace HummblFormalization.Base120.Composition.WindowReduction

open HummblFormalization.Base120.Semantics

abbrev Row (n : Nat) (A : Type) := P10.Event × DE5.Point n A

structure Plan (n : Nat) (A B : Type) where
  window : P10.Window
  mask : P10.Event → DE5.Mask n
  fill : P10.Event → DE5.Point n A
  target : P10.Event → DE5.Point n A → B

variable {n : Nat} {A B C : Type} (p : Plan n A B)

def accepted (r : Row n A) := P10.keep p.window r.1

def reduce (r : Row n A) : Row n A :=
  (r.1, DE5.project (p.mask r.1) (p.fill r.1) r.2)

def readout (r : Row n A) := p.target r.1 r.2

def view (xs : List (Row n A)) := (xs.filter (accepted p)).map (reduce p)

def answer (xs : List (Row n A)) := (xs.filter (accepted p)).map (readout p)

def Recoverable (observe : List (Row n A) → C) : Prop :=
  ∃ decode : C → List B, ∀ xs, decode (observe xs) = answer p xs

def Safe : Prop :=
  ∀ e, P10.keep p.window e = true → DE5.Stable (p.target e) (p.mask e)

/-- General success. Read each masked row directly in selection order. -/
theorem read_view (xs : List (Row n A)) (safe : Safe p) :
    (view p xs).map (readout p) = answer p xs := by
  unfold view answer
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  exact DE5.project_preserves _ _ _ (safe r.1 (List.mem_filter.mp hr).2) r.2

/-- General criterion, even for a decoder that sees the entire list. -/
theorem view_iff : Recoverable p (view p) ↔ Safe p := by
  constructor
  · rintro ⟨decode, correct⟩ e he i hi x y same
    have eq : DE5.project (p.mask e) (p.fill e) x = DE5.project (p.mask e) (p.fill e) y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [DE5.project, hi]
      · simp only [DE5.project, same j hj]
    have collision : view p [(e,x)] = view p [(e,y)] := by
      simp [view, accepted, he, reduce, eq]
    have equal := congrArg decode collision
    rw [correct, correct] at equal
    simpa [answer, accepted, he, readout] using equal
  · exact fun safe => ⟨List.map (readout p), fun xs => read_view p xs safe⟩

def early (cut : Nat) (r : Row n A) : Bool := decide (r.1.tick < cut)

def split (cut : Nat) (ys : List (Row n A)) :=
  (ys.filter (early cut), ys.filter (fun r => !early cut r))

/-- General bridge. For an in-bounds cut the split agrees with the two P10 windows. -/
theorem split_windows (cut : Nat) (xs : List (Row n A))
    (lo : p.window.start ≤ cut) (hi : cut ≤ p.window.stop) :
    split cut (view p xs) =
      (view {p with window := P10.earlier p.window cut} xs,
       view {p with window := P10.later p.window cut} xs) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have hl : P10.keep (P10.earlier p.window cut) r.1 =
        (accepted p r && early cut r) := by
      by_cases ht : r.1.tick < cut
      · simp [accepted, early, P10.earlier, P10.keep, ht, show r.1.tick < p.window.stop by omega]
      · simp [accepted, early, P10.earlier, P10.keep, ht]
    have hr : P10.keep (P10.later p.window cut) r.1 =
        (accepted p r && !early cut r) := by
      by_cases ht : r.1.tick < cut
      · simp [accepted, early, P10.later, P10.keep, ht, show ¬ cut ≤ r.1.tick by omega]
      · simp [accepted, early, P10.later, P10.keep, ht, show cut ≤ r.1.tick by omega,
          show p.window.start ≤ r.1.tick by omega]
    unfold split view at *
    simp only [Prod.mk.injEq] at ih
    have er : early cut (reduce p r) = early cut r := rfl
    change accepted {p with window := P10.earlier p.window cut} r = _ at hl
    change accepted {p with window := P10.later p.window cut} r = _ at hr
    cases ha : accepted p r <;> cases he : early cut r <;>
      simp [hl, hr, ha, er, he, ih.1, ih.2] <;> rfl

/-- The only pairs whose relative order the two lists can conceal. -/
def Across (cut : Nat) : Prop :=
  ∀ a b, accepted p a = true → accepted p b = true →
    early cut a = true → early cut b = false → readout p a = readout p b

/-- General limit. Opposite orders always give the same pair of lists. -/
theorem swap_collision (cut : Nat) (a b : Row n A) (ha : accepted p a = true)
    (hb : accepted p b = true) (ea : early cut a = true) (eb : early cut b = false) :
    split cut (view p [a,b]) = split cut (view p [b,a]) := by
  have ra : early cut (reduce p a) = true := ea
  have rb : early cut (reduce p b) = false := eb
  simp [view, split, ha, hb, ra, rb]

/-- General sufficiency for regrouping. A late value crosses only equal early values. -/
theorem regroup (cut : Nat) (ys : List (Row n A)) (cross : Across p cut)
    (inside : ∀ r ∈ ys, accepted p r = true) :
    ((split cut ys).1 ++ (split cut ys).2).map (readout p) = ys.map (readout p) := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    have tail := List.forall_mem_cons.mp inside
    specialize ih tail.2
    unfold split at *
    cases eb : early cut b with
    | true => simpa [eb] using congrArg (List.cons (readout p b)) ih
    | false =>
      have move : ∀ as : List (Row n A), (∀ a ∈ as, readout p a = readout p b) →
          ∀ zs : List B, as.map (readout p) ++ (readout p b :: zs) =
            readout p b :: (as.map (readout p) ++ zs) := by
        intro as h zs
        induction as with
        | nil => rfl
        | cons a as step =>
          obtain ⟨head, rest⟩ := List.forall_mem_cons.mp h
          simp only [List.map_cons, List.cons_append, head, step rest]
      have agree : ∀ a ∈ bs.filter (early cut), readout p a = readout p b := by
        intro a ha
        obtain ⟨mem, ea⟩ := List.mem_filter.mp ha
        exact cross a b (tail.2 a mem) tail.1 ea eb
      simp only [List.map_append] at ih
      simp [eb, move _ agree, ih]

/-- General criterion. Correctness quantifies over all lists and all payloads. -/
theorem split_iff (cut : Nat) :
    Recoverable p (fun xs => split cut (view p xs)) ↔ Safe p ∧ Across p cut := by
  constructor
  · rintro ⟨decode, correct⟩
    refine ⟨(view_iff p).mp ⟨decode ∘ split cut, correct⟩, ?_⟩
    intro a b ha hb ea eb
    have eq := congrArg decode (swap_collision p cut a b ha hb ea eb)
    rw [correct, correct] at eq
    simp [answer, ha, hb] at eq
    exact eq.1
  · rintro ⟨safe, cross⟩
    refine ⟨fun pair => (pair.1 ++ pair.2).map (readout p), fun xs => ?_⟩
    apply Eq.trans (regroup p cut (view p xs) cross ?_) (read_view p xs safe)
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact (List.mem_filter.mp hs).2

/-- General consequence for a cut with a possible row on each side.
Recovering every sequence without tags then requires a constant outcome. -/
theorem two_sides_iff (cut : Nat)
    (left : ∃ a, accepted p a = true ∧ early cut a = true)
    (right : ∃ b, accepted p b = true ∧ early cut b = false) :
    Recoverable p (fun xs => split cut (view p xs)) ↔
      ∃ v, ∀ r, accepted p r = true → readout p r = v := by
  constructor
  · intro ok
    obtain ⟨a, ha, ea⟩ := left
    obtain ⟨b, hb, eb⟩ := right
    have cross := ((split_iff p cut).mp ok).2
    refine ⟨readout p b, ?_⟩
    intro r hr
    cases h : early cut r with
    | true => exact cross r b hr hb h eb
    | false => exact (cross a r ha hr ea h).symm.trans (cross a b ha hb ea eb)
  · rintro ⟨v, constant⟩
    apply (split_iff p cut).mpr
    constructor
    · intro e he _ _ x y _
      exact (constant (e,x) he).trans (constant (e,y) he).symm
    · intro a b ha hb _ _
      exact (constant a ha).trans (constant b hb).symm

def tagged (cut : Nat) (ys : List (Row n A)) := (ys.map (early cut), split cut ys)

/-- Inverse on triples produced by `tagged`. Assumes genuine inputs.
The fallback for inconsistent streams has no reconstruction guarantee. -/
def weave {R : Type} : List Bool → List R → List R → List R
  | true :: ts, a :: as, bs => a :: weave ts as bs
  | false :: ts, as, b :: bs => b :: weave ts as bs
  | _, _, _ => []

/-- General repair. Side tags saved in input order restore the entire input to the split. -/
theorem weave_split (cut : Nat) (ys : List (Row n A)) :
    weave (ys.map (early cut)) (split cut ys).1 (split cut ys).2 = ys := by
  induction ys with
  | nil => rfl
  | cons a as ih =>
    unfold split at *
    cases h : early cut a <;> simp [h, weave, ih]

/-- General criterion. Side tags eliminate precisely the extra order requirement. -/
theorem tagged_iff (cut : Nat) :
    Recoverable p (fun xs => tagged cut (view p xs)) ↔ Safe p := by
  constructor
  · rintro ⟨decode, correct⟩
    exact (view_iff p).mp ⟨decode ∘ tagged cut, correct⟩
  · intro safe
    refine ⟨fun t => (weave t.1 t.2.1 t.2.2).map (readout p), fun xs => ?_⟩
    simp only [tagged, weave_split, read_view p xs safe]

def word {R : Type} (a b : R) (ts : List Bool) := ts.map (fun t => if t then a else b)

/-- General lower bound on distinguishable messages, restricted to two fixed
rows. For each fixed pair of counts, any sufficient extra signal must separate
all interleavings whenever the two accepted outcomes differ. -/
theorem signal_separates (cut : Nat) (a b : Row n A) (ha : accepted p a = true)
    (hb : accepted p b = true) (ea : early cut a = true) (eb : early cut b = false)
    (diff : readout p a ≠ readout p b) (signal : List (Row n A) → C)
    (ok : Recoverable p (fun xs => (signal xs, split cut (view p xs))))
    (u v : List Bool) (left : u.count true = v.count true) (right : u.count false = v.count false)
    (same : signal (word a b u) = signal (word a b v)) : u = v := by
  have ra : early cut (reduce p a) = true := ea
  have rb : early cut (reduce p b) = false := eb
  have counts : ∀ ts, split cut (view p (word a b ts)) =
      (List.replicate (ts.count true) (reduce p a), List.replicate (ts.count false) (reduce p b)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      unfold word split view at *
      simp only [Prod.mk.injEq] at ih
      cases t <;> simp [ha, hb, ra, rb, List.replicate_succ, ih.1, ih.2]
  have values : ∀ ts, answer p (word a b ts) = word (readout p a) (readout p b) ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      unfold answer word at *
      cases t <;> simp [ha, hb, ih]
  obtain ⟨decode, correct⟩ := ok
  have eq : answer p (word a b u) = answer p (word a b v) := by
    rw [← correct, ← correct]
    simp only [counts, left, right, same]
  rw [values, values] at eq
  apply (List.map_inj_right (f := fun t : Bool => if t then readout p a else readout p b) ?_).mp eq
  intro x y h
  cases x <;> cases y <;> first | rfl | exact (diff h).elim | exact (diff h.symm).elim

def examplePlan (m : DE5.Mask 2) : Plan 2 Bool Bool :=
  ⟨P10.sample, fun _ => m, fun _ => DE5.bits false false, fun _ => DE5.parity⟩

/-- Two-bit worked criterion. Even with tags, parity needs both coordinates. -/
theorem tagged_parity (m : DE5.Mask 2) (cut : Nat) :
    Recoverable (examplePlan m) (fun xs => tagged cut (view (examplePlan m) xs)) ↔
      m 0 = true ∧ m 1 = true := by
  rw [tagged_iff]
  have iff := (DE5.recovers_iff_stable DE5.parity m (DE5.bits false false)).symm.trans
    (DE5.parity_needs_both m (DE5.bits false false))
  exact ⟨fun h => iff.mp (h (P10.atTick 2) rfl), fun h _ _ => iff.mpr h⟩

/-- Concrete order failure with all coordinates retained and the cut in bounds. -/
theorem full_mask_loses_order :
    let q := examplePlan (DE5.bits true true)
    let a : Row 2 Bool := (P10.atTick 2, DE5.bits false false)
    let b : Row 2 Bool := (P10.atTick 3, DE5.bits false true)
    Safe q ∧ split 3 (view q [a,b]) = split 3 (view q [b,a]) ∧
      answer q [a,b] = [false,true] ∧ answer q [b,a] = [true,false] ∧
      ¬ Recoverable q (fun xs => split 3 (view q xs)) := by
  intro q a b
  refine ⟨(tagged_iff q 3).mp ((tagged_parity _ 3).mpr ⟨rfl, rfl⟩), rfl, rfl, rfl, ?_⟩
  intro ok
  exact absurd ((split_iff q 3).mp ok).2 (fun cross => absurd
    (cross a b rfl rfl rfl rfl) (by decide))

/-- Concrete value failure. All cross-window pairs agree vacuously with a
cut at the start. Losing the second bit still defeats both decoders. -/
theorem tags_cannot_repair_values :
    let q := examplePlan (DE5.bits true false)
    Across q 2 ∧ ¬ Recoverable q (fun xs => split 2 (view q xs)) ∧
      ¬ Recoverable q (fun xs => tagged 2 (view q xs)) := by
  intro q
  have no : ¬ Recoverable q (fun xs => tagged 2 (view q xs)) :=
    fun h => absurd ((tagged_parity _ 2).mp h).2 (by decide)
  refine ⟨?_, fun h => no ((tagged_iff q 2).mpr ((split_iff q 2).mp h).1), no⟩
  intro a _ ha _ ea _
  simp [accepted, q, examplePlan, P10.sample, P10.keep] at ha
  simp [early] at ea
  omega

end HummblFormalization.Base120.Composition.WindowReduction
