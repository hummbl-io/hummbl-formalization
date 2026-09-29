/-
# Tenable — "make all wicked problems ten-able"

The HUAOMP × MTSMU thesis stated as Lean 4 objects.

A wicked problem is one that exhibits all ten Rittel–Webber
properties (Rittel & Webber, "Dilemmas in a General Theory of
Planning", 1973). The "ten" in "ten-able" is literal: to hold the
problem is to cover the decagon. "Impossible from most
perspectives" is formalized as individual insufficiency — no
single lens covers all ten. "Bullseye" / "Perfect 10" is a
composed set of perspectives in which every property is held and
every member is individually insufficient.

Proved here:

- `empty_untenable` — with no holders, nothing is held (the
  literal un-ten-able edge case).
- `pair_tenable` — a two-lens complementary pair is ten-able.
- `alpha_untenable` / `beta_untenable` — each lens alone fails,
  with constructive gap witnesses (`alpha_gap`, `beta_gap`).
- `pair_bullseye` — composed tenability from individually
  un-ten-able parts.
- `bullseye_ne_singleton` — a bullseye is never a singleton.
- `bullseye_small` — cardinality is not the constraint; coverage is.
- `heldUnderOf_iff` / `tenableOf_iff` — tenability is decidable by
  enumeration: the check is the receipt.
- `heldUnder_mono_*` — coverage monotonicity in both arguments.

Recorded explicitly open (MISSION.md, "record an open question
without pretending it is checked"): `TenAbleWitness` — the spec a
future contribution inhabits when HUAOMP's lenses are shown to
cover the decagon for an actual problem under the MTSMU evidence
discipline. The mechanism is proved; the witness is the empirical
payload.

No `sorry`, `axiom`, `partial`, or `unsafe`. Init only.
-/

import Init

namespace HummblFormalization.Tenable

/-- The ten Rittel–Webber properties of a wicked problem. -/
inductive RittelWebber where
  | noDefinitiveFormulation   -- 1  no definitive formulation
  | noStoppingRule            -- 2  no stopping rule
  | goodOrBad                 -- 3  solutions are good-or-bad, not true-or-false
  | noUltimateTest            -- 4  no immediate and no ultimate test
  | oneShot                   -- 5  every solution is a one-shot operation
  | noEnumerableSolutions     -- 6  no enumerable set of solutions
  | essentiallyUnique         -- 7  essentially unique
  | symptomOfAnother          -- 8  a symptom of another problem
  | discrepantExplanations    -- 9  explanation determines resolution
  | plannerLiable             -- 10 the planner has no right to be wrong
  deriving DecidableEq, BEq, Repr

/-- The decagon: all ten properties. -/
def RittelWebber.all : List RittelWebber :=
  [ .noDefinitiveFormulation, .noStoppingRule, .goodOrBad, .noUltimateTest,
    .oneShot, .noEnumerableSolutions, .essentiallyUnique, .symptomOfAnother,
    .discrepantExplanations, .plannerLiable ]

/-- The decagon is complete: every constructor is a member. -/
theorem RittelWebber.all_complete : ∀ r : RittelWebber, r ∈ RittelWebber.all := by
  intro r
  cases r <;> repeat (first | apply List.Mem.head | apply List.Mem.tail)

/-- The count is the pun: there are exactly ten. -/
theorem RittelWebber.all_length : RittelWebber.all.length = 10 := by decide

/-- A perspective: a named vantage covering some properties. -/
structure Perspective where
  name : String
  covers : RittelWebber → Bool

/-- A problem is *held under* `Ps` for `exhibits` when every exhibited
property is covered by at least one perspective. -/
def HeldUnder (exhibits : List RittelWebber) (Ps : List Perspective) : Prop :=
  ∀ r ∈ exhibits, Ps.any (fun p => p.covers r) = true

/-- **Ten-able**: held across all ten Rittel–Webber properties —
the Perfect 10. -/
def Tenable (Ps : List Perspective) : Prop :=
  HeldUnder RittelWebber.all Ps

/-- Decision procedure: held-ness is checkable by enumeration. -/
def heldUnderOf (exhibits : List RittelWebber) (Ps : List Perspective) : Bool :=
  exhibits.all (fun r => Ps.any (fun p => p.covers r))

/-- Decision procedure specialized to the decagon. -/
def tenableOf (Ps : List Perspective) : Bool :=
  heldUnderOf RittelWebber.all Ps

/-- The enumeration is correct: `heldUnderOf` agrees with `HeldUnder`. -/
theorem heldUnderOf_iff (exhibits : List RittelWebber) (Ps : List Perspective) :
    heldUnderOf exhibits Ps = true ↔ HeldUnder exhibits Ps := by
  constructor
  · intro h r hr
    exact List.all_eq_true.mp h r hr
  · intro h
    exact List.all_eq_true.mpr (fun r hr => h r hr)

/-- Tenability is decidable: the check is the receipt. -/
theorem tenableOf_iff (Ps : List Perspective) :
    tenableOf Ps = true ↔ Tenable Ps :=
  heldUnderOf_iff RittelWebber.all Ps

/-- **un-ten-able**, literally: with no holders, nothing is held. -/
theorem empty_untenable : ¬ Tenable [] := by
  intro h
  exact absurd ((tenableOf_iff []).mpr h) (by decide)

/-- Coverage is monotone in the property set: exhibiting fewer
properties is easier to hold. -/
theorem heldUnder_mono_exhibits {ex₁ ex₂ : List RittelWebber}
    (Ps : List Perspective)
    (hsub : ∀ r, r ∈ ex₂ → r ∈ ex₁) (h : HeldUnder ex₁ Ps) :
    HeldUnder ex₂ Ps :=
  fun r hr => h r (hsub r hr)

/-- Coverage is monotone in the holder set: more perspectives
can only help. -/
theorem heldUnder_mono_perspectives (exhibits : List RittelWebber)
    {Ps Qs : List Perspective}
    (hsub : ∀ p, p ∈ Ps → p ∈ Qs) (h : HeldUnder exhibits Ps) :
    HeldUnder exhibits Qs := by
  intro r hr
  cases List.any_eq_true.mp (h r hr) with
  | intro p hp =>
      cases hp with
      | intro hpm hpc =>
          exact List.any_eq_true.mpr ⟨p, hsub p hpm, hpc⟩

/-- Front half of the decagon: properties 1–5. -/
def firstFive : List RittelWebber :=
  [.noDefinitiveFormulation, .noStoppingRule, .goodOrBad,
   .noUltimateTest, .oneShot]

/-- Back half of the decagon: properties 6–10. -/
def lastFive : List RittelWebber :=
  [.noEnumerableSolutions, .essentiallyUnique, .symptomOfAnother,
   .discrepantExplanations, .plannerLiable]

/-- The halves partition the decagon. -/
theorem halves_partition : firstFive ++ lastFive = RittelWebber.all := by decide

/-- Lens α: holds the first five properties. -/
def alpha : Perspective where
  name := "alpha:first-five"
  covers := fun r => firstFive.contains r

/-- Lens β: holds the last five properties. -/
def beta : Perspective where
  name := "beta:last-five"
  covers := fun r => lastFive.contains r

/-- Constructive gap witness: `plannerLiable` escapes α. -/
theorem alpha_gap : alpha.covers RittelWebber.plannerLiable = false := by decide

/-- Constructive gap witness: `noDefinitiveFormulation` escapes β. -/
theorem beta_gap : beta.covers RittelWebber.noDefinitiveFormulation = false := by
  decide

/-- α alone is un-ten-able: the back half escapes it. -/
theorem alpha_untenable : ¬ Tenable [alpha] := by
  intro h
  exact absurd ((tenableOf_iff [alpha]).mpr h) (by decide)

/-- β alone is un-ten-able: the front half escapes it. -/
theorem beta_untenable : ¬ Tenable [beta] := by
  intro h
  exact absurd ((tenableOf_iff [beta]).mpr h) (by decide)

/-- **Ten-able by composition**: the α⊕β pair covers the decagon.
Impossible from each perspective; achieved by the pair. -/
theorem pair_tenable : Tenable [alpha, beta] :=
  (tenableOf_iff [alpha, beta]).mp (by decide)

/-- Every member of the pair is individually insufficient —
"impossible from most perspectives," made constructive. -/
theorem pair_no_singleton : ∀ q ∈ [alpha, beta], ¬ Tenable [q] := by
  intro q hq
  cases List.mem_cons.mp hq with
  | inl hqa => cases hqa; exact alpha_untenable
  | inr hqb =>
      cases List.mem_cons.mp hqb with
      | inl hqb' => cases hqb'; exact beta_untenable
      | inr hnil => cases hnil

/-- **Bullseye** / **Perfect 10**: every property held, and no
member sufficient alone — the minimal-complement condition. -/
def Bullseye (Ps : List Perspective) : Prop :=
  Tenable Ps ∧ ∀ q ∈ Ps, ¬ Tenable [q]

/-- The α⊕β pair is a bullseye: composed tenability from
individually un-ten-able parts. -/
theorem pair_bullseye : Bullseye [alpha, beta] :=
  ⟨pair_tenable, pair_no_singleton⟩

/-- A bullseye is never a singleton: the one member would have to
be both sufficient and insufficient. -/
theorem bullseye_ne_singleton (p : Perspective) : ¬ Bullseye [p] :=
  fun ⟨ht, hn⟩ => hn p (by constructor) ht

/-- The bullseye need not be large: two complementary lenses
suffice. Cardinality is not the constraint — coverage is. -/
theorem bullseye_small :
    ∃ Ps : List Perspective, Bullseye Ps ∧ Ps.length = 2 :=
  ⟨[alpha, beta], pair_bullseye, rfl⟩

/-- The HUAOMP × MTSMU payload, stated as a spec awaiting an
inhabitant: a lens set that is a bullseye for an actual wicked
problem. `pair_bullseye` shows the type is inhabited in the toy
model; the open question is whether HUAOMP's lenses satisfy it
under the MTSMU evidence discipline for a real problem —
instantiation requires receipts, not axioms. -/
structure TenAbleWitness where
  lenses : List Perspective
  evidence : Bullseye lenses

/-- The spec is satisfiable in principle: the α⊕β pair inhabits it. -/
theorem witness_inhabited : Nonempty TenAbleWitness :=
  ⟨⟨[alpha, beta], pair_bullseye⟩⟩

end HummblFormalization.Tenable

