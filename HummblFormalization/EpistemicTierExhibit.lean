import Init

/-!
# Epistemic tier exhibit — evidence lattice, anti-laundering bounds, and justification acyclicity

Formalization exhibit for HUMMBL epistemic grading and claim-honesty governance
(`MISSION.md`: "Every admitted theorem carries its exact axiom list, an
independent multi-kernel verdict, and a prose claim"). Models a five-level
`EvidenceTier` total order (`unverified < anecdotal < empirical <
mechanicallyVerified < multiKernelVerified`), weakest-premise compound claim
derivation (`deriveTier`), witness-gated promotion (`promoteWithWitness`),
capping demotion (`demote`), and strictly ranked justification-graph acyclicity.

## Main results

1. **Five-tier evidence total order & meet semilattice**: `tierLe` is reflexive,
   transitive, antisymmetric, and total (`tierLe_refl`, `tierLe_trans`,
   `tierLe_antisymm`, `tierLe_total`); `tierMin` is a commutative, associative,
   idempotent greatest-lower-bound with absorbing bottom `unverified` and
   identity top `multiKernelVerified` (`tierMin_le_left`, `tierMin_le_right`,
   `tierMin_comm`, `tierMin_assoc`, `tierMin_idem`, `tierMin_unverified_left`,
   `tierMin_multiKernel_left`).
2. **Anti-laundering weakest-premise law**: a compound claim derived from a list
   of premises cannot exceed its own claim tier (`deriveTier_le_claim`) or any
   premise's tier (`deriveTier_le_premise`); adding premises can never raise a
   derived tier (`deriveTier_cons_le`, `deriveTier_append_le_right`); any single
   `unverified` premise collapses the compound claim to `unverified`
   (`unverified_premise_taints`); and reaching `multiKernelVerified` requires
   both the claim itself and every premise to be `multiKernelVerified`
   (`deriveTier_multiKernel_requires_all`).
3. **Witness-gated promotion & monotone demotion**: an unverified witness leaves
   the evidence tier unchanged (`promote_without_witness_noop`); promotion never
   demotes (`promote_never_demotes`) and never exceeds `tierMax current
   w.targetTier` (`promote_bounded_by_max`); demotion never promotes
   (`demote_never_promotes`) and never exceeds its ceiling
   (`demote_bounded_by_ceiling`).
4. **Grounded justification-graph acyclicity**: in any strictly rank-increasing
   justification graph (`ClaimGraph`), transitive dependency (`DependsOn`)
   strictly increases rank (`dependsOn_rank_lt`), ruling out self-justification
   (`no_circular_justification`) and mutual circular justification
   (`no_mutual_justification`).

## What this is NOT

* Not a probabilistic Bayesian belief network, citation-graph scraper, or
  automated fact-checking pipeline.
* Not a claim that prose claims in `claims-index.json` are machine-checked
  against informal English semantics by Lean alone.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.EpistemicTierExhibit

-------------------------------------------------------------------------------
-- 1. EvidenceTier order & lattice operations
-------------------------------------------------------------------------------

/-- Ordered five-tier epistemic evidence ladder. -/
inductive EvidenceTier where
  | unverified
  | anecdotal
  | empirical
  | mechanicallyVerified
  | multiKernelVerified

/-- Numeric rank embedding `EvidenceTier` strictly into `Nat`. -/
def tierRank : EvidenceTier → Nat
  | EvidenceTier.unverified => 0
  | EvidenceTier.anecdotal => 1
  | EvidenceTier.empirical => 2
  | EvidenceTier.mechanicallyVerified => 3
  | EvidenceTier.multiKernelVerified => 4

/-- Epistemic order: `a` is at most as strong as `b`. -/
def tierLe (a b : EvidenceTier) : Prop :=
  tierRank a ≤ tierRank b

/-- Structural `a ≤ b` test on `Nat`, zero axioms. -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natLeBool_true_iff (a b : Nat) : natLeBool a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => exact ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_succ_le_zero a' h)⟩
    | succ b' =>
      exact ⟨fun h => Nat.succ_le_succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.le_of_succ_le_succ h)⟩

private theorem natLeBool_false_iff (a b : Nat) : natLeBool a b = false ↔ b < a := by
  induction a generalizing b with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero b h)⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ a', fun _ => rfl⟩
    | succ b' =>
      exact ⟨fun h => Nat.succ_lt_succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.lt_of_succ_lt_succ h)⟩

/-- Greatest lower bound (weakest link) of two evidence tiers. -/
def tierMin (a b : EvidenceTier) : EvidenceTier :=
  match natLeBool (tierRank a) (tierRank b) with
  | true => a
  | false => b

/-- Least upper bound (stronger) of two evidence tiers. -/
def tierMax (a b : EvidenceTier) : EvidenceTier :=
  match natLeBool (tierRank a) (tierRank b) with
  | true => b
  | false => a

private def rankTier : Nat → EvidenceTier
  | 0 => EvidenceTier.unverified
  | 1 => EvidenceTier.anecdotal
  | 2 => EvidenceTier.empirical
  | 3 => EvidenceTier.mechanicallyVerified
  | _ => EvidenceTier.multiKernelVerified

private theorem rankTier_tierRank (a : EvidenceTier) : rankTier (tierRank a) = a := by
  cases a <;> rfl

private theorem tierRank_inj {a b : EvidenceTier} (h : tierRank a = tierRank b) : a = b :=
  Eq.trans (rankTier_tierRank a).symm (Eq.trans (congrArg rankTier h) (rankTier_tierRank b))

theorem tierLe_refl (a : EvidenceTier) : tierLe a a :=
  Nat.le_refl (tierRank a)

theorem tierLe_trans {a b c : EvidenceTier} (hab : tierLe a b) (hbc : tierLe b c) :
    tierLe a c :=
  Nat.le_trans hab hbc

theorem tierLe_antisymm {a b : EvidenceTier} (hab : tierLe a b) (hba : tierLe b a) :
    a = b :=
  tierRank_inj (Nat.le_antisymm hab hba)

theorem tierLe_total (a b : EvidenceTier) : tierLe a b ∨ tierLe b a := by
  cases h : natLeBool (tierRank a) (tierRank b) with
  | true => exact Or.inl ((natLeBool_true_iff _ _).mp h)
  | false => exact Or.inr (Nat.le_of_lt ((natLeBool_false_iff _ _).mp h))

theorem tierMin_le_left (a b : EvidenceTier) : tierLe (tierMin a b) a := by
  unfold tierMin
  cases h : natLeBool (tierRank a) (tierRank b) with
  | true => exact tierLe_refl a
  | false => exact Nat.le_of_lt ((natLeBool_false_iff _ _).mp h)

theorem tierMin_le_right (a b : EvidenceTier) : tierLe (tierMin a b) b := by
  unfold tierMin
  cases h : natLeBool (tierRank a) (tierRank b) with
  | true => exact (natLeBool_true_iff _ _).mp h
  | false => exact tierLe_refl b

theorem tierMin_glb {x a b : EvidenceTier} (ha : tierLe x a) (hb : tierLe x b) :
    tierLe x (tierMin a b) := by
  unfold tierMin
  cases natLeBool (tierRank a) (tierRank b) with
  | true => exact ha
  | false => exact hb

theorem tierMin_comm (a b : EvidenceTier) : tierMin a b = tierMin b a :=
  tierLe_antisymm
    (tierMin_glb (tierMin_le_right a b) (tierMin_le_left a b))
    (tierMin_glb (tierMin_le_right b a) (tierMin_le_left b a))

theorem tierMin_assoc (a b c : EvidenceTier) :
    tierMin (tierMin a b) c = tierMin a (tierMin b c) :=
  tierLe_antisymm
    (tierMin_glb
      (tierLe_trans (tierMin_le_left (tierMin a b) c) (tierMin_le_left a b))
      (tierMin_glb
        (tierLe_trans (tierMin_le_left (tierMin a b) c) (tierMin_le_right a b))
        (tierMin_le_right (tierMin a b) c)))
    (tierMin_glb
      (tierMin_glb
        (tierMin_le_left a (tierMin b c))
        (tierLe_trans (tierMin_le_right a (tierMin b c)) (tierMin_le_left b c)))
      (tierLe_trans (tierMin_le_right a (tierMin b c)) (tierMin_le_right b c)))

theorem tierMin_idem (a : EvidenceTier) : tierMin a a = a :=
  tierLe_antisymm (tierMin_le_left a a) (tierMin_glb (tierLe_refl a) (tierLe_refl a))

theorem tierMin_unverified_left (a : EvidenceTier) :
    tierMin EvidenceTier.unverified a = EvidenceTier.unverified :=
  rfl

theorem tierMin_multiKernel_left (a : EvidenceTier) :
    tierMin EvidenceTier.multiKernelVerified a = a := by
  cases a <;> rfl

theorem tierMin_mono {a₁ a₂ b₁ b₂ : EvidenceTier}
    (ha : tierLe a₁ a₂) (hb : tierLe b₁ b₂) :
    tierLe (tierMin a₁ b₁) (tierMin a₂ b₂) :=
  tierMin_glb
    (tierLe_trans (tierMin_le_left a₁ b₁) ha)
    (tierLe_trans (tierMin_le_right a₁ b₁) hb)

-------------------------------------------------------------------------------
-- 2. Weakest-premise compound claim derivation (anti-laundering)
-------------------------------------------------------------------------------

/-- Compound claim tier: weakest link across all premises and the claim's own tier. -/
def deriveTier : List EvidenceTier → EvidenceTier → EvidenceTier
  | [], claimTier => claimTier
  | p :: ps, claimTier => tierMin p (deriveTier ps claimTier)

theorem deriveTier_le_claim (ps : List EvidenceTier) (claimTier : EvidenceTier) :
    tierLe (deriveTier ps claimTier) claimTier := by
  induction ps with
  | nil => exact tierLe_refl claimTier
  | cons p rest ih => exact tierLe_trans (tierMin_le_right p (deriveTier rest claimTier)) ih

theorem deriveTier_le_premise (ps : List EvidenceTier) (claimTier p : EvidenceTier)
    (hmem : p ∈ ps) :
    tierLe (deriveTier ps claimTier) p := by
  induction ps with
  | nil => cases hmem
  | cons hd tl ih =>
    cases hmem with
    | head => exact tierMin_le_left p (deriveTier tl claimTier)
    | tail _ htl =>
      exact tierLe_trans (tierMin_le_right hd (deriveTier tl claimTier)) (ih htl)

theorem deriveTier_cons_le (p : EvidenceTier) (ps : List EvidenceTier) (claimTier : EvidenceTier) :
    tierLe (deriveTier (p :: ps) claimTier) (deriveTier ps claimTier) :=
  tierMin_le_right p (deriveTier ps claimTier)

theorem deriveTier_append_le_right (ps₁ ps₂ : List EvidenceTier) (claimTier : EvidenceTier) :
    tierLe (deriveTier (ps₁ ++ ps₂) claimTier) (deriveTier ps₂ claimTier) := by
  induction ps₁ with
  | nil => exact tierLe_refl (deriveTier ps₂ claimTier)
  | cons p rest ih =>
    exact tierLe_trans (tierMin_le_right p (deriveTier (rest ++ ps₂) claimTier)) ih

theorem unverified_premise_taints (ps : List EvidenceTier) (claimTier : EvidenceTier)
    (hmem : EvidenceTier.unverified ∈ ps) :
    deriveTier ps claimTier = EvidenceTier.unverified :=
  tierLe_antisymm
    (deriveTier_le_premise ps claimTier EvidenceTier.unverified hmem)
    (Nat.zero_le _)

private theorem eq_multiKernel_of_le (a : EvidenceTier)
    (h : tierLe EvidenceTier.multiKernelVerified a) :
    a = EvidenceTier.multiKernelVerified := by
  cases a with
  | multiKernelVerified => rfl
  | unverified => exact False.elim (Nat.not_succ_le_zero 3 h)
  | anecdotal => exact False.elim (Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ h))
  | empirical =>
    exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
  | mechanicallyVerified =>
    exact False.elim (Nat.not_succ_le_zero 0
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

/-- Reaching `multiKernelVerified` on a compound claim requires both the claim
    and every premise to be `multiKernelVerified`. -/
theorem deriveTier_multiKernel_requires_all (ps : List EvidenceTier) (claimTier : EvidenceTier)
    (h : deriveTier ps claimTier = EvidenceTier.multiKernelVerified) :
    claimTier = EvidenceTier.multiKernelVerified ∧
      ∀ p, p ∈ ps → p = EvidenceTier.multiKernelVerified := by
  constructor
  · have hle : tierLe EvidenceTier.multiKernelVerified claimTier := by
      rw [← h]
      exact deriveTier_le_claim ps claimTier
    exact eq_multiKernel_of_le claimTier hle
  · intro p hmem
    have hle : tierLe EvidenceTier.multiKernelVerified p := by
      rw [← h]
      exact deriveTier_le_premise ps claimTier p hmem
    exact eq_multiKernel_of_le p hle

-------------------------------------------------------------------------------
-- 3. Witness-gated promotion & monotone demotion
-------------------------------------------------------------------------------

/-- Verification witness attempting to elevate a claim to `targetTier`. -/
structure Witness where
  isVerified : Bool
  targetTier : EvidenceTier

/-- Promote `current` to at most `tierMax current w.targetTier` only if `w.isVerified = true`. -/
def promoteWithWitness (current : EvidenceTier) (w : Witness) : EvidenceTier :=
  match w.isVerified with
  | true => tierMax current w.targetTier
  | false => current

/-- Cap an evidence tier at a lower ceiling when counterevidence or downgrade occurs. -/
def demote (current ceiling : EvidenceTier) : EvidenceTier :=
  tierMin current ceiling

theorem promote_without_witness_noop (current : EvidenceTier) (w : Witness)
    (hunv : w.isVerified = false) :
    promoteWithWitness current w = current := by
  unfold promoteWithWitness
  rw [hunv]

theorem tierMax_ge_left (a b : EvidenceTier) : tierLe a (tierMax a b) := by
  unfold tierMax
  cases h : natLeBool (tierRank a) (tierRank b) with
  | true => exact (natLeBool_true_iff _ _).mp h
  | false => exact tierLe_refl a

theorem promote_never_demotes (current : EvidenceTier) (w : Witness) :
    tierLe current (promoteWithWitness current w) := by
  unfold promoteWithWitness
  cases w.isVerified with
  | true => exact tierMax_ge_left current w.targetTier
  | false => exact tierLe_refl current

theorem promote_bounded_by_max (current : EvidenceTier) (w : Witness) :
    tierLe (promoteWithWitness current w) (tierMax current w.targetTier) := by
  unfold promoteWithWitness
  cases w.isVerified with
  | true => exact tierLe_refl (tierMax current w.targetTier)
  | false => exact tierMax_ge_left current w.targetTier

theorem demote_never_promotes (current ceiling : EvidenceTier) :
    tierLe (demote current ceiling) current :=
  tierMin_le_left current ceiling

theorem demote_bounded_by_ceiling (current ceiling : EvidenceTier) :
    tierLe (demote current ceiling) ceiling :=
  tierMin_le_right current ceiling

-------------------------------------------------------------------------------
-- 4. Strictly ranked justification-graph acyclicity
-------------------------------------------------------------------------------

/-- Grounded claim graph where every direct justification edge strictly raises rank. -/
structure ClaimGraph where
  rank : Nat → Nat
  edge : Nat → Nat → Prop
  rank_increasing : ∀ u v, edge u v → rank u < rank v

/-- Transitive justification dependency (`u` directly or indirectly justifies `v`). -/
inductive DependsOn (g : ClaimGraph) : Nat → Nat → Prop where
  | single {u v : Nat} : g.edge u v → DependsOn g u v
  | step {u v w : Nat} : g.edge u v → DependsOn g v w → DependsOn g u w

theorem dependsOn_rank_lt (g : ClaimGraph) {u v : Nat} (h : DependsOn g u v) :
    g.rank u < g.rank v := by
  induction h with
  | single he => exact g.rank_increasing _ _ he
  | step he _ ih => exact Nat.lt_trans (g.rank_increasing _ _ he) ih

/-- No claim in a grounded justification graph can circularly justify itself. -/
theorem no_circular_justification (g : ClaimGraph) (u : Nat) :
    ¬ DependsOn g u u := fun h =>
  Nat.lt_irrefl (g.rank u) (dependsOn_rank_lt g h)

/-- No two claims in a grounded justification graph can mutually justify each other. -/
theorem no_mutual_justification (g : ClaimGraph) {u v : Nat}
    (huv : DependsOn g u v) (hvu : DependsOn g v u) : False :=
  Nat.lt_irrefl (g.rank u) (Nat.lt_trans (dependsOn_rank_lt g huv) (dependsOn_rank_lt g hvu))

end HummblFormalization.EpistemicTierExhibit
