import Init

/-!
# Trust adjustment and authority sweep exhibit — non-escalating penalties (K3) and expiry sweeps (K6)

Formalization exhibit for HUMMBL primitives **P36 `TrustAdjuster` (K3)** and
**P34 `AuthoritySweeper` (K6)** (`MISSION.md`: "governance *when stated as
theorems*"). Models violation-driven trust-tier reductions on a five-level
trust lattice (proving strict monotone non-escalation and immediate revocation
on critical violations) alongside a callable authority-grant sweeper (proving
complete removal of expired grants, non-collateral preservation of valid
grants, idempotency, and time monotonicity).

## Main results

1. **Violation-driven trust reduction (K3 / P36)**:
   * `adjustTrust_monotone_nonincreasing`: every violation adjustment keeps the
     trust rank at or below its prior level (never self-promotes).
   * `adjustTrust_critical_revokes`: any `critical` violation collapses any
     trust tier immediately to `revoked`.
   * `adjustTrust_revoked_absorbing`: once `revoked`, further violations leave
     the tier `revoked`.
   * `applyViolations_nonincreasing`: across any finite sequence of violations,
     trust rank can only stay equal or decrease.
   * `applyViolations_with_critical_revokes`: any violation sequence containing
     a `critical` violation ends at `revoked`.
2. **Expired authority grant sweeper (K6 / P34)**:
   * `sweepExpired_removes_all_expired`: no grant surviving `sweepExpired now`
     has `expiresAt ≤ now` or `revoked = true`.
   * `sweepExpired_preserves_active`: every non-revoked grant with
     `now < expiresAt` is preserved by `sweepExpired now`.
   * `sweepExpired_idempotent`: running the sweep twice at the same timestamp
     yields the exact same surviving list as running it once.
   * `sweepExpired_monotone_time`: if `t₁ ≤ t₂`, every grant surviving at `t₂`
     also survives at `t₁` (advancing time never resurrects expired grants).
   * `sweepExpired_length_le`: sweeping never creates new authority grants.

## What this is NOT

* Not a model of trust promotion (`IdentityEngine`'s separate operator-gated
  promotion path is intentionally excluded here).
* Not a background scheduler or clock synchronization proof (P34 is explicitly
  callable, not scheduled).
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.TrustSweepExhibit

-------------------------------------------------------------------------------
-- 1. K3 / P36 TrustAdjuster (violation-driven reduction only)
-------------------------------------------------------------------------------

/-- Five-level agent trust lattice ordered from `revoked` (0) to `elevated` (4). -/
inductive TrustTier where
  | revoked
  | untrusted
  | provisional
  | standard
  | elevated
  deriving DecidableEq, Repr

/-- Numeric rank of a trust tier. -/
def tierRank : TrustTier → Nat
  | .revoked => 0
  | .untrusted => 1
  | .provisional => 2
  | .standard => 3
  | .elevated => 4

/-- Map a rank back to `TrustTier` (saturating at `elevated`). -/
def tierOfRank : Nat → TrustTier
  | 0 => .revoked
  | 1 => .untrusted
  | 2 => .provisional
  | 3 => .standard
  | _ => .elevated

/-- Compliance violation severity levels (`PRIMITIVES.md` P36). -/
inductive ViolationSeverity where
  | low
  | medium
  | high
  | critical
  deriving DecidableEq, Repr

/-- Tier penalty by severity: low=1, medium=2, high=3, critical=full revocation. -/
def adjustTrust (t : TrustTier) : ViolationSeverity → TrustTier
  | .low => tierOfRank (tierRank t - 1)
  | .medium => tierOfRank (tierRank t - 2)
  | .high => tierOfRank (tierRank t - 3)
  | .critical => .revoked

/-- Apply a finite list of compliance violations sequentially. -/
def applyViolations : List ViolationSeverity → TrustTier → TrustTier
  | [], t => t
  | sev :: rest, t => applyViolations rest (adjustTrust t sev)

theorem adjustTrust_monotone_nonincreasing (t : TrustTier) (sev : ViolationSeverity) :
    tierRank (adjustTrust t sev) ≤ tierRank t := by
  cases t <;> cases sev <;> decide

theorem adjustTrust_critical_revokes (t : TrustTier) :
    adjustTrust t .critical = .revoked :=
  rfl

theorem adjustTrust_revoked_absorbing (sev : ViolationSeverity) :
    adjustTrust .revoked sev = .revoked := by
  cases sev <;> rfl

theorem applyViolations_nonincreasing (vs : List ViolationSeverity) (t : TrustTier) :
    tierRank (applyViolations vs t) ≤ tierRank t := by
  induction vs generalizing t with
  | nil => exact Nat.le_refl _
  | cons sev rest ih =>
    exact Nat.le_trans (ih (adjustTrust t sev)) (adjustTrust_monotone_nonincreasing t sev)

theorem applyViolations_revoked_absorbing (vs : List ViolationSeverity) :
    applyViolations vs .revoked = .revoked := by
  induction vs with
  | nil => rfl
  | cons sev rest ih =>
    change applyViolations rest (adjustTrust .revoked sev) = .revoked
    rw [adjustTrust_revoked_absorbing]
    exact ih

theorem applyViolations_with_critical_revokes (vs : List ViolationSeverity)
    (t : TrustTier) (hcrit : ViolationSeverity.critical ∈ vs) :
    applyViolations vs t = .revoked := by
  induction vs generalizing t with
  | nil => cases hcrit
  | cons sev rest ih =>
    cases List.mem_cons.mp hcrit with
    | inl heq =>
      cases heq
      exact applyViolations_revoked_absorbing rest
    | inr htail =>
      exact ih (adjustTrust t sev) htail

-------------------------------------------------------------------------------
-- 2. K6 / P34 AuthoritySweeper
-------------------------------------------------------------------------------

/-- A time-bounded authority grant subject to periodic expiry sweeps. -/
structure AuthorityGrant where
  grantId : Nat
  expiresAt : Nat
  revoked : Bool
  deriving DecidableEq, Repr

/-- Whether a grant remains active (unrevoked and strictly before expiry) at `now`. -/
def grantActiveAt (now : Nat) (g : AuthorityGrant) : Bool :=
  !g.revoked && decide (now < g.expiresAt)

/-- Remove all revoked or expired (`expiresAt ≤ now`) grants. -/
def sweepExpired (now : Nat) : List AuthorityGrant → List AuthorityGrant
  | [] => []
  | g :: rest =>
    if grantActiveAt now g then g :: sweepExpired now rest else sweepExpired now rest

theorem sweepExpired_mem_iff (now : Nat) (grants : List AuthorityGrant)
    (g : AuthorityGrant) :
    g ∈ sweepExpired now grants ↔ g ∈ grants ∧ grantActiveAt now g = true := by
  induction grants with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨h, _⟩; cases h
  | cons hd tl ih =>
    simp only [sweepExpired]
    split
    · rename_i hact
      constructor
      · intro hmem
        cases List.mem_cons.mp hmem with
        | inl heq =>
          cases heq
          exact ⟨List.mem_cons.mpr (Or.inl rfl), hact⟩
        | inr htl =>
          have ⟨hm, ha⟩ := ih.mp htl
          exact ⟨List.mem_cons.mpr (Or.inr hm), ha⟩
      · intro ⟨hmem, hga⟩
        cases List.mem_cons.mp hmem with
        | inl heq =>
          cases heq
          exact List.mem_cons.mpr (Or.inl rfl)
        | inr htl =>
          exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨htl, hga⟩))
    · rename_i hnot
      constructor
      · intro hmem
        have ⟨hm, ha⟩ := ih.mp hmem
        exact ⟨List.mem_cons.mpr (Or.inr hm), ha⟩
      · intro ⟨hmem, hga⟩
        cases List.mem_cons.mp hmem with
        | inl heq =>
          cases heq
          exact False.elim (hnot hga)
        | inr htl =>
          exact ih.mpr ⟨htl, hga⟩

/-- No expired (`expiresAt ≤ now`) or revoked grant survives `sweepExpired now`. -/
theorem sweepExpired_removes_all_expired (now : Nat) (grants : List AuthorityGrant)
    (g : AuthorityGrant) (hmem : g ∈ sweepExpired now grants) :
    g.revoked = false ∧ now < g.expiresAt := by
  have hact := ((sweepExpired_mem_iff now grants g).mp hmem).2
  unfold grantActiveAt at hact
  cases hr : g.revoked with
  | true =>
    rw [hr] at hact
    exact Bool.noConfusion hact
  | false =>
    rw [hr] at hact
    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hact
    exact ⟨rfl, hact⟩

/-- Every unrevoked, unexpired grant in `grants` is preserved by `sweepExpired now`. -/
theorem sweepExpired_preserves_active (now : Nat) (grants : List AuthorityGrant)
    (g : AuthorityGrant) (hmem : g ∈ grants)
    (hrev : g.revoked = false) (hfresh : now < g.expiresAt) :
    g ∈ sweepExpired now grants := by
  apply (sweepExpired_mem_iff now grants g).mpr
  refine ⟨hmem, ?_⟩
  unfold grantActiveAt
  rw [hrev]
  simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
  exact hfresh

/-- Sweeping twice at the same timestamp equals sweeping once. -/
theorem sweepExpired_idempotent (now : Nat) (grants : List AuthorityGrant) :
    sweepExpired now (sweepExpired now grants) = sweepExpired now grants := by
  induction grants with
  | nil => rfl
  | cons hd tl ih =>
    simp only [sweepExpired]
    split
    · rename_i hact
      simp only [sweepExpired, hact, ↓reduceIte, ih]
    · exact ih

/-- Time monotonicity: advancing time `t₁ ≤ t₂` never resurrects grants
    removed at `t₁`. -/
theorem sweepExpired_monotone_time {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (grants : List AuthorityGrant) (g : AuthorityGrant)
    (hmem : g ∈ sweepExpired t₂ grants) :
    g ∈ sweepExpired t₁ grants := by
  have ⟨horig, hact₂⟩ := (sweepExpired_mem_iff t₂ grants g).mp hmem
  have ⟨hrev, hlt₂⟩ := sweepExpired_removes_all_expired t₂ grants g hmem
  exact sweepExpired_preserves_active t₁ grants g horig hrev (Nat.lt_of_le_of_lt hle hlt₂)

/-- Sweeping never increases the number of authority grants. -/
theorem sweepExpired_length_le (now : Nat) (grants : List AuthorityGrant) :
    (sweepExpired now grants).length ≤ grants.length := by
  induction grants with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [sweepExpired]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_trans ih (Nat.le_succ _)

end HummblFormalization.TrustSweepExhibit
