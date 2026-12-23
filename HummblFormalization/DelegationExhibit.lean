import Init

/-!
# Delegation exhibit — capability attenuation, non-escalation, depth bounds, and kill-switch safety

Formalization exhibit for HUMMBL agency and bounded delegation (`MISSION.md`:
"agency" and "governance *when stated as theorems*"). Models decidable
capability scopes (`Scope Act := Act → Bool`), meet-semilattice attenuation,
multi-hop delegation chains (`DelegationLink`), strict delegation-depth
termination, transitive link revocation, and fail-closed kill-switch dominance.

## Main results

1. **Capability scope semilattice**: `SubScope` is a preorder (`subScope_refl`,
   `subScope_trans`) bounded by `emptyScope` and `fullScope`; `attenuate` is
   the exact meet (`attenuate_sub_left`, `attenuate_sub_right`,
   `attenuate_greatest`), satisfies pointwise commutativity, associativity, and
   idempotence (`attenuate_comm_at`, `attenuate_assoc_at`, `attenuate_idem_at`),
   and is monotone in both arguments (`attenuate_mono`).
2. **Transitive non-escalation & revocation soundness**:
   * Across any finite delegation chain, `effectiveScope root chain` never
     exceeds `root` (`chain_non_escalation`) and is bounded by every link's
     requested scope (`chain_bounded_by_every_link`).
   * Appending links can only attenuate authority (`append_chain_attenuates`).
   * Revoking any link anywhere in a chain collapses downstream authority to
     `emptyScope` (`revoked_link_zeros_chain`).
   * When `killSwitch = true`, `authorized` returns `false` for every action
     regardless of root scope or chain (`killSwitch_halts_all`); authorization
     always implies `killSwitch = false` and root permission
     (`authorized_implies_root`).
3. **Strict depth termination**: any chain obeying `ValidDepthChain d` has
   length `≤ d` (`validDepthChain_length_le`), no nonempty chain satisfies
   `ValidDepthChain 0` (`zero_depth_forbids_subdelegation`), and no valid chain
   can exceed its root depth (`no_chain_exceeding_depth`).
4. **Concrete escalation-refutation witness**: on `Action` (`read`, `edit`,
   `merge`, `forcePush`), a two-hop chain whose second delegate requests
   `fullScope` retains `read` (`twoHop_permits_read`), fails to escalate to
   `merge` (`twoHop_blocks_escalation_merge`), loses `read` upon intermediate
   revocation (`twoHop_revoked_blocks_read`), and satisfies `ValidDepthChain 2`
   (`twoHop_valid_depth`).

## What this is NOT

* Not cryptographic bearer tokens (macaroons/UCANs), wall-clock TTL expiry, or
  runtime permission enforcement inside any sibling Python/TypeScript service.
* Not a check of delegation provenance (that each link's `grantor` matches the
  previous link's `grantee` starting from the root holder) or depth validity
  inside `effectiveScope`/`authorized`: `authorized` reads only `killSwitch`,
  `revoked`, and `requested` scopes, treating chain provenance and
  `ValidDepthChain` as separate external preconditions.
* Not a formalization of multi-agent utility optimization or economic agency.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.DelegationExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom boolean helpers
-------------------------------------------------------------------------------

private theorem bool_and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => Bool.noConfusion h, fun ⟨ha, _⟩ => Bool.noConfusion ha⟩
  | true =>
    cases b with
    | false => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hb⟩ => Bool.noConfusion hb⟩
    | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

-------------------------------------------------------------------------------
-- 1. Capability scopes & meet-semilattice attenuation
-------------------------------------------------------------------------------

/-- Decidable capability scope over action type `Act`. -/
abbrev Scope (Act : Type) := Act → Bool

/-- Empty capability scope permitting no actions. -/
def emptyScope {Act : Type} : Scope Act := fun _ => false

/-- Universal capability scope permitting all actions. -/
def fullScope {Act : Type} : Scope Act := fun _ => true

/-- Scope containment: `s₁ ⊆ s₂` when every action permitted by `s₁` is permitted by `s₂`. -/
def SubScope {Act : Type} (s₁ s₂ : Scope Act) : Prop :=
  ∀ a, s₁ a = true → s₂ a = true

/-- Scope attenuation (intersection): permits an action iff both scopes permit it. -/
def attenuate {Act : Type} (s₁ s₂ : Scope Act) : Scope Act :=
  fun a => s₁ a && s₂ a

theorem subScope_refl {Act : Type} (s : Scope Act) : SubScope s s :=
  fun _ h => h

theorem subScope_trans {Act : Type} {s₁ s₂ s₃ : Scope Act}
    (h₁₂ : SubScope s₁ s₂) (h₂₃ : SubScope s₂ s₃) : SubScope s₁ s₃ :=
  fun a ha => h₂₃ a (h₁₂ a ha)

theorem emptyScope_sub {Act : Type} (s : Scope Act) : SubScope emptyScope s :=
  fun _ h => Bool.noConfusion h

theorem sub_fullScope {Act : Type} (s : Scope Act) : SubScope s fullScope :=
  fun _ _ => rfl

theorem attenuate_sub_left {Act : Type} (s₁ s₂ : Scope Act) :
    SubScope (attenuate s₁ s₂) s₁ :=
  fun a ha => ((bool_and_true_iff (s₁ a) (s₂ a)).mp ha).1

theorem attenuate_sub_right {Act : Type} (s₁ s₂ : Scope Act) :
    SubScope (attenuate s₁ s₂) s₂ :=
  fun a ha => ((bool_and_true_iff (s₁ a) (s₂ a)).mp ha).2

theorem attenuate_greatest {Act : Type} {k s₁ s₂ : Scope Act}
    (h₁ : SubScope k s₁) (h₂ : SubScope k s₂) :
    SubScope k (attenuate s₁ s₂) :=
  fun a ha => (bool_and_true_iff (s₁ a) (s₂ a)).mpr ⟨h₁ a ha, h₂ a ha⟩

theorem attenuate_comm_at {Act : Type} (s₁ s₂ : Scope Act) (a : Act) :
    attenuate s₁ s₂ a = attenuate s₂ s₁ a := by
  unfold attenuate
  cases s₁ a <;> cases s₂ a <;> rfl

theorem attenuate_assoc_at {Act : Type} (s₁ s₂ s₃ : Scope Act) (a : Act) :
    attenuate (attenuate s₁ s₂) s₃ a = attenuate s₁ (attenuate s₂ s₃) a := by
  unfold attenuate
  cases s₁ a <;> cases s₂ a <;> cases s₃ a <;> rfl

theorem attenuate_idem_at {Act : Type} (s : Scope Act) (a : Act) :
    attenuate s s a = s a := by
  unfold attenuate
  cases s a <;> rfl

theorem attenuate_mono {Act : Type} {s₁ s₂ t₁ t₂ : Scope Act}
    (h₁ : SubScope s₁ t₁) (h₂ : SubScope s₂ t₂) :
    SubScope (attenuate s₁ s₂) (attenuate t₁ t₂) :=
  attenuate_greatest
    (subScope_trans (attenuate_sub_left s₁ s₂) h₁)
    (subScope_trans (attenuate_sub_right s₁ s₂) h₂)

-------------------------------------------------------------------------------
-- 2. Delegation chains, non-escalation, revocation & kill-switch
-------------------------------------------------------------------------------

/-- A single hop in a capability-bounded delegation chain. -/
structure DelegationLink (Act : Type) where
  grantor : Nat
  grantee : Nat
  requested : Scope Act
  depth : Nat
  revoked : Bool

/-- Compute the attenuated effective scope across a delegation chain starting from `root`. -/
def effectiveScope {Act : Type} (root : Scope Act) : List (DelegationLink Act) → Scope Act
  | [] => root
  | l :: ls =>
    match l.revoked with
    | true => emptyScope
    | false => effectiveScope (attenuate root l.requested) ls

/-- Final fail-closed action authorization combining kill-switch and attenuated
    delegation scopes. Evaluates `killSwitch`, `revoked`, and `requested` only;
    delegation provenance (`grantor`/`grantee` connectedness) and depth bounds
    (`ValidDepthChain`) are separate external preconditions. -/
def authorized {Act : Type} (killSwitch : Bool) (root : Scope Act)
    (chain : List (DelegationLink Act)) (a : Act) : Bool :=
  match killSwitch with
  | true => false
  | false => effectiveScope root chain a

theorem effectiveScope_mono {Act : Type} {r₁ r₂ : Scope Act}
    (hsub : SubScope r₁ r₂) (chain : List (DelegationLink Act)) :
    SubScope (effectiveScope r₁ chain) (effectiveScope r₂ chain) := by
  induction chain generalizing r₁ r₂ with
  | nil => exact hsub
  | cons l ls ih =>
    unfold effectiveScope
    cases l.revoked with
    | true => exact subScope_refl emptyScope
    | false => exact ih (attenuate_mono hsub (subScope_refl l.requested))

/-- Fundamental non-escalation theorem: no delegation chain of any length can
    ever authorize an action outside `root`. -/
theorem chain_non_escalation {Act : Type} (root : Scope Act)
    (chain : List (DelegationLink Act)) :
    SubScope (effectiveScope root chain) root := by
  induction chain generalizing root with
  | nil => exact subScope_refl root
  | cons l ls ih =>
    unfold effectiveScope
    cases l.revoked with
    | true => exact emptyScope_sub root
    | false =>
      exact subScope_trans (ih (attenuate root l.requested)) (attenuate_sub_left root l.requested)

theorem effectiveScope_empty_root {Act : Type} (chain : List (DelegationLink Act)) (a : Act) :
    effectiveScope (emptyScope : Scope Act) chain a = false := by
  cases h : effectiveScope (emptyScope : Scope Act) chain a with
  | false => rfl
  | true => exact Bool.noConfusion (chain_non_escalation emptyScope chain a h)

/-- Effective scope is bounded by every link's requested scope along the chain. -/
theorem chain_bounded_by_every_link {Act : Type} (root : Scope Act)
    (chain : List (DelegationLink Act)) (l : DelegationLink Act) (hmem : l ∈ chain) :
    SubScope (effectiveScope root chain) l.requested := by
  induction chain generalizing root with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold effectiveScope
    cases hd.revoked with
    | true => exact emptyScope_sub l.requested
    | false =>
      cases hmem with
      | head =>
        exact subScope_trans (chain_non_escalation (attenuate root l.requested) tl)
          (attenuate_sub_right root l.requested)
      | tail _ htl =>
        exact ih (attenuate root hd.requested) htl

/-- Transitive revocation soundness: if any link in `chain` is revoked, effective
    authority collapses to `false` for every action. -/
theorem revoked_link_zeros_chain {Act : Type} (root : Scope Act)
    (chain : List (DelegationLink Act)) (l : DelegationLink Act)
    (hmem : l ∈ chain) (hrev : l.revoked = true) (a : Act) :
    effectiveScope root chain a = false := by
  induction chain generalizing root with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold effectiveScope
    cases hhd : hd.revoked with
    | true => rfl
    | false =>
      cases hmem with
      | head =>
        rw [hrev] at hhd
        exact Bool.noConfusion hhd
      | tail _ htl =>
        exact ih (attenuate root hd.requested) htl

/-- Extending a delegation chain can only attenuate authority, never widen it. -/
theorem append_chain_attenuates {Act : Type} (root : Scope Act)
    (c₁ c₂ : List (DelegationLink Act)) :
    SubScope (effectiveScope root (c₁ ++ c₂)) (effectiveScope root c₁) := by
  induction c₁ generalizing root with
  | nil => exact chain_non_escalation root c₂
  | cons l ls ih =>
    change SubScope (effectiveScope root (l :: (ls ++ c₂))) (effectiveScope root (l :: ls))
    unfold effectiveScope
    cases l.revoked with
    | true => exact subScope_refl emptyScope
    | false => exact ih (attenuate root l.requested)

/-- Fail-closed kill-switch dominance: when engaged, every action is denied. -/
theorem killSwitch_halts_all {Act : Type} (root : Scope Act)
    (chain : List (DelegationLink Act)) (a : Act) :
    authorized true root chain a = false :=
  rfl

/-- Authorization implies both an unengaged kill switch and root permission. -/
theorem authorized_implies_root {Act : Type} (ks : Bool) (root : Scope Act)
    (chain : List (DelegationLink Act)) (a : Act)
    (hauth : authorized ks root chain a = true) :
    ks = false ∧ root a = true := by
  unfold authorized at hauth
  cases ks with
  | true => exact Bool.noConfusion hauth
  | false => exact ⟨rfl, chain_non_escalation root chain a hauth⟩

-------------------------------------------------------------------------------
-- 3. Strict delegation-depth termination
-------------------------------------------------------------------------------

/-- Inductive well-foundedness invariant requiring each hop to strictly decrease depth. -/
def ValidDepthChain {Act : Type} : Nat → List (DelegationLink Act) → Prop
  | _, [] => True
  | d, l :: ls => l.depth < d ∧ ValidDepthChain l.depth ls

/-- Any strictly depth-decreasing chain starting from root depth `d` has length `≤ d`. -/
theorem validDepthChain_length_le {Act : Type} (d : Nat)
    (chain : List (DelegationLink Act)) (h : ValidDepthChain d chain) :
    chain.length ≤ d := by
  induction chain generalizing d with
  | nil => exact Nat.zero_le d
  | cons l ls ih =>
    rcases h with ⟨hlt, hrest⟩
    have hlen : ls.length ≤ l.depth := ih l.depth hrest
    exact Nat.le_trans (Nat.succ_le_succ hlen) hlt

/-- No nonempty delegation chain satisfies `ValidDepthChain 0`. -/
theorem zero_depth_forbids_subdelegation {Act : Type}
    (l : DelegationLink Act) (ls : List (DelegationLink Act)) :
    ¬ ValidDepthChain 0 (l :: ls) := by
  intro ⟨hlt, _⟩
  exact Nat.not_lt_zero l.depth hlt

/-- No valid depth-bounded chain can exceed its root depth budget `d`. -/
theorem no_chain_exceeding_depth {Act : Type} (d : Nat)
    (chain : List (DelegationLink Act)) (hgt : d < chain.length) :
    ¬ ValidDepthChain d chain :=
  fun hval => Nat.not_le_of_gt hgt (validDepthChain_length_le d chain hval)

-------------------------------------------------------------------------------
-- 4. Concrete multi-hop escalation-refutation & revocation witness
-------------------------------------------------------------------------------

/-- Minimal repository-action alphabet for the concrete exhibit. -/
inductive Action where
  | read
  | edit
  | merge
  | forcePush

/-- Root grant allowing `read` and `edit`, excluding `merge` and `forcePush`. -/
def readAndEdit : Scope Action
  | Action.read => true
  | Action.edit => true
  | Action.merge => false
  | Action.forcePush => false

/-- Two-hop chain whose second delegate attempts to request `fullScope`. -/
def twoHopChain : List (DelegationLink Action) :=
  [ ⟨0, 1, readAndEdit, 1, false⟩,
    ⟨1, 2, fullScope, 0, false⟩ ]

/-- Same two-hop chain with the first link revoked. -/
def twoHopRevoked : List (DelegationLink Action) :=
  [ ⟨0, 1, readAndEdit, 1, true⟩,
    ⟨1, 2, fullScope, 0, false⟩ ]

theorem twoHop_permits_read :
    authorized false readAndEdit twoHopChain Action.read = true :=
  rfl

/-- Second delegate's `fullScope` request cannot escalate to `merge`. -/
theorem twoHop_blocks_escalation_merge :
    authorized false readAndEdit twoHopChain Action.merge = false :=
  rfl

/-- Revoking the intermediate link blocks even root-permitted `read`. -/
theorem twoHop_revoked_blocks_read :
    authorized false readAndEdit twoHopRevoked Action.read = false :=
  rfl

theorem twoHop_valid_depth : ValidDepthChain 2 twoHopChain :=
  ⟨Nat.lt_succ_self 1, ⟨Nat.lt_succ_self 0, trivial⟩⟩

end HummblFormalization.DelegationExhibit
