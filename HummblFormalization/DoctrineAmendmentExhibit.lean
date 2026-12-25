import Init

/-!
# Doctrine amendment and canon promotion exhibit — six-level lattice (P27) and multi-signal D7 gate (P38)

Formalization exhibit for HUMMBL primitives **P27 `CanonRegistry` (D5)** and
**P38 `DoctrineAmendment` (D7)** (`MISSION.md`: "governance *when stated as
theorems*"). Models the six-level canon promotion lattice
(`draft → reviewed → validated → adopted → canonical → deprecated`) matching
the shipped `CanonRegistry.validate_transition`: strict single-step forward
promotion with `canonical` terminal for promotion, plus a separate deprecation
branch reachable from any non-deprecated level (`deprecated` itself terminal),
and the multi-signal D7
invariant-surface amendment gate requiring operator approval and a recorded
receipt whenever **any** of three detection signals fires (field-triggered,
content-based, or path-based).

## Main results

1. **Six-level canon promotion lattice (P27 / D5)**:
   * `nextCanonLevel` advances by exactly one rank from `draft` through
     `adopted` to `canonical`; `canonical` and `deprecated` have no forward
     successor (`deprecated_is_terminal`).
   * `isValidStep` mirrors `CanonRegistry.validate_transition`: same-level
     transitions are rejected, `deprecated` is reachable from any
     non-deprecated level (`deprecation_allowed_from_any_level`), and every
     other legal step is the single forward successor.
   * `validPromotion_step_one`: every legal non-deprecation promotion increases
     `canonRank` by exactly 1 — skip-promotions such as `draft → canonical` are
     rejected (`skip_promotion_rejected`).
   * `promote_never_demotes`: valid promotions never decrease `canonRank`.
   * `no_auto_promotion_without_operator`: any promotion lacking
     `operatorApproved = true` is blocked (`promoteCanon` returns `none`).
2. **Multi-signal D7 invariant-surface gate (P38 / D7)**:
   * `isInvariantAmendment_true_iff`: an artifact is classified as an invariant
     amendment iff at least one of the three detection signals fires
     (`hasAmendmentField ∨ hasInvariantContent ∨ targetsInvariantPath`).
   * `d7_blocks_ungated_field`, `d7_blocks_ungated_content`, and
     `d7_blocks_ungated_path`: omitting `amendment_type` cannot bypass D7 when
     either content-based or path-based signals match — every invariant
     amendment missing either `operatorApproved` or `receiptRecorded` is
     strictly blocked (`promoteCanon` returns `none`).
   * `d7_admits_fully_gated_amendment`: an invariant amendment carrying both
     `operatorApproved = true` and `receiptRecorded = true` advances one level
     (non-vacuity witness).
   * **Limit (`single_signal_detector_bypassed_by_content_or_path`)**:
     concrete witness showing that a naive field-only D7 detector fails to
     flag a path-targeting invariant amendment that the 3-signal detector
     catches.

## What this is NOT

* Not a formalization of git diff parsing, AST scanning, or regex surface
  matching inside `DoctrineEngine.promote()` in `hummbl-io/oss`.
* Not a cryptographic proof of operator identity or receipt signature validity.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.DoctrineAmendmentExhibit

-------------------------------------------------------------------------------
-- 1. P27 CanonRegistry six-level promotion lattice
-------------------------------------------------------------------------------

/-- Six canonical maturity levels (`PRIMITIVES.md` P27). -/
inductive CanonLevel where
  | draft
  | reviewed
  | validated
  | adopted
  | canonical
  | deprecated
  deriving DecidableEq, Repr

/-- Ordinal rank of each canon level. -/
def canonRank : CanonLevel → Nat
  | .draft => 0
  | .reviewed => 1
  | .validated => 2
  | .adopted => 3
  | .canonical => 4
  | .deprecated => 5

/-- Strict single-step forward promotion transition. Mirrors
    `_FORWARD_TRANSITIONS` in `canon_registry.py`: `canonical` has no forward
    successor; `deprecated` is reached only through the deprecation branch of
    `isValidStep`, not through `nextCanonLevel`. -/
def nextCanonLevel : CanonLevel → Option CanonLevel
  | .draft => some .reviewed
  | .reviewed => some .validated
  | .validated => some .adopted
  | .adopted => some .canonical
  | .canonical => none
  | .deprecated => none

/-- Check whether transitioning from `cur` to `target` is legal, mirroring
    `CanonRegistry.validate_transition`: same-level transitions are rejected,
    `deprecated` is reachable from any non-deprecated level, and every other
    step must be the single forward successor (no skip-promotions, no
    demotions, `deprecated` terminal). -/
def isValidStep (cur target : CanonLevel) : Bool :=
  if decide (cur = target) then false
  else if decide (target = .deprecated) then decide (cur ≠ .deprecated)
  else match nextCanonLevel cur with
    | some nxt => decide (nxt = target)
    | none => false

theorem deprecated_is_terminal (target : CanonLevel) :
    isValidStep .deprecated target = false := by
  cases target <;> rfl

/-- Deprecation is reachable from every non-deprecated level, matching the
    shipped `CanonRegistry` ("Deprecation can occur from any level"). -/
theorem deprecation_allowed_from_any_level :
    isValidStep .draft .deprecated = true ∧
    isValidStep .reviewed .deprecated = true ∧
    isValidStep .validated .deprecated = true ∧
    isValidStep .adopted .deprecated = true ∧
    isValidStep .canonical .deprecated = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem validPromotion_step_one (cur target : CanonLevel)
    (ht : target ≠ .deprecated)
    (h : isValidStep cur target = true) :
    canonRank target = canonRank cur + 1 := by
  cases cur <;> cases target <;>
    simp [isValidStep, nextCanonLevel, canonRank] at h ht ⊢ <;> omega

theorem skip_promotion_rejected :
    isValidStep .draft .canonical = false ∧
    isValidStep .draft .validated = false ∧
    isValidStep .reviewed .adopted = false :=
  ⟨rfl, rfl, rfl⟩

theorem promote_never_demotes (cur target : CanonLevel)
    (h : isValidStep cur target = true) :
    canonRank cur ≤ canonRank target := by
  cases cur <;> cases target <;>
    simp [isValidStep, nextCanonLevel, canonRank] at h ⊢ <;> omega

-------------------------------------------------------------------------------
-- 2. P38 / D7 Multi-signal invariant-surface amendment gate
-------------------------------------------------------------------------------

/-- Three independent D7 detection signals matching `DoctrineEngine._is_invariant_amendment()`. -/
structure AmendmentSignals where
  hasAmendmentField : Bool
  hasInvariantContent : Bool
  targetsInvariantPath : Bool
  deriving DecidableEq, Repr

/-- Multi-signal D7 detector: true if ANY of the three signals fires. -/
def isInvariantAmendment (sig : AmendmentSignals) : Bool :=
  sig.hasAmendmentField || sig.hasInvariantContent || sig.targetsInvariantPath

/-- Promotion request bundled with D5/D7 gate evidence. -/
structure PromotionRequest where
  current : CanonLevel
  target : CanonLevel
  signals : AmendmentSignals
  operatorApproved : Bool
  receiptRecorded : Bool
  deriving DecidableEq, Repr

/-- Fail-closed P27 + D5 + D7 promotion gate:
    1. Requires a valid single-step transition (`isValidStep`).
    2. Requires `operatorApproved = true` (D5 NO_AUTO_PROMOTION).
    3. If `isInvariantAmendment signals = true`, additionally requires
       `receiptRecorded = true` (D7 DOCTRINE_AMENDMENT). -/
def promoteCanon (req : PromotionRequest) : Option CanonLevel :=
  if !isValidStep req.current req.target then none
  else if !req.operatorApproved then none
  else if isInvariantAmendment req.signals && !req.receiptRecorded then none
  else some req.target

theorem isInvariantAmendment_true_iff (sig : AmendmentSignals) :
    isInvariantAmendment sig = true ↔
      sig.hasAmendmentField = true ∨
      sig.hasInvariantContent = true ∨
      sig.targetsInvariantPath = true := by
  cases sig with
  | mk f c p =>
    unfold isInvariantAmendment
    cases f <;> cases c <;> cases p <;> decide

theorem no_auto_promotion_without_operator (req : PromotionRequest)
    (hno : req.operatorApproved = false) :
    promoteCanon req = none := by
  unfold promoteCanon
  rw [hno]
  cases isValidStep req.current req.target <;> rfl

/-- Any invariant amendment flagged by `hasAmendmentField` without a recorded
    receipt (or operator approval) is blocked. -/
theorem d7_blocks_ungated_field (req : PromotionRequest)
    (hf : req.signals.hasAmendmentField = true)
    (hgate : req.operatorApproved = false ∨ req.receiptRecorded = false) :
    promoteCanon req = none := by
  cases hgate with
  | inl hop => exact no_auto_promotion_without_operator req hop
  | inr hrec =>
    unfold promoteCanon isInvariantAmendment
    rw [hf, hrec]
    cases isValidStep req.current req.target <;> cases req.operatorApproved <;> rfl

/-- Omitting `amendment_type` cannot bypass D7 when content-based signals fire. -/
theorem d7_blocks_ungated_content (req : PromotionRequest)
    (hc : req.signals.hasInvariantContent = true)
    (hgate : req.operatorApproved = false ∨ req.receiptRecorded = false) :
    promoteCanon req = none := by
  cases hgate with
  | inl hop => exact no_auto_promotion_without_operator req hop
  | inr hrec =>
    unfold promoteCanon isInvariantAmendment
    rw [hc, hrec]
    cases isValidStep req.current req.target <;>
      cases req.operatorApproved <;>
      cases req.signals.hasAmendmentField <;> rfl

/-- Omitting `amendment_type` cannot bypass D7 when path-based signals fire. -/
theorem d7_blocks_ungated_path (req : PromotionRequest)
    (hp : req.signals.targetsInvariantPath = true)
    (hgate : req.operatorApproved = false ∨ req.receiptRecorded = false) :
    promoteCanon req = none := by
  cases hgate with
  | inl hop => exact no_auto_promotion_without_operator req hop
  | inr hrec =>
    unfold promoteCanon isInvariantAmendment
    rw [hp, hrec]
    cases isValidStep req.current req.target <;>
      cases req.operatorApproved <;>
      cases req.signals.hasAmendmentField <;>
      cases req.signals.hasInvariantContent <;> rfl

/-- Non-vacuity witness: a valid single-step invariant amendment with both
    operator approval and a recorded receipt is admitted. -/
theorem d7_admits_fully_gated_amendment (sig : AmendmentSignals) :
    promoteCanon ⟨.draft, .reviewed, sig, true, true⟩ = some .reviewed := by
  unfold promoteCanon
  cases isInvariantAmendment sig <;> rfl

/-- Limit witness: a naive field-only detector misses a path-targeting
    invariant amendment that the 3-signal D7 detector catches. -/
theorem single_signal_detector_bypassed_by_content_or_path :
    let bypassAttempt : AmendmentSignals := ⟨false, false, true⟩
    bypassAttempt.hasAmendmentField = false ∧
    isInvariantAmendment bypassAttempt = true ∧
    promoteCanon ⟨.draft, .reviewed, bypassAttempt, true, false⟩ = none := by
  intro bypassAttempt
  decide

end HummblFormalization.DoctrineAmendmentExhibit
