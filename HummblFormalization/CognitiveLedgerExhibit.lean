import Init

/-!
# Cognitive ledger exhibit — belief-DAG acyclicity, bi-temporal snapshots, hash-chain binding, and stigmergic merge

Formalization exhibit for HUMMBL's Cognitive Ledger Protocol (CLP) and
append-only memory substrate (`MISSION.md`: "governance *when stated as
theorems*"). Models four structural invariants of a cognitive ledger together
with explicit limit counterexamples showing where each guarantee fails when
its structural discipline is dropped.

## Main results

1. **Belief-DAG supersession & append-only contestation**:
   * `append_preserves_wellOrdered`: appending an entry whose optional
     `supersedes` index points strictly earlier (`j < ledger.length`) preserves
     `WellOrderedSupersedes`.
   * `supersedesReach_strictly_decreasing` and `supersedes_acyclic`: under
     `WellOrderedSupersedes`, transitive supersession strictly decreases entry
     indices, so no entry can supersede itself through any positive-length
     chain (acyclic belief DAG).
   * `latest_entry_is_active`: in any non-empty well-ordered ledger, the most
     recently appended entry belongs to the active (non-superseded) frontier.
   * `contesting_preserves_history_and_marks_disputed`: appending a pure
     contestation (`supersedes = none`, `contests = some target`) preserves
     every prior entry, preserves `target`'s active status, and marks `target`
     disputed without mutating or erasing history.
   * **Limit (`unconstrained_supersedes_allows_cycle`)**: dropping the
     strictly-earlier index discipline admits a concrete two-entry supersession
     cycle.
2. **Bi-temporal point-in-time query stability**:
   * `validAsOf_append_future`: appending an entry with `t < e.validTime`
     leaves the point-in-time snapshot `validAsOf t` identically unchanged.
   * `validAsOf_monotone_in_time`: increasing the query horizon `t₁ ≤ t₂`
     never drops entries already visible at `t₁`.
   * `validAsOf_idempotent`: applying `validAsOf t` twice equals applying it
     once.
   * **Limit (`backdated_append_changes_snapshot`)**: dropping `t < e.validTime`
     allows a backdated entry (`e.validTime ≤ t`) to change the `validAsOf t`
     snapshot (distinguishing valid-time retroactivity from transaction-time
     immutability).
3. **Chronological hash-chain tamper evidence**:
   * `computeTip_snoc`: appending a single entry updates the chronological
     ledger tip via one application of `hashFn`.
   * `same_tip_implies_same_ledger` and `distinct_ledgers_differ_at_tip`: under
     `InjectiveHash hashFn` and `GenesisFresh hashFn genesis`, two ledgers
     sharing the same tip are identically equal, so any alteration to any
     entry changes the tip.
   * **Limit (`colliding_hash_allows_distinct_ledgers_same_tip`)**: under a
     colliding hash function, two distinct ledgers share the exact same tip.
4. **Derived search index anti-shrink guard & stigmergic retrieval-counter merge**:
   * `saveIndexGuard_monotone_when_protected` and `saveIndexGuard_accepts_growth`:
     with `allowShrink = false`, the derived index count is monotonically
     non-decreasing while permitting growth; **limit
     (`saveIndexGuard_allows_shrink_when_opted_in`)** shows explicit
     `allowShrink = true` intentionally allows compaction/shrink.
   * `mergeStats_comm`, `mergeStats_assoc`, `mergeStats_idem`, and
     `mergeStats_preserves_accessCount`: pointwise `Nat.max` merge of
     stigmergic retrieval counters (`accessCount`, `lastAccessed`) forms a
     commutative, associative, idempotent join that never loses concurrent
     retrieval increments during derived-index swaps; **limit
     (`blind_overwrite_loses_concurrent_access`)** witnesses count loss under
     blind replacement.

## What this is NOT

* Not a proof that SHA-256 or any concrete cryptographic hash function is
  collision-free (`InjectiveHash` and `GenesisFresh` are explicit hypotheses).
* Not a formalization of BM25 ranking quality, vector embedding recall,
  SQLite/FTS5 file locking, or OS atomic-rename semantics.
* Not a claim about empirical retrieval accuracy or agent decision quality.
* Limit witnesses (`unconstrained_supersedes_allows_cycle`,
  `backdated_append_changes_snapshot`,
  `colliding_hash_allows_distinct_ledgers_same_tip`,
  `saveIndexGuard_allows_shrink_when_opted_in`,
  `blind_overwrite_loses_concurrent_access`) are concrete finite counterexamples
  establishing necessity of each stated hypothesis, not general impossibility
  theorems over all protocols.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CognitiveLedgerExhibit

-------------------------------------------------------------------------------
-- 1. Core ledger entries, safe indexing, and belief-DAG supersession
-------------------------------------------------------------------------------

/-- A single append-only cognitive ledger entry carrying payload, valid-time
    timestamp, optional supersession target index, and optional contestation
    target index. -/
structure BeliefEntry (Payload : Type) where
  payload : Payload
  validTime : Nat
  supersedes : Option Nat
  contests : Option Nat
  deriving DecidableEq, Repr

/-- Total zero-indexed lookup on a chronological oldest-first ledger. -/
def entryAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => entryAt xs n

private theorem entryAt_some_lt {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α), entryAt xs i = some x → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, x, h => Nat.succ_lt_succ (entryAt_some_lt xs i x h)

private theorem entryAt_append_left {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → entryAt (xs ++ ys) i = entryAt xs i
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => entryAt_append_left xs ys i (Nat.lt_of_succ_lt_succ h)

private theorem entryAt_append_singleton_eq {α : Type} :
    ∀ (xs : List α) (e : α), entryAt (xs ++ [e]) xs.length = some e
  | [], _ => rfl
  | _ :: xs, e => entryAt_append_singleton_eq xs e

private theorem entryAt_append_singleton_gt {α : Type} :
    ∀ (xs : List α) (e : α) (i : Nat), xs.length < i → entryAt (xs ++ [e]) i = none
  | [], _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | [], _, _ + 1, _ => rfl
  | _ :: _, _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: xs, e, i + 1, h =>
    entryAt_append_singleton_gt xs e i (Nat.lt_of_succ_lt_succ h)

/-- Append-only ordering discipline: every supersession link points to a
    strictly earlier entry index. -/
def WellOrderedSupersedes {Payload : Type} (ledger : List (BeliefEntry Payload)) : Prop :=
  ∀ i e j, entryAt ledger i = some e → e.supersedes = some j → j < i

/-- Direct supersession edge `i → j` ("entry `i` supersedes entry `j`"). -/
def SupersedesEdge {Payload : Type} (ledger : List (BeliefEntry Payload)) (i j : Nat) : Prop :=
  ∃ e, entryAt ledger i = some e ∧ e.supersedes = some j

/-- Non-empty transitive supersession path `i →⁺ j`. -/
inductive SupersedesReach {Payload : Type} (ledger : List (BeliefEntry Payload)) :
    Nat → Nat → Prop where
  | single {i j : Nat} : SupersedesEdge ledger i j → SupersedesReach ledger i j
  | step {i k j : Nat} :
      SupersedesEdge ledger i k → SupersedesReach ledger k j → SupersedesReach ledger i j

/-- Entry `j` is superseded if some entry in the ledger points to it via `supersedes`. -/
def isSuperseded {Payload : Type} (ledger : List (BeliefEntry Payload)) (j : Nat) : Prop :=
  ∃ i, SupersedesEdge ledger i j

/-- Entry `j` belongs to the active frontier when it exists in the ledger and is
    not superseded by any entry. -/
def isActive {Payload : Type} (ledger : List (BeliefEntry Payload)) (j : Nat) : Prop :=
  j < ledger.length ∧ ¬ isSuperseded ledger j

/-- Entry `j` is disputed when at least one entry records `contests = some j`. -/
def isDisputed {Payload : Type} (ledger : List (BeliefEntry Payload)) (j : Nat) : Prop :=
  ∃ i e, entryAt ledger i = some e ∧ e.contests = some j

/-- Appending an entry whose optional `supersedes` target is strictly before
    `ledger.length` preserves `WellOrderedSupersedes`. -/
theorem append_preserves_wellOrdered {Payload : Type}
    (ledger : List (BeliefEntry Payload)) (e : BeliefEntry Payload)
    (hwo : WellOrderedSupersedes ledger)
    (he : ∀ j, e.supersedes = some j → j < ledger.length) :
    WellOrderedSupersedes (ledger ++ [e]) := by
  intro i e' j hat hsup
  cases Nat.lt_trichotomy i ledger.length with
  | inl hlt =>
    rw [entryAt_append_left ledger [e] i hlt] at hat
    exact hwo i e' j hat hsup
  | inr hge =>
    cases hge with
    | inl heq =>
      cases heq
      rw [entryAt_append_singleton_eq ledger e] at hat
      cases Option.some.inj hat
      exact he j hsup
    | inr hgt =>
      rw [entryAt_append_singleton_gt ledger e i hgt] at hat
      cases hat

/-- Under `WellOrderedSupersedes`, any positive-length supersession path
    strictly decreases entry index. -/
theorem supersedesReach_strictly_decreasing {Payload : Type}
    {ledger : List (BeliefEntry Payload)}
    (hwo : WellOrderedSupersedes ledger)
    {i j : Nat} (hreach : SupersedesReach ledger i j) :
    j < i := by
  induction hreach with
  | single hedge =>
    rcases hedge with ⟨e, hat, hsup⟩
    exact hwo _ e _ hat hsup
  | step hedge _ ih =>
    rcases hedge with ⟨e, hat, hsup⟩
    exact Nat.lt_trans ih (hwo _ e _ hat hsup)

/-- Acyclicity: in a well-ordered ledger, no entry can supersede itself
    directly or transitively through any cycle of length ≥ 1. -/
theorem supersedes_acyclic {Payload : Type}
    {ledger : List (BeliefEntry Payload)}
    (hwo : WellOrderedSupersedes ledger) (i : Nat) :
    ¬ SupersedesReach ledger i i := by
  intro hcyc
  exact Nat.lt_irrefl i (supersedesReach_strictly_decreasing hwo hcyc)

/-- Frontier non-emptiness: in any non-empty well-ordered ledger, the most
    recently appended entry (`ledger.length - 1`) is guaranteed to be active. -/
theorem latest_entry_is_active {Payload : Type}
    {ledger : List (BeliefEntry Payload)}
    (hwo : WellOrderedSupersedes ledger)
    (hne : 0 < ledger.length) :
    isActive ledger (ledger.length - 1) := by
  refine ⟨Nat.sub_lt hne Nat.zero_lt_one, ?_⟩
  intro ⟨i, e, hat, hsup⟩
  have hlt_len : i < ledger.length := entryAt_some_lt ledger i e hat
  have hgt_last : ledger.length - 1 < i := hwo i e (ledger.length - 1) hat hsup
  omega

/-- Append-only contestation: appending a contesting entry with `supersedes = none`
    and `contests = some target` preserves every prior entry, preserves `target`'s
    active status, and marks `target` disputed. -/
theorem contesting_preserves_history_and_marks_disputed {Payload : Type}
    (ledger : List (BeliefEntry Payload))
    (payload : Payload) (vt target : Nat)
    (hact : isActive ledger target) :
    let e : BeliefEntry Payload := ⟨payload, vt, none, some target⟩
    (∀ i, i < ledger.length → entryAt (ledger ++ [e]) i = entryAt ledger i) ∧
    isActive (ledger ++ [e]) target ∧
    isDisputed (ledger ++ [e]) target := by
  intro e
  rcases hact with ⟨ht_lt, ht_unsup⟩
  refine ⟨fun i hi => entryAt_append_left ledger [e] i hi, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [List.length_append]
      exact Nat.lt_of_lt_of_le ht_lt (Nat.le_add_right _ _)
    · intro ⟨i, e', hat, hsup⟩
      cases Nat.lt_trichotomy i ledger.length with
      | inl hlt =>
        rw [entryAt_append_left ledger [e] i hlt] at hat
        exact ht_unsup ⟨i, e', hat, hsup⟩
      | inr hge =>
        cases hge with
        | inl heq =>
          cases heq
          rw [entryAt_append_singleton_eq ledger e] at hat
          cases Option.some.inj hat
          cases hsup
        | inr hgt =>
          rw [entryAt_append_singleton_gt ledger e i hgt] at hat
          cases hat
  · exact ⟨ledger.length, e, entryAt_append_singleton_eq ledger e, rfl⟩

/-- Concrete two-entry ledger violating `WellOrderedSupersedes` (0 → 1 → 0). -/
def cyclicLedger : List (BeliefEntry Nat) :=
  [⟨0, 0, some 1, none⟩, ⟨1, 0, some 0, none⟩]

/-- Limit witness: dropping `WellOrderedSupersedes` permits a two-node
    supersession cycle. -/
theorem unconstrained_supersedes_allows_cycle :
    ¬ WellOrderedSupersedes cyclicLedger ∧ SupersedesReach cyclicLedger 0 0 := by
  constructor
  · intro hwo
    have hlt : 1 < 0 := hwo 0 ⟨0, 0, some 1, none⟩ 1 rfl rfl
    exact Nat.not_lt_zero 1 hlt
  · exact SupersedesReach.step
      ⟨⟨0, 0, some 1, none⟩, rfl, rfl⟩
      (SupersedesReach.single ⟨⟨1, 0, some 0, none⟩, rfl, rfl⟩)

-------------------------------------------------------------------------------
-- 2. Bi-temporal point-in-time query stability
-------------------------------------------------------------------------------

/-- Point-in-time snapshot selecting all entries valid at or before `t`. -/
def validAsOf {Payload : Type} (t : Nat) :
    List (BeliefEntry Payload) → List (BeliefEntry Payload)
  | [] => []
  | e :: rest =>
    if e.validTime ≤ t then e :: validAsOf t rest else validAsOf t rest

private theorem validAsOf_append {Payload : Type} (t : Nat)
    (xs ys : List (BeliefEntry Payload)) :
    validAsOf t (xs ++ ys) = validAsOf t xs ++ validAsOf t ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, validAsOf]
    split
    · simp only [List.cons_append, ih]
    · exact ih

/-- Future-dated appends (`t < e.validTime`) leave the `validAsOf t` snapshot
    identically unchanged. -/
theorem validAsOf_append_future {Payload : Type} (t : Nat)
    (ledger : List (BeliefEntry Payload)) (e : BeliefEntry Payload)
    (hfut : t < e.validTime) :
    validAsOf t (ledger ++ [e]) = validAsOf t ledger := by
  rw [validAsOf_append]
  have hnot : ¬ (e.validTime ≤ t) := Nat.not_le_of_gt hfut
  simp only [validAsOf, hnot, ↓reduceIte, List.append_nil]

/-- Snapshot monotonicity: increasing the query time `t₁ ≤ t₂` never drops
    entries already visible at `t₁`. -/
theorem validAsOf_monotone_in_time {Payload : Type} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (ledger : List (BeliefEntry Payload))
    (e : BeliefEntry Payload) (hmem : e ∈ validAsOf t₁ ledger) :
    e ∈ validAsOf t₂ ledger := by
  induction ledger with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [validAsOf] at hmem ⊢
    split at hmem
    · rename_i hx
      have hx2 : x.validTime ≤ t₂ := Nat.le_trans hx hle
      simp only [hx2, ↓reduceIte]
      cases List.mem_cons.mp hmem with
      | inl heq => exact List.mem_cons.mpr (Or.inl heq)
      | inr htail => exact List.mem_cons.mpr (Or.inr (ih htail))
    · split
      · exact List.mem_cons.mpr (Or.inr (ih hmem))
      · exact ih hmem

/-- Idempotency: filtering a snapshot at the same horizon `t` is a no-op. -/
theorem validAsOf_idempotent {Payload : Type} (t : Nat)
    (ledger : List (BeliefEntry Payload)) :
    validAsOf t (validAsOf t ledger) = validAsOf t ledger := by
  induction ledger with
  | nil => rfl
  | cons x rest ih =>
    simp only [validAsOf]
    split
    · rename_i hx
      simp only [validAsOf, hx, ↓reduceIte, ih]
    · exact ih

/-- Limit witness: dropping `t < e.validTime` allows a backdated entry
    (`validTime ≤ t`) to alter the `validAsOf t` snapshot. -/
theorem backdated_append_changes_snapshot :
    let e : BeliefEntry Nat := ⟨42, 5, none, none⟩
    validAsOf 10 ([] ++ [e]) ≠ validAsOf 10 [] := by
  intro e
  decide

-------------------------------------------------------------------------------
-- 3. Chronological hash-chain binding and collision limit
-------------------------------------------------------------------------------

/-- Chronological oldest-first hash-chain tip folded from `acc`. -/
def computeTip {Payload Hash : Type}
    (hashFn : Hash → BeliefEntry Payload → Hash)
    (acc : Hash) : List (BeliefEntry Payload) → Hash
  | [] => acc
  | e :: rest => computeTip hashFn (hashFn acc e) rest

/-- Injectivity (collision-freedom) of `hashFn` on `(prevTip, entry)` pairs. -/
def InjectiveHash {Payload Hash : Type}
    (hashFn : Hash → BeliefEntry Payload → Hash) : Prop :=
  ∀ h₁ h₂ e₁ e₂, hashFn h₁ e₁ = hashFn h₂ e₂ → h₁ = h₂ ∧ e₁ = e₂

/-- Domain separation: no hashed step collides with the genesis anchor. -/
def GenesisFresh {Payload Hash : Type}
    (hashFn : Hash → BeliefEntry Payload → Hash) (genesis : Hash) : Prop :=
  ∀ h e, hashFn h e ≠ genesis

private theorem computeTip_append {Payload Hash : Type}
    (hashFn : Hash → BeliefEntry Payload → Hash) (acc : Hash)
    (xs ys : List (BeliefEntry Payload)) :
    computeTip hashFn acc (xs ++ ys) =
      computeTip hashFn (computeTip hashFn acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => exact ih (hashFn acc x)

/-- Appending one entry updates the chronological hash tip by one `hashFn` step. -/
theorem computeTip_snoc {Payload Hash : Type}
    (hashFn : Hash → BeliefEntry Payload → Hash) (acc : Hash)
    (xs : List (BeliefEntry Payload)) (e : BeliefEntry Payload) :
    computeTip hashFn acc (xs ++ [e]) = hashFn (computeTip hashFn acc xs) e := by
  rw [computeTip_append]
  rfl

private theorem list_eq_nil_or_snoc {α : Type} :
    ∀ l : List α, l = [] ∨ ∃ init last, l = init ++ [last]
  | [] => Or.inl rfl
  | x :: xs =>
    match list_eq_nil_or_snoc xs with
    | Or.inl h => Or.inr ⟨[], x, by rw [h]; rfl⟩
    | Or.inr ⟨init, last, h⟩ => Or.inr ⟨x :: init, last, by rw [h]; rfl⟩

private theorem same_tip_aux {Payload Hash : Type}
    {hashFn : Hash → BeliefEntry Payload → Hash} {genesis : Hash}
    (hinj : InjectiveHash hashFn) (hgen : GenesisFresh hashFn genesis) :
    ∀ (n : Nat) (l₁ l₂ : List (BeliefEntry Payload)),
      l₁.length = n →
      computeTip hashFn genesis l₁ = computeTip hashFn genesis l₂ →
      l₁ = l₂
  | 0, l₁, l₂, hlen, htip => by
    cases l₁ with
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
    | nil =>
      cases list_eq_nil_or_snoc l₂ with
      | inl hnil => exact hnil.symm
      | inr hsnoc =>
        rcases hsnoc with ⟨init₂, e₂, hl₂⟩
        rw [hl₂, computeTip_snoc] at htip
        exact False.elim (hgen _ _ htip.symm)
  | n + 1, l₁, l₂, hlen, htip => by
    cases list_eq_nil_or_snoc l₁ with
    | inl hnil =>
      rw [hnil] at hlen
      exact False.elim (Nat.noConfusion hlen)
    | inr hsnoc₁ =>
      rcases hsnoc₁ with ⟨init₁, e₁, hl₁⟩
      cases list_eq_nil_or_snoc l₂ with
      | inl hnil₂ =>
        rw [hl₁, hnil₂, computeTip_snoc] at htip
        exact False.elim (hgen _ _ htip)
      | inr hsnoc₂ =>
        rcases hsnoc₂ with ⟨init₂, e₂, hl₂⟩
        rw [hl₁, hl₂, computeTip_snoc, computeTip_snoc] at htip
        have ⟨htip_init, heq_e⟩ := hinj _ _ _ _ htip
        have hlen_init : init₁.length = n := by
          rw [hl₁, List.length_append] at hlen
          exact Nat.succ.inj hlen
        have hinit_eq : init₁ = init₂ :=
          same_tip_aux hinj hgen n init₁ init₂ hlen_init htip_init
        rw [hl₁, hl₂, hinit_eq, heq_e]

/-- Tip-binding uniqueness: under `InjectiveHash` and `GenesisFresh`, identical
    tips uniquely determine the entire chronological ledger. -/
theorem same_tip_implies_same_ledger {Payload Hash : Type}
    {hashFn : Hash → BeliefEntry Payload → Hash} {genesis : Hash}
    (hinj : InjectiveHash hashFn) (hgen : GenesisFresh hashFn genesis)
    {l₁ l₂ : List (BeliefEntry Payload)}
    (htip : computeTip hashFn genesis l₁ = computeTip hashFn genesis l₂) :
    l₁ = l₂ :=
  same_tip_aux hinj hgen l₁.length l₁ l₂ rfl htip

/-- Tamper evidence: any two distinct ledgers must differ at their tip hash
    under `InjectiveHash` and `GenesisFresh`. -/
theorem distinct_ledgers_differ_at_tip {Payload Hash : Type}
    {hashFn : Hash → BeliefEntry Payload → Hash} {genesis : Hash}
    (hinj : InjectiveHash hashFn) (hgen : GenesisFresh hashFn genesis)
    {l₁ l₂ : List (BeliefEntry Payload)} (hne : l₁ ≠ l₂) :
    computeTip hashFn genesis l₁ ≠ computeTip hashFn genesis l₂ :=
  fun htip => hne (same_tip_implies_same_ledger hinj hgen htip)

/-- Limit witness: dropping `InjectiveHash` allows two distinct ledgers to
    produce the exact same tip hash under a constant hash function. -/
theorem colliding_hash_allows_distinct_ledgers_same_tip :
    let constHash : Nat → BeliefEntry Nat → Nat := fun _ _ => 0
    let l₁ : List (BeliefEntry Nat) := [⟨1, 1, none, none⟩]
    let l₂ : List (BeliefEntry Nat) := [⟨2, 1, none, none⟩]
    l₁ ≠ l₂ ∧ computeTip constHash 0 l₁ = computeTip constHash 0 l₂ := by
  intro constHash l₁ l₂
  exact ⟨by decide, rfl⟩

-------------------------------------------------------------------------------
-- 4. Derived index anti-shrink guard & stigmergic retrieval-counter merge
-------------------------------------------------------------------------------

/-- Anti-shrink guard for derived index persistence: when `allowShrink = false`,
    a smaller candidate index cannot silently replace a larger persisted count. -/
def saveIndexGuard (allowShrink : Bool) (existingCount candidateCount : Nat) : Nat :=
  if !allowShrink && candidateCount < existingCount then existingCount else candidateCount

/-- Protected persistence is monotonically non-decreasing. -/
theorem saveIndexGuard_monotone_when_protected (existingCount candidateCount : Nat) :
    existingCount ≤ saveIndexGuard false existingCount candidateCount := by
  unfold saveIndexGuard
  by_cases hlt : candidateCount < existingCount
  · simp [hlt]
  · simp [hlt]
    omega

/-- Non-shrinking updates always commit the candidate count regardless of flag. -/
theorem saveIndexGuard_accepts_growth (allowShrink : Bool)
    (existingCount candidateCount : Nat) (hge : existingCount ≤ candidateCount) :
    saveIndexGuard allowShrink existingCount candidateCount = candidateCount := by
  unfold saveIndexGuard
  have hnot : ¬ (candidateCount < existingCount) := Nat.not_lt_of_ge hge
  cases allowShrink <;> simp [hnot]

/-- Limit witness: setting `allowShrink = true` explicitly permits shrinking
    the derived index count (e.g., deliberate compaction or rebuild). -/
theorem saveIndexGuard_allows_shrink_when_opted_in :
    saveIndexGuard true 10 3 = 3 ∧ 3 < 10 := by
  decide

/-- Stigmergic retrieval metadata attached to a ledger entry. -/
structure RetrievalStats where
  accessCount : Nat
  lastAccessed : Nat
  deriving DecidableEq, Repr

/-- Pointwise join-semilattice merge preserving the highest observed retrieval
    count and latest access timestamp across concurrent index rebuilds. -/
def mergeStats (a b : RetrievalStats) : RetrievalStats :=
  ⟨max a.accessCount b.accessCount, max a.lastAccessed b.lastAccessed⟩

theorem mergeStats_comm (a b : RetrievalStats) :
    mergeStats a b = mergeStats b a := by
  dsimp only [mergeStats]
  rw [Nat.max_comm a.accessCount b.accessCount, Nat.max_comm a.lastAccessed b.lastAccessed]

theorem mergeStats_assoc (a b c : RetrievalStats) :
    mergeStats (mergeStats a b) c = mergeStats a (mergeStats b c) := by
  dsimp only [mergeStats]
  rw [Nat.max_assoc a.accessCount b.accessCount c.accessCount,
      Nat.max_assoc a.lastAccessed b.lastAccessed c.lastAccessed]

theorem mergeStats_idem (a : RetrievalStats) :
    mergeStats a a = a := by
  cases a with
  | mk ac la =>
    dsimp only [mergeStats]
    simp

/-- Monotone counter preservation: merging live and rebuilt stats never drops
    retrieval increments from either side. -/
theorem mergeStats_preserves_accessCount (a b : RetrievalStats) :
    a.accessCount ≤ (mergeStats a b).accessCount ∧
    b.accessCount ≤ (mergeStats a b).accessCount :=
  ⟨Nat.le_max_left a.accessCount b.accessCount, Nat.le_max_right a.accessCount b.accessCount⟩

/-- Limit witness: a blind overwrite drops concurrent retrieval counts that
    `mergeStats` preserves. -/
theorem blind_overwrite_loses_concurrent_access :
    let live : RetrievalStats := ⟨5, 100⟩
    let rebuilt : RetrievalStats := ⟨4, 90⟩
    rebuilt.accessCount < live.accessCount ∧
    (mergeStats live rebuilt).accessCount = live.accessCount := by
  intro live rebuilt
  decide

end HummblFormalization.CognitiveLedgerExhibit
