import Init

/-!
# Cognitive ledger exhibit — belief-DAG acyclicity, bi-temporal snapshots, hash-chain binding, and index persistence invariants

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
2. **Bi-temporal point-in-time snapshots (index-preserving)**:
   * `bitemporalSnapshot vTime txTime ledger` selects `(originalIndex, entry)`
     pairs satisfying `e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime` without
     renumbering entry indices, so `supersedes` and `contests` references remain
     valid after filtering.
   * `bitemporalSnapshot_preserves_index`: `(i, e)` belongs to
     `bitemporalSnapshot vTime txTime ledger` if and only if
     `entryAt ledger i = some e ∧ e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime`.
   * `bitemporalSnapshot_supersedes_sound`: if a visible entry in the snapshot
     supersedes `j`, then `j` is superseded in the snapshot (`¬ snapIsActive`),
     even when earlier non-visible entries are filtered out.
   * `bitemporalSnapshot_append_after_tx`: appending an entry recorded after
     the transaction-time horizon (`txTime < e.recordedTime`) leaves
     `bitemporalSnapshot vTime txTime` identically unchanged even if the entry
     is backdated in valid time (`e.validTime ≤ vTime`).
   * `bitemporalSnapshot_append_future_valid`: appending an entry with
     `vTime < e.validTime` leaves `bitemporalSnapshot vTime txTime` identically
     unchanged.
   * `bitemporalSnapshot_monotone`: increasing either horizon (`v₁ ≤ v₂` and
     `tx₁ ≤ tx₂`) never drops previously visible `(index, entry)` pairs.
   * **Limit (`in_window_backdated_append_changes_snapshot`)**: dropping
     `txTime < e.recordedTime` allows an entry with `e.validTime ≤ vTime` and
     `e.recordedTime ≤ txTime` to alter the snapshot.
3. **Chronological hash-chain tamper evidence**:
   * `computeTip_snoc`: appending a single entry updates the chronological
     ledger tip via one application of `hashFn`.
   * `same_tip_implies_same_ledger` and `distinct_ledgers_differ_at_tip`: under
     `InjectiveHash hashFn` and `GenesisFresh hashFn genesis`, two ledgers
     sharing the same tip are identically equal, so any alteration to any
     entry changes the tip.
   * **Isolated limits**:
     - `colliding_hash_allows_distinct_ledgers_same_tip`: drops `InjectiveHash`
       while keeping `GenesisFresh` satisfied (`genesis = 0`, constant output `1`).
     - `nonfresh_genesis_allows_distinct_ledgers_same_tip`: drops `GenesisFresh`
       while keeping `InjectiveHash` satisfied (an injective step function with
       a fixed point at genesis).
4. **Derived search index anti-shrink guard & proposed max-counter merge**:
   * `saveIndexGuard_monotone_when_protected` and `saveIndexGuard_accepts_growth`:
     with `allowShrink = false`, the derived index count is monotonically
     non-decreasing while permitting growth; **limit
     (`saveIndexGuard_allows_shrink_when_opted_in`)** shows explicit
     `allowShrink = true` intentionally allows compaction/shrink.
   * `mergeStats_comm`, `mergeStats_assoc`, `mergeStats_idem`, and
     `mergeStats_preserves_max_accessCount`: models a **proposed** pointwise
     `Nat.max` join-semilattice merge of retrieval metadata (`accessCount`,
     `lastAccessed`) that preserves the larger observed counter across two
     snapshots; **limit (`blind_overwrite_loses_higher_access_count`)**
     witnesses count regression under blind replacement. This is a proposed
     invariant rather than a theorem about the current copy-then-swap CLP
     reindex implementation in `hummbl-cognition`.

## What this is NOT

* Not a proof that SHA-256 or any concrete cryptographic hash function is
  collision-free (`InjectiveHash` and `GenesisFresh` are explicit hypotheses).
* Not a claim that the current `hummbl-cognition` CLP reindex swap implements
  `mergeStats`; the current server copies counters before saving and then swaps
  the index without applying a join merge, so `mergeStats` is formalized as a
  proposed design invariant.
* `mergeStats` preserves only the maximum recorded count (`Nat.max`), not the
  sum of independent concurrent increments from a shared base (e.g., two writers
  each incrementing `5` to `6` merge to `6`, not `7`; lossless multi-writer
  summation would require per-writer grow-only counters / G-Counters).
* Not a formalization of BM25 ranking quality, vector embedding recall,
  SQLite/FTS5 file locking, or OS atomic-rename semantics.
* Not a claim about empirical retrieval accuracy or agent decision quality.
* Limit witnesses (`unconstrained_supersedes_allows_cycle`,
  `in_window_backdated_append_changes_snapshot`,
  `colliding_hash_allows_distinct_ledgers_same_tip`,
  `nonfresh_genesis_allows_distinct_ledgers_same_tip`,
  `saveIndexGuard_allows_shrink_when_opted_in`,
  `blind_overwrite_loses_higher_access_count`) are concrete finite
  counterexamples establishing necessity of each stated hypothesis, not general
  impossibility theorems over all protocols.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CognitiveLedgerExhibit

-------------------------------------------------------------------------------
-- 1. Core ledger entries, safe indexing, and belief-DAG supersession
-------------------------------------------------------------------------------

/-- A single append-only cognitive ledger entry carrying payload, valid-time
    timestamp, transaction (recording-time) timestamp, optional supersession
    target index, and optional contestation target index. -/
structure BeliefEntry (Payload : Type) where
  payload : Payload
  validTime : Nat
  recordedTime : Nat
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
    (payload : Payload) (vt rt target : Nat)
    (hact : isActive ledger target) :
    let e : BeliefEntry Payload := ⟨payload, vt, rt, none, some target⟩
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
  [⟨0, 0, 0, some 1, none⟩, ⟨1, 0, 1, some 0, none⟩]

/-- Limit witness: dropping `WellOrderedSupersedes` permits a two-node
    supersession cycle. -/
theorem unconstrained_supersedes_allows_cycle :
    ¬ WellOrderedSupersedes cyclicLedger ∧ SupersedesReach cyclicLedger 0 0 := by
  constructor
  · intro hwo
    have hlt : 1 < 0 := hwo 0 ⟨0, 0, 0, some 1, none⟩ 1 rfl rfl
    exact Nat.not_lt_zero 1 hlt
  · exact SupersedesReach.step
      ⟨⟨0, 0, 0, some 1, none⟩, rfl, rfl⟩
      (SupersedesReach.single ⟨⟨1, 0, 1, some 0, none⟩, rfl, rfl⟩)

-------------------------------------------------------------------------------
-- 2. Bi-temporal point-in-time snapshots (index-preserving)
-------------------------------------------------------------------------------

/-- Index-preserving helper emitting `(originalIndex, entry)` pairs for all
    entries valid at or before `vTime` and recorded at or before `txTime`. -/
def bitemporalEntriesFrom {Payload : Type} (vTime txTime : Nat) :
    Nat → List (BeliefEntry Payload) → List (Nat × BeliefEntry Payload)
  | _, [] => []
  | idx, e :: rest =>
    if e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime then
      (idx, e) :: bitemporalEntriesFrom vTime txTime (idx + 1) rest
    else
      bitemporalEntriesFrom vTime txTime (idx + 1) rest

/-- Bi-temporal point-in-time snapshot preserving each visible entry's original
    ledger index so `supersedes` and `contests` target indices stay valid across
    filtering. -/
def bitemporalSnapshot {Payload : Type} (vTime txTime : Nat)
    (ledger : List (BeliefEntry Payload)) : List (Nat × BeliefEntry Payload) :=
  bitemporalEntriesFrom vTime txTime 0 ledger

/-- Snapshot supersession predicate defined over preserved original indices. -/
def snapIsSuperseded {Payload : Type}
    (snap : List (Nat × BeliefEntry Payload)) (j : Nat) : Prop :=
  ∃ i e, (i, e) ∈ snap ∧ e.supersedes = some j

/-- Entry with original index `j` is active in a snapshot when it is present in
    the snapshot and not superseded by any entry in the snapshot. -/
def snapIsActive {Payload : Type}
    (snap : List (Nat × BeliefEntry Payload)) (j : Nat) : Prop :=
  (∃ e, (j, e) ∈ snap) ∧ ¬ snapIsSuperseded snap j

/-- Entry with original index `j` is disputed in a snapshot when some entry in
    the snapshot contests `j`. -/
def snapIsDisputed {Payload : Type}
    (snap : List (Nat × BeliefEntry Payload)) (j : Nat) : Prop :=
  ∃ i e, (i, e) ∈ snap ∧ e.contests = some j

private theorem bitemporalEntriesFrom_append {Payload : Type} (vTime txTime : Nat) :
    ∀ (base : Nat) (xs ys : List (BeliefEntry Payload)),
      bitemporalEntriesFrom vTime txTime base (xs ++ ys) =
        bitemporalEntriesFrom vTime txTime base xs ++
        bitemporalEntriesFrom vTime txTime (base + xs.length) ys
  | base, [], ys => by
    simp only [List.nil_append, bitemporalEntriesFrom, List.length_nil, Nat.add_zero]
  | base, x :: rest, ys => by
    simp only [List.cons_append, bitemporalEntriesFrom, List.length_cons]
    have hadd : base + 1 + rest.length = base + (rest.length + 1) := by omega
    split
    · simp only [List.cons_append, bitemporalEntriesFrom_append vTime txTime (base + 1) rest ys, hadd]
    · rw [bitemporalEntriesFrom_append vTime txTime (base + 1) rest ys, hadd]

private theorem bitemporalEntriesFrom_mem_iff {Payload : Type} (vTime txTime : Nat) :
    ∀ (base : Nat) (xs : List (BeliefEntry Payload)) (i : Nat) (e : BeliefEntry Payload),
      (i, e) ∈ bitemporalEntriesFrom vTime txTime base xs ↔
        base ≤ i ∧ entryAt xs (i - base) = some e ∧
        e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime
  | base, [], i, e => by
    simp only [bitemporalEntriesFrom, entryAt, List.not_mem_nil, false_iff]
    intro ⟨_, hat, _, _⟩
    cases hat
  | base, x :: rest, i, e => by
    simp only [bitemporalEntriesFrom]
    split
    · rename_i hvis
      rw [List.mem_cons, bitemporalEntriesFrom_mem_iff]
      constructor
      · intro h
        cases h with
        | inl heq =>
          injection heq with hi he
          subst hi; subst he
          exact ⟨Nat.le_refl _, by simp [entryAt], hvis.1, hvis.2⟩
        | inr htail =>
          rcases htail with ⟨hge, hat, hv, hr⟩
          have hgt : base < i := Nat.lt_of_succ_le hge
          have hsub : i - base = (i - (base + 1)) + 1 := by omega
          rw [hsub]
          exact ⟨Nat.le_of_lt hgt, hat, hv, hr⟩
      · intro ⟨hge, hat, hv, hr⟩
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          subst heq
          simp only [Nat.sub_self, entryAt] at hat
          cases Option.some.inj hat
          exact Or.inl rfl
        | inr hlt =>
          have hsub : i - base = (i - (base + 1)) + 1 := by omega
          rw [hsub] at hat
          exact Or.inr ⟨hlt, hat, hv, hr⟩
    · rename_i hvis
      rw [bitemporalEntriesFrom_mem_iff]
      constructor
      · intro ⟨hge, hat, hv, hr⟩
        have hgt : base < i := Nat.lt_of_succ_le hge
        have hsub : i - base = (i - (base + 1)) + 1 := by omega
        rw [hsub]
        exact ⟨Nat.le_of_lt hgt, hat, hv, hr⟩
      · intro ⟨hge, hat, hv, hr⟩
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          subst heq
          simp only [Nat.sub_self, entryAt] at hat
          cases Option.some.inj hat
          exact False.elim (hvis ⟨hv, hr⟩)
        | inr hlt =>
          have hsub : i - base = (i - (base + 1)) + 1 := by omega
          rw [hsub] at hat
          exact ⟨hlt, hat, hv, hr⟩

/-- Exact index preservation: `(i, e)` belongs to `bitemporalSnapshot vTime txTime ledger`
    if and only if `e` sits at original ledger index `i` and falls within both the
    valid-time and transaction-time horizons. -/
theorem bitemporalSnapshot_preserves_index {Payload : Type}
    (vTime txTime : Nat) (ledger : List (BeliefEntry Payload))
    (i : Nat) (e : BeliefEntry Payload) :
    (i, e) ∈ bitemporalSnapshot vTime txTime ledger ↔
      entryAt ledger i = some e ∧ e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime := by
  unfold bitemporalSnapshot
  rw [bitemporalEntriesFrom_mem_iff]
  simp only [Nat.zero_le, Nat.sub_zero, true_and]

/-- Snapshot frontier soundness: whenever a visible entry at original index `i`
    supersedes original index `j`, `j` is superseded (and therefore not active)
    in the snapshot, even when earlier non-visible entries were filtered out. -/
theorem bitemporalSnapshot_supersedes_sound {Payload : Type}
    (vTime txTime : Nat) (ledger : List (BeliefEntry Payload))
    {i j : Nat} {e : BeliefEntry Payload}
    (hat : entryAt ledger i = some e)
    (hv : e.validTime ≤ vTime) (hr : e.recordedTime ≤ txTime)
    (hsup : e.supersedes = some j) :
    snapIsSuperseded (bitemporalSnapshot vTime txTime ledger) j ∧
    ¬ snapIsActive (bitemporalSnapshot vTime txTime ledger) j := by
  have hmem : (i, e) ∈ bitemporalSnapshot vTime txTime ledger :=
    (bitemporalSnapshot_preserves_index vTime txTime ledger i e).mpr ⟨hat, hv, hr⟩
  have hsup_snap : snapIsSuperseded (bitemporalSnapshot vTime txTime ledger) j :=
    ⟨i, e, hmem, hsup⟩
  exact ⟨hsup_snap, fun hact => hact.2 hsup_snap⟩

/-- Transaction-time append stability: appending an entry recorded after `txTime`
    (`txTime < e.recordedTime`) leaves `bitemporalSnapshot vTime txTime`
    identically unchanged, even when `e` is backdated in valid time
    (`e.validTime ≤ vTime`). -/
theorem bitemporalSnapshot_append_after_tx {Payload : Type} (vTime txTime : Nat)
    (ledger : List (BeliefEntry Payload)) (e : BeliefEntry Payload)
    (hafter : txTime < e.recordedTime) :
    bitemporalSnapshot vTime txTime (ledger ++ [e]) =
      bitemporalSnapshot vTime txTime ledger := by
  unfold bitemporalSnapshot
  rw [bitemporalEntriesFrom_append]
  have hnot : ¬ (e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime) :=
    fun h => Nat.not_le_of_gt hafter h.2
  simp only [bitemporalEntriesFrom, hnot, ↓reduceIte, List.append_nil]

/-- Valid-time append stability: appending an entry with `vTime < e.validTime`
    leaves `bitemporalSnapshot vTime txTime` identically unchanged. -/
theorem bitemporalSnapshot_append_future_valid {Payload : Type} (vTime txTime : Nat)
    (ledger : List (BeliefEntry Payload)) (e : BeliefEntry Payload)
    (hfut : vTime < e.validTime) :
    bitemporalSnapshot vTime txTime (ledger ++ [e]) =
      bitemporalSnapshot vTime txTime ledger := by
  unfold bitemporalSnapshot
  rw [bitemporalEntriesFrom_append]
  have hnot : ¬ (e.validTime ≤ vTime ∧ e.recordedTime ≤ txTime) :=
    fun h => Nat.not_le_of_gt hfut h.1
  simp only [bitemporalEntriesFrom, hnot, ↓reduceIte, List.append_nil]

/-- Bi-temporal monotonicity: advancing valid time (`v₁ ≤ v₂`) and transaction
    time (`tx₁ ≤ tx₂`) never drops previously visible `(index, entry)` pairs. -/
theorem bitemporalSnapshot_monotone {Payload : Type}
    {v₁ v₂ tx₁ tx₂ : Nat} (hv : v₁ ≤ v₂) (htx : tx₁ ≤ tx₂)
    (ledger : List (BeliefEntry Payload)) (i : Nat) (e : BeliefEntry Payload)
    (hmem : (i, e) ∈ bitemporalSnapshot v₁ tx₁ ledger) :
    (i, e) ∈ bitemporalSnapshot v₂ tx₂ ledger := by
  rw [bitemporalSnapshot_preserves_index] at hmem ⊢
  exact ⟨hmem.1, Nat.le_trans hmem.2.1 hv, Nat.le_trans hmem.2.2 htx⟩

/-- Limit witness: dropping `txTime < e.recordedTime` allows a backdated entry
    recorded within the query window (`validTime = 5 ≤ 10`, `recordedTime = 8 ≤ 10`)
    to alter `bitemporalSnapshot 10 10`. -/
theorem in_window_backdated_append_changes_snapshot :
    let e : BeliefEntry Nat := ⟨42, 5, 8, none, none⟩
    bitemporalSnapshot 10 10 ([] ++ [e]) ≠ bitemporalSnapshot 10 10 [] := by
  intro e
  decide

-------------------------------------------------------------------------------
-- 3. Chronological hash-chain binding and isolated hypothesis limits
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

private theorem snoc_inj {α : Type} :
    ∀ (xs ys : List α) (x y : α), xs ++ [x] = ys ++ [y] → xs = ys ∧ x = y
  | [], [], x, y, h => by
    injection h with hxy _
    exact ⟨rfl, hxy⟩
  | [], _ :: ys, _, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    injection h with _ htail
    cases ys <;> cases htail
  | _ :: xs, [], _, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    injection h with _ htail
    cases xs <;> cases htail
  | a :: xs, b :: ys, x, y, h => by
    simp only [List.cons_append] at h
    injection h with hab htail
    have ⟨hxs, hxy⟩ := snoc_inj xs ys x y htail
    exact ⟨by rw [hab, hxs], hxy⟩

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

/-- Isolated limit witness for `InjectiveHash`: with `genesis = 0` and constant
    output `1`, `GenesisFresh` still holds while `InjectiveHash` fails, letting
    two distinct single-entry ledgers share the same tip. -/
theorem colliding_hash_allows_distinct_ledgers_same_tip :
    let constHash : Nat → BeliefEntry Nat → Nat := fun _ _ => 1
    let l₁ : List (BeliefEntry Nat) := [⟨1, 1, 1, none, none⟩]
    let l₂ : List (BeliefEntry Nat) := [⟨2, 1, 1, none, none⟩]
    GenesisFresh constHash 0 ∧
    ¬ InjectiveHash constHash ∧
    l₁ ≠ l₂ ∧
    computeTip constHash 0 l₁ = computeTip constHash 0 l₂ := by
  intro constHash l₁ l₂
  refine ⟨fun _ _ h => Nat.noConfusion h, ?_, by decide, rfl⟩
  intro hinj
  have h := hinj 0 0 ⟨1, 1, 1, none, none⟩ ⟨2, 1, 1, none, none⟩ rfl
  exact absurd h.2 (by decide)

/-- Distinguished entry used to construct an injective step function with a
    genesis fixed point. -/
def genesisAnchorEntry : BeliefEntry Nat := ⟨0, 0, 0, none, none⟩

/-- Injective step function over `List (BeliefEntry Nat)` that maps
    `([], genesisAnchorEntry)` back to `[]` and appends for all other inputs,
    preserving `InjectiveHash` while violating `GenesisFresh []`. -/
def fixedGenesisHash (acc : List (BeliefEntry Nat)) (e : BeliefEntry Nat) :
    List (BeliefEntry Nat) :=
  if acc = [] ∧ e = genesisAnchorEntry then [] else acc ++ [e]

private theorem append_singleton_ne_nil {α : Type} (xs : List α) (x : α) :
    xs ++ [x] ≠ [] := by
  cases xs <;> intro h <;> cases h

/-- Isolated limit witness for `GenesisFresh`: `fixedGenesisHash` satisfies
    `InjectiveHash` while violating `GenesisFresh []`, allowing `[]` and
    `[genesisAnchorEntry]` to share the same tip `[]`. -/
theorem nonfresh_genesis_allows_distinct_ledgers_same_tip :
    let l₁ : List (BeliefEntry Nat) := []
    let l₂ : List (BeliefEntry Nat) := [genesisAnchorEntry]
    InjectiveHash fixedGenesisHash ∧
    ¬ GenesisFresh fixedGenesisHash [] ∧
    l₁ ≠ l₂ ∧
    computeTip fixedGenesisHash [] l₁ = computeTip fixedGenesisHash [] l₂ := by
  intro l₁ l₂
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro h₁ h₂ e₁ e₂ hEq
    dsimp only [fixedGenesisHash] at hEq
    by_cases c₁ : h₁ = [] ∧ e₁ = genesisAnchorEntry
    · by_cases c₂ : h₂ = [] ∧ e₂ = genesisAnchorEntry
      · exact ⟨c₁.1.trans c₂.1.symm, c₁.2.trans c₂.2.symm⟩
      · simp only [c₁, c₂, ↓reduceIte] at hEq
        exact False.elim (append_singleton_ne_nil h₂ e₂ hEq.symm)
    · by_cases c₂ : h₂ = [] ∧ e₂ = genesisAnchorEntry
      · simp only [c₁, c₂, ↓reduceIte] at hEq
        exact False.elim (append_singleton_ne_nil h₁ e₁ hEq)
      · simp only [c₁, c₂, ↓reduceIte] at hEq
        exact snoc_inj h₁ h₂ e₁ e₂ hEq
  · intro hgen
    exact hgen [] genesisAnchorEntry (by simp [fixedGenesisHash])
  · simp [l₁, l₂, computeTip, fixedGenesisHash]

-------------------------------------------------------------------------------
-- 4. Derived index anti-shrink guard & proposed max-counter merge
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

/-- Proposed pointwise join-semilattice merge retaining the larger recorded
    `accessCount` and latest `lastAccessed` timestamp across two snapshots
    (not a model of the current copy-then-swap CLP reindex implementation). -/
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

/-- Maximum-count preservation: merging two `RetrievalStats` snapshots yields
    an `accessCount` at least as large as each input's recorded count (it
    preserves the maximum observed count, not the sum of concurrent increments). -/
theorem mergeStats_preserves_max_accessCount (a b : RetrievalStats) :
    a.accessCount ≤ (mergeStats a b).accessCount ∧
    b.accessCount ≤ (mergeStats a b).accessCount :=
  ⟨Nat.le_max_left a.accessCount b.accessCount, Nat.le_max_right a.accessCount b.accessCount⟩

/-- Limit witness: a blind overwrite with a stale lower-count snapshot drops
    the higher recorded count that `mergeStats` preserves. -/
theorem blind_overwrite_loses_higher_access_count :
    let live : RetrievalStats := ⟨5, 100⟩
    let rebuilt : RetrievalStats := ⟨4, 90⟩
    rebuilt.accessCount < live.accessCount ∧
    (mergeStats live rebuilt).accessCount = live.accessCount := by
  intro live rebuilt
  decide

end HummblFormalization.CognitiveLedgerExhibit
