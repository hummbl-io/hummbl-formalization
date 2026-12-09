import Init

/-!
# Idempotency exhibit — append-only request deduplication and at-most-once execution

Formalization exhibit for HUMMBL durable-receipt deduplication and at-most-once
command delivery (`MISSION.md`: "governance *when stated as theorems*"). Models
a total deterministic deduplicating ledger (`seen : List Nat`, `appliedCount`,
`duplicateCount`) that records every unseen `requestId` in append-only order,
applies its side effect exactly once, and flags all subsequent replays as
duplicates (incrementing `duplicateCount` only, with zero change to `seen` or
`appliedCount`).

## Main results

1. **Append-only seen log**: every delivery extends `seen` only by appending at
   the tail (`stepId_prefix`, `runIds_prefix`), preserving all previously
   recorded request IDs (`stepId_preserves_mem`, `runIds_preserves_mem`), and
   every delivered ID in a trace is permanently recorded
   (`seen_contains_all_inputs`).
2. **At-most-once execution & duplicate flagging**: an already-seen `requestId`
   is flagged as a duplicate (`duplicate_flagged`) and produces zero effect or
   `seen`-log mutation (`duplicate_no_effect`); an unseen `requestId` is
   accepted (`fresh_accepted`), recorded in `seen`, and increments
   `appliedCount` by `1` (`fresh_records_and_increments`).
3. **Strong replay idempotency**: immediately replaying a `requestId` is always
   flagged as a duplicate (`second_delivery_is_duplicate`), and delivering the
   same `requestId` `k + 1` consecutive times yields the exact same `seen` log
   and `appliedCount` as delivering it once (`replay_k_times_same_effects`).
4. **Global invariant & exact accounting**: `WellFormed` (`NoDup seen ∧
   appliedCount = seen.length`) holds at initialization
   (`initState_wellFormed`) and across every finite request trace
   (`wellFormed_preserved`, `wellFormed_trace_preserved`); every delivery is
   counted either as applied or duplicate (`total_processed_step`,
   `total_processed_trace`), and `appliedCount` never increases by more than the
   input length (`appliedCount_bounded_by_inputs`).

## What this is NOT

* Not a distributed consensus log, SQLite/Postgres unique-index driver, or
  cryptographic hash-based request-ID generator.
* Not a claim that any sibling HTTP bus bridge compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.IdempotencyExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom equality & membership helpers
-------------------------------------------------------------------------------

/-- Structural equality on `Nat`, 4-arm exhaustive with zero axioms. -/
def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

private theorem natEq_true_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ b' => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
    | succ b' =>
      exact ⟨fun h => congrArg Nat.succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.succ.inj h)⟩

private theorem natEq_false_iff (a b : Nat) : natEq a b = false ↔ a ≠ b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩
    | succ b' => exact ⟨fun _ h => Nat.noConfusion h, fun _ => rfl⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun _ h => Nat.noConfusion h, fun _ => rfl⟩
    | succ b' =>
      exact ⟨fun h heq => (ih b').mp h (Nat.succ.inj heq),
             fun h => (ih b').mpr (fun heq => h (congrArg Nat.succ heq))⟩

/-- Structural membership test in `List Nat`, zero axioms. -/
def memNatBool (x : Nat) : List Nat → Bool
  | [] => false
  | hd :: tl =>
    match natEq x hd with
    | true => true
    | false => memNatBool x tl

theorem memNatBool_true_iff (x : Nat) (xs : List Nat) :
    memNatBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | cons hd tl ih =>
    unfold memNatBool
    cases heq : natEq x hd with
    | true =>
      have h : x = hd := (natEq_true_iff x hd).mp heq
      rw [h]
      exact ⟨fun _ => List.Mem.head tl, fun _ => rfl⟩
    | false =>
      have hne : x ≠ hd := (natEq_false_iff x hd).mp heq
      constructor
      · intro htl
        exact List.Mem.tail hd (ih.mp htl)
      · intro hmem
        cases hmem with
        | head => exact False.elim (hne rfl)
        | tail _ htl => exact ih.mpr htl

theorem memNatBool_false_iff (x : Nat) (xs : List Nat) :
    memNatBool x xs = false ↔ x ∉ xs := by
  constructor
  · intro hf hmem
    have ht : memNatBool x xs = true := (memNatBool_true_iff x xs).mpr hmem
    rw [hf] at ht
    exact Bool.noConfusion ht
  · intro hnmem
    cases hb : memNatBool x xs with
    | false => rfl
    | true => exact False.elim (hnmem ((memNatBool_true_iff x xs).mp hb))

private theorem mem_append_left {α : Type} {x : α} {xs ys : List α} (h : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction h with
  | head tl => exact List.Mem.head (tl ++ ys)
  | tail hd _ ih => exact List.Mem.tail hd ih

private theorem mem_append_right {α : Type} {x : α} (xs : List α) {ys : List α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons hd tl ih => exact List.Mem.tail hd ih

private theorem mem_append_or {α : Type} {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons hd tl ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head tl)
    | tail _ htl =>
      cases ih htl with
      | inl hl => exact Or.inl (List.Mem.tail hd hl)
      | inr hr => exact Or.inr hr

-------------------------------------------------------------------------------
-- 1. Deduplicating ledger model & append-only prefix laws
-------------------------------------------------------------------------------

/-- Deduplicating ledger state: append-only `seen` IDs and exact delivery counts. -/
structure DedupState where
  seen : List Nat
  appliedCount : Nat
  duplicateCount : Nat

/-- Outcome of delivering a single `requestId`. -/
structure ApplyOutcome where
  wasDuplicate : Bool
  nextState : DedupState

/-- Empty initial ledger state. -/
def initState : DedupState :=
  { seen := [], appliedCount := 0, duplicateCount := 0 }

/-- Total deterministic single-delivery deduplication transition. -/
def applyId (st : DedupState) (reqId : Nat) : ApplyOutcome :=
  match memNatBool reqId st.seen with
  | true =>
    { wasDuplicate := true
      nextState := { st with duplicateCount := st.duplicateCount + 1 } }
  | false =>
    { wasDuplicate := false
      nextState :=
        { seen := st.seen ++ [reqId]
          appliedCount := st.appliedCount + 1
          duplicateCount := st.duplicateCount } }

/-- Successor state after delivering one `requestId`. -/
def stepId (st : DedupState) (reqId : Nat) : DedupState :=
  (applyId st reqId).nextState

/-- Process a finite list of request IDs sequentially. -/
def runIds : List Nat → DedupState → DedupState
  | [], st => st
  | reqId :: rest, st => runIds rest (stepId st reqId)

/-- Repeat a single request ID `n` times. -/
def replicateId : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, reqId => reqId :: replicateId n reqId

/-- Append-only prefix relation on seen lists. -/
def IsPrefix (xs ys : List Nat) : Prop :=
  ∃ suf, ys = xs ++ suf

/-- Structural pairwise-distinctness predicate on `List Nat`. -/
inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons {hd : Nat} {tl : List Nat} : hd ∉ tl → NoDup tl → NoDup (hd :: tl)

/-- Global ledger invariant: `seen` has no duplicates and equals `appliedCount` in length. -/
def WellFormed (st : DedupState) : Prop :=
  NoDup st.seen ∧ st.appliedCount = st.seen.length

private theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (List.cons hd) ih

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (List.cons hd) ih

private theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add ys.length).symm
  | cons hd tl ih =>
    change (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
    rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

private theorem isPrefix_refl (xs : List Nat) : IsPrefix xs xs :=
  ⟨[], (list_append_nil xs).symm⟩

private theorem isPrefix_trans {xs ys zs : List Nat}
    (h1 : IsPrefix xs ys) (h2 : IsPrefix ys zs) : IsPrefix xs zs := by
  cases h1 with
  | intro s1 hs1 =>
    cases h2 with
    | intro s2 hs2 =>
      exact ⟨s1 ++ s2, by rw [hs2, hs1, list_append_assoc]⟩

theorem stepId_prefix (st : DedupState) (reqId : Nat) :
    IsPrefix st.seen (stepId st reqId).seen := by
  unfold stepId applyId
  cases memNatBool reqId st.seen with
  | true => exact isPrefix_refl st.seen
  | false => exact ⟨[reqId], rfl⟩

theorem runIds_prefix (ids : List Nat) (st : DedupState) :
    IsPrefix st.seen (runIds ids st).seen := by
  induction ids generalizing st with
  | nil => exact isPrefix_refl st.seen
  | cons reqId rest ih =>
    exact isPrefix_trans (stepId_prefix st reqId) (ih (stepId st reqId))

theorem stepId_preserves_mem (st : DedupState) (reqId x : Nat) (hx : x ∈ st.seen) :
    x ∈ (stepId st reqId).seen := by
  cases stepId_prefix st reqId with
  | intro suf hsuf =>
    rw [hsuf]
    exact mem_append_left hx

theorem runIds_preserves_mem (ids : List Nat) (st : DedupState) (x : Nat) (hx : x ∈ st.seen) :
    x ∈ (runIds ids st).seen := by
  cases runIds_prefix ids st with
  | intro suf hsuf =>
    rw [hsuf]
    exact mem_append_left hx

theorem stepId_records_id (st : DedupState) (reqId : Nat) :
    reqId ∈ (stepId st reqId).seen := by
  unfold stepId applyId
  cases hm : memNatBool reqId st.seen with
  | true => exact (memNatBool_true_iff reqId st.seen).mp hm
  | false => exact mem_append_right st.seen (List.Mem.head [])

/-- Every request ID delivered in a trace is permanently present in the final `seen` log. -/
theorem seen_contains_all_inputs (ids : List Nat) (st : DedupState) (x : Nat) (hx : x ∈ ids) :
    x ∈ (runIds ids st).seen := by
  induction ids generalizing st with
  | nil => cases hx
  | cons hd tl ih =>
    cases hx with
    | head =>
      exact runIds_preserves_mem tl (stepId st x) x (stepId_records_id st x)
    | tail _ htl =>
      exact ih (stepId st hd) htl

-------------------------------------------------------------------------------
-- 2. At-most-once execution & strong k-replay idempotency
-------------------------------------------------------------------------------

theorem duplicate_flagged (st : DedupState) (reqId : Nat) (hmem : reqId ∈ st.seen) :
    (applyId st reqId).wasDuplicate = true := by
  unfold applyId
  have ht : memNatBool reqId st.seen = true := (memNatBool_true_iff reqId st.seen).mpr hmem
  rw [ht]

theorem fresh_accepted (st : DedupState) (reqId : Nat) (hnmem : reqId ∉ st.seen) :
    (applyId st reqId).wasDuplicate = false := by
  unfold applyId
  have hf : memNatBool reqId st.seen = false := (memNatBool_false_iff reqId st.seen).mpr hnmem
  rw [hf]

theorem duplicate_no_effect (st : DedupState) (reqId : Nat) (hmem : reqId ∈ st.seen) :
    (stepId st reqId).appliedCount = st.appliedCount ∧
      (stepId st reqId).seen = st.seen := by
  unfold stepId applyId
  have ht : memNatBool reqId st.seen = true := (memNatBool_true_iff reqId st.seen).mpr hmem
  rw [ht]
  exact ⟨rfl, rfl⟩

theorem fresh_records_and_increments (st : DedupState) (reqId : Nat) (hnmem : reqId ∉ st.seen) :
    reqId ∈ (stepId st reqId).seen ∧
      (stepId st reqId).appliedCount = st.appliedCount + 1 := by
  unfold stepId applyId
  have hf : memNatBool reqId st.seen = false := (memNatBool_false_iff reqId st.seen).mpr hnmem
  rw [hf]
  exact ⟨mem_append_right st.seen (List.Mem.head []), rfl⟩

theorem second_delivery_is_duplicate (st : DedupState) (reqId : Nat) :
    (applyId (stepId st reqId) reqId).wasDuplicate = true :=
  duplicate_flagged (stepId st reqId) reqId (stepId_records_id st reqId)

private theorem replay_after_seen_invariant (k : Nat) (st : DedupState) (reqId : Nat)
    (hmem : reqId ∈ st.seen) :
    (runIds (replicateId k reqId) st).appliedCount = st.appliedCount ∧
      (runIds (replicateId k reqId) st).seen = st.seen := by
  induction k generalizing st with
  | zero => exact ⟨rfl, rfl⟩
  | succ k' ih =>
    have hstep := duplicate_no_effect st reqId hmem
    have hmem' : reqId ∈ (stepId st reqId).seen := by
      rw [hstep.2]
      exact hmem
    have hrec := ih (stepId st reqId) hmem'
    exact ⟨Eq.trans hrec.1 hstep.1, Eq.trans hrec.2 hstep.2⟩

/-- Strong `k`-replay idempotency: delivering the same `requestId` `k + 1`
    consecutive times yields the exact same `appliedCount` and `seen` log as
    delivering it once (while `duplicateCount` records the `k` extra replays). -/
theorem replay_k_times_same_effects (k : Nat) (st : DedupState) (reqId : Nat) :
    (runIds (replicateId (k + 1) reqId) st).appliedCount = (stepId st reqId).appliedCount ∧
      (runIds (replicateId (k + 1) reqId) st).seen = (stepId st reqId).seen :=
  replay_after_seen_invariant k (stepId st reqId) reqId (stepId_records_id st reqId)

-------------------------------------------------------------------------------
-- 3. Global invariant & exact delivery accounting
-------------------------------------------------------------------------------

private theorem noDup_append_singleton {xs : List Nat} {x : Nat}
    (hnd : NoDup xs) (hnmem : x ∉ xs) : NoDup (xs ++ [x]) := by
  induction hnd with
  | nil => exact NoDup.cons (fun h => by cases h) NoDup.nil
  | @cons hd tl hnot _ ih =>
    have hne : x ≠ hd := fun h => hnmem (by rw [h]; exact List.Mem.head tl)
    have hntl : x ∉ tl := fun h => hnmem (List.Mem.tail hd h)
    have hhd_not : hd ∉ tl ++ [x] := by
      intro hmem
      cases mem_append_or hmem with
      | inl hl => exact hnot hl
      | inr hr =>
        cases hr with
        | head => exact hne rfl
        | tail _ hnil => cases hnil
    exact NoDup.cons hhd_not (ih hntl)

theorem initState_wellFormed : WellFormed initState :=
  ⟨NoDup.nil, rfl⟩

theorem wellFormed_preserved (st : DedupState) (reqId : Nat) (hwf : WellFormed st) :
    WellFormed (stepId st reqId) := by
  unfold WellFormed stepId applyId
  cases hm : memNatBool reqId st.seen with
  | true => exact hwf
  | false =>
    have hnmem : reqId ∉ st.seen := (memNatBool_false_iff reqId st.seen).mp hm
    constructor
    · exact noDup_append_singleton hwf.1 hnmem
    · dsimp only
      rw [hwf.2, list_length_append]
      rfl

theorem wellFormed_trace_preserved (ids : List Nat) (st : DedupState) (hwf : WellFormed st) :
    WellFormed (runIds ids st) := by
  induction ids generalizing st with
  | nil => exact hwf
  | cons reqId rest ih => exact ih (stepId st reqId) (wellFormed_preserved st reqId hwf)

theorem total_processed_step (st : DedupState) (reqId : Nat) :
    (stepId st reqId).appliedCount + (stepId st reqId).duplicateCount =
    st.appliedCount + st.duplicateCount + 1 := by
  unfold stepId applyId
  cases memNatBool reqId st.seen with
  | true =>
    dsimp only
    rw [Nat.add_assoc]
  | false =>
    dsimp only
    rw [Nat.add_assoc, Nat.add_comm 1 st.duplicateCount, ← Nat.add_assoc]

theorem total_processed_trace (ids : List Nat) (st : DedupState) :
    (runIds ids st).appliedCount + (runIds ids st).duplicateCount =
    st.appliedCount + st.duplicateCount + ids.length := by
  induction ids generalizing st with
  | nil => exact (Nat.add_zero _).symm
  | cons reqId rest ih =>
    rw [runIds, ih (stepId st reqId), total_processed_step st reqId]
    change st.appliedCount + st.duplicateCount + 1 + rest.length =
      st.appliedCount + st.duplicateCount + (rest.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem appliedCount_monotone (st : DedupState) (reqId : Nat) :
    st.appliedCount ≤ (stepId st reqId).appliedCount := by
  unfold stepId applyId
  cases memNatBool reqId st.seen with
  | true => exact Nat.le_refl st.appliedCount
  | false => exact Nat.le_succ st.appliedCount

theorem appliedCount_bounded_by_inputs (ids : List Nat) (st : DedupState) :
    (runIds ids st).appliedCount ≤ st.appliedCount + ids.length := by
  induction ids generalizing st with
  | nil => exact Nat.le_refl st.appliedCount
  | cons reqId rest ih =>
    have hstep : (stepId st reqId).appliedCount ≤ st.appliedCount + 1 := by
      unfold stepId applyId
      cases memNatBool reqId st.seen with
      | true => exact Nat.le_succ st.appliedCount
      | false => exact Nat.le_refl (st.appliedCount + 1)
    have h1 : (runIds rest (stepId st reqId)).appliedCount ≤
        (stepId st reqId).appliedCount + rest.length := ih (stepId st reqId)
    have h2 : (stepId st reqId).appliedCount + rest.length ≤
        (st.appliedCount + 1) + rest.length := Nat.add_le_add_right hstep rest.length
    have h3 : (st.appliedCount + 1) + rest.length = st.appliedCount + (rest.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [h3] at h2
    exact Nat.le_trans h1 h2

end HummblFormalization.IdempotencyExhibit
