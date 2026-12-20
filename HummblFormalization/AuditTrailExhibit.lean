import Init

/-!
# Audit trail exhibit — dense sequence indexing, historical immutability, and retention-window safety

Formalization exhibit for HUMMBL compliance audit logs and retention-policy
governance (`MISSION.md`: "governance *when stated as theorems*"). Models an
append-only audit log (`AuditLog`) issuing dense 0-based sequential IDs
(`nextSeq`) together with a cutoff-based retention filter (`retainSince`).

## Main results

1. **Dense sequential indexing & uniqueness**: `SeqIndexed` (`entries.length =
   nextSeq` and every entry at index `i` carries `seq = i`) holds initially
   (`initLog_seqIndexed`), is preserved by every single append
   (`appendEntry_seqIndexed`) and every finite batch (`appendBatch_seqIndexed`),
   guarantees strict sequence ordering (`seqIndexed_strictly_ordered`), and
   guarantees global sequence uniqueness (`seqIndexed_unique_seq`).
2. **Historical immutability**: appending new audit records leaves every
   previously recorded index `i < log.entries.length` strictly unchanged
   (`appendEntry_preserves_existing`) and writes the new record at `log.nextSeq`
   (`appendEntry_places_latest`).
3. **Retention-window soundness, completeness, & idempotency**:
   `retainSince cutoff xs` retains an entry iff it belonged to `xs` and satisfies
   `cutoff ≤ e.timestamp` (`retainSince_mem_iff`), ensuring zero expired entries
   survive (`retainSince_all_fresh`) and zero in-window entries are lost
   (`retainSince_preserves_in_window`). Retention pruning is idempotent
   (`retainSince_idempotent`), monotone in cutoff (`retainSince_monotone_cutoff`),
   length-non-increasing (`retainSince_length_le`), and preserves strict
   chronological sequence order (`retainSince_preserves_strict_order`).

## What this is NOT

* Not a cryptographic Merkle/WORM storage engine, SQLite/Parquet log writer, or
  wall-clock retention cron job.
* Not a claim that any sibling compliance script compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.AuditTrailExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helper
-------------------------------------------------------------------------------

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

-------------------------------------------------------------------------------
-- 1. Audit log model & dense sequence indexing
-------------------------------------------------------------------------------

/-- Single immutable audit record with monotonic sequence ID, timestamp, and payload hash. -/
structure AuditEntry where
  seq : Nat
  timestamp : Nat
  payloadHash : Nat

/-- Append-only audit log tracking recorded entries and the next sequence ID. -/
structure AuditLog where
  entries : List AuditEntry
  nextSeq : Nat

/-- Empty initial audit log starting at sequence `0`. -/
def initLog : AuditLog :=
  { entries := [], nextSeq := 0 }

/-- Append a new audit entry stamped with `log.nextSeq`. -/
def appendEntry (log : AuditLog) (ts payloadHash : Nat) : AuditLog :=
  { entries := log.entries ++ [{ seq := log.nextSeq, timestamp := ts, payloadHash := payloadHash }]
    nextSeq := log.nextSeq + 1 }

/-- Append a finite batch of `(timestamp, payloadHash)` pairs sequentially. -/
def appendBatch : List (Nat × Nat) → AuditLog → AuditLog
  | [], log => log
  | (ts, h) :: rest, log => appendBatch rest (appendEntry log ts h)

/-- Indexed lookup at 0-based position `i`. -/
def entryAt : List AuditEntry → Nat → Option AuditEntry
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: rest, i + 1 => entryAt rest i

/-- Retention-window filter keeping all entries with `cutoff ≤ e.timestamp`. -/
def retainSince (cutoff : Nat) : List AuditEntry → List AuditEntry
  | [] => []
  | e :: rest =>
    match natLeBool cutoff e.timestamp with
    | true => e :: retainSince cutoff rest
    | false => retainSince cutoff rest

/-- Dense sequential indexing invariant: `entries.length = nextSeq` and entry `i` has `seq = i`. -/
def SeqIndexed (log : AuditLog) : Prop :=
  log.entries.length = log.nextSeq ∧
    ∀ i e, entryAt log.entries i = some e → e.seq = i

/-- Strict chronological sequence ordering across list indices. -/
def StrictlySeqOrdered (xs : List AuditEntry) : Prop :=
  ∀ i j ei ej, i < j → entryAt xs i = some ei → entryAt xs j = some ej → ei.seq < ej.seq

private theorem list_length_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => exact congrArg Nat.succ ih

private theorem entryAt_append_lt {xs ys : List AuditEntry} {i : Nat} (hi : i < xs.length) :
    entryAt (xs ++ ys) i = entryAt xs i := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem entryAt_append_eq {xs : List AuditEntry} {x : AuditEntry} :
    entryAt (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => exact ih

private theorem entryAt_append_gt {xs : List AuditEntry} {x : AuditEntry} {i : Nat}
    (hgt : xs.length < i) :
    entryAt (xs ++ [x]) i = none := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl 0 hgt)
    | succ i' =>
      cases i' with
      | zero => rfl
      | succ _ => rfl
  | cons _ tl ih =>
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hgt)
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hgt)

theorem initLog_seqIndexed : SeqIndexed initLog := by
  refine ⟨rfl, fun i e h => ?_⟩
  cases h

theorem appendEntry_seqIndexed (log : AuditLog) (ts payloadHash : Nat)
    (hidx : SeqIndexed log) :
    SeqIndexed (appendEntry log ts payloadHash) := by
  constructor
  · unfold appendEntry
    dsimp only
    rw [list_length_append_singleton, hidx.1]
  · intro i e hget
    unfold appendEntry at hget
    dsimp only at hget
    cases hle : natLeBool i log.entries.length with
    | true =>
      have hle' : i ≤ log.entries.length := (natLeBool_true_iff i log.entries.length).mp hle
      cases hlt : natLeBool (i + 1) log.entries.length with
      | true =>
        have hlt' : i < log.entries.length := (natLeBool_true_iff (i + 1) log.entries.length).mp hlt
        rw [entryAt_append_lt hlt'] at hget
        exact hidx.2 i e hget
      | false =>
        have hge : log.entries.length ≤ i :=
          Nat.le_of_lt_succ ((natLeBool_false_iff (i + 1) log.entries.length).mp hlt)
        have heq : i = log.entries.length := Nat.le_antisymm hle' hge
        rw [heq, entryAt_append_eq] at hget
        have he : ({ seq := log.nextSeq, timestamp := ts, payloadHash := payloadHash } : AuditEntry) = e :=
          Option.some.inj hget
        rw [← he, heq, hidx.1]
    | false =>
      have hgt : log.entries.length < i := (natLeBool_false_iff i log.entries.length).mp hle
      rw [entryAt_append_gt hgt] at hget
      cases hget

theorem appendBatch_seqIndexed (batch : List (Nat × Nat)) (log : AuditLog)
    (hidx : SeqIndexed log) :
    SeqIndexed (appendBatch batch log) := by
  induction batch generalizing log with
  | nil => exact hidx
  | cons pair rest ih =>
    cases pair with
    | mk ts h => exact ih (appendEntry log ts h) (appendEntry_seqIndexed log ts h hidx)

theorem seqIndexed_strictly_ordered (log : AuditLog) (hidx : SeqIndexed log) :
    StrictlySeqOrdered log.entries := by
  intro i j ei ej hlt hi hj
  rw [hidx.2 i ei hi, hidx.2 j ej hj]
  exact hlt

theorem seqIndexed_unique_seq (log : AuditLog) (hidx : SeqIndexed log)
    {i j : Nat} {ei ej : AuditEntry}
    (hi : entryAt log.entries i = some ei)
    (hj : entryAt log.entries j = some ej)
    (hseq : ei.seq = ej.seq) : i = j := by
  rw [hidx.2 i ei hi, hidx.2 j ej hj] at hseq
  exact hseq

theorem appendEntry_preserves_existing (log : AuditLog) (ts payloadHash i : Nat)
    (hi : i < log.entries.length) :
    entryAt (appendEntry log ts payloadHash).entries i = entryAt log.entries i :=
  entryAt_append_lt hi

theorem appendEntry_places_latest (log : AuditLog) (ts payloadHash : Nat)
    (hidx : SeqIndexed log) :
    entryAt (appendEntry log ts payloadHash).entries log.nextSeq =
    some { seq := log.nextSeq, timestamp := ts, payloadHash := payloadHash } := by
  unfold appendEntry
  dsimp only
  rw [← hidx.1]
  exact entryAt_append_eq

-------------------------------------------------------------------------------
-- 2. Retention-window soundness, completeness, idempotency, and order safety
-------------------------------------------------------------------------------

/-- Exact retention-window characterization: `e ∈ retainSince cutoff xs` iff
    `e ∈ xs ∧ cutoff ≤ e.timestamp`. -/
theorem retainSince_mem_iff (cutoff : Nat) (xs : List AuditEntry) (e : AuditEntry) :
    e ∈ retainSince cutoff xs ↔ e ∈ xs ∧ cutoff ≤ e.timestamp := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons hd tl ih =>
    dsimp only [retainSince]
    cases hc : natLeBool cutoff hd.timestamp with
    | true =>
      have hle : cutoff ≤ hd.timestamp := (natLeBool_true_iff cutoff hd.timestamp).mp hc
      constructor
      · intro hmem
        cases hmem with
        | head => exact ⟨List.Mem.head tl, hle⟩
        | tail _ htl =>
          have hpair := ih.mp htl
          exact ⟨List.Mem.tail hd hpair.1, hpair.2⟩
      · intro hpair
        cases hpair.1 with
        | head => exact List.Mem.head (retainSince cutoff tl)
        | tail _ htl => exact List.Mem.tail hd (ih.mpr ⟨htl, hpair.2⟩)
    | false =>
      have hlt : hd.timestamp < cutoff := (natLeBool_false_iff cutoff hd.timestamp).mp hc
      constructor
      · intro hmem
        have hpair := ih.mp hmem
        exact ⟨List.Mem.tail hd hpair.1, hpair.2⟩
      · intro hpair
        cases hpair.1 with
        | head =>
          exact False.elim (Nat.lt_irrefl cutoff (Nat.lt_of_le_of_lt hpair.2 hlt))
        | tail _ htl => exact ih.mpr ⟨htl, hpair.2⟩

theorem retainSince_all_fresh (cutoff : Nat) (xs : List AuditEntry) (e : AuditEntry)
    (hmem : e ∈ retainSince cutoff xs) : cutoff ≤ e.timestamp :=
  ((retainSince_mem_iff cutoff xs e).mp hmem).2

theorem retainSince_preserves_in_window (cutoff : Nat) (xs : List AuditEntry) (e : AuditEntry)
    (hmem : e ∈ xs) (hfresh : cutoff ≤ e.timestamp) : e ∈ retainSince cutoff xs :=
  (retainSince_mem_iff cutoff xs e).mpr ⟨hmem, hfresh⟩

theorem retainSince_idempotent (cutoff : Nat) (xs : List AuditEntry) :
    retainSince cutoff (retainSince cutoff xs) = retainSince cutoff xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [retainSince]
    cases hc : natLeBool cutoff hd.timestamp with
    | true =>
      dsimp only [retainSince]
      rw [hc]
      exact congrArg (List.cons hd) ih
    | false => exact ih

theorem retainSince_zero_all (xs : List AuditEntry) :
    retainSince 0 xs = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (List.cons hd) ih

theorem retainSince_monotone_cutoff {c₁ c₂ : Nat} (hle : c₁ ≤ c₂)
    (xs : List AuditEntry) (e : AuditEntry)
    (hmem : e ∈ retainSince c₂ xs) : e ∈ retainSince c₁ xs := by
  have hpair := (retainSince_mem_iff c₂ xs e).mp hmem
  exact (retainSince_mem_iff c₁ xs e).mpr ⟨hpair.1, Nat.le_trans hle hpair.2⟩

theorem retainSince_length_le (cutoff : Nat) (xs : List AuditEntry) :
    (retainSince cutoff xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    dsimp only [retainSince]
    cases natLeBool cutoff hd.timestamp with
    | true => exact Nat.succ_le_succ ih
    | false => exact Nat.le_trans ih (Nat.le_succ tl.length)

private theorem entryAt_cons_ordered {hd : AuditEntry} {tl : List AuditEntry}
    (hord : StrictlySeqOrdered (hd :: tl)) : StrictlySeqOrdered tl := fun i j ei ej hlt hi hj =>
  hord (i + 1) (j + 1) ei ej (Nat.succ_lt_succ hlt) hi hj

private theorem entryAt_mem {xs : List AuditEntry} {i : Nat} {e : AuditEntry}
    (h : entryAt xs i = some e) : e ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons hd tl ih =>
    cases i with
    | zero =>
      have heq : hd = e := Option.some.inj h
      rw [← heq]
      exact List.Mem.head tl
    | succ i' => exact List.Mem.tail hd (ih h)

private theorem mem_entryAt {xs : List AuditEntry} {e : AuditEntry}
    (h : e ∈ xs) : ∃ i, entryAt xs i = some e := by
  induction h with
  | head tl => exact ⟨0, rfl⟩
  | tail hd _ ih =>
    cases ih with
    | intro i hi => exact ⟨i + 1, hi⟩

/-- Retention pruning preserves strict chronological sequence ordering across
    all surviving audit entries. -/
theorem retainSince_preserves_strict_order (cutoff : Nat) (xs : List AuditEntry)
    (hord : StrictlySeqOrdered xs) : StrictlySeqOrdered (retainSince cutoff xs) := by
  induction xs with
  | nil =>
    intro i j ei ej _ hi
    cases hi
  | cons hd tl ih =>
    have ihtl : StrictlySeqOrdered (retainSince cutoff tl) :=
      ih (entryAt_cons_ordered hord)
    dsimp only [retainSince]
    cases natLeBool cutoff hd.timestamp with
    | false => exact ihtl
    | true =>
      intro i j ei ej hlt hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (Nat.lt_irrefl 0 hlt)
        | succ j' =>
          have hei : hd = ei := Option.some.inj hi
          have hmem_filt : ej ∈ retainSince cutoff tl := entryAt_mem hj
          have hmem_tl : ej ∈ tl := ((retainSince_mem_iff cutoff tl ej).mp hmem_filt).1
          cases mem_entryAt hmem_tl with
          | intro k hk =>
            rw [← hei]
            exact hord 0 (k + 1) hd ej (Nat.zero_lt_succ k) rfl hk
      | succ i' =>
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hlt)
        | succ j' => exact ihtl i' j' ei ej (Nat.lt_of_succ_lt_succ hlt) hi hj

end HummblFormalization.AuditTrailExhibit
