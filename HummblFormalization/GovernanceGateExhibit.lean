import Init

/-!
# Governance gate exhibit — append-only audit logs and fail-closed consensus merge safety

Formalization exhibit for HUMMBL governance invariants (`MISSION.md`:
"governance *when stated as theorems*"). Models an append-only audit log
(`IsPrefix`) and a fail-closed consensus merge gate (`MergeAuthorized`)
requiring exact-head binding, non-author seats, distinct model lineages,
seat deduplication, and absence of blocking verdicts (`veto`, `changes`,
`hold`).

## Main results

1. **Append-only audit log invariants**: `IsPrefix` is a preorder
   (`isPrefix_refl`, `isPrefix_trans`), is length-monotone
   (`isPrefix_length_le`), guarantees receipt permanence
   (`isPrefix_preserves_mem`), and preserves every historical entry at its
   original index (`isPrefix_preserves_get`).
2. **Receipt validity & disjointness**: executable predicate
   `isValidAcceptBool` agrees identically with logical `ValidAccept`
   (`isValidAcceptBool_true_iff`); self-reviews (`self_review_not_valid`),
   same-lineage reviews (`same_lineage_not_valid`), and stale-head receipts
   (`stale_head_not_valid`) are never valid accepts.
3. **Seat deduplication & ballot-stuffing obstruction**: `acceptSeats`
   contains no duplicate reviewer seats (`acceptSeats_noDup`), every counted
   seat is backed by a valid accept receipt (`mem_acceptSeats_exists_valid`),
   any log authored by a single reviewer seat has `≤ 1` counted accept
   (`ballot_stuffing_bounded`), and head movement invalidates all prior-head
   accepts (`head_movement_voids_accepts`).
4. **Fail-closed consensus merge gate**:
   * Empty logs never authorize any positive quorum (`empty_log_blocks_merge`).
   * Any `veto`, `changes`, or `hold` on the current head blocks merge
     regardless of accept count (`veto_blocks_merge`, `changes_blocks_merge`,
     `hold_blocks_merge`), and blocking signals persist under append-only
     extensions (`blocking_signal_permanent_under_append`).
   * A single reviewer seat cannot satisfy quorum `≥ 2`
     (`single_seat_cannot_meet_two_quorum`), and head movement blocks merge on
     a prior-head-only log (`head_movement_blocks_merge`).
   * Concrete two-seat disjoint-lineage witness satisfies quorum 2
     (`twoSeatLog_authorized`), while appending a veto revokes authorization
     (`twoSeatLog_veto_revokes`).

## What this is NOT

* Not cryptographic signature verification (Ed25519/GPG) or a full model of
  supersession/tombstone re-reviews after a `changes` receipt.
* Not a per-head author-identity consensus check across receipts: `ValidAccept`
  and `MergeAuthorized` check `reviewerSeat ≠ authorSeat` and
  `reviewerLineage ≠ authorLineage` per receipt, assuming as an external
  precondition that all receipts for a given `head` agree on a single
  authoritative `(authorSeat, authorLineage)` pair.
* Not a claim that any external Python/GitHub merge script compiles from this
  Lean model; it formalizes the abstract gate safety invariants only.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.GovernanceGateExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom boolean equality helpers
-------------------------------------------------------------------------------

/-- Structural natural-number equality (reduces definitionally, zero axioms). -/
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
    | succ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
    | succ b' =>
      exact ⟨fun h => congrArg Nat.succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.succ.inj h)⟩

private theorem natEq_false_iff (a b : Nat) : natEq a b = false ↔ a ≠ b := by
  cases h : natEq a b with
  | true =>
    have heq : a = b := (natEq_true_iff a b).mp h
    exact ⟨fun hf => Bool.noConfusion hf, fun hne => False.elim (hne heq)⟩
  | false =>
    exact ⟨fun _ heq => Bool.noConfusion (Eq.trans (Eq.symm h) ((natEq_true_iff a b).mpr heq)),
           fun _ => rfl⟩

private theorem bool_and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => Bool.noConfusion h, fun ⟨ha, _⟩ => Bool.noConfusion ha⟩
  | true =>
    cases b with
    | false => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hb⟩ => Bool.noConfusion hb⟩
    | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem bool_not_true_iff (a : Bool) : (!a) = true ↔ a = false := by
  cases a with
  | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

-------------------------------------------------------------------------------
-- 1. Append-only audit log invariants
-------------------------------------------------------------------------------

/-- `log₁` is a prefix of `log₂` when `log₂` extends `log₁` by appending a tail. -/
def IsPrefix {α : Type} (log₁ log₂ : List α) : Prop :=
  ∃ tail, log₁ ++ tail = log₂

/-- Safe indexed lookup on a list. -/
def getEntry {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => getEntry xs i

private theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem list_append_length {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact Eq.symm (Nat.zero_add ys.length)
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.add_right_comm]

private theorem mem_append_left {α : Type} {x : α} {xs : List α} (ys : List α)
    (hx : x ∈ xs) : x ∈ xs ++ ys := by
  induction hx with
  | head => exact List.Mem.head _
  | tail y _ ih => exact List.Mem.tail y ih

private theorem getEntry_append_left {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) :
    getEntry (xs ++ ys) i = getEntry xs i := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

theorem isPrefix_refl {α : Type} (log : List α) : IsPrefix log log :=
  ⟨[], list_append_nil log⟩

theorem isPrefix_trans {α : Type} {a b c : List α}
    (h₁ : IsPrefix a b) (h₂ : IsPrefix b c) : IsPrefix a c := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  refine ⟨t₁ ++ t₂, ?_⟩
  rw [← list_append_assoc, ht₁, ht₂]

theorem isPrefix_length_le {α : Type} {log₁ log₂ : List α}
    (h : IsPrefix log₁ log₂) : log₁.length ≤ log₂.length := by
  rcases h with ⟨tail, htail⟩
  rw [← htail, list_append_length]
  exact Nat.le_add_right log₁.length tail.length

/-- Receipt permanence: once recorded in `log₁`, an entry persists in every
    append-only extension `log₂`. -/
theorem isPrefix_preserves_mem {α : Type} {log₁ log₂ : List α}
    (h : IsPrefix log₁ log₂) {x : α} (hx : x ∈ log₁) : x ∈ log₂ := by
  rcases h with ⟨tail, htail⟩
  rw [← htail]
  exact mem_append_left tail hx

/-- Historical immutability: every entry at index `i < log₁.length` is
    unchanged in every append-only extension `log₂`. -/
theorem isPrefix_preserves_get {α : Type} {log₁ log₂ : List α}
    (h : IsPrefix log₁ log₂) (i : Nat) (hi : i < log₁.length) :
    getEntry log₂ i = getEntry log₁ i := by
  rcases h with ⟨tail, htail⟩
  rw [← htail]
  exact getEntry_append_left log₁ tail i hi

-------------------------------------------------------------------------------
-- 2. Review receipts, verdicts, and disjointness
-------------------------------------------------------------------------------

/-- Review verdict vocabulary for merge gating. -/
inductive Verdict where
  | adopt
  | changes
  | veto
  | hold
  deriving DecidableEq

/-- Structured review receipt bound to a commit head, author/reviewer seats,
    and model lineages. -/
structure ReviewReceipt where
  head : Nat
  authorSeat : Nat
  reviewerSeat : Nat
  authorLineage : Nat
  reviewerLineage : Nat
  verdict : Verdict

/-- Blocking verdicts that fail-close the consensus merge gate. -/
def isBlockingVerdict : Verdict → Bool
  | Verdict.adopt => false
  | Verdict.changes => true
  | Verdict.veto => true
  | Verdict.hold => true

private def isAdoptBool : Verdict → Bool
  | Verdict.adopt => true
  | Verdict.changes => false
  | Verdict.veto => false
  | Verdict.hold => false

private theorem isAdoptBool_true_iff (v : Verdict) :
    isAdoptBool v = true ↔ v = Verdict.adopt := by
  cases v with
  | adopt => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | changes => exact ⟨fun h => Bool.noConfusion h, fun h => Verdict.noConfusion h⟩
  | veto => exact ⟨fun h => Bool.noConfusion h, fun h => Verdict.noConfusion h⟩
  | hold => exact ⟨fun h => Bool.noConfusion h, fun h => Verdict.noConfusion h⟩

/-- Executable check for a valid non-author, cross-lineage accept receipt on `head`. -/
def isValidAcceptBool (head : Nat) (r : ReviewReceipt) : Bool :=
  natEq r.head head &&
  isAdoptBool r.verdict &&
  !(natEq r.reviewerSeat r.authorSeat) &&
  !(natEq r.reviewerLineage r.authorLineage)

/-- Logical specification of a valid non-author, cross-lineage accept receipt on `head`. -/
def ValidAccept (head : Nat) (r : ReviewReceipt) : Prop :=
  r.head = head ∧
  r.verdict = Verdict.adopt ∧
  r.reviewerSeat ≠ r.authorSeat ∧
  r.reviewerLineage ≠ r.authorLineage

theorem isValidAcceptBool_true_iff (head : Nat) (r : ReviewReceipt) :
    isValidAcceptBool head r = true ↔ ValidAccept head r := by
  unfold isValidAcceptBool ValidAccept
  constructor
  · intro h
    have ⟨h123, h4⟩ := (bool_and_true_iff _ _).mp h
    have ⟨h12, h3⟩ := (bool_and_true_iff _ _).mp h123
    have ⟨h1, h2⟩ := (bool_and_true_iff _ _).mp h12
    exact ⟨(natEq_true_iff _ _).mp h1,
           (isAdoptBool_true_iff _).mp h2,
           (natEq_false_iff _ _).mp ((bool_not_true_iff _).mp h3),
           (natEq_false_iff _ _).mp ((bool_not_true_iff _).mp h4)⟩
  · intro ⟨h1, h2, h3, h4⟩
    have b1 : natEq r.head head = true := (natEq_true_iff _ _).mpr h1
    have b2 : isAdoptBool r.verdict = true := (isAdoptBool_true_iff _).mpr h2
    have b3 : (!natEq r.reviewerSeat r.authorSeat) = true :=
      (bool_not_true_iff (natEq r.reviewerSeat r.authorSeat)).mpr ((natEq_false_iff _ _).mpr h3)
    have b4 : (!natEq r.reviewerLineage r.authorLineage) = true :=
      (bool_not_true_iff (natEq r.reviewerLineage r.authorLineage)).mpr ((natEq_false_iff _ _).mpr h4)
    exact (bool_and_true_iff _ _).mpr
      ⟨(bool_and_true_iff _ _).mpr
        ⟨(bool_and_true_iff _ _).mpr ⟨b1, b2⟩, b3⟩, b4⟩

theorem self_review_not_valid (head : Nat) (r : ReviewReceipt)
    (hself : r.reviewerSeat = r.authorSeat) :
    ¬ ValidAccept head r :=
  fun hv => hv.2.2.1 hself

theorem same_lineage_not_valid (head : Nat) (r : ReviewReceipt)
    (hsame : r.reviewerLineage = r.authorLineage) :
    ¬ ValidAccept head r :=
  fun hv => hv.2.2.2 hsame

theorem stale_head_not_valid (head : Nat) (r : ReviewReceipt)
    (hstale : r.head ≠ head) :
    ¬ ValidAccept head r :=
  fun hv => hstale hv.1

-------------------------------------------------------------------------------
-- 3. Deduplicated seat counting & ballot-stuffing obstruction
-------------------------------------------------------------------------------

/-- Boolean membership test for `Nat` lists. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
    match natEq x y with
    | true => true
    | false => memNat x ys

/-- Insert `x` into `xs` only if absent. -/
def insertUnique (x : Nat) (xs : List Nat) : List Nat :=
  match memNat x xs with
  | true => xs
  | false => x :: xs

/-- Inductive duplicate-free invariant for `Nat` lists. -/
def NoDupNat : List Nat → Prop
  | [] => True
  | x :: xs => memNat x xs = false ∧ NoDupNat xs

/-- Deduplicated list of distinct reviewer seats with valid accepts on `head`. -/
def acceptSeats (head : Nat) : List ReviewReceipt → List Nat
  | [] => []
  | r :: rs =>
    match isValidAcceptBool head r with
    | true => insertUnique r.reviewerSeat (acceptSeats head rs)
    | false => acceptSeats head rs

private theorem memNat_cons_true {x y : Nat} {ys : List Nat}
    (h : memNat x (y :: ys) = true) : x = y ∨ memNat x ys = true := by
  unfold memNat at h
  cases hxy : natEq x y with
  | true => exact Or.inl ((natEq_true_iff x y).mp hxy)
  | false =>
    rw [hxy] at h
    exact Or.inr h

private theorem memNat_insertUnique_iff (x y : Nat) (xs : List Nat) :
    memNat y (insertUnique x xs) = true ↔ y = x ∨ memNat y xs = true := by
  unfold insertUnique
  cases hmx : memNat x xs with
  | true =>
    constructor
    · intro hy; exact Or.inr hy
    · intro hor
      cases hor with
      | inl hyx => rw [hyx]; exact hmx
      | inr hy => exact hy
  | false =>
    constructor
    · intro hy; exact memNat_cons_true hy
    · intro hor
      unfold memNat
      cases hor with
      | inl hyx =>
        have hb : natEq y x = true := (natEq_true_iff y x).mpr hyx
        rw [hb]
      | inr hy =>
        cases natEq y x with
        | true => rfl
        | false => exact hy

private theorem insertUnique_noDup (x : Nat) (xs : List Nat) (h : NoDupNat xs) :
    NoDupNat (insertUnique x xs) := by
  unfold insertUnique
  cases hmx : memNat x xs with
  | true => exact h
  | false => exact ⟨hmx, h⟩

theorem acceptSeats_noDup (head : Nat) (log : List ReviewReceipt) :
    NoDupNat (acceptSeats head log) := by
  induction log with
  | nil => trivial
  | cons r rs ih =>
    unfold acceptSeats
    cases isValidAcceptBool head r with
    | true => exact insertUnique_noDup r.reviewerSeat (acceptSeats head rs) ih
    | false => exact ih

/-- Every seat counted in `acceptSeats` is backed by a valid accept receipt in `log`. -/
theorem mem_acceptSeats_exists_valid (head : Nat) (log : List ReviewReceipt) (s : Nat)
    (hm : memNat s (acceptSeats head log) = true) :
    ∃ r, r ∈ log ∧ ValidAccept head r ∧ r.reviewerSeat = s := by
  induction log with
  | nil => exact Bool.noConfusion hm
  | cons r rs ih =>
    unfold acceptSeats at hm
    cases hv : isValidAcceptBool head r with
    | true =>
      rw [hv] at hm
      cases (memNat_insertUnique_iff r.reviewerSeat s (acceptSeats head rs)).mp hm with
      | inl heq =>
        exact ⟨r, List.Mem.head rs, (isValidAcceptBool_true_iff head r).mp hv, Eq.symm heq⟩
      | inr htail =>
        rcases ih htail with ⟨r', hmem', hval', hseat'⟩
        exact ⟨r', List.Mem.tail r hmem', hval', hseat'⟩
    | false =>
      rw [hv] at hm
      rcases ih hm with ⟨r', hmem', hval', hseat'⟩
      exact ⟨r', List.Mem.tail r hmem', hval', hseat'⟩

private theorem natEq_refl (x : Nat) : natEq x x = true :=
  (natEq_true_iff x x).mpr rfl

private theorem memNat_head_eq (x : Nat) (xs : List Nat) : memNat x (x :: xs) = true := by
  change (match natEq x x with | true => true | false => memNat x xs) = true
  rw [natEq_refl x]

private theorem memNat_tail_eq (x y : Nat) (xs : List Nat) (h : memNat x xs = true) :
    memNat x (y :: xs) = true := by
  change (match natEq x y with | true => true | false => memNat x xs) = true
  cases natEq x y with
  | true => rfl
  | false => exact h

private theorem noDup_single_val_len_le_one (s : Nat) (xs : List Nat)
    (hnd : NoDupNat xs) (hall : ∀ y, memNat y xs = true → y = s) :
    xs.length ≤ 1 := by
  cases xs with
  | nil => exact Nat.zero_le 1
  | cons x rest =>
    rcases hnd with ⟨hxnot, _⟩
    have hxs : x = s := hall x (memNat_head_eq x rest)
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons z zs =>
      have hzmem : memNat z (x :: z :: zs) = true :=
        memNat_tail_eq z x (z :: zs) (memNat_head_eq z zs)
      have hzs : z = s := hall z hzmem
      have hzx : z = x := Eq.trans hzs (Eq.symm hxs)
      have hxz_in : memNat x (z :: zs) = true := by
        rw [hzx]
        exact memNat_head_eq x zs
      rw [hxnot] at hxz_in
      exact Bool.noConfusion hxz_in

/-- Ballot-stuffing obstruction: any log whose receipts all come from a single
    reviewer seat `s` yields at most `1` deduplicated accept. -/
theorem ballot_stuffing_bounded (head s : Nat) (log : List ReviewReceipt)
    (hall : ∀ r, r ∈ log → r.reviewerSeat = s) :
    (acceptSeats head log).length ≤ 1 := by
  apply noDup_single_val_len_le_one s (acceptSeats head log) (acceptSeats_noDup head log)
  intro y hy
  rcases mem_acceptSeats_exists_valid head log y hy with ⟨r, hmem, _, hseat⟩
  exact Eq.trans (Eq.symm hseat) (hall r hmem)

/-- Head-movement invalidation: a log whose receipts all target `head₁` yields
    zero valid accepts for any distinct head `head₂ ≠ head₁`. -/
theorem head_movement_voids_accepts (head₁ head₂ : Nat) (hne : head₁ ≠ head₂)
    (log : List ReviewReceipt) (hall : ∀ r, r ∈ log → r.head = head₁) :
    acceptSeats head₂ log = [] := by
  induction log with
  | nil => rfl
  | cons r rs ih =>
    unfold acceptSeats
    have hrhead : r.head = head₁ := hall r (List.Mem.head rs)
    have hbf : isValidAcceptBool head₂ r = false := by
      cases hv : isValidAcceptBool head₂ r with
      | false => rfl
      | true =>
        have hva := (isValidAcceptBool_true_iff head₂ r).mp hv
        exact False.elim (hne (Eq.trans (Eq.symm hrhead) hva.1))
    rw [hbf]
    exact ih (fun r' hm' => hall r' (List.Mem.tail r hm'))

-------------------------------------------------------------------------------
-- 4. Fail-closed consensus merge gate
-------------------------------------------------------------------------------

/-- Presence of any blocking verdict (`veto`, `changes`, `hold`) targeting `head`. -/
def HasBlockingSignal (head : Nat) (log : List ReviewReceipt) : Prop :=
  ∃ r, r ∈ log ∧ r.head = head ∧ isBlockingVerdict r.verdict = true

/-- Fail-closed consensus merge authorization predicate.
    Precondition for log-wide non-author semantics: all receipts in `log`
    targeting `head` agree on a single `(authorSeat, authorLineage)` pair,
    since `ValidAccept` checks reviewer/author disjointness per receipt. -/
def MergeAuthorized (head minQuorum : Nat) (log : List ReviewReceipt) : Prop :=
  ¬ HasBlockingSignal head log ∧ minQuorum ≤ (acceptSeats head log).length

theorem empty_log_blocks_merge (head minQuorum : Nat) (hq : 1 ≤ minQuorum) :
    ¬ MergeAuthorized head minQuorum [] := by
  intro ⟨_, hlen⟩
  have hle : 1 ≤ 0 := Nat.le_trans hq hlen
  exact Nat.not_succ_le_zero 0 hle

theorem veto_blocks_merge (head minQuorum : Nat) (log : List ReviewReceipt)
    (r : ReviewReceipt) (hmem : r ∈ log) (hhead : r.head = head)
    (hveto : r.verdict = Verdict.veto) :
    ¬ MergeAuthorized head minQuorum log := by
  intro ⟨hnoblk, _⟩
  apply hnoblk
  refine ⟨r, hmem, hhead, ?_⟩
  rw [hveto]
  rfl

theorem changes_blocks_merge (head minQuorum : Nat) (log : List ReviewReceipt)
    (r : ReviewReceipt) (hmem : r ∈ log) (hhead : r.head = head)
    (hchg : r.verdict = Verdict.changes) :
    ¬ MergeAuthorized head minQuorum log := by
  intro ⟨hnoblk, _⟩
  apply hnoblk
  refine ⟨r, hmem, hhead, ?_⟩
  rw [hchg]
  rfl

theorem hold_blocks_merge (head minQuorum : Nat) (log : List ReviewReceipt)
    (r : ReviewReceipt) (hmem : r ∈ log) (hhead : r.head = head)
    (hhold : r.verdict = Verdict.hold) :
    ¬ MergeAuthorized head minQuorum log := by
  intro ⟨hnoblk, _⟩
  apply hnoblk
  refine ⟨r, hmem, hhead, ?_⟩
  rw [hhold]
  rfl

theorem single_seat_cannot_meet_two_quorum (head minQuorum s : Nat)
    (hq : 2 ≤ minQuorum) (log : List ReviewReceipt)
    (hall : ∀ r, r ∈ log → r.reviewerSeat = s) :
    ¬ MergeAuthorized head minQuorum log := by
  intro ⟨_, hlen⟩
  have hbound : (acceptSeats head log).length ≤ 1 := ballot_stuffing_bounded head s log hall
  have h2le1 : 2 ≤ 1 := Nat.le_trans hq (Nat.le_trans hlen hbound)
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h2le1)

theorem head_movement_blocks_merge (head₁ head₂ minQuorum : Nat)
    (hne : head₁ ≠ head₂) (hq : 1 ≤ minQuorum)
    (log : List ReviewReceipt) (hall : ∀ r, r ∈ log → r.head = head₁) :
    ¬ MergeAuthorized head₂ minQuorum log := by
  intro ⟨_, hlen⟩
  rw [head_movement_voids_accepts head₁ head₂ hne log hall] at hlen
  exact Nat.not_succ_le_zero 0 (Nat.le_trans hq hlen)

theorem blocking_signal_permanent_under_append (head : Nat)
    {log₁ log₂ : List ReviewReceipt} (hpre : IsPrefix log₁ log₂)
    (hblk : HasBlockingSignal head log₁) :
    HasBlockingSignal head log₂ := by
  rcases hblk with ⟨r, hmem, hhead, hbv⟩
  exact ⟨r, isPrefix_preserves_mem hpre hmem, hhead, hbv⟩

theorem quorum_mono {head q₁ q₂ : Nat} {log : List ReviewReceipt}
    (hle : q₁ ≤ q₂) (hauth : MergeAuthorized head q₂ log) :
    MergeAuthorized head q₁ log :=
  ⟨hauth.1, Nat.le_trans hle hauth.2⟩

-------------------------------------------------------------------------------
-- 5. Concrete governance witness & veto revocation exhibit
-------------------------------------------------------------------------------

/-- Two independent cross-lineage accepts on head `42` (author seat 1, lineage 1). -/
def twoSeatLog : List ReviewReceipt :=
  [ ⟨42, 1, 2, 1, 2, Verdict.adopt⟩,
    ⟨42, 1, 3, 1, 3, Verdict.adopt⟩ ]

/-- A veto receipt targeting head `42`. -/
def vetoReceipt42 : ReviewReceipt :=
  ⟨42, 1, 4, 1, 4, Verdict.veto⟩

/-- Concrete two-seat disjoint-lineage log authorizes quorum 2 on head `42`. -/
theorem twoSeatLog_authorized : MergeAuthorized 42 2 twoSeatLog := by
  constructor
  · intro ⟨r, hmem, _, hbv⟩
    cases hmem with
    | head => exact Bool.noConfusion hbv
    | tail _ h2 =>
      cases h2 with
      | head => exact Bool.noConfusion hbv
      | tail _ h3 => cases h3
  · exact Nat.le_refl 2

/-- Appending a veto on head `42` revokes merge authorization on the extended log. -/
theorem twoSeatLog_veto_revokes :
    ¬ MergeAuthorized 42 2 (twoSeatLog ++ [vetoReceipt42]) :=
  veto_blocks_merge 42 2 (twoSeatLog ++ [vetoReceipt42]) vetoReceipt42
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head [])))
    rfl
    rfl

end HummblFormalization.GovernanceGateExhibit
