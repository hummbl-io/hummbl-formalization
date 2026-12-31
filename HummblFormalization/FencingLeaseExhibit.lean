import Init

/-!
# Fencing lease exhibit — mutual exclusion, monotonic fencing tokens, and permanent zombie fencing

Formalization exhibit for HUMMBL distributed lock/lease coordination and
fenced storage writes (`MISSION.md`: "governance *when stated as theorems*").
Models a lease coordinator (`LockState`) issuing strictly increasing fencing
tokens together with a fenced storage resource (`StorageState`) that accepts
writes only when `highestToken ≤ token`.

## Main results

1. **Lease mutual exclusion & strict token monotonicity**: an unexpired live
   lease (`ls.now < lease.expiry`) blocks takeover by any challenger
   (`live_lease_blocks_takeover`); acquiring a free or expired lease issues a
   strictly fresh token equal to `ls.nextToken` and advances `nextToken`
   (`acquire_free_issues_token`, `acquire_expired_issues_token`); and the
   invariant `LockWellFormed` (`∀ lease, active = some lease → lease.token <
   nextToken`) is preserved across acquisition, clock advance, and release
   (`lockWellFormed_acquire`, `lockWellFormed_advance`, `lockWellFormed_release`,
   `lockWellFormed_trace`), guaranteeing every successor lease token strictly
   exceeds all prior tokens (`successor_token_strictly_greater`). Release is
   fencing-token-checked: a release carrying a mismatched token is ignored
   (`zombie_release_rejected`), a matching release clears the lease
   (`matching_release_clears`), and a delayed release from an expired lease
   cannot clear a newer lease for the same holder
   (`delayed_release_cannot_clear_newer_lease`).
2. **Fenced storage monotonicity & stale-write rejection**: `highestToken` is
   monotonically non-decreasing across every single write and every finite
   write trace (`fencedWrite_highestToken_monotone`,
   `runWrites_highestToken_monotone`); any stale token (`tok < highestToken`)
   is rejected without mutating `value` or `highestToken`
   (`stale_write_rejected`); and any current-or-newer token (`highestToken ≤
   tok`) commits `val` and advances `highestToken` to `tok`
   (`current_write_accepted`).
3. **Permanent zombie fencing**: once a newer leaseholder with `t_old < t_new`
   commits a write, `t_old` stays permanently fenced out after any subsequent
   trace of writes (`zombie_permanently_fenced`), ruling out delayed-GC zombie
   corruption.
4. **Exact write accounting**: every write attempt increments `writesAccepted +
   staleRejected` by exactly `1` (`write_accounting_step`,
   `write_accounting_trace`).

## What this is NOT

* Not a Paxos/Raft lock service (etcd/ZooKeeper/Chubby), real-time clock-skew
  bound, or network-partitioned storage engine.
* Not a claim that any sibling coordination server compiles from this Lean
  model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.FencingLeaseExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom equality & ordering helpers
-------------------------------------------------------------------------------

/-- Structural equality on `Nat`, 4-arm exhaustive with zero axioms. -/
def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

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

private theorem natEq_refl (a : Nat) : natEq a a = true :=
  (natEq_true_iff a a).mpr rfl

-------------------------------------------------------------------------------
-- 1. Lease coordinator model & strict fencing-token monotonicity
-------------------------------------------------------------------------------

/-- An active distributed lease carrying holder ID, monotonic fencing token, and expiry time. -/
structure Lease where
  holder : Nat
  token : Nat
  expiry : Nat

/-- Coordinator state tracking current optional lease, next fencing token, and logical time. -/
structure LockState where
  active : Option Lease
  nextToken : Nat
  now : Nat

/-- Operations on the lease coordinator. Release carries the fencing token the
    holder believes it holds, so a delayed release from an expired lease cannot
    clear a newer lease for the same holder. -/
inductive LockOp where
  | acquire (holder : Nat) (ttl : Nat)
  | advance (delta : Nat)
  | release (holder : Nat) (token : Nat)

/-- Fresh coordinator with no active lease, `nextToken = 1`, and `now = 0`. -/
def initLock : LockState :=
  { active := none, nextToken := 1, now := 0 }

/-- Attempt to acquire the lease; succeeds iff no active lease or active lease has expired. -/
def acquireLease (ls : LockState) (holder ttl : Nat) : LockState :=
  match ls.active with
  | none =>
    { active := some { holder := holder, token := ls.nextToken, expiry := ls.now + ttl }
      nextToken := ls.nextToken + 1
      now := ls.now }
  | some lease =>
    match natLeBool lease.expiry ls.now with
    | true =>
      { active := some { holder := holder, token := ls.nextToken, expiry := ls.now + ttl }
        nextToken := ls.nextToken + 1
        now := ls.now }
    | false => ls

/-- Advance logical clock by `delta`. -/
def advanceClock (ls : LockState) (delta : Nat) : LockState :=
  { ls with now := ls.now + delta }

/-- Release active lease iff both holder and fencing token match the active
    lease. A delayed release carrying a stale token is ignored, so it cannot
    clear a newer lease for the same holder. -/
def releaseLease (ls : LockState) (holder token : Nat) : LockState :=
  match ls.active with
  | none => ls
  | some lease =>
    match natEq lease.holder holder with
    | true =>
      match natEq lease.token token with
      | true => { ls with active := none }
      | false => ls
    | false => ls

/-- Single-step coordinator transition. -/
def stepLock (ls : LockState) : LockOp → LockState
  | LockOp.acquire h ttl => acquireLease ls h ttl
  | LockOp.advance d => advanceClock ls d
  | LockOp.release h tok => releaseLease ls h tok

/-- Execute a finite sequence of coordinator operations. -/
def runLock : List LockOp → LockState → LockState
  | [], ls => ls
  | op :: rest, ls => runLock rest (stepLock ls op)

/-- Coordinator invariant: any active lease has token strictly below `nextToken`. -/
def LockWellFormed (ls : LockState) : Prop :=
  ∀ lease, ls.active = some lease → lease.token < ls.nextToken

theorem initLock_wellFormed : LockWellFormed initLock := by
  intro lease h
  cases h

theorem acquire_nextToken_monotone (ls : LockState) (holder ttl : Nat) :
    ls.nextToken ≤ (acquireLease ls holder ttl).nextToken := by
  unfold acquireLease
  cases ls.active with
  | none => exact Nat.le_succ ls.nextToken
  | some lease =>
    dsimp only
    cases natLeBool lease.expiry ls.now with
    | true => exact Nat.le_succ ls.nextToken
    | false => exact Nat.le_refl ls.nextToken

theorem live_lease_blocks_takeover (ls : LockState) (lease : Lease)
    (holder ttl : Nat) (hact : ls.active = some lease) (hlive : ls.now < lease.expiry) :
    acquireLease ls holder ttl = ls := by
  unfold acquireLease
  rw [hact]
  dsimp only
  have hf : natLeBool lease.expiry ls.now = false :=
    (natLeBool_false_iff lease.expiry ls.now).mpr hlive
  rw [hf]

theorem acquire_free_issues_token (ls : LockState) (holder ttl : Nat)
    (hfree : ls.active = none) :
    (acquireLease ls holder ttl).active =
      some { holder := holder, token := ls.nextToken, expiry := ls.now + ttl } ∧
    (acquireLease ls holder ttl).nextToken = ls.nextToken + 1 := by
  unfold acquireLease
  rw [hfree]
  exact ⟨rfl, rfl⟩

theorem acquire_expired_issues_token (ls : LockState) (lease : Lease)
    (holder ttl : Nat) (hact : ls.active = some lease) (hexp : lease.expiry ≤ ls.now) :
    (acquireLease ls holder ttl).active =
      some { holder := holder, token := ls.nextToken, expiry := ls.now + ttl } ∧
    (acquireLease ls holder ttl).nextToken = ls.nextToken + 1 := by
  unfold acquireLease
  rw [hact]
  dsimp only
  have ht : natLeBool lease.expiry ls.now = true :=
    (natLeBool_true_iff lease.expiry ls.now).mpr hexp
  rw [ht]
  exact ⟨rfl, rfl⟩

theorem lockWellFormed_acquire (ls : LockState) (holder ttl : Nat)
    (hwf : LockWellFormed ls) :
    LockWellFormed (acquireLease ls holder ttl) := by
  unfold LockWellFormed acquireLease
  cases hact : ls.active with
  | none =>
    intro l hl
    have heq : { holder := holder, token := ls.nextToken, expiry := ls.now + ttl } = l :=
      Option.some.inj hl
    rw [← heq]
    exact Nat.lt_succ_self ls.nextToken
  | some lease =>
    dsimp only
    cases natLeBool lease.expiry ls.now with
    | true =>
      intro l hl
      have heq : { holder := holder, token := ls.nextToken, expiry := ls.now + ttl } = l :=
        Option.some.inj hl
      rw [← heq]
      exact Nat.lt_succ_self ls.nextToken
    | false =>
      intro l hl
      exact hwf l hl

theorem lockWellFormed_advance (ls : LockState) (delta : Nat)
    (hwf : LockWellFormed ls) :
    LockWellFormed (advanceClock ls delta) :=
  hwf

theorem lockWellFormed_release (ls : LockState) (holder token : Nat)
    (hwf : LockWellFormed ls) :
    LockWellFormed (releaseLease ls holder token) := by
  unfold LockWellFormed releaseLease
  cases hact : ls.active with
  | none => exact hwf
  | some lease =>
    dsimp only
    cases natEq lease.holder holder with
    | true =>
      cases natEq lease.token token with
      | true =>
        intro l hl
        cases hl
      | false => exact hwf
    | false => exact hwf

theorem lockWellFormed_trace (ops : List LockOp) (ls : LockState)
    (hwf : LockWellFormed ls) :
    LockWellFormed (runLock ops ls) := by
  induction ops generalizing ls with
  | nil => exact hwf
  | cons op rest ih =>
    cases op with
    | acquire h ttl => exact ih _ (lockWellFormed_acquire ls h ttl hwf)
    | advance d => exact ih _ (lockWellFormed_advance ls d hwf)
    | release h tok => exact ih _ (lockWellFormed_release ls h tok hwf)

/-- A release carrying a mismatched fencing token is ignored entirely: the
    coordinator state is unchanged, so a delayed release from an expired lease
    cannot clear a newer lease. -/
theorem zombie_release_rejected (ls : LockState) (lease : Lease) (holder token : Nat)
    (hact : ls.active = some lease) (htok : lease.token ≠ token) :
    releaseLease ls holder token = ls := by
  unfold releaseLease
  rw [hact]
  dsimp only
  have hf : natEq lease.token token = false := by
    cases ht : natEq lease.token token with
    | true => exact absurd ((natEq_true_iff lease.token token).mp ht) htok
    | false => rfl
  rw [hf]
  cases natEq lease.holder holder with
  | true => rfl
  | false => rfl

/-- A release carrying the matching holder and fencing token clears the active
    lease. -/
theorem matching_release_clears (ls : LockState) (lease : Lease) (token : Nat)
    (hact : ls.active = some lease) (htok : lease.token = token) :
    (releaseLease ls lease.holder token).active = none := by
  unfold releaseLease
  rw [hact]
  dsimp only
  subst htok
  rw [natEq_refl lease.holder, natEq_refl lease.token]

/-- The delayed-release replay attack fails end-to-end: after an expired lease is
    re-acquired by the same holder (strictly greater token), delivering the old
    lease's release is ignored — the newer lease survives intact. -/
theorem delayed_release_cannot_clear_newer_lease (ls : LockState) (oldLease : Lease)
    (holder ttl : Nat) (hwf : LockWellFormed ls)
    (hact : ls.active = some oldLease) (hexp : oldLease.expiry ≤ ls.now) :
    releaseLease (acquireLease ls holder ttl) holder oldLease.token =
      acquireLease ls holder ttl := by
  have hlt : oldLease.token < ls.nextToken := hwf oldLease hact
  have hiss := acquire_expired_issues_token ls oldLease holder ttl hact hexp
  have hne : ls.nextToken ≠ oldLease.token := by
    intro h
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  exact zombie_release_rejected (acquireLease ls holder ttl)
    { holder := holder, token := ls.nextToken, expiry := ls.now + ttl }
    holder oldLease.token hiss.1 hne

/-- Strict fencing monotonicity across lease handoff: when an expired lease is
    replaced, the successor lease's token is strictly greater than the old token. -/
theorem successor_token_strictly_greater (ls : LockState) (oldLease : Lease)
    (holder ttl : Nat) (hwf : LockWellFormed ls)
    (hact : ls.active = some oldLease) (hexp : oldLease.expiry ≤ ls.now) :
    ∃ newLease, (acquireLease ls holder ttl).active = some newLease ∧
      oldLease.token < newLease.token := by
  have hlt : oldLease.token < ls.nextToken := hwf oldLease hact
  have hiss := acquire_expired_issues_token ls oldLease holder ttl hact hexp
  exact ⟨{ holder := holder, token := ls.nextToken, expiry := ls.now + ttl }, hiss.1, hlt⟩

-------------------------------------------------------------------------------
-- 2. Fenced storage resource & permanent zombie fencing
-------------------------------------------------------------------------------

/-- Fenced storage state tracking highest committed token, stored value, and counters. -/
structure StorageState where
  highestToken : Nat
  value : Nat
  writesAccepted : Nat
  staleRejected : Nat

/-- A fenced write request carrying a client fencing token and proposed new value. -/
structure WriteReq where
  token : Nat
  newValue : Nat

/-- Total deterministic fenced write check: accepts iff `ss.highestToken ≤ req.token`. -/
def fencedWrite (ss : StorageState) (req : WriteReq) : StorageState :=
  match natLeBool ss.highestToken req.token with
  | true =>
    { highestToken := req.token
      value := req.newValue
      writesAccepted := ss.writesAccepted + 1
      staleRejected := ss.staleRejected }
  | false =>
    { ss with staleRejected := ss.staleRejected + 1 }

/-- Execute a finite list of fenced writes sequentially. -/
def runWrites : List WriteReq → StorageState → StorageState
  | [], ss => ss
  | req :: rest, ss => runWrites rest (fencedWrite ss req)

theorem fencedWrite_highestToken_monotone (ss : StorageState) (req : WriteReq) :
    ss.highestToken ≤ (fencedWrite ss req).highestToken := by
  unfold fencedWrite
  cases h : natLeBool ss.highestToken req.token with
  | true => exact (natLeBool_true_iff ss.highestToken req.token).mp h
  | false => exact Nat.le_refl ss.highestToken

theorem runWrites_highestToken_monotone (ws : List WriteReq) (ss : StorageState) :
    ss.highestToken ≤ (runWrites ws ss).highestToken := by
  induction ws generalizing ss with
  | nil => exact Nat.le_refl ss.highestToken
  | cons req rest ih =>
    exact Nat.le_trans (fencedWrite_highestToken_monotone ss req) (ih (fencedWrite ss req))

/-- Any write carrying a strictly stale fencing token (`req.token < highestToken`)
    is rejected without modifying `value` or `highestToken`. -/
theorem stale_write_rejected (ss : StorageState) (req : WriteReq)
    (hstale : req.token < ss.highestToken) :
    (fencedWrite ss req).value = ss.value ∧
      (fencedWrite ss req).highestToken = ss.highestToken := by
  unfold fencedWrite
  have hf : natLeBool ss.highestToken req.token = false :=
    (natLeBool_false_iff ss.highestToken req.token).mpr hstale
  rw [hf]
  exact ⟨rfl, rfl⟩

/-- Any write with `highestToken ≤ req.token` commits `req.newValue` and updates
    `highestToken` to `req.token`. -/
theorem current_write_accepted (ss : StorageState) (req : WriteReq)
    (hfresh : ss.highestToken ≤ req.token) :
    (fencedWrite ss req).value = req.newValue ∧
      (fencedWrite ss req).highestToken = req.token := by
  unfold fencedWrite
  have ht : natLeBool ss.highestToken req.token = true :=
    (natLeBool_true_iff ss.highestToken req.token).mpr hfresh
  rw [ht]
  exact ⟨rfl, rfl⟩

/-- Permanent zombie fencing: once a newer leaseholder with `t_old < t_new`
    commits a write, no subsequent sequence of writes `ws` can ever allow a
    delayed zombie holding `t_old` to overwrite storage again. -/
theorem zombie_permanently_fenced (ss : StorageState) (t_old t_new val_new val_zombie : Nat)
    (hfresh : ss.highestToken ≤ t_new) (hgt : t_old < t_new) (ws : List WriteReq) :
    let ssAfter := runWrites ws (fencedWrite ss { token := t_new, newValue := val_new })
    (fencedWrite ssAfter { token := t_old, newValue := val_zombie }).value = ssAfter.value := by
  intro ssAfter
  have h1 : (fencedWrite ss { token := t_new, newValue := val_new }).highestToken = t_new :=
    (current_write_accepted ss { token := t_new, newValue := val_new } hfresh).2
  have h2 : t_new ≤ ssAfter.highestToken := by
    have hm := runWrites_highestToken_monotone ws
      (fencedWrite ss { token := t_new, newValue := val_new })
    rw [h1] at hm
    exact hm
  have hstale : t_old < ssAfter.highestToken := Nat.lt_of_lt_of_le hgt h2
  exact (stale_write_rejected ssAfter { token := t_old, newValue := val_zombie } hstale).1

theorem write_accounting_step (ss : StorageState) (req : WriteReq) :
    (fencedWrite ss req).writesAccepted + (fencedWrite ss req).staleRejected =
    ss.writesAccepted + ss.staleRejected + 1 := by
  unfold fencedWrite
  cases natLeBool ss.highestToken req.token with
  | true =>
    dsimp only
    rw [Nat.add_assoc, Nat.add_comm 1 ss.staleRejected, ← Nat.add_assoc]
  | false =>
    dsimp only
    rw [Nat.add_assoc]

theorem write_accounting_trace (ws : List WriteReq) (ss : StorageState) :
    (runWrites ws ss).writesAccepted + (runWrites ws ss).staleRejected =
    ss.writesAccepted + ss.staleRejected + ws.length := by
  induction ws generalizing ss with
  | nil => exact (Nat.add_zero _).symm
  | cons req rest ih =>
    rw [runWrites, ih (fencedWrite ss req), write_accounting_step ss req]
    change ss.writesAccepted + ss.staleRejected + 1 + rest.length =
      ss.writesAccepted + ss.staleRejected + (rest.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

end HummblFormalization.FencingLeaseExhibit
