import Init

/-!
# Receipt integrity and Merkle anchor exhibit — sequence continuity (K11) and commitment binding (P50)

Formalization exhibit for HUMMBL invariant **K11 (INTEGRITY / P30
`ReceiptIntegrityMonitor`)** and **P50 `MerkleAnchor`** (`MISSION.md`:
"governance *when stated as theorems*"). Models a sequence-numbered,
hash-chained receipt stream together with a binary Merkle commitment tree,
proving sound gap/break detection (`MonitorVerdict.kernelPanic`) and
collision-free root binding, paired with explicit limit counterexamples.

## Main results

1. **Sequence-numbered hash-chained receipt monitoring (K11 / P30)**:
   * `appendReceipt_preserves_valid`: appending the next sequentially numbered
     receipt with matching `prevHash` and `receiptHash` preserves
     `ReceiptLogValid` and passes `monitorLog = .ok`.
   * `valid_log_monitor_ok` and `monitor_ok_iff_valid`: the executable
     boolean monitor `monitorLog` returns `.ok` iff the receipt stream has
     dense zero-based sequence numbers and unbroken hash links.
   * `sequence_gap_triggers_panic`: a wrong sequence number on the first
     (head) receipt of the monitored log unconditionally triggers
     `MonitorVerdict.kernelPanic`.
   * `broken_prevHash_triggers_panic` and `tampered_payload_triggers_panic`:
     a broken predecessor link or a mutated payload on the head receipt —
     under `CollisionFreeDigest` for the payload case — triggers
     `MonitorVerdict.kernelPanic`.
   * **Scope limit**: the three panic theorems are proved for violations at
     the head of the monitored (sub)log. Interior violations are rejected by
     the same recursive `checkReceiptsFrom` walk (`monitor_ok_iff_valid`), but
     this exhibit does not separately prove the arbitrary-position case.
2. **Merkle anchor commitment binding (P50)**:
   * `merkleRoot_injective`: under an injective leaf/node digest pair
     (`InjectiveMerkle`), two Merkle trees of the same shape with equal roots
     are identically equal (`t₁ = t₂`).
   * `distinct_trees_same_shape_differ_root`: mutating any leaf in a Merkle
     tree changes its root digest under `InjectiveMerkle`.
   * **Limit (`colliding_merkle_allows_distinct_leaves_same_root`)**: dropping
     injectivity allows two distinct single-leaf Merkle trees to share the
     exact same root.

## What this is NOT

* Not a proof of SHA-256 collision resistance or Ed25519 signature verification
  (`CollisionFreeDigest` and `InjectiveMerkle` are explicit hypotheses).
* Not a formalization of RFC 6962 Certificate Transparency inclusion/consistency
  proof serialization or witness gossip protocols.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.ReceiptIntegrityExhibit

-------------------------------------------------------------------------------
-- 1. K11 / P30 ReceiptIntegrityMonitor
-------------------------------------------------------------------------------

/-- A sequence-numbered, hash-chained governance receipt. -/
structure Receipt (Payload Hash : Type) where
  seqId : Nat
  payload : Payload
  prevHash : Hash
  receiptHash : Hash
  deriving DecidableEq, Repr

/-- Monitor decision emitted by the receipt integrity check. -/
inductive MonitorVerdict where
  | ok
  | kernelPanic
  deriving DecidableEq, Repr

/-- Injectivity (collision-freedom) of the receipt digest function. -/
def CollisionFreeDigest {Payload Hash : Type}
    (digestFn : Hash → Nat → Payload → Hash) : Prop :=
  ∀ h₁ h₂ s₁ s₂ p₁ p₂,
    digestFn h₁ s₁ p₁ = digestFn h₂ s₂ p₂ → h₁ = h₂ ∧ s₁ = s₂ ∧ p₁ = p₂

/-- Recursive sequence + hash-chain integrity check starting from `(expectedSeq, expectedPrev)`. -/
def checkReceiptsFrom {Payload Hash : Type} [DecidableEq Hash]
    (digestFn : Hash → Nat → Payload → Hash)
    (expectedSeq : Nat) (expectedPrev : Hash) :
    List (Receipt Payload Hash) → Bool
  | [] => true
  | r :: rest =>
    decide (r.seqId = expectedSeq) &&
    decide (r.prevHash = expectedPrev) &&
    decide (r.receiptHash = digestFn r.prevHash r.seqId r.payload) &&
    checkReceiptsFrom digestFn (expectedSeq + 1) r.receiptHash rest

/-- Top-level K11 monitor verdict on a chronological receipt log. -/
def monitorLog {Payload Hash : Type} [DecidableEq Hash]
    (digestFn : Hash → Nat → Payload → Hash) (genesis : Hash)
    (log : List (Receipt Payload Hash)) : MonitorVerdict :=
  if checkReceiptsFrom digestFn 0 genesis log then .ok else .kernelPanic

/-- Logical K11 integrity predicate matching `checkReceiptsFrom`. -/
def ReceiptLogValidFrom {Payload Hash : Type}
    (digestFn : Hash → Nat → Payload → Hash)
    (expectedSeq : Nat) (expectedPrev : Hash) :
    List (Receipt Payload Hash) → Prop
  | [] => True
  | r :: rest =>
    r.seqId = expectedSeq ∧
    r.prevHash = expectedPrev ∧
    r.receiptHash = digestFn r.prevHash r.seqId r.payload ∧
    ReceiptLogValidFrom digestFn (expectedSeq + 1) r.receiptHash rest

/-- Final hash tip of a chronological receipt log (`genesis` if empty). -/
def logTip {Payload Hash : Type} (genesis : Hash) :
    List (Receipt Payload Hash) → Hash
  | [] => genesis
  | r :: rest => logTip r.receiptHash rest

/-- Append a well-formed receipt at the next dense sequence number `log.length`. -/
def appendReceipt {Payload Hash : Type}
    (digestFn : Hash → Nat → Payload → Hash) (genesis : Hash)
    (log : List (Receipt Payload Hash)) (p : Payload) :
    List (Receipt Payload Hash) :=
  let prev := logTip genesis log
  let seq := log.length
  log ++ [⟨seq, p, prev, digestFn prev seq p⟩]

theorem checkReceiptsFrom_true_iff {Payload Hash : Type} [DecidableEq Hash]
    (digestFn : Hash → Nat → Payload → Hash)
    (expectedSeq : Nat) (expectedPrev : Hash)
    (log : List (Receipt Payload Hash)) :
    checkReceiptsFrom digestFn expectedSeq expectedPrev log = true ↔
      ReceiptLogValidFrom digestFn expectedSeq expectedPrev log := by
  induction log generalizing expectedSeq expectedPrev with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons r rest ih =>
    simp only [checkReceiptsFrom, ReceiptLogValidFrom, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨⟨⟨hs, hp⟩, hh⟩, hrest⟩
      exact ⟨hs, hp, hh, (ih (expectedSeq + 1) r.receiptHash).mp hrest⟩
    · intro ⟨hs, hp, hh, hrest⟩
      exact ⟨⟨⟨hs, hp⟩, hh⟩, (ih (expectedSeq + 1) r.receiptHash).mpr hrest⟩

theorem monitor_ok_iff_valid {Payload Hash : Type} [DecidableEq Hash]
    (digestFn : Hash → Nat → Payload → Hash) (genesis : Hash)
    (log : List (Receipt Payload Hash)) :
    monitorLog digestFn genesis log = .ok ↔
      ReceiptLogValidFrom digestFn 0 genesis log := by
  unfold monitorLog
  cases h : checkReceiptsFrom digestFn 0 genesis log with
  | true =>
    simp only [↓reduceIte, true_iff]
    exact (checkReceiptsFrom_true_iff digestFn 0 genesis log).mp h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    intro hv
    have ht := (checkReceiptsFrom_true_iff digestFn 0 genesis log).mpr hv
    rw [h] at ht
    exact Bool.noConfusion ht

private theorem appendReceipt_valid_aux {Payload Hash : Type}
    (digestFn : Hash → Nat → Payload → Hash)
    (expectedSeq : Nat) (expectedPrev : Hash)
    (log : List (Receipt Payload Hash)) (p : Payload)
    (hv : ReceiptLogValidFrom digestFn expectedSeq expectedPrev log) :
    ReceiptLogValidFrom digestFn expectedSeq expectedPrev
      (log ++ [⟨expectedSeq + log.length, p, logTip expectedPrev log,
        digestFn (logTip expectedPrev log) (expectedSeq + log.length) p⟩]) := by
  induction log generalizing expectedSeq expectedPrev with
  | nil =>
    exact ⟨rfl, rfl, rfl, trivial⟩
  | cons r rest ih =>
    rcases hv with ⟨hs, hp, hh, hrest⟩
    have hnext := ih (expectedSeq + 1) r.receiptHash hrest
    have hlen : expectedSeq + 1 + rest.length = expectedSeq + (r :: rest).length := by
      simp only [List.length_cons]
      omega
    rw [hlen] at hnext
    exact ⟨hs, hp, hh, hnext⟩

theorem appendReceipt_preserves_valid {Payload Hash : Type}
    (digestFn : Hash → Nat → Payload → Hash) (genesis : Hash)
    (log : List (Receipt Payload Hash)) (p : Payload)
    (hv : ReceiptLogValidFrom digestFn 0 genesis log) :
    ReceiptLogValidFrom digestFn 0 genesis (appendReceipt digestFn genesis log p) := by
  unfold appendReceipt
  have h := appendReceipt_valid_aux digestFn 0 genesis log p hv
  simpa only [Nat.zero_add] using h

/-- Sequence gap at the head (`r.seqId ≠ 0`) unconditionally triggers `kernelPanic`. -/
theorem sequence_gap_triggers_panic {Payload Hash : Type} [DecidableEq Hash]
    (digestFn : Hash → Nat → Payload → Hash) (genesis : Hash)
    (r : Receipt Payload Hash) (rest : List (Receipt Payload Hash))
    (hgap : r.seqId ≠ 0) :
    monitorLog digestFn genesis (r :: rest) = .kernelPanic := by
  cases hm : monitorLog digestFn genesis (r :: rest) with
  | kernelPanic => rfl
  | ok =>
    have hv := (monitor_ok_iff_valid digestFn genesis (r :: rest)).mp hm
    exact False.elim (hgap hv.1)

/-- Broken predecessor hash at the head triggers `kernelPanic`. -/
theorem broken_prevHash_triggers_panic {Payload Hash : Type} [DecidableEq Hash]
    (digestFn : Hash → Nat → Payload → Hash) (genesis : Hash)
    (r : Receipt Payload Hash) (rest : List (Receipt Payload Hash))
    (hbad : r.prevHash ≠ genesis) :
    monitorLog digestFn genesis (r :: rest) = .kernelPanic := by
  cases hm : monitorLog digestFn genesis (r :: rest) with
  | kernelPanic => rfl
  | ok =>
    have hv := (monitor_ok_iff_valid digestFn genesis (r :: rest)).mp hm
    exact False.elim (hbad hv.2.1)

/-- Mutating the head receipt's payload without recomputing its hash triggers
    `kernelPanic` under `CollisionFreeDigest`. -/
theorem tampered_payload_triggers_panic {Payload Hash : Type} [DecidableEq Hash]
    {digestFn : Hash → Nat → Payload → Hash} (hcf : CollisionFreeDigest digestFn)
    (genesis : Hash) (r : Receipt Payload Hash) (rest : List (Receipt Payload Hash))
    (p' : Payload) (hv : ReceiptLogValidFrom digestFn 0 genesis (r :: rest))
    (hne : r.payload ≠ p') :
    monitorLog digestFn genesis ({ r with payload := p' } :: rest) = .kernelPanic := by
  cases hm : monitorLog digestFn genesis ({ r with payload := p' } :: rest) with
  | kernelPanic => rfl
  | ok =>
    have hv' := (monitor_ok_iff_valid digestFn genesis ({ r with payload := p' } :: rest)).mp hm
    have heq : digestFn r.prevHash r.seqId r.payload = digestFn r.prevHash r.seqId p' :=
      Eq.trans (Eq.symm hv.2.2.1) hv'.2.2.1
    have ⟨_, _, hpeq⟩ := hcf _ _ _ _ _ _ heq
    exact False.elim (hne hpeq)

-------------------------------------------------------------------------------
-- 2. P50 MerkleAnchor commitment binding & collision limit
-------------------------------------------------------------------------------

/-- Binary Merkle tree over leaf payloads. -/
inductive MerkleTree (Leaf : Type) where
  | leaf (v : Leaf)
  | node (left right : MerkleTree Leaf)
  deriving DecidableEq, Repr

/-- Structural shape equality of two Merkle trees (ignoring leaf contents). -/
def SameShape {Leaf : Type} : MerkleTree Leaf → MerkleTree Leaf → Prop
  | .leaf _, .leaf _ => True
  | .node l₁ r₁, .node l₂ r₂ => SameShape l₁ l₂ ∧ SameShape r₁ r₂
  | _, _ => False

/-- Compute the Merkle root digest using domain-separated leaf and internal hashers. -/
def merkleRoot {Leaf Hash : Type}
    (leafHash : Leaf → Hash) (nodeHash : Hash → Hash → Hash) :
    MerkleTree Leaf → Hash
  | .leaf v => leafHash v
  | .node l r => nodeHash (merkleRoot leafHash nodeHash l) (merkleRoot leafHash nodeHash r)

/-- Collision-freedom hypotheses for a Merkle anchor hash pair. -/
def InjectiveMerkle {Leaf Hash : Type}
    (leafHash : Leaf → Hash) (nodeHash : Hash → Hash → Hash) : Prop :=
  (∀ v₁ v₂, leafHash v₁ = leafHash v₂ → v₁ = v₂) ∧
  (∀ a₁ b₁ a₂ b₂, nodeHash a₁ b₁ = nodeHash a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)

/-- Same-shape Merkle commitment binding: under `InjectiveMerkle`, equal roots
    uniquely determine every leaf in the tree. -/
theorem merkleRoot_injective {Leaf Hash : Type}
    {leafHash : Leaf → Hash} {nodeHash : Hash → Hash → Hash}
    (hinj : InjectiveMerkle leafHash nodeHash)
    {t₁ t₂ : MerkleTree Leaf} (hshape : SameShape t₁ t₂)
    (hroot : merkleRoot leafHash nodeHash t₁ = merkleRoot leafHash nodeHash t₂) :
    t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf v₁ =>
    cases t₂ with
    | leaf v₂ => exact congrArg MerkleTree.leaf (hinj.1 v₁ v₂ hroot)
    | node _ _ => exact False.elim hshape
  | node l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => exact False.elim hshape
    | node l₂ r₂ =>
      have ⟨hl, hr⟩ := hinj.2 _ _ _ _ hroot
      rw [ihl hshape.1 hl, ihr hshape.2 hr]

theorem distinct_trees_same_shape_differ_root {Leaf Hash : Type}
    {leafHash : Leaf → Hash} {nodeHash : Hash → Hash → Hash}
    (hinj : InjectiveMerkle leafHash nodeHash)
    {t₁ t₂ : MerkleTree Leaf} (hshape : SameShape t₁ t₂) (hne : t₁ ≠ t₂) :
    merkleRoot leafHash nodeHash t₁ ≠ merkleRoot leafHash nodeHash t₂ :=
  fun hroot => hne (merkleRoot_injective hinj hshape hroot)

/-- Limit witness: dropping `InjectiveMerkle` allows two distinct leaves to
    produce the same Merkle root under a colliding leaf hash. -/
theorem colliding_merkle_allows_distinct_leaves_same_root :
    let lh : Nat → Nat := fun _ => 0
    let nh : Nat → Nat → Nat := fun _ _ => 0
    MerkleTree.leaf 1 ≠ MerkleTree.leaf 2 ∧
    merkleRoot lh nh (MerkleTree.leaf 1) = merkleRoot lh nh (MerkleTree.leaf 2) := by
  intro lh nh
  exact ⟨by decide, rfl⟩

end HummblFormalization.ReceiptIntegrityExhibit
