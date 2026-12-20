import Init

/-!
# Provenance ledger exhibit — hash-chained audit logs, tip binding, and tamper detection

Formalization exhibit for HUMMBL's provenance and evidence-chain discipline
(`MISSION.md`: "governance *when stated as theorems*"). Models a newest-first
hash-chained ledger (`Block Payload Hash`, `ValidChain hashFn genesis`)
parametric over an abstract hash function `hashFn : Hash → Payload → Hash`
with explicit `CollisionFree` and `GenesisDistinct` (domain-separation)
hypotheses.

## Main results

1. **Chain construction & structural preservation**: `appendBlock` and
   `buildChain` preserve `ValidChain` (`validChain_appendBlock`,
   `validChain_buildChain`), `payloads_buildChain` recovers the exact payload
   history, and `validChain_deterministic` proves that identical payloads under
   the same genesis determine the exact block sequence and tip.
2. **Tip-binding uniqueness**: under `CollisionFree hashFn` and
   `GenesisDistinct hashFn genesis`, two valid chains sharing the same tip
   `chainTip genesis c₁ = chainTip genesis c₂` must be identically equal
   (`same_tip_implies_equal_chains`) with identical payload histories
   (`same_tip_implies_equal_payloads`).
3. **Tamper-detection obstructions**:
   * Any chain `c₂` with payloads distinct from a valid chain `c₁` cannot
     simultaneously remain `ValidChain` and preserve `chainTip`
     (`tamper_payloads_breaks_validity_or_tip`).
   * Mutating a single block's payload in place (`replacePayloadAt`) to a
     distinct value unconditionally invalidates `ValidChain` under
     `CollisionFree` (`replacePayloadAt_invalidates`).
   * Over `[DecidableEq Payload]`, `[DecidableEq Hash]`, two valid equal-length
     chains with distinct payloads and matching tips constructively witness a
     `HashCollision` (`equal_length_forgery_yields_collision`).
4. **Concrete consistent model & tamper witness**: the free commitment type
   `LedgerHash` (`genesis | link prev payload`) constructively satisfies both
   `CollisionFree` (`link_collisionFree`) and `GenesisDistinct`
   (`link_genesisDistinct`), proving the hypotheses non-vacuous, and witnesses
   tamper rejection on a two-block audit chain (`concrete_tamper_detected`).

## What this is NOT

* Not a proof that SHA-256 or any specific cryptographic hash function is
  collision-free (`CollisionFree` and `GenesisDistinct` are explicit
  assumptions).
* Not a consensus protocol, distributed BFT ledger, or implementation of the
  Cognitive Ledger Protocol runtime.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.ProvenanceLedger

-------------------------------------------------------------------------------
-- 1. Hash-chained blocks, validity, and construction
-------------------------------------------------------------------------------

/-- A single hash-linked ledger block carrying a payload, predecessor hash,
    and declared block hash. -/
structure Block (Payload Hash : Type) where
  payload : Payload
  prevHash : Hash
  blockHash : Hash

/-- Tip hash of a newest-first chain (`genesis` when empty). -/
def chainTip {Payload Hash : Type} (genesis : Hash) :
    List (Block Payload Hash) → Hash
  | [] => genesis
  | b :: _ => b.blockHash

/-- Inductive chain-integrity predicate under `hashFn` and anchor `genesis`. -/
def ValidChain {Payload Hash : Type} (hashFn : Hash → Payload → Hash)
    (genesis : Hash) : List (Block Payload Hash) → Prop
  | [] => True
  | b :: rest =>
    b.prevHash = chainTip genesis rest ∧
    b.blockHash = hashFn b.prevHash b.payload ∧
    ValidChain hashFn genesis rest

/-- Append a new payload block onto a newest-first chain. -/
def appendBlock {Payload Hash : Type} (hashFn : Hash → Payload → Hash)
    (genesis : Hash) (chain : List (Block Payload Hash)) (p : Payload) :
    List (Block Payload Hash) :=
  ⟨p, chainTip genesis chain, hashFn (chainTip genesis chain) p⟩ :: chain

/-- Extract payloads in newest-first order. -/
def payloads {Payload Hash : Type} : List (Block Payload Hash) → List Payload
  | [] => []
  | b :: rest => b.payload :: payloads rest

/-- Build a valid newest-first chain from a newest-first payload list. -/
def buildChain {Payload Hash : Type} (hashFn : Hash → Payload → Hash)
    (genesis : Hash) : List Payload → List (Block Payload Hash)
  | [] => []
  | p :: rest => appendBlock hashFn genesis (buildChain hashFn genesis rest) p

/-- Collision-freedom (injectivity) of `hashFn` on `(prevHash, payload)` pairs. -/
def CollisionFree {Payload Hash : Type} (hashFn : Hash → Payload → Hash) : Prop :=
  ∀ h₁ h₂ p₁ p₂, hashFn h₁ p₁ = hashFn h₂ p₂ → h₁ = h₂ ∧ p₁ = p₂

/-- Domain separation: no block hash equals the genesis anchor. -/
def GenesisDistinct {Payload Hash : Type} (hashFn : Hash → Payload → Hash)
    (genesis : Hash) : Prop :=
  ∀ h p, hashFn h p ≠ genesis

/-- Constructive witness of a hash collision in `hashFn`. -/
def HashCollision {Payload Hash : Type} (hashFn : Hash → Payload → Hash) : Prop :=
  ∃ h₁ h₂ p₁ p₂, (h₁ ≠ h₂ ∨ p₁ ≠ p₂) ∧ hashFn h₁ p₁ = hashFn h₂ p₂

theorem validChain_nil {Payload Hash : Type}
    (hashFn : Hash → Payload → Hash) (genesis : Hash) :
    ValidChain hashFn genesis [] :=
  trivial

theorem validChain_appendBlock {Payload Hash : Type}
    (hashFn : Hash → Payload → Hash) (genesis : Hash)
    {chain : List (Block Payload Hash)} (hv : ValidChain hashFn genesis chain)
    (p : Payload) :
    ValidChain hashFn genesis (appendBlock hashFn genesis chain p) :=
  ⟨rfl, rfl, hv⟩

theorem validChain_buildChain {Payload Hash : Type}
    (hashFn : Hash → Payload → Hash) (genesis : Hash) (ps : List Payload) :
    ValidChain hashFn genesis (buildChain hashFn genesis ps) := by
  induction ps with
  | nil => trivial
  | cons p rest ih => exact validChain_appendBlock hashFn genesis ih p

theorem payloads_buildChain {Payload Hash : Type}
    (hashFn : Hash → Payload → Hash) (genesis : Hash) (ps : List Payload) :
    payloads (buildChain hashFn genesis ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => exact congrArg (List.cons p) ih

theorem validChain_tail {Payload Hash : Type}
    {hashFn : Hash → Payload → Hash} {genesis : Hash}
    {b : Block Payload Hash} {rest : List (Block Payload Hash)}
    (hv : ValidChain hashFn genesis (b :: rest)) :
    ValidChain hashFn genesis rest :=
  hv.2.2

/-- Determinism: two valid chains with identical payloads and genesis are identical. -/
theorem validChain_deterministic {Payload Hash : Type}
    (hashFn : Hash → Payload → Hash) (genesis : Hash)
    {c₁ c₂ : List (Block Payload Hash)}
    (hv₁ : ValidChain hashFn genesis c₁) (hv₂ : ValidChain hashFn genesis c₂)
    (hp : payloads c₁ = payloads c₂) :
    c₁ = c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
    cases c₂ with
    | nil => rfl
    | cons _ _ => cases hp
  | cons b₁ r₁ ih =>
    cases c₂ with
    | nil => cases hp
    | cons b₂ r₂ =>
      rcases hv₁ with ⟨hprev₁, hhash₁, hrest₁⟩
      rcases hv₂ with ⟨hprev₂, hhash₂, hrest₂⟩
      have hphead : b₁.payload = b₂.payload := List.cons.inj hp |>.1
      have hptail : payloads r₁ = payloads r₂ := List.cons.inj hp |>.2
      have hreq : r₁ = r₂ := ih hrest₁ hrest₂ hptail
      have hprevEq : b₁.prevHash = b₂.prevHash := by
        rw [hprev₁, hprev₂, hreq]
      have hhashEq : b₁.blockHash = b₂.blockHash := by
        rw [hhash₁, hhash₂, hprevEq, hphead]
      cases b₁
      cases b₂
      cases hphead
      cases hprevEq
      cases hhashEq
      rw [hreq]

-------------------------------------------------------------------------------
-- 2. Tip-binding uniqueness & tamper detection
-------------------------------------------------------------------------------

/-- Fundamental tip-binding theorem: under `CollisionFree` and `GenesisDistinct`,
    two valid chains sharing the same tip are identically equal. -/
theorem same_tip_implies_equal_chains {Payload Hash : Type}
    {hashFn : Hash → Payload → Hash} {genesis : Hash}
    (hcf : CollisionFree hashFn) (hgd : GenesisDistinct hashFn genesis)
    {c₁ c₂ : List (Block Payload Hash)}
    (hv₁ : ValidChain hashFn genesis c₁) (hv₂ : ValidChain hashFn genesis c₂)
    (htip : chainTip genesis c₁ = chainTip genesis c₂) :
    c₁ = c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
    cases c₂ with
    | nil => rfl
    | cons b₂ r₂ =>
      rcases hv₂ with ⟨_, hhash₂, _⟩
      have hbad : hashFn b₂.prevHash b₂.payload = genesis :=
        Eq.trans (Eq.symm hhash₂) (Eq.symm htip)
      exact False.elim (hgd b₂.prevHash b₂.payload hbad)
  | cons b₁ r₁ ih =>
    cases c₂ with
    | nil =>
      rcases hv₁ with ⟨_, hhash₁, _⟩
      have hbad : hashFn b₁.prevHash b₁.payload = genesis :=
        Eq.trans (Eq.symm hhash₁) htip
      exact False.elim (hgd b₁.prevHash b₁.payload hbad)
    | cons b₂ r₂ =>
      rcases hv₁ with ⟨hprev₁, hhash₁, hrest₁⟩
      rcases hv₂ with ⟨hprev₂, hhash₂, hrest₂⟩
      have hheq : hashFn b₁.prevHash b₁.payload = hashFn b₂.prevHash b₂.payload :=
        Eq.trans (Eq.symm hhash₁) (Eq.trans htip hhash₂)
      have ⟨hprevEq, hpayEq⟩ := hcf b₁.prevHash b₂.prevHash b₁.payload b₂.payload hheq
      have htipRest : chainTip genesis r₁ = chainTip genesis r₂ :=
        Eq.trans (Eq.symm hprev₁) (Eq.trans hprevEq hprev₂)
      have hreq : r₁ = r₂ := ih hrest₁ hrest₂ htipRest
      cases b₁
      cases b₂
      cases hpayEq
      cases hprevEq
      cases htip
      rw [hreq]

theorem same_tip_implies_equal_payloads {Payload Hash : Type}
    {hashFn : Hash → Payload → Hash} {genesis : Hash}
    (hcf : CollisionFree hashFn) (hgd : GenesisDistinct hashFn genesis)
    {c₁ c₂ : List (Block Payload Hash)}
    (hv₁ : ValidChain hashFn genesis c₁) (hv₂ : ValidChain hashFn genesis c₂)
    (htip : chainTip genesis c₁ = chainTip genesis c₂) :
    payloads c₁ = payloads c₂ :=
  congrArg payloads (same_tip_implies_equal_chains hcf hgd hv₁ hv₂ htip)

/-- Tamper-detection obstruction: any chain whose payloads differ from a valid
    chain `c₁` cannot both remain valid and keep the same tip. -/
theorem tamper_payloads_breaks_validity_or_tip {Payload Hash : Type}
    {hashFn : Hash → Payload → Hash} {genesis : Hash}
    (hcf : CollisionFree hashFn) (hgd : GenesisDistinct hashFn genesis)
    {c₁ c₂ : List (Block Payload Hash)}
    (hv₁ : ValidChain hashFn genesis c₁)
    (hdiff : payloads c₁ ≠ payloads c₂) :
    ¬ (ValidChain hashFn genesis c₂ ∧ chainTip genesis c₂ = chainTip genesis c₁) := by
  intro ⟨hv₂, htip⟩
  exact hdiff (same_tip_implies_equal_payloads hcf hgd hv₁ hv₂ (Eq.symm htip))

/-- Mutate the payload of the block at depth `i` in place without recomputing hashes. -/
def replacePayloadAt {Payload Hash : Type} :
    List (Block Payload Hash) → Nat → Payload → List (Block Payload Hash)
  | [], _, _ => []
  | b :: rest, 0, p' => ⟨p', b.prevHash, b.blockHash⟩ :: rest
  | b :: rest, i + 1, p' => b :: replacePayloadAt rest i p'

/-- Read the payload at depth `i` (`none` if out of bounds). -/
def getPayloadAt {Payload Hash : Type} :
    List (Block Payload Hash) → Nat → Option Payload
  | [], _ => none
  | b :: _, 0 => some b.payload
  | _ :: rest, i + 1 => getPayloadAt rest i

/-- In-place payload tampering at any valid index `i` to a distinct payload `p'`
    unconditionally invalidates the chain under `CollisionFree`. -/
theorem replacePayloadAt_invalidates {Payload Hash : Type}
    {hashFn : Hash → Payload → Hash} {genesis : Hash}
    (hcf : CollisionFree hashFn)
    (c : List (Block Payload Hash)) (i : Nat) (p p' : Payload)
    (hv : ValidChain hashFn genesis c)
    (hget : getPayloadAt c i = some p)
    (hne : p ≠ p') :
    ¬ ValidChain hashFn genesis (replacePayloadAt c i p') := by
  induction c generalizing i with
  | nil => cases hget
  | cons b rest ih =>
    cases i with
    | zero =>
      intro hv'
      have hp : b.payload = p := Option.some.inj hget
      rcases hv with ⟨_, hhash, _⟩
      rcases hv' with ⟨_, hhash', _⟩
      have heq : hashFn b.prevHash b.payload = hashFn b.prevHash p' :=
        Eq.trans (Eq.symm hhash) hhash'
      have ⟨_, hpeq⟩ := hcf b.prevHash b.prevHash b.payload p' heq
      exact hne (Eq.trans (Eq.symm hp) hpeq)
    | succ i' =>
      intro hv'
      exact ih i' hv.2.2 hget hv'.2.2

/-- Constructive collision extraction: two valid chains of equal length with
    distinct payloads and matching tips yield a concrete `HashCollision`. -/
theorem equal_length_forgery_yields_collision {Payload Hash : Type}
    [DecidableEq Payload] [DecidableEq Hash]
    {hashFn : Hash → Payload → Hash} {genesis : Hash}
    {c₁ c₂ : List (Block Payload Hash)}
    (hlen : c₁.length = c₂.length)
    (hv₁ : ValidChain hashFn genesis c₁) (hv₂ : ValidChain hashFn genesis c₂)
    (htip : chainTip genesis c₁ = chainTip genesis c₂)
    (hdiff : payloads c₁ ≠ payloads c₂) :
    HashCollision hashFn := by
  induction c₁ generalizing c₂ with
  | nil =>
    cases c₂ with
    | nil => exact False.elim (hdiff rfl)
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons b₁ r₁ ih =>
    cases c₂ with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons b₂ r₂ =>
      rcases hv₁ with ⟨hprev₁, hhash₁, hrest₁⟩
      rcases hv₂ with ⟨hprev₂, hhash₂, hrest₂⟩
      have hheq : hashFn b₁.prevHash b₁.payload = hashFn b₂.prevHash b₂.payload :=
        Eq.trans (Eq.symm hhash₁) (Eq.trans htip hhash₂)
      by_cases hpay : b₁.payload = b₂.payload
      · by_cases hprev : b₁.prevHash = b₂.prevHash
        · have htipRest : chainTip genesis r₁ = chainTip genesis r₂ :=
            Eq.trans (Eq.symm hprev₁) (Eq.trans hprev hprev₂)
          have hdiffRest : payloads r₁ ≠ payloads r₂ := by
            intro heqRest
            apply hdiff
            change b₁.payload :: payloads r₁ = b₂.payload :: payloads r₂
            rw [hpay, heqRest]
          exact ih (Nat.succ.inj hlen) hrest₁ hrest₂ htipRest hdiffRest
        · exact ⟨b₁.prevHash, b₂.prevHash, b₁.payload, b₂.payload, Or.inl hprev, hheq⟩
      · exact ⟨b₁.prevHash, b₂.prevHash, b₁.payload, b₂.payload, Or.inr hpay, hheq⟩

-------------------------------------------------------------------------------
-- 3. Concrete consistent model & tamper witness
-------------------------------------------------------------------------------

/-- Free structural commitment type witnessing non-vacuity of `CollisionFree`
    and `GenesisDistinct`. -/
inductive LedgerHash where
  | genesis
  | link (prev : LedgerHash) (payload : Nat)

theorem link_collisionFree : CollisionFree LedgerHash.link := by
  intro h₁ h₂ p₁ p₂ heq
  cases heq
  exact ⟨rfl, rfl⟩

theorem link_genesisDistinct : GenesisDistinct LedgerHash.link LedgerHash.genesis := by
  intro _ _ heq
  exact LedgerHash.noConfusion heq

/-- Valid two-block ledger chain carrying payloads `[20, 10]`. -/
def sampleChain : List (Block Nat LedgerHash) :=
  buildChain LedgerHash.link LedgerHash.genesis [20, 10]

/-- Concrete tamper detection: mutating block 1's payload from `10` to `99`
    invalidates `sampleChain`. -/
theorem concrete_tamper_detected :
    ValidChain LedgerHash.link LedgerHash.genesis sampleChain ∧
    ¬ ValidChain LedgerHash.link LedgerHash.genesis (replacePayloadAt sampleChain 1 99) :=
  ⟨validChain_buildChain LedgerHash.link LedgerHash.genesis [20, 10],
   replacePayloadAt_invalidates link_collisionFree sampleChain 1 10 99
     (validChain_buildChain LedgerHash.link LedgerHash.genesis [20, 10])
     rfl
     (fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
       (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))))))))⟩

end HummblFormalization.ProvenanceLedger
