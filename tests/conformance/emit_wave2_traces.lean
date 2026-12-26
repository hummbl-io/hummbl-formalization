import HummblFormalization.DelegationExhibit
import HummblFormalization.CapabilityLatticeExhibit
import HummblFormalization.GovernanceGateExhibit

/-!
Deterministic Wave 2 differential-conformance trace emitter (test-only).

Evaluates the admitted Lean 4.34.1 definitions in
`HummblFormalization.DelegationExhibit`,
`HummblFormalization.CapabilityLatticeExhibit`, and
`HummblFormalization.GovernanceGateExhibit` directly and prints canonical JSON
to stdout. Consumed by `tests/test_conformance_wave2_traces.py` and reusable by
downstream runtime conformance suites in `hummbl-io/oss`.

Init-only. No `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace Wave2ConformanceEmitter

open HummblFormalization

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonList (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def jsonObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (k, v) => jsonStr k ++ ":" ++ v) ++ "}"

-------------------------------------------------------------------------------
-- 1. DelegationExhibit traces
-------------------------------------------------------------------------------

private def actionName : DelegationExhibit.Action → String
  | .read => "read"
  | .edit => "edit"
  | .merge => "merge"
  | .forcePush => "forcePush"

private def allActions : List DelegationExhibit.Action :=
  [.read, .edit, .merge, .forcePush]

private def readOnlyScope : DelegationExhibit.Scope DelegationExhibit.Action
  | .read => true
  | _ => false

private def scopeMaskObj (s : DelegationExhibit.Scope DelegationExhibit.Action) : String :=
  jsonObj (allActions.map fun a => (actionName a, jsonBool (s a)))

private def validDepthBool : Nat → List (DelegationExhibit.DelegationLink DelegationExhibit.Action) → Bool
  | _, [] => true
  | d, l :: ls => decide (l.depth < d) && validDepthBool l.depth ls

private structure DelegationTraceSpec where
  id : String
  description : String
  killSwitch : Bool
  rootDepth : Nat
  rootScopeName : String
  rootScope : DelegationExhibit.Scope DelegationExhibit.Action
  chain : List (DelegationExhibit.DelegationLink DelegationExhibit.Action)

private def linkObj (l : DelegationExhibit.DelegationLink DelegationExhibit.Action) : String :=
  jsonObj [
    ("grantor", toString l.grantor),
    ("grantee", toString l.grantee),
    ("depth", toString l.depth),
    ("revoked", jsonBool l.revoked),
    ("requested", scopeMaskObj l.requested)
  ]

private def delegationSpecs : List DelegationTraceSpec := [
  { id := "del_two_hop_blocks_escalation"
    description := "Second delegate requesting fullScope cannot escalate past readAndEdit root"
    killSwitch := false
    rootDepth := 2
    rootScopeName := "readAndEdit"
    rootScope := DelegationExhibit.readAndEdit
    chain := DelegationExhibit.twoHopChain },
  { id := "del_revoked_intermediate_zeros_all"
    description := "Revoking intermediate hop collapses effective scope to emptyScope"
    killSwitch := false
    rootDepth := 2
    rootScopeName := "readAndEdit"
    rootScope := DelegationExhibit.readAndEdit
    chain := DelegationExhibit.twoHopRevoked },
  { id := "del_kill_switch_dominates_full_scope"
    description := "Engaged killSwitch denies every action even under fullScope with empty chain"
    killSwitch := true
    rootDepth := 3
    rootScopeName := "fullScope"
    rootScope := DelegationExhibit.fullScope
    chain := [] },
  { id := "del_three_hop_strict_attenuation"
    description := "Multi-hop chain narrows fullScope -> readAndEdit -> readOnly"
    killSwitch := false
    rootDepth := 3
    rootScopeName := "fullScope"
    rootScope := DelegationExhibit.fullScope
    chain := [
      ⟨0, 1, DelegationExhibit.readAndEdit, 2, false⟩,
      ⟨1, 2, readOnlyScope, 1, false⟩,
      ⟨2, 3, DelegationExhibit.fullScope, 0, false⟩
    ] },
  { id := "del_zero_depth_rejects_nonempty_chain"
    description := "Non-empty chain violates ValidDepthChain 0"
    killSwitch := false
    rootDepth := 0
    rootScopeName := "readAndEdit"
    rootScope := DelegationExhibit.readAndEdit
    chain := [⟨0, 1, readOnlyScope, 0, false⟩] }
]

private def emitDelegationCase (spec : DelegationTraceSpec) : String :=
  let authMap := jsonObj (allActions.map fun a =>
    (actionName a, jsonBool (DelegationExhibit.authorized spec.killSwitch spec.rootScope spec.chain a)))
  jsonObj [
    ("id", jsonStr spec.id),
    ("description", jsonStr spec.description),
    ("kill_switch", jsonBool spec.killSwitch),
    ("root_depth", toString spec.rootDepth),
    ("root_scope_name", jsonStr spec.rootScopeName),
    ("root_scope", scopeMaskObj spec.rootScope),
    ("chain", jsonList (spec.chain.map linkObj)),
    ("valid_depth", jsonBool (validDepthBool spec.rootDepth spec.chain)),
    ("authorized", authMap)
  ]

-------------------------------------------------------------------------------
-- 2. CapabilityLatticeExhibit traces
-------------------------------------------------------------------------------

private def capUniverse : List Nat := [0, 1, 2, 3, 4]

private def capMembershipObj (s : CapabilityLatticeExhibit.CapSet) : String :=
  jsonObj (capUniverse.map fun c => (toString c, jsonBool (CapabilityLatticeExhibit.hasCap c s)))

private inductive CapOp where
  | inter (mask : CapabilityLatticeExhibit.CapSet)
  | union (extra : CapabilityLatticeExhibit.CapSet)
  | revoke (cap : Nat)
  | safeGrant (sodA sodB target : Nat)

private def stepCap (s : CapabilityLatticeExhibit.CapSet) : CapOp → CapabilityLatticeExhibit.CapSet
  | .inter mask => CapabilityLatticeExhibit.capInter s mask
  | .union extra => CapabilityLatticeExhibit.capUnion s extra
  | .revoke c => CapabilityLatticeExhibit.capRevoke c s
  | .safeGrant a b c => CapabilityLatticeExhibit.safeGrant a b s c

private def capOpObj : CapOp → String
  | .inter mask => jsonObj [("kind", jsonStr "inter"), ("mask", jsonList (mask.map toString))]
  | .union extra => jsonObj [("kind", jsonStr "union"), ("extra", jsonList (extra.map toString))]
  | .revoke c => jsonObj [("kind", jsonStr "revoke"), ("cap", toString c)]
  | .safeGrant a b c =>
    jsonObj [
      ("kind", jsonStr "safeGrant"),
      ("sod_a", toString a),
      ("sod_b", toString b),
      ("target", toString c)
    ]

private def runCapSteps (s : CapabilityLatticeExhibit.CapSet) : List CapOp → List String
  | [] => []
  | op :: rest =>
    let nxt := stepCap s op
    let row := jsonObj [
      ("op", capOpObj op),
      ("has_cap", capMembershipObj nxt)
    ]
    row :: runCapSteps nxt rest

private def runCapFinal (s : CapabilityLatticeExhibit.CapSet) :
    List CapOp → CapabilityLatticeExhibit.CapSet
  | [] => s
  | op :: rest => runCapFinal (stepCap s op) rest

private structure CapTraceSpec where
  id : String
  description : String
  initial : CapabilityLatticeExhibit.CapSet
  ops : List CapOp

private def capTraceSpecs : List CapTraceSpec := [
  { id := "cap_empty_default_deny_and_safe_grant_sod"
    description := "Empty set denies all; safeGrant permits cap 1, blocks conflicting cap 2, permits cap 3"
    initial := CapabilityLatticeExhibit.emptyCap
    ops := [.safeGrant 1 2 1, .safeGrant 1 2 2, .safeGrant 1 2 3] },
  { id := "cap_revoke_unblocks_sod_partner"
    description := "Revoking cap 1 removes all duplicates without affecting cap 3 and permits safeGrant of cap 2"
    initial := [1, 3, 1]
    ops := [.safeGrant 1 2 2, .revoke 1, .safeGrant 1 2 2] },
  { id := "cap_inter_attenuates_union_aggregates"
    description := "Intersection attenuates to shared capabilities; union restores added capabilities"
    initial := [0, 1, 2]
    ops := [.inter [1, 2, 4], .union [3], .revoke 2] },
  { id := "cap_self_conflict_safe_grant_blocked"
    description := "Self-conflicting SoD pair (a = b = 1) blocks granting 1 even from emptyCap"
    initial := CapabilityLatticeExhibit.emptyCap
    ops := [.safeGrant 1 1 1, .safeGrant 1 1 2] }
]

private def emitCapTrace (spec : CapTraceSpec) : String :=
  let finalSet := runCapFinal spec.initial spec.ops
  jsonObj [
    ("id", jsonStr spec.id),
    ("description", jsonStr spec.description),
    ("initial", jsonList (spec.initial.map toString)),
    ("initial_has_cap", capMembershipObj spec.initial),
    ("final_has_cap", capMembershipObj finalSet),
    ("steps", jsonList (runCapSteps spec.initial spec.ops))
  ]

-------------------------------------------------------------------------------
-- 3. GovernanceGateExhibit traces
-------------------------------------------------------------------------------

private def verdictName : GovernanceGateExhibit.Verdict → String
  | .adopt => "adopt"
  | .changes => "changes"
  | .veto => "veto"
  | .hold => "hold"

private def receiptObj (r : GovernanceGateExhibit.ReviewReceipt) : String :=
  jsonObj [
    ("head", toString r.head),
    ("author_seat", toString r.authorSeat),
    ("reviewer_seat", toString r.reviewerSeat),
    ("author_lineage", toString r.authorLineage),
    ("reviewer_lineage", toString r.reviewerLineage),
    ("verdict", jsonStr (verdictName r.verdict))
  ]

private def hasBlockingBool (head : Nat) : List GovernanceGateExhibit.ReviewReceipt → Bool
  | [] => false
  | r :: rs =>
    (GovernanceGateExhibit.natEq r.head head &&
      GovernanceGateExhibit.isBlockingVerdict r.verdict) ||
    hasBlockingBool head rs

private def mergeAuthorizedBool (head minQuorum : Nat)
    (log : List GovernanceGateExhibit.ReviewReceipt) : Bool :=
  !hasBlockingBool head log &&
  decide (minQuorum ≤ (GovernanceGateExhibit.acceptSeats head log).length)

private structure GateTraceSpec where
  id : String
  description : String
  head : Nat
  minQuorum : Nat
  log : List GovernanceGateExhibit.ReviewReceipt

private def gateTraceSpecs : List GateTraceSpec := [
  { id := "gate_two_seat_disjoint_lineage_passes"
    description := "Two distinct cross-lineage adopts on head 42 meet quorum 2"
    head := 42
    minQuorum := 2
    log := GovernanceGateExhibit.twoSeatLog },
  { id := "gate_veto_revokes_quorum"
    description := "Appending a veto on head 42 revokes merge authorization"
    head := 42
    minQuorum := 2
    log := GovernanceGateExhibit.twoSeatLog ++ [GovernanceGateExhibit.vetoReceipt42] },
  { id := "gate_ballot_stuffing_dedup_blocks_quorum2"
    description := "Repeated adopts from the same reviewer seat 2 count once and fail quorum 2"
    head := 42
    minQuorum := 2
    log := [
      ⟨42, 1, 2, 1, 2, .adopt⟩,
      ⟨42, 1, 2, 1, 2, .adopt⟩,
      ⟨42, 1, 2, 1, 2, .adopt⟩
    ] },
  { id := "gate_self_review_and_same_lineage_rejected"
    description := "Self-review and same-lineage adopts produce zero counted seats"
    head := 42
    minQuorum := 1
    log := [
      ⟨42, 1, 1, 1, 2, .adopt⟩,
      ⟨42, 1, 2, 1, 1, .adopt⟩
    ] },
  { id := "gate_stale_head_voids_prior_accepts"
    description := "Head movement from 42 to 43 invalidates all head-42 accepts"
    head := 43
    minQuorum := 1
    log := GovernanceGateExhibit.twoSeatLog },
  { id := "gate_changes_and_hold_block_merge"
    description := "Both changes and hold on active head block merge even with sufficient accepts"
    head := 42
    minQuorum := 1
    log := [
      ⟨42, 1, 2, 1, 2, .adopt⟩,
      ⟨42, 1, 3, 1, 3, .changes⟩,
      ⟨42, 1, 4, 1, 4, .hold⟩
    ] }
]

private def emitGateCase (spec : GateTraceSpec) : String :=
  let seats := GovernanceGateExhibit.acceptSeats spec.head spec.log
  let validPerReceipt := spec.log.map fun r =>
    jsonBool (GovernanceGateExhibit.isValidAcceptBool spec.head r)
  jsonObj [
    ("id", jsonStr spec.id),
    ("description", jsonStr spec.description),
    ("head", toString spec.head),
    ("min_quorum", toString spec.minQuorum),
    ("log", jsonList (spec.log.map receiptObj)),
    ("per_receipt_valid_accept", jsonList validPerReceipt),
    ("accept_seats", jsonList (seats.map toString)),
    ("accept_count", toString seats.length),
    ("has_blocking", jsonBool (hasBlockingBool spec.head spec.log)),
    ("merge_authorized", jsonBool (mergeAuthorizedBool spec.head spec.minQuorum spec.log))
  ]

-------------------------------------------------------------------------------
-- Top-level emitter
-------------------------------------------------------------------------------

def emitJson : String :=
  jsonObj [
    ("emitter", jsonStr "tests/conformance/emit_wave2_traces.lean"),
    ("modules", jsonList [
      jsonStr "HummblFormalization.DelegationExhibit",
      jsonStr "HummblFormalization.CapabilityLatticeExhibit",
      jsonStr "HummblFormalization.GovernanceGateExhibit"
    ]),
    ("delegation", jsonObj [
      ("cases", jsonList (delegationSpecs.map emitDelegationCase))
    ]),
    ("capability_lattice", jsonObj [
      ("universe", jsonList (capUniverse.map toString)),
      ("traces", jsonList (capTraceSpecs.map emitCapTrace))
    ]),
    ("governance_gate", jsonObj [
      ("cases", jsonList (gateTraceSpecs.map emitGateCase))
    ])
  ]

end Wave2ConformanceEmitter

def main : IO Unit :=
  IO.println Wave2ConformanceEmitter.emitJson
