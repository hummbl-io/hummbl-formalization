import HummblFormalization.KillSwitchExhibit
import HummblFormalization.CostGovernorExhibit

/-!
Deterministic differential-conformance trace emitter (test-only).

Evaluates the admitted Lean 4.34.1 definitions in
`HummblFormalization.KillSwitchExhibit` and
`HummblFormalization.CostGovernorExhibit` directly and prints canonical JSON
to stdout. Consumed by `tests/test_conformance_traces.py` and vendored into
`hummbl-io/oss` for differential conformance testing against
`hummbl-governance`.

Init-only. No `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace ConformanceTraceEmitter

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
-- KillSwitchExhibit serialization & trace execution
-------------------------------------------------------------------------------

private def modeName : KillSwitchExhibit.Mode → String
  | .normal => "normal"
  | .haltNoncritical => "haltNoncritical"
  | .haltAll => "haltAll"
  | .emergency => "emergency"

private def tierName : KillSwitchExhibit.ActionTier → String
  | .safetyCritical => "safetyCritical"
  | .readOnly => "readOnly"
  | .mutating => "mutating"

private def actionAllowedObj (m : KillSwitchExhibit.Mode) : String :=
  jsonObj [
    ("safetyCritical", jsonBool (KillSwitchExhibit.actionAllowed m .safetyCritical)),
    ("readOnly", jsonBool (KillSwitchExhibit.actionAllowed m .readOnly)),
    ("mutating", jsonBool (KillSwitchExhibit.actionAllowed m .mutating))
  ]

private def commandObj : KillSwitchExhibit.SwitchCommand → String
  | .engage target =>
    jsonObj [
      ("kind", jsonStr "engage"),
      ("target", jsonStr (modeName target))
    ]
  | .disengage target auth dualAck =>
    jsonObj [
      ("kind", jsonStr "disengage"),
      ("target", jsonStr (modeName target)),
      ("authorized", jsonBool auth),
      ("dualAck", jsonBool dualAck)
    ]

private def runKillSwitchSteps (m : KillSwitchExhibit.Mode) :
    List KillSwitchExhibit.SwitchCommand → List String
  | [] => []
  | cmd :: rest =>
    let next := KillSwitchExhibit.stepSwitch m cmd
    let entry := jsonObj [
      ("command", commandObj cmd),
      ("mode_after", jsonStr (modeName next)),
      ("action_allowed", actionAllowedObj next)
    ]
    entry :: runKillSwitchSteps next rest

private def killSwitchMatrixJson : String :=
  let modes : List KillSwitchExhibit.Mode := [.normal, .haltNoncritical, .haltAll, .emergency]
  jsonObj (modes.map fun m => (modeName m, actionAllowedObj m))

private structure KillSwitchTraceSpec where
  id : String
  description : String
  initialMode : KillSwitchExhibit.Mode
  commands : List KillSwitchExhibit.SwitchCommand

private def killSwitchTraceSpecs : List KillSwitchTraceSpec := [
  { id := "ks_monotone_escalation_ladder"
    description := "Stepwise monotone escalation across all four modes"
    initialMode := .normal
    commands := [.engage .haltNoncritical, .engage .haltAll, .engage .emergency] },
  { id := "ks_sticky_non_downgrade_engage"
    description := "engage with weaker targets never lowers active mode"
    initialMode := .normal
    commands := [
      .engage .haltAll,
      .engage .haltNoncritical,
      .engage .normal,
      .engage .emergency,
      .engage .haltAll,
      .engage .normal
    ] },
  { id := "ks_unauth_and_single_ack_disengage_noop"
    description := "Disengage missing authorized or dualAck is a no-op; emergency remains absorbing"
    initialMode := .normal
    commands := [
      .engage .emergency,
      .disengage .normal false false,
      .disengage .normal true false,
      .disengage .normal false true,
      .engage .haltNoncritical
    ] },
  { id := "ks_dual_auth_recovery_and_reengage"
    description := "Dual-authorized disengage returns to normal and allows subsequent re-engagement"
    initialMode := .normal
    commands := [
      .engage .haltAll,
      .disengage .normal false true,
      .disengage .normal true true,
      .engage .haltNoncritical,
      .engage .emergency,
      .disengage .normal true false,
      .disengage .normal true true
    ] },
  { id := "ks_idempotent_same_mode_engage"
    description := "Repeated engage at the active mode is idempotent"
    initialMode := .normal
    commands := [
      .engage .haltNoncritical,
      .engage .haltNoncritical,
      .engage .emergency,
      .engage .emergency
    ] },
  { id := "ks_emergency_absorbing_multi_step"
    description := "Starting in emergency with no dual-auth disengage keeps emergency locked"
    initialMode := .emergency
    commands := [
      .engage .normal,
      .disengage .haltNoncritical false false,
      .disengage .normal true false,
      .disengage .haltAll false true,
      .engage .haltAll
    ] }
]

private def emitKillSwitchTrace (spec : KillSwitchTraceSpec) : String :=
  let finalMode := KillSwitchExhibit.runSwitch spec.commands spec.initialMode
  let hasDual := KillSwitchExhibit.hasDualAuthDisengage spec.commands
  jsonObj [
    ("id", jsonStr spec.id),
    ("description", jsonStr spec.description),
    ("initial_mode", jsonStr (modeName spec.initialMode)),
    ("has_dual_auth_disengage", jsonBool hasDual),
    ("final_mode", jsonStr (modeName finalMode)),
    ("steps", jsonList (runKillSwitchSteps spec.initialMode spec.commands))
  ]

-------------------------------------------------------------------------------
-- CostGovernorExhibit serialization & trace execution
-------------------------------------------------------------------------------

private def decisionName : CostGovernorExhibit.Decision → String
  | .accepted => "accepted"
  | .rejected => "rejected"

private def budgetStateObj (st : CostGovernorExhibit.BudgetState) : String :=
  jsonObj [
    ("budget", toString st.budget),
    ("spent", toString st.spent),
    ("remaining", toString (CostGovernorExhibit.remaining st)),
    ("accepted_count", toString st.acceptedCount),
    ("rejected_count", toString st.rejectedCount)
  ]

private def runCostSteps (st : CostGovernorExhibit.BudgetState) :
    List CostGovernorExhibit.SpendRequest → List String
  | [] => []
  | req :: rest =>
    let out := CostGovernorExhibit.evaluate st req
    let entry := jsonObj [
      ("cost", toString req.cost),
      ("decision", jsonStr (decisionName out.decision)),
      ("state_after", budgetStateObj out.nextState)
    ]
    entry :: runCostSteps out.nextState rest

private structure CostTraceSpec where
  id : String
  description : String
  budget : Nat
  costs : List Nat

private def costTraceSpecs : List CostTraceSpec := [
  { id := "cg_within_budget_exact_exhaustion"
    description := "Sequential affordable requests exhausting budget exactly"
    budget := 100
    costs := [25, 30, 45] },
  { id := "cg_within_budget_with_zero_cost"
    description := "Zero-cost requests accepted without altering cumulative spend"
    budget := 100
    costs := [0, 20, 0, 30, 0] },
  { id := "cg_exhausted_zero_and_positive_boundary"
    description := "Exhausted budget allows zero-cost requests and rejects positive-cost requests"
    budget := 50
    costs := [50, 0, 1, 0] },
  { id := "cg_prespend_rejection_preserves_spent"
    description := "Over-cap request rejected before committing spend so subsequent affordable request succeeds"
    budget := 100
    costs := [60, 50, 40, 1] },
  { id := "cg_zero_budget_cap"
    description := "Zero budget admits zero-cost requests and rejects any positive cost"
    budget := 0
    costs := [0, 1, 0] },
  { id := "cg_oversize_single_then_fit"
    description := "Single request exceeding entire budget is rejected without preventing an exact-fit request"
    budget := 100
    costs := [101, 100] },
  { id := "cg_alternating_fits_and_overflows"
    description := "Interleaved affordable and overflowing requests reconcile spent and accepted_cost"
    budget := 10
    costs := [4, 7, 3, 4, 3, 1] }
]

private def emitCostTrace (spec : CostTraceSpec) : String :=
  let init := CostGovernorExhibit.initState spec.budget
  let reqs := spec.costs.map fun c => ({ cost := c } : CostGovernorExhibit.SpendRequest)
  let finalSt := CostGovernorExhibit.runRequests reqs init
  let accCost := CostGovernorExhibit.acceptedCost reqs init
  jsonObj [
    ("id", jsonStr spec.id),
    ("description", jsonStr spec.description),
    ("budget", toString spec.budget),
    ("accepted_cost", toString accCost),
    ("final_state", budgetStateObj finalSt),
    ("steps", jsonList (runCostSteps init reqs))
  ]

-------------------------------------------------------------------------------
-- Top-level emitter
-------------------------------------------------------------------------------

def emitJson : String :=
  jsonObj [
    ("emitter", jsonStr "tests/conformance/emit_traces.lean"),
    ("modules", jsonList [
      jsonStr "HummblFormalization.KillSwitchExhibit",
      jsonStr "HummblFormalization.CostGovernorExhibit"
    ]),
    ("kill_switch", jsonObj [
      ("mode_action_matrix", killSwitchMatrixJson),
      ("traces", jsonList (killSwitchTraceSpecs.map emitKillSwitchTrace))
    ]),
    ("cost_governor", jsonObj [
      ("traces", jsonList (costTraceSpecs.map emitCostTrace))
    ])
  ]

end ConformanceTraceEmitter

def main : IO Unit :=
  IO.println ConformanceTraceEmitter.emitJson
