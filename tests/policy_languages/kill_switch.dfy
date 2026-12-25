// Which actions may run in each stop mode, with proofs. Mirrors KillSwitchExhibit.lean.
datatype Mode = normal | haltNoncritical | haltAll | emergency
datatype Tier = safetyCritical | readOnly | mutating
function Rank(m: Mode): nat { match m case normal => 0 case haltNoncritical => 1 case haltAll => 2 case emergency => 3 }
function Limit(t: Tier): nat { match t case mutating => 1 case readOnly => 2 case safetyCritical => 3 }
predicate Allow(m: Mode, t: Tier) { Rank(m) < Limit(t) }
lemma StricterNeverGrants(a: Mode, b: Mode, t: Tier) requires Rank(a) <= Rank(b) && Allow(b, t) ensures Allow(a, t) {}
lemma EmergencyDeniesAll(t: Tier) ensures !Allow(emergency, t) {}
datatype Cmd = Engage(to: Mode) | Disengage(to2: Mode, auth: bool, dual: bool)
function Step(m: Mode, c: Cmd): Mode { match c case Engage(t) => if Rank(m) <= Rank(t) then t else m case Disengage(t, a, d) => if a && d then t else m }
function Run(m: Mode, cs: seq<Cmd>): Mode decreases |cs| { if cs == [] then m else Run(Step(m, cs[0]), cs[1..]) }
predicate HasDualAuthDisengage(cs: seq<Cmd>) decreases |cs| { cs != [] && ((cs[0].Disengage? && cs[0].auth && cs[0].dual) || HasDualAuthDisengage(cs[1..])) }
lemma NoUnauthorizedDowngrade(m: Mode, cs: seq<Cmd>)
  requires !HasDualAuthDisengage(cs)
  ensures Rank(m) <= Rank(Run(m, cs)) decreases |cs| { if cs != [] { NoUnauthorizedDowngrade(Step(m, cs[0]), cs[1..]); } }
method Main() {
  var ms := [normal, haltNoncritical, haltAll, emergency]; var ts := [safetyCritical, readOnly, mutating];
  for i := 0 to |ms| { for j := 0 to |ts| { print ms[i], " ", ts[j], " ", Allow(ms[i], ts[j]), "\n"; } }
}
