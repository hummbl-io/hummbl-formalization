---- MODULE KillSwitch ----
EXTENDS Integers, Sequences, TLC
\* Which actions may run in each stop mode, and the rule that a stop is only
\* lifted with both approvals. Mirrors KillSwitchExhibit.lean.
Modes == <<"normal", "haltNoncritical", "haltAll", "emergency">>
Tiers == <<"safetyCritical", "readOnly", "mutating">>
Limit(t) == CASE t = "mutating" -> 1 [] t = "readOnly" -> 2 [] t = "safetyCritical" -> 3
Allow(r, t) == r < Limit(t)
VARIABLES rank, both
Init == rank \in 0..3 /\ both = FALSE
Engage(t) == rank' = (IF rank <= t THEN t ELSE rank) /\ both' = FALSE
Disengage(t, a, d) == /\ both' = (a /\ d)
                      /\ rank' = IF a /\ d THEN t ELSE rank
Next == \E t \in 0..3 : Engage(t) \/ \E a, d \in BOOLEAN : Disengage(t, a, d)
Spec == Init /\ [][Next]_<<rank, both>>
NoUnauthorizedDowngrade == [][~both' => rank' >= rank]_<<rank, both>>
ASSUME \A i \in 1..4, j \in 1..3 : PrintT("ROW " \o Modes[i] \o " " \o Tiers[j] \o " " \o ToString(Allow(i - 1, Tiers[j])))
====
