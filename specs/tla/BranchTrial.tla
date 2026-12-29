---------------------------- MODULE BranchTrial ----------------------------
EXTENDS Naturals
CONSTANTS Limit, IgnoreRight
VARIABLES enabled, clean, left, right, phase, seen
vars == <<enabled, clean, left, right, phase, seen>>
Init ==
  /\ enabled \in BOOLEAN /\ clean \in BOOLEAN
  /\ left \in 0..Limit /\ right \in 0..Limit
  /\ phase = "choose" /\ seen = {}
Step ==
  /\ phase \in {"choose", "left", "right"}
  /\ CASE phase = "choose" ->
            /\ phase' = IF enabled THEN "left" ELSE "fallback"
            /\ seen' = seen
       [] phase = "left" ->
            /\ phase' = "right" /\ seen' = {"left"}
       [] OTHER ->
            /\ phase' = IF clean /\ left > 0 /\ (left = right \/ IgnoreRight)
                        THEN "equal" ELSE "fallback"
            /\ seen' = seen \cup {"right"}
  /\ UNCHANGED <<enabled, clean, left, right>>
Next == Step \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
Evidence == phase = "equal" => seen = {"left", "right"} /\ enabled /\ clean
SameLive == phase = "equal" => left = right /\ left > 0
Complete == <>(phase \in {"equal", "fallback"})
============================================================================
