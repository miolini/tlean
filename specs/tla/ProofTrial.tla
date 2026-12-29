----------------------------- MODULE ProofTrial -----------------------------
EXTENDS Naturals
CONSTANT SkipEquality
VARIABLES valid, stage, seen, outcome
vars == <<valid, stage, seen, outcome>>
\* 1 and 3 recover types, 2 and 4 confirm Prop, 5 compares both types.
Init ==
  /\ valid \in SUBSET (1..5)
  /\ stage = 1 /\ seen = {} /\ outcome = "checking"
Check ==
  /\ outcome = "checking"
  /\ LET passed == stage \in valid
         use == passed \/ (SkipEquality /\ stage = 5)
     IN /\ seen' = IF passed THEN seen \cup {stage} ELSE seen
        /\ outcome' = IF ~use THEN "fallback" ELSE
                         IF stage = 5 THEN "equal" ELSE "checking"
        /\ stage' = IF use /\ stage < 5 THEN stage+1 ELSE stage
  /\ UNCHANGED valid
Next == Check \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Check)
Bounds == stage \in 1..5 /\ seen \subseteq valid
ProofEvidence == outcome = "equal" => seen = 1..5
Fallback == outcome = "fallback" => stage \notin valid
Complete == <>(outcome # "checking")
=============================================================================
