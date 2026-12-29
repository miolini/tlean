-------------------------- MODULE DeclarationCopy --------------------------
EXTENDS Naturals
CONSTANT SkipBody
VARIABLES source, shape, levels, sameType, sameValue, scoped, checked, phase, accepted
input == <<source, shape, levels, sameType, sameValue, scoped, checked>>
vars == <<input, phase, accepted>>
Init ==
  /\ source \in {"missing", "definition", "other"}
  /\ shape \in BOOLEAN
  /\ levels \in BOOLEAN
  /\ sameType \in BOOLEAN
  /\ sameValue \in BOOLEAN
  /\ scoped \in BOOLEAN
  /\ checked \in BOOLEAN
  /\ phase = "group"
  /\ accepted = FALSE
Compare ==
  /\ phase = "group"
  /\ phase' = IF source = "definition" /\ shape /\ levels /\ sameType /\ (SkipBody \/ sameValue)
              THEN "check" ELSE "done"
  /\ UNCHANGED <<input, accepted>>
Check ==
  /\ phase = "check"
  /\ accepted' = (scoped /\ checked)
  /\ phase' = "done"
  /\ UNCHANGED input
Step == Compare \/ Check
Next == Step \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
ExactCopy ==
  phase = "check" \/ accepted =>
    source = "definition" /\ shape /\ levels /\ sameType /\ sameValue
FullCheck == accepted => phase = "done" /\ scoped /\ checked
Complete == <>(phase = "done")
=============================================================================
