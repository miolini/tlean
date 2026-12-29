-------------------------- MODULE DeclarationCopy --------------------------
EXTENDS Naturals
CONSTANT SkipBody
VARIABLES source, late, shape, levels, sameType, sameValue, scoped, checked, phase, accepted
input == <<source, late, shape, levels, sameType, sameValue, scoped, checked>>
vars == <<input, phase, accepted>>
Init ==
  /\ source \in {"missing", "definition", "structure", "other"}
  /\ late \in BOOLEAN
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
  /\ phase' = IF ~shape THEN "done" ELSE IF late THEN "pending" ELSE
                 IF source \in {"definition", "structure"} /\ levels /\ sameType /\ (SkipBody \/ sameValue)
                 THEN "check" ELSE "done"
  /\ UNCHANGED <<input, accepted>>
Check ==
  /\ phase = "check"
  /\ accepted' = (scoped /\ checked)
  /\ phase' = "done"
  /\ UNCHANGED input
Discharge ==
  /\ phase = "pending"
  /\ phase' = "done"
  /\ accepted' = (scoped /\ checked /\ source = "definition" /\ levels /\ sameType /\
                  (SkipBody \/ sameValue))
  /\ UNCHANGED input
Step == Compare \/ Check \/ Discharge
Next == Step \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
ExactCopy ==
  (phase = "check" \/ accepted) =>
    (source = "definition" \/ (source = "structure" /\ ~late)) /\
    shape /\ levels /\ sameType /\ sameValue
FullCheck == accepted => phase = "done" /\ scoped /\ checked
Complete == <>(phase = "done")
=============================================================================
