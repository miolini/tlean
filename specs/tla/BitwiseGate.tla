------------------------ MODULE BitwiseGate -------------------------
EXTENDS Naturals

\* A registration saves the binder state and disables type reuse.
\* No evaluator may observe a slot until the entry, truth table,
\* input shapes, both base cases and both successor branches match.
CONSTANTS Checks, SkipRight
VARIABLES checked, active, saved, cache, phase, registered, good
vars == <<checked,active,saved,cache,phase,registered,good>>
Init ==
  /\ saved \in BOOLEAN /\ active = 0 /\ cache = saved
  /\ phase = 0 /\ checked = 0 /\ registered = FALSE /\ good = TRUE
Enter ==
  /\ phase = 0 /\ phase' = 1 /\ active' = 3 /\ cache' = FALSE
  /\ UNCHANGED <<saved,checked,registered,good>>
Check ==
  /\ phase = 1 /\ checked < Checks
  /\ checked' = checked + 1
  /\ active' = IF checked < 3 THEN 3 ELSE 5
  /\ good' \in BOOLEAN
  /\ phase' = IF good' /\ checked' < Checks THEN 1 ELSE 2
  /\ UNCHANGED <<saved,cache,registered>>
Restore ==
  /\ phase = 2 /\ phase' = 3 /\ active' = 0 /\ cache' = saved
  /\ registered' = (good \/ (SkipRight /\ checked = 5))
  /\ UNCHANGED <<checked,good,saved>>
Next == Enter \/ Check \/ Restore \/ (phase = 3 /\ UNCHANGED vars)
Private == phase \in {1,2} => ~cache /\ ~registered
Restored == phase = 3 => cache = saved /\ active = 0
AllChecked == registered => good /\ checked = Checks /\ phase = 3
Complete == phase = 3 /\ good => registered
====================================================================
