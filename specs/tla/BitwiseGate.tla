------------------------ MODULE BitwiseGate -------------------------
EXTENDS Naturals

\* A registration saves the binder state and disables type reuse.
\* No evaluator may observe a slot until the entry, truth table,
\* input shapes, both base cases and both successor branches match.
\* Mode 0 covers the bitwise evaluator. Modes 1 and 2 check division
\* entry and successor guards. Their seven obligations are the two
\* recursor applications, discriminant, two constructor routes and
\* two worker equations. Each route gets a separate proof binder.
CONSTANTS Checks, SkipRight
VARIABLES checked, active, saved, cache, phase, registered, good, mode
vars == <<checked,active,saved,cache,phase,registered,good,mode>>
Base == IF mode = 0 THEN 3 ELSE IF mode = 1 THEN 2 ELSE 5
Init ==
  /\ mode \in 0..2 /\ saved \in BOOLEAN /\ active = 0 /\ cache = saved
  /\ phase = 0 /\ checked = 0 /\ registered = FALSE /\ good = TRUE
Enter ==
  /\ phase = 0 /\ phase' = 1 /\ active' = Base /\ cache' = FALSE
  /\ UNCHANGED <<saved,checked,registered,good,mode>>
Check ==
  /\ phase = 1 /\ checked < Checks
  /\ checked' = checked + 1
  /\ active' = IF mode = 0 THEN (IF checked < 3 THEN 3 ELSE 5)
                ELSE (IF checked < 3 THEN Base ELSE Base + 1)
  /\ good' \in BOOLEAN
  /\ phase' = IF good' /\ checked' < Checks THEN 1 ELSE 2
  /\ UNCHANGED <<saved,cache,registered,mode>>
Restore ==
  /\ phase = 2 /\ phase' = 3 /\ active' = 0 /\ cache' = saved
  /\ registered' = (good \/ (SkipRight /\ checked = 5))
  /\ UNCHANGED <<checked,good,saved,mode>>
Next == Enter \/ Check \/ Restore \/ (phase = 3 /\ UNCHANGED vars)
Private == phase \in {1,2} => ~cache /\ ~registered /\ active \in Base..(Base + 2)
Restored == phase = 3 => cache = saved /\ active = 0
AllChecked == registered => good /\ checked = Checks /\ phase = 3
Complete == phase = 3 /\ good => registered
====================================================================
