---- MODULE HoleContext ----
EXTENDS Naturals, Sequences
CONSTANTS Depth, Leak
VARIABLES outer, saved, active, phase
vars == <<outer, saved, active, phase>>
Init ==
  /\ outer = <<>>
  /\ saved = <<>>
  /\ active = <<>>
  /\ phase = 0
Push ==
  /\ phase = 0
  /\ Len(active) < Depth
  /\ \E name \in 1..2 : active' = Append(active, name)
  /\ UNCHANGED <<outer, saved, phase>>
Mark ==
  /\ phase = 0
  /\ outer' = active
  /\ UNCHANGED <<active, saved, phase>>
Capture ==
  /\ phase = 0
  /\ saved' = active
  /\ active' = outer
  /\ phase' = 1
  /\ UNCHANGED outer
Enter ==
  /\ phase = 1
  /\ active' = saved
  /\ phase' = 2
  /\ UNCHANGED <<outer, saved>>
Leave ==
  /\ phase = 2
  /\ active' = IF Leak THEN saved ELSE outer
  /\ phase' = 3
  /\ UNCHANGED <<outer, saved>>
Next == Push \/ Mark \/ Capture \/ Enter \/ Leave \/ (phase = 3 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Scope == phase = 2 => active = saved
Restored == phase = 3 => active = outer
Bound == Len(active) <= Depth
====
