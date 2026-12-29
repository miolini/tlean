------------------------------- MODULE BoolClaim -------------------------------
EXTENDS Naturals
CONSTANT SkipConversion
VARIABLES suitable, constructed, typeOK, conversion, slot, phase, published
input == <<suitable, constructed, typeOK, conversion>>
vars == <<suitable, constructed, typeOK, conversion, slot, phase, published>>
Init ==
  /\ suitable \in BOOLEAN
  /\ constructed \in BOOLEAN
  /\ typeOK \in BOOLEAN
  /\ conversion \in BOOLEAN
  /\ slot = "empty"
  /\ phase = "ready"
  /\ published = FALSE
Stage ==
  /\ phase = "ready"
  /\ LET valid == suitable /\ constructed
     IN /\ slot' = IF valid THEN "witness" ELSE "empty"
        /\ phase' = IF valid THEN "check" ELSE "done"
  /\ UNCHANGED <<input, published>>
Check ==
  /\ phase = "check"
  /\ slot = "witness"
  /\ published' = (typeOK /\ (SkipConversion \/ conversion))
  /\ slot' = "empty"
  /\ phase' = "done"
  /\ UNCHANGED input
Next == Stage \/ Check \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Stage \/ Check)
CheckedRefl == published => suitable /\ constructed /\ typeOK /\ conversion
Scratch == (slot = "witness") <=> (phase = "check")
Complete == <>(phase = "done" /\ slot = "empty")
===============================================================================
