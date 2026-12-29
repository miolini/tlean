--------------------------- MODULE NestedProduct ---------------------------
EXTENDS Naturals
CONSTANT SkipCtor
VARIABLES eligible, familyOK, ctorOK, predicate, applied, domain,
          pc, mark, allowed
input == <<eligible, familyOK, ctorOK, predicate, applied, domain>>
vars == <<eligible, familyOK, ctorOK, predicate, applied, domain, pc, mark, allowed>>
Init ==
  /\ eligible \in BOOLEAN
  /\ familyOK \in BOOLEAN
  /\ ctorOK \in BOOLEAN
  /\ predicate \in BOOLEAN
  /\ applied \in BOOLEAN
  /\ domain \in BOOLEAN
  /\ pc = "committed"
  /\ mark \in 0..2
  /\ allowed = FALSE
Certify ==
  /\ pc = "committed"
  /\ mark' = IF eligible /\ familyOK /\ (ctorOK \/ SkipCtor) THEN 3 ELSE mark
  /\ pc' = "certified"
  /\ UNCHANGED <<input, allowed>>
Inspect ==
  /\ pc = "certified"
  /\ allowed' = (mark = 3 /\ ~predicate /\ applied /\ ~domain)
  /\ pc' = "done"
  /\ UNCHANGED <<input, mark>>
Next == Certify \/ Inspect \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
ProductEvidence == mark = 3 => eligible /\ familyOK /\ ctorOK
PositiveOnly == allowed => ~domain /\ ~predicate /\ applied /\ mark = 3
ExactUse ==
  pc = "done" =>
    (allowed <=> (eligible /\ familyOK /\ ctorOK /\ ~predicate /\ applied /\ ~domain))
Complete == <>(pc = "done")
=============================================================================
