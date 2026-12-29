--------------------------- MODULE NestedProduct ---------------------------
EXTENDS Naturals
CONSTANT SkipCtor
VARIABLES eligible, familyOK, checked, variant, predicate, depth, domain, first,
          pc, mark, allowed
input == <<eligible, familyOK, checked, variant, predicate, depth, domain, first>>
vars == <<eligible, familyOK, checked, variant, predicate, depth, domain, first,
          pc, mark, allowed>>
\* Certificate 3 is a binary product, certificate 4 is a three-way sum.
\* Certificate 5 requires a constructor, list and product, 6 a constructor and list.
\* For certificate 7 the single evidence bit means all constructors passed.
\* Certificate 8 checks both tree constructors. Certificates 9 and 10
\* require a closed order, the previous certificate and the exact constructor.
\* Depth counts arguments before the last one in a complete application.
\* Domain flags any forbidden position, including key and comparator.
\* Certificates 11 and 12 require all fields and the final result
\* of every constructor. A single evidence bit represents that conjunction.
LastCheck == IF variant = 3 \/ variant = 7 \/ variant >= 11 THEN 1
             ELSE IF variant = 6 \/ variant = 8 THEN 2 ELSE 3
Prefix == IF variant = 6 \/ variant = 7 \/ variant = 11 THEN 0
          ELSE IF variant = 4 \/ variant = 9 \/ variant = 10 THEN 2 ELSE 1
\* First selects the argument before the last. Only the two-parameter
\* field scan establishes positivity in both slots.
Position == ~first \/ variant = 12
Evidence == eligible /\ familyOK /\ (1..LastCheck \subseteq checked)
Init ==
  /\ eligible \in BOOLEAN
  /\ familyOK \in BOOLEAN
  /\ checked \in SUBSET (1..3)
  /\ variant \in 3..12
  /\ predicate \in BOOLEAN
  /\ depth \in 0..3
  /\ domain \in BOOLEAN
  /\ first \in BOOLEAN
  /\ pc = "committed"
  /\ mark \in 0..2
  /\ allowed = FALSE
Certify ==
  /\ pc = "committed"
  /\ LET required == IF SkipCtor THEN LastCheck - 1 ELSE LastCheck
     IN mark' = IF eligible /\ familyOK /\ (1..required \subseteq checked)
                THEN variant ELSE mark
  /\ pc' = "certified"
  /\ UNCHANGED <<input, allowed>>
Inspect ==
  /\ pc = "certified"
  /\ allowed' = (mark = variant /\ ~predicate /\ depth = Prefix /\ ~domain /\ Position)
  /\ pc' = "done"
  /\ UNCHANGED <<input, mark>>
Next == Certify \/ Inspect \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
ProductEvidence == mark \in 3..12 => (mark = variant /\ Evidence)
PositiveOnly == allowed => (~first \/ mark = 12) /\ ~domain /\ ~predicate /\ depth = Prefix /\ mark = variant
ExactUse ==
  pc = "done" =>
    (allowed <=> (Evidence /\ ~predicate /\ depth = Prefix /\ ~domain /\ Position))
Complete == <>(pc = "done")
=============================================================================
