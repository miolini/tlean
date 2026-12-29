------------------------------- MODULE LetTrial -------------------------------
EXTENDS Naturals
CONSTANTS Limit, SkipRestore
VARIABLES base, inherited, ambient, theoremRow, span, checked, general, fatal, eagerOK,
          pc, depth, blocked, active, result
vars == <<base, inherited, ambient, theoremRow, span, checked, general, fatal, eagerOK,
          pc, depth, blocked, active, result>>
inputs == <<base, inherited, ambient, theoremRow, span, checked, general, fatal, eagerOK>>
Init ==
    /\ base \in 0..Limit
    /\ inherited \in BOOLEAN
    /\ ambient \in BOOLEAN
    /\ theoremRow \in BOOLEAN
    /\ span \in {1, 2, 7, 8}
    /\ active = ambient
    /\ checked \in BOOLEAN
    /\ general \in BOOLEAN
    /\ fatal \in BOOLEAN
    /\ eagerOK \in BOOLEAN
    /\ pc = "start"
    /\ depth = base
    /\ blocked = inherited
    /\ result = "none"
chain == span >= (IF theoremRow THEN 8 ELSE 2)
Trial == checked /\ ~inherited /\ base < Limit /\ (ambient \/ chain)
Choose ==
    /\ pc = "start"
    /\ pc' = IF ~checked THEN "done" ELSE IF Trial THEN "infer" ELSE "select"
    /\ depth' = IF Trial THEN base + 1 ELSE base
    /\ active' = IF Trial THEN TRUE ELSE ambient
    /\ UNCHANGED <<inputs, blocked, result>>
Pop ==
    /\ pc = "infer"
    /\ depth' = IF SkipRestore THEN depth ELSE base
    /\ active' = ambient
    /\ pc' = "select"
    /\ UNCHANGED <<inputs, blocked, result>>
Select ==
    /\ pc = "select"
    /\ LET retry == ~fatal /\ ~(Trial /\ general) IN
        /\ pc' = IF retry THEN "eager" ELSE "done"
        /\ blocked' = IF retry /\ Trial THEN TRUE ELSE inherited
        /\ result' = IF ~fatal /\ Trial /\ general THEN "type" ELSE "none"
    /\ UNCHANGED <<inputs, depth, active>>
Eager ==
    /\ pc = "eager"
    /\ result' = IF eagerOK THEN "body" ELSE "none"
    /\ pc' = "done"
    /\ blocked' = inherited
    /\ UNCHANGED <<inputs, depth, active>>
Next == Choose \/ Pop \/ Select \/ Eager \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
LetScope == depth = (IF pc = "infer" THEN base + 1 ELSE base) /\ depth <= Limit
ActiveTrial == active = (IF pc = "infer" THEN TRUE ELSE ambient)
RetryOff == blocked = (IF pc = "eager" /\ Trial THEN TRUE ELSE inherited)
LetEvidence ==
    /\ (result = "type" <=> (pc = "done" /\ Trial /\ general /\ ~fatal))
    /\ (result = "body" <=> (pc = "done" /\ checked /\ ~fatal /\
                               ~(Trial /\ general) /\ eagerOK))
Complete == <>(pc = "done")
=============================================================================
