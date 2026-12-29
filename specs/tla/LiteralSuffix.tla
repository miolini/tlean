-------------------------- MODULE LiteralSuffix --------------------------
EXTENDS Naturals
CONSTANTS Limit, IgnoreCell
VARIABLES len, bad, index, checked, done, published
vars == <<len, bad, index, checked, done, published>>
\* Step 0 checks nil, 1..len check the cells, len+1 checks the wrapper.
\* bad = len+2 means that all checks succeed.
Init ==
  /\ len \in 0..Limit /\ bad \in 0..(len+2)
  /\ index = 0 /\ checked = {} /\ done = FALSE /\ published = FALSE
Advance ==
  /\ ~done
  /\ LET ok == index # bad
         wrap == index = len+1
         proceed == ok \/ (IgnoreCell /\ index \in 1..len)
     IN /\ checked' = IF ok THEN checked \cup {index} ELSE checked
        /\ published' = (wrap /\ ok)
        /\ done' = (wrap \/ ~proceed)
        /\ index' = IF wrap \/ ~proceed THEN index ELSE index+1
  /\ UNCHANGED <<len, bad>>
Next == Advance \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Advance)
Bounds == index \in 0..(len+1) /\ checked \subseteq 0..(len+1)
CheckedSuffix == published => done /\ checked = 0..(len+1) /\ bad = len+2
Complete == <>done
=========================================================================
