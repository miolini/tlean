-------------------------- MODULE MemoRows --------------------------
EXTENDS Naturals
CONSTANTS Slots, Short, Long, Truncate
VARIABLES width, filled, memory
vars == <<width, filled, memory>>
Rows == 0..(Slots-1)
Fields == 0..(width-1)
Cells == 0..(Slots*Long-1)
Value(i,j) == 1 + i*Long + j
Index(i,j) == i*(IF Truncate THEN width-1 ELSE width) + j
Init ==
  /\ width \in {Short, Long}
  /\ filled = {}
  /\ memory = [k \in Cells |-> 0]
Write(i) ==
  /\ i \in Rows \ filled
  /\ filled' = filled \cup {i}
  /\ memory' = [k \in Cells |->
      IF Index(i,0) <= k /\ k <= Index(i,width-1)
      THEN Value(i,k-Index(i,0)) ELSE memory[k]]
  /\ UNCHANGED width
Next == (\E i \in Rows : Write(i)) \/ (filled = Rows /\ UNCHANGED vars)
\* A scheduled reducer advances while an internal step is enabled.
\* The negative model permits an indefinitely idle scheduler.
IdleNext == Next \/ UNCHANGED vars
Unfair == Init /\ [][IdleNext]_vars
Spec == Init /\ [][IdleNext]_vars /\ WF_vars(Next)
Fits == \A i \in Rows, j \in Fields : Index(i,j) \in 0..(Slots*width-1)
OwnRow == \A i \in filled, j \in Fields : memory[Index(i,j)] = Value(i,j)
Complete == <>(filled = Rows)
=========================================================================
