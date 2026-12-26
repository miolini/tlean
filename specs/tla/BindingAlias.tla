---- MODULE BindingAlias ----
EXTENDS Naturals
CONSTANTS Capacity, MaxValue, AliasParent
VARIABLES depth, slots, declared
vars == <<depth, slots, declared>>
Indices == 1..Capacity
Values == 0..MaxValue
Empty == [i \in Indices |-> 0]
Init == /\ depth = 0 /\ slots = Empty /\ declared = Empty
Push(v) ==
  /\ depth < Capacity
  /\ depth' = depth + 1
  /\ declared' = [declared EXCEPT ![depth+1] = v]
  /\ slots' = [slots EXCEPT ![IF AliasParent /\ depth > 0 THEN depth ELSE depth+1] = v]
Pop ==
  /\ depth > 0
  /\ depth' = depth - 1
  /\ declared' = [declared EXCEPT ![depth] = 0]
  /\ slots' = [slots EXCEPT ![depth] = 0]
Next == (\E v \in Values : Push(v)) \/ Pop
Spec == Init /\ [][Next]_vars
Bounds == /\ depth \in 0..Capacity /\ slots \in [Indices -> Values]
OnlyActive == \A i \in Indices : i > depth => slots[i] = 0
ValuePreserved == \A i \in Indices : i <= depth => declared[i] = slots[i]
====
