-------------------- MODULE PackedMagnitudes ---------------------
EXTENDS Naturals
\* A record stores a length and one or two packed words. All inputs
\* collide at slot 1. The address is published after the whole record.
CONSTANTS Slots, Capacity, Calls, IgnoreHigh
VARIABLES tab, mem, used, phase, probe, len, lo, hi, answer, calls
vars == <<tab,mem,used,phase,probe,len,lo,hi,answer,calls>>
Indices == 1..Slots
Words(n) == 1 + ((n+1) \div 2)
Init ==
  /\ tab = [i \in Indices |-> 0]
  /\ mem = [i \in 0..(Capacity+2) |-> 0]
  /\ used = 0 /\ phase = 0 /\ probe = 1 /\ len = 0
  /\ lo = 0 /\ hi = 0 /\ answer = 0 /\ calls = 0
Ask ==
  /\ (phase = 0 \/ phase = 2) /\ calls < Calls
  /\ len' \in 1..3 /\ lo' \in {0,1} /\ hi' \in {0,1}
  /\ (len' < 3 => hi' = 0)
  /\ probe' = 1 /\ calls' = calls+1 /\ phase' = 1 /\ answer' = 0
  /\ UNCHANGED <<tab,mem,used>>
Old == tab[probe]
Room == used+Words(len) <= Capacity
Match == mem[Old] = len /\ mem[Old+1] = lo /\
         (len < 3 \/ IgnoreHigh \/ mem[Old+2] = hi)
Insert ==
  /\ phase = 1 /\ Old = 0 /\ Room
  /\ IF len < 3
     THEN mem' = [mem EXCEPT ![used+1] = len, ![used+2] = lo]
     ELSE mem' = [mem EXCEPT ![used+1] = len, ![used+2] = lo, ![used+3] = hi]
  /\ tab' = [tab EXCEPT ![probe] = used+1] /\ used' = used+Words(len)
  /\ phase' = 2 /\ answer' = used+1
  /\ UNCHANGED <<probe,len,lo,hi,calls>>
Hit ==
  /\ phase = 1 /\ Old > 0 /\ Match
  /\ phase' = 2 /\ answer' = Old
  /\ UNCHANGED <<tab,mem,used,probe,len,lo,hi,calls>>
Advance ==
  /\ phase = 1 /\ Old > 0 /\ ~Match /\ probe < Slots
  /\ probe' = probe+1
  /\ UNCHANGED <<tab,mem,used,phase,len,lo,hi,answer,calls>>
Fail ==
  /\ phase = 1 /\ ((Old = 0 /\ ~Room) \/ (Old > 0 /\ ~Match /\ probe = Slots))
  /\ phase' = 3
  /\ UNCHANGED <<tab,mem,used,probe,len,lo,hi,answer,calls>>
Next == Ask \/ Insert \/ Hit \/ Advance \/ Fail \/ UNCHANGED vars
Bounds ==
  /\ used <= Capacity /\ answer <= used /\ probe \in Indices
  /\ calls <= Calls /\ phase \in 0..3
  /\ (phase = 0 => calls = 0) /\ (phase > 0 => calls > 0)
  /\ (phase = 1 => len \in 1..3)
  /\ phase = 3 => answer = 0
Published ==
  \A i \in Indices : tab[i] > 0 =>
    mem[tab[i]] \in 1..3 /\ tab[i]+Words(mem[tab[i]]) <= used+1
ExactValue ==
  phase = 2 => answer > 0 /\ mem[answer] = len /\ mem[answer+1] = lo
    /\ (len = 3 => mem[answer+2] = hi)
Disjoint ==
  \A i,j \in Indices : i < j /\ tab[j] > 0 =>
    tab[i] > 0 /\ tab[i]+Words(mem[tab[i]]) <= tab[j]
==================================================================
