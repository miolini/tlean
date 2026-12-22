---- MODULE StringPool ----
EXTENDS Naturals
CONSTANTS N, Keys, Overwrite
VARIABLES table, key, index, steps, phase, result, saved
vars == <<table, key, index, steps, phase, result, saved>>
Slots == 1..N
Init ==
  /\ table = [i \in Slots |-> 0]
  /\ saved = table
  /\ key = 0
  /\ index = 1
  /\ steps = 0
  /\ phase = "idle"
  /\ result = 0

Start ==
  /\ phase = "idle"
  /\ key' \in 1..Keys
  /\ index' = 1 + (key' % N)
  /\ saved' = table
  /\ phase' = "probe"
  /\ steps' = 0
  /\ result' = 0
  /\ UNCHANGED table

Probe ==
  /\ phase = "probe"
  /\ steps' = steps + 1
  /\ UNCHANGED <<key, saved>>
  /\ IF table[index] \in {0,key} \/ Overwrite
        THEN /\ table' = [table EXCEPT ![index] = key]
             /\ result' = index
             /\ phase' = "idle"
             /\ UNCHANGED index
        ELSE /\ index' = 1 + (index % N)
             /\ phase' = IF steps + 1 = N THEN "idle" ELSE "probe"
             /\ UNCHANGED <<table, result>>

Spec == Init /\ [][Start \/ Probe]_vars
Stable == \A i \in Slots : saved[i] # 0 => table[i] = saved[i]
Unique == \A i,j \in Slots : table[i] # 0 /\ table[i] = table[j] => i = j
Bounded == index \in Slots /\ steps <= N
Correct == result # 0 => table[result] = key
Full == (phase = "idle" /\ key # 0 /\ result = 0) => (\A i \in Slots : table[i] # 0 /\ table[i] # key)
====
