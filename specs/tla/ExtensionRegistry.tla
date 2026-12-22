---- MODULE ExtensionRegistry ----
EXTENDS Naturals
CONSTANTS Capacity, Heads, PublishInvalid
VARIABLES count, keys, values, valid, last
vars == <<count, keys, values, valid, last>>
Slots == 1..Capacity
Init ==
  /\ count = 0
  /\ keys = [i \in Slots |-> 0]
  /\ values = keys
  /\ valid = {}
  /\ last = 0
Register ==
  \E head \in 1..Heads, checked \in BOOLEAN :
    IF count < Capacity /\ (checked \/ PublishInvalid)
    THEN /\ count' = count + 1
         /\ keys' = [keys EXCEPT ![count + 1] = head]
         /\ values' = [values EXCEPT ![count + 1] = count + 1]
         /\ valid' = IF checked THEN valid \cup {count + 1} ELSE valid
         /\ last' = head
    ELSE UNCHANGED vars
Spec == Init /\ [][Register]_vars
Bounds == count \in 0..Capacity
Checked == \A i \in 1..count : values[i] \in valid
Indexed == \A i \in Slots : IF i <= count THEN keys[i] \in 1..Heads /\ values[i] = i
                            ELSE keys[i] = 0 /\ values[i] = 0
Newest == count = 0 \/ keys[count] = last
====
