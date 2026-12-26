---- MODULE LevelListReuse ----
EXTENDS Naturals
CONSTANTS Capacity, MaxLevel, IgnoreTail
VARIABLES used, cache, heads, tails, chosen, requested, rest
vars == <<used, cache, heads, tails, chosen, requested, rest>>
Slots == 0..Capacity
Values == 0..MaxLevel
Init ==
  /\ used = 0 /\ cache = 0 /\ chosen = 0
  /\ heads = [i \in Slots |-> 0]
  /\ tails = [i \in Slots |-> 0]
  /\ requested = 0 /\ rest = 0
\* One cache slot forces collisions. A rollback can leave a stale address.
Hit(v, t) ==
  /\ cache > 0 /\ cache <= used
  /\ heads[cache] = v
  /\ IgnoreTail \/ tails[cache] = t
Reuse(v, t) ==
  /\ Hit(v, t)
  /\ chosen' = cache /\ requested' = v /\ rest' = t
  /\ UNCHANGED <<used, cache, heads, tails>>
Allocate(v, t) ==
  /\ ~Hit(v, t) /\ used < Capacity
  /\ used' = used + 1 /\ cache' = used + 1 /\ chosen' = used + 1
  /\ heads' = [heads EXCEPT ![used + 1] = v]
  /\ tails' = [tails EXCEPT ![used + 1] = t]
  /\ requested' = v /\ rest' = t
Rollback ==
  /\ used > 0 /\ used' = used - 1
  /\ chosen' = 0 /\ UNCHANGED <<cache, heads, tails, requested, rest>>
Next ==
  \/ Rollback
  \/ \E v \in Values, t \in 0..used : Reuse(v, t) \/ Allocate(v, t)
Spec == Init /\ [][Next]_vars
Bounds == used \in Slots /\ cache \in Slots /\ chosen \in 0..used
OlderTail == \A i \in 1..used : tails[i] < i
Payload == chosen = 0 \/ (heads[chosen] = requested /\ tails[chosen] = rest)
====
