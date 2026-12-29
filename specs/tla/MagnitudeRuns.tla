------------------------ MODULE MagnitudeRuns ------------------------
EXTENDS Naturals

\* An immutable prefix is extended with a run ending at e, carrying w.
\* All requests start at the same slot to exercise collision handling.
CONSTANTS Slots, Limbs, Words, Calls, IgnoreLimb
VARIABLES parent, ends, data, p, e, w, probe, result, phase, calls
vars == <<parent, ends, data, p, e, w, probe, result, phase, calls>>
Cells == 1..Slots
Init ==
  /\ parent = [s \in 0..Slots |-> 0]
  /\ ends = parent /\ data = parent
  /\ p = 0 /\ e = 0 /\ w = 0 /\ probe = 0
  /\ result = 0 /\ phase = 0 /\ calls = 0
Request ==
  /\ phase \in {0,2} /\ calls < Calls
  /\ p' \in 0..Slots /\ (p' = 0 \/ ends[p'] > 0)
  /\ e' \in 1..Limbs /\ ends[p'] < e' /\ w' \in 0..(Words-1)
  /\ probe' = 1 /\ result' = 0 /\ phase' = 1 /\ calls' = calls+1
  /\ UNCHANGED <<parent,ends,data>>
Match == parent[probe] = p /\ ends[probe] = e /\ (IgnoreLimb \/ data[probe] = w)
Insert ==
  /\ phase = 1 /\ ends[probe] = 0
  /\ parent' = [parent EXCEPT ![probe] = p]
  /\ ends' = [ends EXCEPT ![probe] = e]
  /\ data' = [data EXCEPT ![probe] = w]
  /\ result' = probe /\ phase' = 2
  /\ UNCHANGED <<p,e,w,probe,calls>>
Reuse ==
  /\ phase = 1 /\ ends[probe] > 0 /\ Match
  /\ result' = probe /\ phase' = 2
  /\ UNCHANGED <<parent,ends,data,p,e,w,probe,calls>>
Collision ==
  /\ phase = 1 /\ ends[probe] > 0 /\ ~Match
  /\ IF probe < Slots THEN probe' = probe+1 /\ phase' = 1
     ELSE probe' = probe /\ phase' = 3
  /\ UNCHANGED <<parent,ends,data,p,e,w,result,calls>>

Next == Request \/ Insert \/ Reuse \/ Collision \/ UNCHANGED vars
Bounds ==
  /\ calls <= Calls /\ probe <= Slots /\ result <= Slots
  /\ phase = 3 => result = 0
Shorter ==
  \A s \in Cells : ends[s] > 0 => ends[parent[s]] < ends[s]
ExactHit ==
  phase = 2 => result \in Cells /\ parent[result] = p /\ ends[result] = e /\ data[result] = w
Unique ==
  \A s,t \in Cells : ends[s] > 0 /\ ends[s] = ends[t] /\ data[s] = data[t]
    /\ parent[s] = parent[t] => s = t
======================================================================
