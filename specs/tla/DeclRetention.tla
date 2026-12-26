---- MODULE DeclRetention ----
EXTENDS Naturals
CONSTANTS N, DropEdge, DropScope
VARIABLES edges, roots, live, pos, dest, move, copied, phase, cached, scopeAt
vars == <<edges, roots, live, pos, dest, move, copied, phase, cached, scopeAt>>
Nodes == 1..N

Init ==
  /\ edges \in [Nodes -> SUBSET Nodes]
  /\ \A i \in Nodes : edges[i] \subseteq 1..(i-1)
  /\ roots \in SUBSET Nodes
  /\ live = roots
  /\ pos = N
  /\ dest = 1
  /\ move = [i \in Nodes |-> 0]
  /\ copied = [i \in Nodes |-> {}]
  /\ phase = "mark"
  /\ cached = TRUE
  \* Distinct payloads make moving the wrong source observable.
  /\ scopeAt = [i \in Nodes |-> i]

Mark ==
  /\ phase = "mark"
  /\ pos > 0
  /\ live' = IF pos \in live /\ ~DropEdge THEN live \cup edges[pos] ELSE live
  /\ pos' = pos - 1
  /\ UNCHANGED <<edges, roots, dest, move, copied, phase, cached, scopeAt>>

Start ==
  /\ phase = "mark" /\ pos = 0
  /\ pos' = 1 /\ phase' = "copy"
  /\ UNCHANGED <<edges, roots, live, dest, move, copied, cached, scopeAt>>

Copy ==
  /\ phase = "copy" /\ pos <= N
  /\ IF pos \in live
     THEN /\ move' = [move EXCEPT ![pos] = dest]
          /\ copied' = [copied EXCEPT ![dest] = {move[i] : i \in edges[pos]}]
          /\ scopeAt' = IF DropScope THEN scopeAt ELSE [scopeAt EXCEPT ![dest] = scopeAt[pos]]
          /\ dest' = dest + 1
     ELSE UNCHANGED <<move, copied, dest, scopeAt>>
  /\ pos' = pos + 1
  /\ UNCHANGED <<edges, roots, live, phase, cached>>

Flush ==
  /\ phase = "copy" /\ pos = N + 1
  /\ phase' = "check" /\ cached' = FALSE
  /\ UNCHANGED <<edges, roots, live, pos, dest, move, copied, scopeAt>>

Check ==
  /\ phase = "check" /\ ~cached
  /\ phase' = "scratch" /\ cached' = TRUE
  /\ UNCHANGED <<edges, roots, live, pos, dest, move, copied, scopeAt>>

Release ==
  /\ phase = "scratch"
  /\ phase' = "commit" /\ cached' = FALSE
  /\ UNCHANGED <<edges, roots, live, pos, dest, move, copied, scopeAt>>

Next == Mark \/ Start \/ Copy \/ Flush \/ Check \/ Release \/ (phase = "commit" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Closure == phase # "mark" => \A i \in live : edges[i] \subseteq live
NoOverwrite == phase = "copy" => dest <= pos
Preserved ==
  (phase = "check" \/ phase = "commit") =>
    /\ ~cached
    /\ roots \subseteq live
    /\ \A i \in live :
         /\ move[i] \in 1..(dest-1)
         /\ copied[move[i]] = {move[j] : j \in edges[i]}
         /\ \A j \in live : i < j => move[i] < move[j]
ScopePreserved ==
  /\ (phase = "copy" => \A i \in Nodes : (pos <= i => scopeAt[i] = i))
  /\ \A i \in Nodes : move[i] # 0 => scopeAt[move[i]] = i
====
