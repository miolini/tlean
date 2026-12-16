---- MODULE ExprArenaSafety_Mutant ----
EXTENDS Naturals

CONSTANTS MaxNodes, MaxCtx

VARIABLES nextId, ctxLen, validNode, isComposite, child1, child2, done

vars == <<nextId, ctxLen, validNode, isComposite, child1, child2, done>>

NodeIds == 0 .. (MaxNodes - 1)

TypeOK ==
  /\ nextId \in 0 .. MaxNodes
  /\ ctxLen \in 0 .. MaxCtx
  /\ validNode \in [NodeIds -> BOOLEAN]
  /\ isComposite \in [NodeIds -> BOOLEAN]
  /\ child1 \in [NodeIds -> 0 .. MaxNodes]
  /\ child2 \in [NodeIds -> 0 .. MaxNodes]
  /\ done \in BOOLEAN

AcyclicDAG ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i] /\ isComposite[i]) =>
      (child1[i] < i /\ child2[i] < i)

Init ==
  /\ nextId = 0
  /\ ctxLen = 0
  /\ validNode = [i \in NodeIds |-> FALSE]
  /\ isComposite = [i \in NodeIds |-> FALSE]
  /\ child1 = [i \in NodeIds |-> 0]
  /\ child2 = [i \in NodeIds |-> 0]
  /\ done = FALSE

MutantCyclicAlloc ==
  /\ ~done
  /\ nextId < MaxNodes
  /\ isComposite' = [isComposite EXCEPT ![nextId] = TRUE]
  /\ child1' = [child1 EXCEPT ![nextId] = nextId]
  /\ child2' = [child2 EXCEPT ![nextId] = nextId]
  /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
  /\ nextId' = nextId + 1
  /\ UNCHANGED <<ctxLen, done>>

Done ==
  /\ done
  /\ UNCHANGED vars

Next ==
  MutantCyclicAlloc \/ Done

Spec == Init /\ [][Next]_vars

====
