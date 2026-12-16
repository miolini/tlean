---- MODULE ExprArenaSafety ----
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

NoOOBRead ==
  \A i \in NodeIds :
    (i < nextId) => (child1[i] <= nextId /\ child2[i] <= nextId)

Init ==
  /\ nextId = 0
  /\ ctxLen = 0
  /\ validNode = [i \in NodeIds |-> FALSE]
  /\ isComposite = [i \in NodeIds |-> FALSE]
  /\ child1 = [i \in NodeIds |-> 0]
  /\ child2 = [i \in NodeIds |-> 0]
  /\ done = FALSE

AllocLeaf ==
  /\ ~done
  /\ nextId < MaxNodes
  /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
  /\ isComposite' = [isComposite EXCEPT ![nextId] = FALSE]
  /\ child1' = [child1 EXCEPT ![nextId] = 0]
  /\ child2' = [child2 EXCEPT ![nextId] = 0]
  /\ nextId' = nextId + 1
  /\ UNCHANGED <<ctxLen, done>>

AllocApp ==
  /\ ~done
  /\ nextId > 0
  /\ nextId < MaxNodes
  /\ \E f \in NodeIds : \E a \in NodeIds :
       /\ f < nextId /\ a < nextId
       /\ validNode[f] /\ validNode[a]
       /\ isComposite' = [isComposite EXCEPT ![nextId] = TRUE]
       /\ child1' = [child1 EXCEPT ![nextId] = f]
       /\ child2' = [child2 EXCEPT ![nextId] = a]
       /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
       /\ nextId' = nextId + 1
       /\ UNCHANGED <<ctxLen, done>>

PushCtx ==
  /\ ~done
  /\ nextId > 0
  /\ ctxLen < MaxCtx
  /\ ctxLen' = ctxLen + 1
  /\ UNCHANGED <<nextId, validNode, isComposite, child1, child2, done>>

PopCtx ==
  /\ ~done
  /\ ctxLen > 0
  /\ ctxLen' = ctxLen - 1
  /\ UNCHANGED <<nextId, validNode, isComposite, child1, child2, done>>

Halt ==
  /\ ~done
  /\ done' = TRUE
  /\ UNCHANGED <<nextId, ctxLen, validNode, isComposite, child1, child2>>

Done ==
  /\ done
  /\ UNCHANGED vars

Next ==
  AllocLeaf \/ AllocApp \/ PushCtx \/ PopCtx \/ Halt \/ Done

Spec == Init /\ [][Next]_vars

====
