---- MODULE ExprArenaSafety_Mutant ----
EXTENDS Naturals

CONSTANTS MaxNodes, MaxScopes, MaxConsts

VARIABLES nextId, curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom,
          validNode, nodeKind, nodeScope, child1, child2, nConsts, constTy, done

vars == <<nextId, curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom,
          validNode, nodeKind, nodeScope, child1, child2, nConsts, constTy, done>>

NodeIds == 0 .. (MaxNodes - 1)
ScopeIds == 0 .. MaxScopes
CtxIds == 0 .. (MaxScopes - 1)
ConstIds == 0 .. (MaxConsts - 1)

TypeOK ==
  /\ nextId \in 0 .. MaxNodes
  /\ curScope \in ScopeIds
  /\ nextScope \in ScopeIds
  /\ ctxLen \in 0 .. MaxScopes
  /\ ctxScopes \in [CtxIds -> ScopeIds]
  /\ scopePar \in [ScopeIds -> ScopeIds]
  /\ scopeDom \in [ScopeIds -> 0 .. MaxNodes]
  /\ validNode \in [NodeIds -> BOOLEAN]
  /\ nodeKind \in [NodeIds -> {"none", "leaf", "app", "binder"}]
  /\ nodeScope \in [NodeIds -> ScopeIds]
  /\ child1 \in [NodeIds -> 0 .. MaxNodes]
  /\ child2 \in [NodeIds -> 0 .. MaxNodes]
  /\ nConsts \in 0 .. MaxConsts
  /\ constTy \in [ConstIds -> 0 .. MaxNodes]
  /\ done \in BOOLEAN

BinderScopeSound ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i] /\ nodeKind[i] = "binder") =>
      (nodeScope[child2[i]] = 0 \/
        (scopePar[nodeScope[child2[i]]] = nodeScope[i] /\
         scopeDom[nodeScope[child2[i]]] = child1[i]))

Init ==
  /\ nextId = 2
  /\ curScope = 0
  /\ nextScope = 1
  /\ ctxLen = 0
  /\ ctxScopes = [k \in CtxIds |-> 0]
  /\ scopePar = [s \in ScopeIds |-> 0]
  /\ scopeDom = [s \in ScopeIds |-> IF s = 1 THEN 0 ELSE MaxNodes]
  /\ validNode = [i \in NodeIds |-> IF i < 2 THEN TRUE ELSE FALSE]
  /\ nodeKind = [i \in NodeIds |-> IF i < 2 THEN "leaf" ELSE "none"]
  /\ nodeScope = [i \in NodeIds |-> IF i = 1 THEN 1 ELSE 0]
  /\ child1 = [i \in NodeIds |-> 0]
  /\ child2 = [i \in NodeIds |-> 0]
  /\ nConsts = 0
  /\ constTy = [c \in ConstIds |-> 0]
  /\ done = FALSE

\* Allocate leaf 2 (Type0) then forge binder node 3 with dom=2, body=1 where scopeDom[1]=0
MutantAllocLeaf ==
  /\ ~done
  /\ nextId = 2
  /\ validNode' = [validNode EXCEPT ![2] = TRUE]
  /\ nodeKind' = [nodeKind EXCEPT ![2] = "leaf"]
  /\ nodeScope' = [nodeScope EXCEPT ![2] = 0]
  /\ nextId' = 3
  /\ UNCHANGED <<curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, child1, child2, nConsts, constTy, done>>

MutantForgeMismatch ==
  /\ ~done
  /\ nextId = 3
  /\ nextId < MaxNodes
  /\ validNode' = [validNode EXCEPT ![3] = TRUE]
  /\ nodeKind' = [nodeKind EXCEPT ![3] = "binder"]
  /\ nodeScope' = [nodeScope EXCEPT ![3] = 0]
  /\ child1' = [child1 EXCEPT ![3] = 2]
  /\ child2' = [child2 EXCEPT ![3] = 1]
  /\ nextId' = 4
  /\ UNCHANGED <<curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, nConsts, constTy, done>>

Done ==
  /\ done
  /\ UNCHANGED vars

Next ==
  MutantAllocLeaf \/ MutantForgeMismatch \/ Done

Spec == Init /\ [][Next]_vars

====
