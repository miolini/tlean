---- MODULE ExprArenaSafety ----
EXTENDS Naturals

CONSTANTS MaxNodes, MaxScopes, MaxConsts, MaxFVars

VARIABLES nextId, curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom,
          validNode, nodeKind, nodeScope, nodeHasFVar, nodeHasUParam, child1, child2,
          fvarCount, fvarTy, fvarVal, nConsts, constTy, done

vars == <<nextId, curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom,
          validNode, nodeKind, nodeScope, nodeHasFVar, nodeHasUParam, child1, child2,
          fvarCount, fvarTy, fvarVal, nConsts, constTy, done>>

NodeIds == 0 .. (MaxNodes - 1)
ScopeIds == 0 .. MaxScopes
CtxIds == 0 .. (MaxScopes - 1)
ConstIds == 0 .. (MaxConsts - 1)
FVarIds == 0 .. (MaxFVars - 1)

TypeOK ==
  /\ nextId \in 0 .. MaxNodes
  /\ curScope \in ScopeIds
  /\ nextScope \in ScopeIds
  /\ ctxLen \in 0 .. MaxScopes
  /\ ctxScopes \in [CtxIds -> ScopeIds]
  /\ scopePar \in [ScopeIds -> ScopeIds]
  /\ scopeDom \in [ScopeIds -> 0 .. MaxNodes]
  /\ validNode \in [NodeIds -> BOOLEAN]
  /\ nodeKind \in [NodeIds -> {"none", "leaf", "fvar", "app", "binder"}]
  /\ nodeScope \in [NodeIds -> ScopeIds]
  /\ nodeHasFVar \in [NodeIds -> BOOLEAN]
  /\ nodeHasUParam \in [NodeIds -> BOOLEAN]
  /\ child1 \in [NodeIds -> 0 .. MaxNodes]
  /\ child2 \in [NodeIds -> 0 .. MaxNodes]
  /\ fvarCount \in 0 .. MaxFVars
  /\ fvarTy \in [FVarIds -> 0 .. MaxNodes]
  /\ fvarVal \in [FVarIds -> 0 .. MaxNodes]
  /\ nConsts \in 0 .. MaxConsts
  /\ constTy \in [ConstIds -> 0 .. MaxNodes]
  /\ done \in BOOLEAN

AcyclicDAG ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i] /\ (nodeKind[i] = "app" \/ nodeKind[i] = "binder")) =>
      (child1[i] < i /\ child2[i] < i)

NoOOBRead ==
  \A i \in NodeIds :
    (i < nextId) => (child1[i] <= nextId /\ child2[i] <= nextId)

ScopeTreeAcyclic ==
  /\ curScope <= nextScope
  /\ \A s \in ScopeIds : (s > 0 /\ s <= nextScope) => scopePar[s] < s

BinderScopeSound ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i] /\ nodeKind[i] = "binder") =>
      (nodeScope[child2[i]] = 0 \/
        (scopePar[nodeScope[child2[i]]] = nodeScope[i] /\
         scopeDom[nodeScope[child2[i]]] = child1[i]))

FVarClosed ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i] /\ nodeKind[i] = "fvar") => nodeScope[i] = 0

HasFVarSound ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i]) =>
      /\ (nodeKind[i] = "fvar" => nodeHasFVar[i])
      /\ (nodeKind[i] = "leaf" => ~nodeHasFVar[i])
      /\ (nodeKind[i] = "app" => (nodeHasFVar[i] <=> (nodeHasFVar[child1[i]] \/ nodeHasFVar[child2[i]])))
      /\ (nodeKind[i] = "binder" => (nodeHasFVar[i] <=> (nodeHasFVar[child1[i]] \/ nodeHasFVar[child2[i]])))

HasUParamSound ==
  \A i \in NodeIds :
    (i < nextId /\ validNode[i]) =>
      /\ (nodeKind[i] = "fvar" => ~nodeHasUParam[i])
      /\ (nodeKind[i] = "app" => (nodeHasUParam[i] <=> (nodeHasUParam[child1[i]] \/ nodeHasUParam[child2[i]])))
      /\ (nodeKind[i] = "binder" => (nodeHasUParam[i] <=> (nodeHasUParam[child1[i]] \/ nodeHasUParam[child2[i]])))

ClosedConsts ==
  \A c \in ConstIds :
    (c < nConsts) =>
      (constTy[c] < nextId /\ validNode[constTy[c]] /\ nodeScope[constTy[c]] = 0 /\ ~nodeHasFVar[constTy[c]])

Init ==
  /\ nextId = 0
  /\ curScope = 0
  /\ nextScope = 0
  /\ ctxLen = 0
  /\ ctxScopes = [k \in CtxIds |-> 0]
  /\ scopePar = [s \in ScopeIds |-> 0]
  /\ scopeDom = [s \in ScopeIds |-> MaxNodes]
  /\ validNode = [i \in NodeIds |-> FALSE]
  /\ nodeKind = [i \in NodeIds |-> "none"]
  /\ nodeScope = [i \in NodeIds |-> 0]
  /\ nodeHasFVar = [i \in NodeIds |-> FALSE]
  /\ nodeHasUParam = [i \in NodeIds |-> FALSE]
  /\ child1 = [i \in NodeIds |-> 0]
  /\ child2 = [i \in NodeIds |-> 0]
  /\ fvarCount = 0
  /\ fvarTy = [f \in FVarIds |-> 0]
  /\ fvarVal = [f \in FVarIds |-> 0]
  /\ nConsts = 0
  /\ constTy = [c \in ConstIds |-> 0]
  /\ done = FALSE

AllocLeaf ==
  /\ ~done
  /\ nextId < MaxNodes
  /\ \E up \in BOOLEAN :
       /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
       /\ nodeKind' = [nodeKind EXCEPT ![nextId] = "leaf"]
       /\ nodeScope' = [nodeScope EXCEPT ![nextId] = curScope]
       /\ nodeHasFVar' = [nodeHasFVar EXCEPT ![nextId] = FALSE]
       /\ nodeHasUParam' = [nodeHasUParam EXCEPT ![nextId] = up]
       /\ child1' = [child1 EXCEPT ![nextId] = 0]
       /\ child2' = [child2 EXCEPT ![nextId] = 0]
       /\ nextId' = nextId + 1
  /\ UNCHANGED <<curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, fvarCount, fvarTy, fvarVal, nConsts, constTy, done>>

AllocFVar ==
  /\ ~done
  /\ nextId > 0
  /\ nextId < MaxNodes
  /\ fvarCount < MaxFVars
  /\ \E ty \in NodeIds :
       /\ ty < nextId /\ validNode[ty]
       /\ fvarTy' = [fvarTy EXCEPT ![fvarCount] = ty]
       /\ fvarVal' = [fvarVal EXCEPT ![fvarCount] = 0]
       /\ fvarCount' = fvarCount + 1
       /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
       /\ nodeKind' = [nodeKind EXCEPT ![nextId] = "fvar"]
       /\ nodeScope' = [nodeScope EXCEPT ![nextId] = 0]
       /\ nodeHasFVar' = [nodeHasFVar EXCEPT ![nextId] = TRUE]
       /\ nodeHasUParam' = [nodeHasUParam EXCEPT ![nextId] = FALSE]
       /\ child1' = [child1 EXCEPT ![nextId] = fvarCount]
       /\ child2' = [child2 EXCEPT ![nextId] = 0]
       /\ nextId' = nextId + 1
  /\ UNCHANGED <<curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, nConsts, constTy, done>>

AllocApp ==
  /\ ~done
  /\ nextId > 0
  /\ nextId < MaxNodes
  /\ \E f \in NodeIds : \E a \in NodeIds :
       /\ f < nextId /\ a < nextId
       /\ validNode[f] /\ validNode[a]
       /\ (nodeScope[f] = 0 \/ nodeScope[f] = curScope)
       /\ (nodeScope[a] = 0 \/ nodeScope[a] = curScope)
       /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
       /\ nodeKind' = [nodeKind EXCEPT ![nextId] = "app"]
       /\ nodeScope' = [nodeScope EXCEPT ![nextId] = curScope]
       /\ nodeHasFVar' = [nodeHasFVar EXCEPT ![nextId] = nodeHasFVar[f] \/ nodeHasFVar[a]]
       /\ nodeHasUParam' = [nodeHasUParam EXCEPT ![nextId] = nodeHasUParam[f] \/ nodeHasUParam[a]]
       /\ child1' = [child1 EXCEPT ![nextId] = f]
       /\ child2' = [child2 EXCEPT ![nextId] = a]
       /\ nextId' = nextId + 1
       /\ UNCHANGED <<curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, fvarCount, fvarTy, fvarVal, nConsts, constTy, done>>

AllocBinder ==
  /\ ~done
  /\ nextId > 0
  /\ nextId < MaxNodes
  /\ \E d \in NodeIds : \E b \in NodeIds :
       /\ d < nextId /\ b < nextId
       /\ validNode[d] /\ validNode[b]
       /\ (nodeScope[d] = 0 \/ nodeScope[d] = curScope)
       /\ (nodeScope[b] = 0 \/ (scopePar[nodeScope[b]] = curScope /\ scopeDom[nodeScope[b]] = d))
       /\ validNode' = [validNode EXCEPT ![nextId] = TRUE]
       /\ nodeKind' = [nodeKind EXCEPT ![nextId] = "binder"]
       /\ nodeScope' = [nodeScope EXCEPT ![nextId] = curScope]
       /\ nodeHasFVar' = [nodeHasFVar EXCEPT ![nextId] = nodeHasFVar[d] \/ nodeHasFVar[b]]
       /\ nodeHasUParam' = [nodeHasUParam EXCEPT ![nextId] = nodeHasUParam[d] \/ nodeHasUParam[b]]
       /\ child1' = [child1 EXCEPT ![nextId] = d]
       /\ child2' = [child2 EXCEPT ![nextId] = b]
       /\ nextId' = nextId + 1
       /\ UNCHANGED <<curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, fvarCount, fvarTy, fvarVal, nConsts, constTy, done>>

PushCtx ==
  /\ ~done
  /\ nextId > 0
  /\ ctxLen < MaxScopes
  /\ nextScope < MaxScopes
  /\ \E d \in NodeIds :
       /\ d < nextId /\ validNode[d]
       /\ (nodeScope[d] = 0 \/ nodeScope[d] = curScope)
       /\ LET newSc == nextScope + 1 IN
            /\ scopePar' = [scopePar EXCEPT ![newSc] = curScope]
            /\ scopeDom' = [scopeDom EXCEPT ![newSc] = d]
            /\ ctxScopes' = [ctxScopes EXCEPT ![ctxLen] = curScope]
            /\ ctxLen' = ctxLen + 1
            /\ curScope' = newSc
            /\ nextScope' = newSc
       /\ UNCHANGED <<nextId, validNode, nodeKind, nodeScope, nodeHasFVar, nodeHasUParam, child1, child2, fvarCount, fvarTy, fvarVal, nConsts, constTy, done>>

PopCtx ==
  /\ ~done
  /\ ctxLen > 0
  /\ curScope' = ctxScopes[ctxLen - 1]
  /\ ctxLen' = ctxLen - 1
  /\ UNCHANGED <<nextId, nextScope, ctxScopes, scopePar, scopeDom, validNode, nodeKind, nodeScope, nodeHasFVar, nodeHasUParam, child1, child2, fvarCount, fvarTy, fvarVal, nConsts, constTy, done>>

CommitConst ==
  /\ ~done
  /\ curScope = 0
  /\ nConsts < MaxConsts
  /\ \E ty \in NodeIds :
       /\ ty < nextId /\ validNode[ty] /\ nodeScope[ty] = 0 /\ ~nodeHasFVar[ty]
       /\ constTy' = [constTy EXCEPT ![nConsts] = ty]
       /\ nConsts' = nConsts + 1
       /\ UNCHANGED <<nextId, curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, validNode, nodeKind, nodeScope, nodeHasFVar, nodeHasUParam, child1, child2, fvarCount, fvarTy, fvarVal, done>>

Halt ==
  /\ ~done
  /\ done' = TRUE
  /\ UNCHANGED <<nextId, curScope, nextScope, ctxLen, ctxScopes, scopePar, scopeDom, validNode, nodeKind, nodeScope, nodeHasFVar, nodeHasUParam, child1, child2, fvarCount, fvarTy, fvarVal, nConsts, constTy>>

Done ==
  /\ done
  /\ UNCHANGED vars

Next ==
  AllocLeaf \/ AllocFVar \/ AllocApp \/ AllocBinder \/ PushCtx \/ PopCtx \/ CommitConst \/ Halt \/ Done

Spec == Init /\ [][Next]_vars

====
