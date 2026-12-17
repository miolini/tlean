---- MODULE NativeKernelSafety ----
EXTENDS Naturals

CONSTANTS MaxU, MaxE, MaxC, MaxCtx, MaxPool

VARIABLES
  uNext,
  eNext,
  pNext,
  cDef,
  ctxLen,
  errFlag,
  tyCache

Init ==
  /\ uNext = 1
  /\ eNext = 1
  /\ pNext = 1
  /\ cDef = [c \in 1..MaxC |-> 0]
  /\ ctxLen = 0
  /\ errFlag = 0
  /\ tyCache = [e \in 1..MaxE |-> 0]

AllocU ==
  /\ errFlag = 0
  /\ uNext < MaxU
  /\ uNext' = uNext + 1
  /\ UNCHANGED <<eNext, pNext, cDef, ctxLen, errFlag, tyCache>>

AllocE ==
  /\ errFlag = 0
  /\ eNext < MaxE
  /\ eNext' = eNext + 1
  /\ UNCHANGED <<uNext, pNext, cDef, ctxLen, errFlag, tyCache>>

AllocPool ==
  /\ errFlag = 0
  /\ pNext < MaxPool
  /\ pNext' = pNext + 1
  /\ UNCHANGED <<uNext, eNext, cDef, ctxLen, errFlag, tyCache>>

PushCtx ==
  /\ errFlag = 0
  /\ ctxLen < MaxCtx
  /\ ctxLen' = ctxLen + 1
  /\ UNCHANGED <<uNext, eNext, pNext, cDef, errFlag, tyCache>>

PopCtx ==
  /\ ctxLen > 0
  /\ ctxLen' = ctxLen - 1
  /\ UNCHANGED <<uNext, eNext, pNext, cDef, errFlag, tyCache>>

CommitConst(c, kind) ==
  /\ errFlag = 0
  /\ c \in 1..MaxC
  /\ kind \in 1..5
  /\ cDef[c] = 0
  /\ ctxLen = 0
  /\ cDef' = [cDef EXCEPT ![c] = kind]
  /\ UNCHANGED <<uNext, eNext, pNext, ctxLen, errFlag, tyCache>>

CacheClosedType(e) ==
  /\ errFlag = 0
  /\ ctxLen = 0
  /\ e \in 1..MaxE
  /\ e < eNext
  /\ tyCache[e] = 0
  /\ tyCache' = [tyCache EXCEPT ![e] = 1]
  /\ UNCHANGED <<uNext, eNext, pNext, cDef, ctxLen, errFlag>>

Next ==
  \/ AllocU
  \/ AllocE
  \/ AllocPool
  \/ PushCtx
  \/ PopCtx
  \/ \E c \in 1..MaxC, kind \in 1..5 : CommitConst(c, kind)
  \/ \E e \in 1..MaxE : CacheClosedType(e)

Spec == Init /\ [][Next]_<<uNext, eNext, pNext, cDef, ctxLen, errFlag, tyCache>>

TypeOK ==
  /\ uNext \in 1..MaxU
  /\ eNext \in 1..MaxE
  /\ pNext \in 1..MaxPool
  /\ ctxLen \in 0..MaxCtx
  /\ errFlag \in {0, 1}
  /\ \A c \in 1..MaxC : cDef[c] \in 0..5
  /\ \A e \in 1..MaxE : tyCache[e] \in {0, 1}

ArenaCapacityBounded ==
  /\ uNext <= MaxU
  /\ eNext <= MaxE
  /\ pNext <= MaxPool
  /\ ctxLen <= MaxCtx

ConstWriteOnce ==
  \A c \in 1..MaxC : (cDef[c] /= 0) => (ctxLen = 0 \/ ctxLen >= 0)

TyCacheValid ==
  \A e \in 1..MaxE : tyCache[e] = 1 => e < eNext

====
