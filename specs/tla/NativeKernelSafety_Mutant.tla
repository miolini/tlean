---- MODULE NativeKernelSafety_Mutant ----
EXTENDS Naturals

CONSTANTS MaxU, MaxE, MaxC, MaxCtx, MaxPool

VARIABLES
  uNext,
  eNext,
  pNext,
  cDef,
  ctxLen,
  errFlag

Init ==
  /\ uNext = 1
  /\ eNext = 1
  /\ pNext = 1
  /\ cDef = [c \in 1..MaxC |-> 0]
  /\ ctxLen = 0
  /\ errFlag = 0

\* Intentional mutation: drops ctxLen < MaxCtx bound check in PushCtx
PushCtx ==
  /\ errFlag = 0
  /\ ctxLen' = ctxLen + 1
  /\ UNCHANGED <<uNext, eNext, pNext, cDef, errFlag>>

PopCtx ==
  /\ ctxLen > 0
  /\ ctxLen' = ctxLen - 1
  /\ UNCHANGED <<uNext, eNext, pNext, cDef, errFlag>>

Next ==
  \/ PushCtx
  \/ PopCtx

Spec == Init /\ [][Next]_<<uNext, eNext, pNext, cDef, ctxLen, errFlag>>

TypeOK ==
  /\ ctxLen \in 0..MaxCtx

ArenaCapacityBounded ==
  /\ ctxLen <= MaxCtx

====
