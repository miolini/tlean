-------------------- MODULE ExportCheckerSafety_Mutant --------------------
EXTENDS Naturals

CONSTANTS MaxU, MaxLvl, MaxE, MaxC

VARIABLES
  uDef, uVal,
  eDef, eKind, eTyKind, eTyVal,
  cDef, cTy, cOrigKind,
  hasErr

vars == <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, cDef, cTy, cOrigKind, hasErr>>

UIds == 0 .. MaxU
EIds == 1 .. MaxE
CIds == 1 .. MaxC
Lvls == 0 .. MaxLvl

Init ==
  /\ uDef = [u \in UIds |-> u = 0]
  /\ uVal = [u \in UIds |-> 0]
  /\ eDef = [e \in EIds |-> FALSE]
  /\ eKind = [e \in EIds |-> "none"]
  /\ eTyKind = [e \in EIds |-> "none"]
  /\ eTyVal = [e \in EIds |-> 0]
  /\ cDef = [c \in CIds |-> FALSE]
  /\ cTy = [c \in CIds |-> 0]
  /\ cOrigKind = [c \in CIds |-> "none"]
  /\ hasErr = FALSE

DefineUnivSucc(id, u) ==
  /\ ~hasErr
  /\ id \in UIds /\ id > 0 /\ ~uDef[id]
  /\ u \in UIds /\ uDef[u] /\ uVal[u] < MaxLvl
  /\ uDef' = [uDef EXCEPT ![id] = TRUE]
  /\ uVal' = [uVal EXCEPT ![id] = uVal[u] + 1]
  /\ UNCHANGED <<eDef, eKind, eTyKind, eTyVal, cDef, cTy, cOrigKind, hasErr>>

DefineExprSort(id, u) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ u \in UIds /\ uDef[u] /\ uVal[u] < MaxLvl
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "sort"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "sort"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = uVal[u] + 1]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, hasErr>>

\* MUTANT: omits `~eDef[id]` guard, allowing overwriting a committed Sort slot with open bvar0.
DefineExprBVar(id) ==
  /\ ~hasErr
  /\ id \in EIds
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "bvar0"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "open"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = 0]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, hasErr>>

CommitAx(cid, ty) ==
  /\ ~hasErr
  /\ cid \in CIds /\ ~cDef[cid]
  /\ ty \in EIds /\ eDef[ty] /\ eTyKind[ty] = "sort"
  /\ cDef' = [cDef EXCEPT ![cid] = TRUE]
  /\ cTy' = [cTy EXCEPT ![cid] = ty]
  /\ cOrigKind' = [cOrigKind EXCEPT ![cid] = eKind[ty]]
  /\ UNCHANGED <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, hasErr>>

Stutter ==
  UNCHANGED vars

Next ==
  \/ \E id \in UIds, u \in UIds : DefineUnivSucc(id, u)
  \/ \E id \in EIds, u \in UIds : DefineExprSort(id, u)
  \/ \E id \in EIds : DefineExprBVar(id)
  \/ \E cid \in CIds, ty \in EIds : CommitAx(cid, ty)
  \/ Stutter

TypeOK ==
  /\ uDef \in [UIds -> BOOLEAN]
  /\ uVal \in [UIds -> Lvls]
  /\ eDef \in [EIds -> BOOLEAN]
  /\ eKind \in [EIds -> {"none", "sort", "bvar0", "lam", "const"}]
  /\ eTyKind \in [EIds -> {"none", "sort", "open", "lampi", "ref"}]
  /\ cDef \in [CIds -> BOOLEAN]
  /\ cOrigKind \in [CIds -> {"none", "sort", "bvar0", "lam", "const"}]
  /\ hasErr \in BOOLEAN

ConstTypesValidAndClosed ==
  \A cid \in CIds :
    cDef[cid] => (cTy[cid] \in EIds /\ eDef[cTy[cid]] /\ eTyKind[cTy[cid]] = "sort")

ConstTypeSlotImmutable ==
  \A cid \in CIds :
    cDef[cid] => eKind[cTy[cid]] = cOrigKind[cid]

Spec == Init /\ [][Next]_vars

=============================================================================
