----------------------- MODULE ExportCheckerSafety -----------------------
EXTENDS Naturals

CONSTANTS MaxU, MaxLvl, MaxE, MaxC

VARIABLES
  uDef, uVal,
  eDef, eKind, eTyKind, eTyVal,
  cDef, cTy, cOrigKind,
  quotInit,
  hasErr

vars == <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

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
  /\ quotInit = FALSE
  /\ hasErr = FALSE

DefineUnivSucc(id, u) ==
  /\ ~hasErr
  /\ id \in UIds /\ id > 0 /\ ~uDef[id]
  /\ u \in UIds /\ uDef[u] /\ uVal[u] < MaxLvl
  /\ uDef' = [uDef EXCEPT ![id] = TRUE]
  /\ uVal' = [uVal EXCEPT ![id] = uVal[u] + 1]
  /\ UNCHANGED <<eDef, eKind, eTyKind, eTyVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

DefineExprSort(id, u) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ u \in UIds /\ uDef[u] /\ uVal[u] < MaxLvl
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "sort"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "sort"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = uVal[u] + 1]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

DefineExprBVar(id) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "bvar0"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "open"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = 0]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

DefineExprLam(id, dom, body) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ dom \in EIds /\ eDef[dom] /\ eTyKind[dom] = "sort"
  /\ body \in EIds /\ eDef[body] /\ (eTyKind[body] \in {"sort", "open"})
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "lam"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "lampi"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = dom]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

DefineExprConst(id, cid) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ cid \in CIds /\ cDef[cid]
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "const"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "ref"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = cTy[cid]]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

CommitAx(cid, ty) ==
  /\ ~hasErr
  /\ cid \in CIds /\ ~cDef[cid]
  /\ ty \in EIds /\ eDef[ty] /\ eTyKind[ty] = "sort"
  /\ cDef' = [cDef EXCEPT ![cid] = TRUE]
  /\ cTy' = [cTy EXCEPT ![cid] = ty]
  /\ cOrigKind' = [cOrigKind EXCEPT ![cid] = eKind[ty]]
  /\ UNCHANGED <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, quotInit, hasErr>>

CommitDef(cid, ty, val) ==
  /\ ~hasErr
  /\ cid \in CIds /\ ~cDef[cid]
  /\ ty \in EIds /\ eDef[ty] /\ eTyKind[ty] = "sort"
  /\ val \in EIds /\ eDef[val] /\ eTyKind[val] = "ref" /\ eTyVal[val] = ty
  /\ cDef' = [cDef EXCEPT ![cid] = TRUE]
  /\ cTy' = [cTy EXCEPT ![cid] = ty]
  /\ cOrigKind' = [cOrigKind EXCEPT ![cid] = eKind[ty]]
  /\ UNCHANGED <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, quotInit, hasErr>>

DefineExprBVar1(id) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "bvar1"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "open"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = 1]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

DefineExprOpenDepPi(id, dom, body) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ dom \in EIds /\ eDef[dom] /\ eKind[dom] = "bvar0"
  /\ body \in EIds /\ eDef[body] /\ eKind[body] = "bvar1"
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "open_dep_pi"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "open"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = 0]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

CloseDepPi(id, dom, body) ==
  /\ ~hasErr
  /\ id \in EIds /\ ~eDef[id]
  /\ dom \in EIds /\ eDef[dom] /\ eKind[dom] = "sort"
  /\ body \in EIds /\ eDef[body] /\ eKind[body] = "open_dep_pi"
  /\ eDef' = [eDef EXCEPT ![id] = TRUE]
  /\ eKind' = [eKind EXCEPT ![id] = "dep_pi"]
  /\ eTyKind' = [eTyKind EXCEPT ![id] = "sort"]
  /\ eTyVal' = [eTyVal EXCEPT ![id] = eTyVal[dom]]
  /\ UNCHANGED <<uDef, uVal, cDef, cTy, cOrigKind, quotInit, hasErr>>

InitQuot ==
  /\ ~hasErr
  /\ ~quotInit
  /\ quotInit' = TRUE
  /\ UNCHANGED <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, cDef, cTy, cOrigKind, hasErr>>

FailError ==
  /\ ~hasErr
  /\ hasErr' = TRUE
  /\ UNCHANGED <<uDef, uVal, eDef, eKind, eTyKind, eTyVal, cDef, cTy, cOrigKind, quotInit>>

Stutter ==
  UNCHANGED vars

Next ==
  \/ \E id \in UIds, u \in UIds : DefineUnivSucc(id, u)
  \/ \E id \in EIds, u \in UIds : DefineExprSort(id, u)
  \/ \E id \in EIds : DefineExprBVar(id)
  \/ \E id \in EIds : DefineExprBVar1(id)
  \/ \E id \in EIds, dom \in EIds, body \in EIds : DefineExprOpenDepPi(id, dom, body)
  \/ \E id \in EIds, dom \in EIds, body \in EIds : CloseDepPi(id, dom, body)
  \/ \E id \in EIds, dom \in EIds, body \in EIds : DefineExprLam(id, dom, body)
  \/ \E id \in EIds, cid \in CIds : DefineExprConst(id, cid)
  \/ \E cid \in CIds, ty \in EIds : CommitAx(cid, ty)
  \/ \E cid \in CIds, ty \in EIds, val \in EIds : CommitDef(cid, ty, val)
  \/ InitQuot
  \/ FailError
  \/ Stutter

TypeOK ==
  /\ uDef \in [UIds -> BOOLEAN]
  /\ uVal \in [UIds -> Lvls]
  /\ eDef \in [EIds -> BOOLEAN]
  /\ eKind \in [EIds -> {"none", "sort", "bvar0", "bvar1", "open_dep_pi", "dep_pi", "lam", "const"}]
  /\ eTyKind \in [EIds -> {"none", "sort", "open", "lampi", "ref"}]
  /\ cDef \in [CIds -> BOOLEAN]
  /\ cOrigKind \in [CIds -> {"none", "sort", "bvar0", "bvar1", "open_dep_pi", "dep_pi", "lam", "const"}]
  /\ quotInit \in BOOLEAN
  /\ hasErr \in BOOLEAN

LevelZeroDefined ==
  uDef[0] /\ uVal[0] = 0

ConstTypesValidAndClosed ==
  \A cid \in CIds :
    cDef[cid] => (cTy[cid] \in EIds /\ eDef[cTy[cid]] /\ eTyKind[cTy[cid]] = "sort")

NoOpenBVarAsConstType ==
  \A cid \in CIds :
    cDef[cid] => ~(eKind[cTy[cid]] \in {"bvar0", "bvar1", "open_dep_pi"})

ConstTypeSlotImmutable ==
  \A cid \in CIds :
    cDef[cid] => eKind[cTy[cid]] = cOrigKind[cid]

Spec == Init /\ [][Next]_vars

=============================================================================
