----------------------- MODULE ClosureCheckerSafety -----------------------
EXTENDS Naturals

\* Wave 11-B + Wave 12 Closure Type Checker State Machine & Safety Invariants.
\* Models:
\*   1. Disjoint heap layout [OFF_CLO_BASE .. OFF_CLO_END) between OFF_E_UMASK and OFF_EXP_E_MAP.
\*   2. Immutable persistent frame chain (OFF_CFRAME_AOS + OFF_CSLOT).
\*   3. Injective lazy FVar materialization for distinct local levels (OFF_LCTX_AOS).
\*   4. Epoch- and frame-tagged DAG/DEQ memo caches (OFF_CDAG_MEMO, OFF_CDEQ_MEMO).
\*   5. Fail-closed overflow fallback to legacy kernel.
\*
\* Mutants (all must fail IronTLA):
\*   - FVarAliasMutant: reuses an existing FVar id for a distinct local level.
\*   - CacheLeakMutant: hits OFF_CDAG_MEMO without checking epoch or frameId.
\*   - FrameOverwriteMutant: mutates an already-allocated frame slot in place.

CONSTANTS
    FVarAliasMutant,
    CacheLeakMutant,
    FrameOverwriteMutant,
    CloCap,
    CframeCap,
    CslotCap,
    LctxCap,
    MaxEpoch,
    EidDomain

VARIABLES
    cloEpoch,
    cloNext,
    cframeNext,
    cslotNext,
    lctxNext,
    fvarNext,
    cloOverflow,
    \* Frame snapshot: for each frame f in 1..CframeCap, records the slot index it owns (0 = unalloc)
    frameSlotIdx,
    \* Initial immutable value written to each slot s in 1..CslotCap (0 = unalloc)
    slotInitVal,
    \* Current value in each slot s in 1..CslotCap (0 = unalloc)
    slotCurVal,
    \* Lazy FVar id assigned to each local level l in 1..LctxCap (0 = unmaterialized)
    lvarFvar,
    \* Single-bucket CDAG memo entry tracking (eid, frame, epoch, valid)
    memoValid,
    memoEid,
    memoFrame,
    memoEpoch,
    \* Result flags recording whether an illegal cache hit or acceptance occurred
    staleCacheHit,
    acceptedByClosure

vars == <<cloEpoch, cloNext, cframeNext, cslotNext, lctxNext, fvarNext,
          cloOverflow, frameSlotIdx, slotInitVal, slotCurVal, lvarFvar,
          memoValid, memoEid, memoFrame, memoEpoch,
          staleCacheHit, acceptedByClosure>>

\* Scaled symbolic layout bounds matching KernelLower.lean (13 arrays strictly inside [300M .. 360M))
OffEUmaskEnd == 278
OffCloBase == 300
OffCloEnd == 344
OffExpEMap == 360

Init ==
    /\ cloEpoch = 1
    /\ cloNext = 1
    /\ cframeNext = 1
    /\ cslotNext = 0
    /\ lctxNext = 1
    /\ fvarNext = 1
    /\ cloOverflow = FALSE
    /\ frameSlotIdx = [f \in 1..CframeCap |-> 0]
    /\ slotInitVal = [s \in 1..CslotCap |-> 0]
    /\ slotCurVal = [s \in 1..CslotCap |-> 0]
    /\ lvarFvar = [l \in 1..LctxCap |-> 0]
    /\ memoValid = FALSE
    /\ memoEid = 0
    /\ memoFrame = 0
    /\ memoEpoch = 0
    /\ staleCacheHit = FALSE
    /\ acceptedByClosure = FALSE

\* Reset closure arena for next declaration (bumps cloEpoch, clears bump pointers & overflow)
ResetDecl ==
    /\ cloEpoch < MaxEpoch
    /\ cloEpoch' = cloEpoch + 1
    /\ cloNext' = 1
    /\ cframeNext' = 1
    /\ cslotNext' = 0
    /\ lctxNext' = 1
    /\ fvarNext' = 1
    /\ cloOverflow' = FALSE
    /\ frameSlotIdx' = [f \in 1..CframeCap |-> 0]
    /\ slotInitVal' = [s \in 1..CslotCap |-> 0]
    /\ slotCurVal' = [s \in 1..CslotCap |-> 0]
    /\ lvarFvar' = [l \in 1..LctxCap |-> 0]
    /\ acceptedByClosure' = FALSE
    /\ UNCHANGED <<memoValid, memoEid, memoFrame, memoEpoch, staleCacheHit>>

\* Allocate a closure node or trip overflow
AllocClo ==
    /\ ~cloOverflow
    /\ IF cloNext < CloCap
       THEN /\ cloNext' = cloNext + 1
            /\ cloOverflow' = FALSE
       ELSE /\ cloNext' = cloNext
            /\ cloOverflow' = TRUE
    /\ acceptedByClosure' = FALSE
    /\ UNCHANGED <<cloEpoch, cframeNext, cslotNext, lctxNext, fvarNext,
                   frameSlotIdx, slotInitVal, slotCurVal, lvarFvar,
                   memoValid, memoEid, memoFrame, memoEpoch, staleCacheHit>>

\* Allocate a 1-slot immutable frame referencing value v in 1..2
AllocFrame(v) ==
    /\ ~cloOverflow
    /\ IF cframeNext <= CframeCap /\ cslotNext < CslotCap
       THEN /\ LET s == cslotNext + 1 IN
               /\ frameSlotIdx' = [frameSlotIdx EXCEPT ![cframeNext] = s]
               /\ slotInitVal' = [slotInitVal EXCEPT ![s] = v]
               /\ slotCurVal' = [slotCurVal EXCEPT ![s] = v]
               /\ cframeNext' = cframeNext + 1
               /\ cslotNext' = s
               /\ cloOverflow' = FALSE
       ELSE /\ cloOverflow' = TRUE
            /\ UNCHANGED <<cframeNext, cslotNext, frameSlotIdx, slotInitVal, slotCurVal>>
    /\ acceptedByClosure' = FALSE
    /\ UNCHANGED <<cloEpoch, cloNext, lctxNext, fvarNext, lvarFvar,
                   memoValid, memoEid, memoFrame, memoEpoch, staleCacheHit>>

\* Mutant-only action: overwrite an existing allocated frame slot with a different value
MutateFrameSlot(f, v) ==
    /\ FrameOverwriteMutant
    /\ ~cloOverflow
    /\ f < cframeNext
    /\ frameSlotIdx[f] > 0
    /\ slotCurVal[frameSlotIdx[f]] # v
    /\ slotCurVal' = [slotCurVal EXCEPT ![frameSlotIdx[f]] = v]
    /\ UNCHANGED <<cloEpoch, cloNext, cframeNext, cslotNext, lctxNext, fvarNext,
                   cloOverflow, frameSlotIdx, slotInitVal, lvarFvar,
                   memoValid, memoEid, memoFrame, memoEpoch,
                   staleCacheHit, acceptedByClosure>>

\* Mint a fresh local context level
MintLctx ==
    /\ ~cloOverflow
    /\ IF lctxNext <= LctxCap
       THEN /\ lctxNext' = lctxNext + 1
            /\ cloOverflow' = FALSE
       ELSE /\ lctxNext' = lctxNext
            /\ cloOverflow' = TRUE
    /\ acceptedByClosure' = FALSE
    /\ UNCHANGED <<cloEpoch, cloNext, cframeNext, cslotNext, fvarNext,
                   frameSlotIdx, slotInitVal, slotCurVal, lvarFvar,
                   memoValid, memoEid, memoFrame, memoEpoch, staleCacheHit>>

\* Lazy materialization of a local level l into a fresh FVar id
MaterializeLVar(l) ==
    /\ ~cloOverflow
    /\ l < lctxNext
    /\ lvarFvar[l] = 0
    /\ IF FVarAliasMutant /\ fvarNext > 1
       THEN /\ lvarFvar' = [lvarFvar EXCEPT ![l] = 1]
            /\ fvarNext' = fvarNext
       ELSE /\ lvarFvar' = [lvarFvar EXCEPT ![l] = fvarNext]
            /\ fvarNext' = fvarNext + 1
    /\ UNCHANGED <<cloEpoch, cloNext, cframeNext, cslotNext, lctxNext,
                   cloOverflow, frameSlotIdx, slotInitVal, slotCurVal,
                   memoValid, memoEid, memoFrame, memoEpoch,
                   staleCacheHit, acceptedByClosure>>

\* Store a verified DAG memo entry in the current epoch
StoreMemo(e, f) ==
    /\ ~cloOverflow
    /\ f < cframeNext
    /\ memoValid' = TRUE
    /\ memoEid' = e
    /\ memoFrame' = f
    /\ memoEpoch' = cloEpoch
    /\ UNCHANGED <<cloEpoch, cloNext, cframeNext, cslotNext, lctxNext, fvarNext,
                   cloOverflow, frameSlotIdx, slotInitVal, slotCurVal, lvarFvar,
                   staleCacheHit, acceptedByClosure>>

\* Query DAG memo for (e, f) in current cloEpoch
LookupMemo(e, f) ==
    /\ ~cloOverflow
    /\ f < cframeNext
    /\ memoValid
    /\ LET exactHit == (memoEid = e /\ memoFrame = f /\ memoEpoch = cloEpoch)
           mutantHit == (CacheLeakMutant /\ memoEid = e /\ (~exactHit))
       IN /\ (exactHit \/ mutantHit)
          /\ staleCacheHit' = (staleCacheHit \/ mutantHit)
    /\ UNCHANGED <<cloEpoch, cloNext, cframeNext, cslotNext, lctxNext, fvarNext,
                   cloOverflow, frameSlotIdx, slotInitVal, slotCurVal, lvarFvar,
                   memoValid, memoEid, memoFrame, memoEpoch, acceptedByClosure>>

\* Accept declaration on closure path (only permitted when ~cloOverflow)
AcceptDecl ==
    /\ ~cloOverflow
    /\ acceptedByClosure' = TRUE
    /\ UNCHANGED <<cloEpoch, cloNext, cframeNext, cslotNext, lctxNext, fvarNext,
                   cloOverflow, frameSlotIdx, slotInitVal, slotCurVal, lvarFvar,
                   memoValid, memoEid, memoFrame, memoEpoch, staleCacheHit>>

Next ==
    \/ ResetDecl
    \/ AllocClo
    \/ \E v \in 1..2 : AllocFrame(v)
    \/ \E f \in 1..CframeCap, v \in 1..2 : MutateFrameSlot(f, v)
    \/ MintLctx
    \/ \E l \in 1..LctxCap : MaterializeLVar(l)
    \/ \E e \in EidDomain, f \in 0..(CframeCap - 1) : StoreMemo(e, f)
    \/ \E e \in EidDomain, f \in 0..(CframeCap - 1) : LookupMemo(e, f)
    \/ AcceptDecl
    \/ UNCHANGED vars

\* Invariant 1: Layout disjointness and pointer bounds
BoundsAndDisjoint ==
    /\ OffEUmaskEnd <= OffCloBase
    /\ OffCloBase < OffCloEnd
    /\ OffCloEnd <= OffExpEMap
    /\ 1 <= cloEpoch /\ cloEpoch <= MaxEpoch
    /\ 1 <= cloNext /\ cloNext <= CloCap
    /\ 1 <= cframeNext /\ cframeNext <= CframeCap + 1
    /\ cslotNext <= CslotCap
    /\ 1 <= lctxNext /\ lctxNext <= LctxCap + 1

\* Invariant 2: Persistent frame immutability
FrameImmutability ==
    \A s \in 1..CslotCap :
        (slotInitVal[s] > 0) => (slotCurVal[s] = slotInitVal[s])

\* Invariant 3: Injective lazy FVar materialization
LVarFVarInjective ==
    \A l1 \in 1..LctxCap, l2 \in 1..LctxCap :
        (l1 # l2 /\ lvarFvar[l1] > 0 /\ lvarFvar[l2] > 0) =>
            (lvarFvar[l1] # lvarFvar[l2])

\* Invariant 4: No cross-epoch or cross-frame memo hit
NoCrossEpochOrCrossFrameHit ==
    ~staleCacheHit

\* Invariant 5: Fail-closed overflow
FailClosedOverflow ==
    cloOverflow => ~acceptedByClosure

=============================================================================
