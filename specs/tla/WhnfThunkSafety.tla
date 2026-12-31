----------------------- MODULE WhnfThunkSafety -----------------------
EXTENDS Naturals

\* Wave 13-2: Tagged Lazy Spine Thunks inside wh_loop / seek (sp_env)
\*            + L2 Scratch WHNF Filter Safety Model.
\*
\* Models:
\*   1. Disjoint 32M-word sub-arena slice [300M .. 332M) leaving [332M .. 360M) untouched:
\*      OFF_WENV_VAL, OFF_WENV_MEMO, OFF_WENV_META, OFF_L2_SCRATCH_WH.
\*   2. sp_env snapshot push creating bump-allocated envHandle frames and tagged spine
\*      thunks (bit 63 = 1).
\*   3. Lazy thunk forcing with in-place call-by-need memo update (OFF_WENV_MEMO),
\*      guarded by K_WH_TRIPS so fuel-exhausted reductions never poison the memo.
\*   4. Recursive whnf exit materializing surviving neutral spine arguments so no
\*      tagged thunk (bit 63 = 1) can escape into canonical callers.
\*   5. K_SCRATCH_GEN bump invalidating the 128K L2 scratch WHNF cache, plus
\*      K_WH_TRIPS poisoning guard on L2 scratch cache stores.
\*
\* Mutants (all 3 must fail IronTLA):
\*   - MutantUnmaterializedEscape: whnf returns a tagged thunk without materializing.
\*   - MutantStaleScratchCache: L2 scratch WHNF lookup ignores scratchGen mismatch.
\*   - MutantPoisonedMemo: fuel-exhausted reduction (whTrips > startTrips) writes into
\*     in-place call-by-need memo or complete L2 scratch cache.

CONSTANTS
    MutantUnmaterializedEscape,
    MutantStaleScratchCache,
    MutantPoisonedMemo,
    EnvCap,
    SpineCap,
    MaxGen,
    ScratchExprs

VARIABLES
    \* Active K_SCRATCH_GEN epoch (1..MaxGen)
    scratchGen,
    \* Monotonic K_WH_TRIPS fuel-exhaustion counter
    whTrips,
    \* Bump-allocated WhnfEnvPool handle frontier (0..EnvCap)
    envNext,
    \* Per-envHandle slot state: "unalloc", "thunk", or "canonical"
    envSlotKind,
    \* Per-envHandle in-place call-by-need memo state: "empty", "clean", or "poisoned"
    envMemoState,
    \* Per-envHandle canonical value recorded in memo (0 = none, 1..2 = canonical id)
    envMemoVal,
    \* Active wh_loop spine depth (0..SpineCap)
    spineLen,
    \* Spine entry tag for each position 1..SpineCap: "empty", "canonical", "thunk"
    spineTag,
    \* Single-slot L2 scratch WHNF cache modeling OFF_L2_SCRATCH_WH
    l2Valid,
    l2Key,
    l2Gen,
    l2Clean,
    \* Fault observation flags (must all remain FALSE in the verified spec)
    unmaterializedEscaped,
    staleScratchHit,
    poisonedMemoObserved

vars == <<scratchGen, whTrips, envNext, envSlotKind, envMemoState, envMemoVal,
          spineLen, spineTag, l2Valid, l2Key, l2Gen, l2Clean,
          unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

\* Scaled layout bounds matching WhnfThunk.lean (in millions of words)
OffArenaBase == 300
OffWenvVal == 300
OffWenvMemo == 312
OffWenvMeta == 325
OffL2ScratchWh == 329
OffArenaEnd == 330
OffArenaLimit == 332
OffReservedEnd == 360

Init ==
    /\ scratchGen = 1
    /\ whTrips = 0
    /\ envNext = 0
    /\ envSlotKind = [h \in 1..EnvCap |-> "unalloc"]
    /\ envMemoState = [h \in 1..EnvCap |-> "empty"]
    /\ envMemoVal = [h \in 1..EnvCap |-> 0]
    /\ spineLen = 0
    /\ spineTag = [i \in 1..SpineCap |-> "empty"]
    /\ l2Valid = FALSE
    /\ l2Key = 0
    /\ l2Gen = 0
    /\ l2Clean = TRUE
    /\ unmaterializedEscaped = FALSE
    /\ staleScratchHit = FALSE
    /\ poisonedMemoObserved = FALSE

\* Action 1: sp_env snapshot push allocates a new envHandle and pushes a tagged thunk onto spine
SpEnvSnapshotPush ==
    /\ envNext < EnvCap
    /\ spineLen < SpineCap
    /\ LET h == envNext + 1
           sp == spineLen + 1
       IN /\ envNext' = h
          /\ envSlotKind' = [envSlotKind EXCEPT ![h] = "thunk"]
          /\ envMemoState' = [envMemoState EXCEPT ![h] = "empty"]
          /\ envMemoVal' = [envMemoVal EXCEPT ![h] = 0]
          /\ spineLen' = sp
          /\ spineTag' = [spineTag EXCEPT ![sp] = "thunk"]
    /\ UNCHANGED <<scratchGen, whTrips, l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

\* Action 2: Push an already-canonical argument (bit 63 == 0) onto the spine
PushCanonicalArg ==
    /\ spineLen < SpineCap
    /\ LET sp == spineLen + 1
       IN /\ spineLen' = sp
          /\ spineTag' = [spineTag EXCEPT ![sp] = "canonical"]
    /\ UNCHANGED <<scratchGen, whTrips, envNext, envSlotKind, envMemoState, envMemoVal,
                   l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

\* Action 3: Discard an unused spine argument (e.g., unused Lam binder / Proj field / Rec index)
\* without forcing or materializing it
DiscardUnusedSpineArg ==
    /\ spineLen > 0
    /\ spineTag' = [spineTag EXCEPT ![spineLen] = "empty"]
    /\ spineLen' = spineLen - 1
    /\ UNCHANGED <<scratchGen, whTrips, envNext, envSlotKind, envMemoState, envMemoVal,
                   l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

\* Action 4: Force a thunk slot cleanly (tripsDelta = 0) and write its canonical value
\* into the in-place call-by-need memo slot (subsequent reads reuse it without re-reducing)
ForceThunkClean(h) ==
    /\ h >= 1 /\ h <= envNext
    /\ envSlotKind[h] = "thunk"
    /\ IF envMemoState[h] = "empty"
       THEN /\ envMemoState' = [envMemoState EXCEPT ![h] = "clean"]
            /\ envMemoVal' = [envMemoVal EXCEPT ![h] = h]
       ELSE /\ UNCHANGED <<envMemoState, envMemoVal>>
    /\ UNCHANGED <<scratchGen, whTrips, envNext, envSlotKind,
                   spineLen, spineTag, l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

\* Action 5: Attempt to force a thunk slot when fuel trips (whTrips increments).
\* Verified kernel leaves envMemoState unchanged; MutantPoisonedMemo corrupts the memo slot.
ForceThunkTripped(h) ==
    /\ h >= 1 /\ h <= envNext
    /\ envSlotKind[h] = "thunk"
    /\ whTrips < 2
    /\ whTrips' = whTrips + 1
    /\ IF MutantPoisonedMemo /\ envMemoState[h] = "empty"
       THEN /\ envMemoState' = [envMemoState EXCEPT ![h] = "poisoned"]
            /\ envMemoVal' = [envMemoVal EXCEPT ![h] = h]
            /\ poisonedMemoObserved' = TRUE
       ELSE /\ UNCHANGED <<envMemoState, envMemoVal, poisonedMemoObserved>>
    /\ UNCHANGED <<scratchGen, envNext, envSlotKind,
                   spineLen, spineTag, l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped, staleScratchHit>>

\* Action 6: Recursive whnf exit materializes all surviving neutral spine arguments
\* so only canonical ExprIds (bit 63 == 0) escape to canonical callers.
\* MutantUnmaterializedEscape skips materializing a surviving tagged thunk.
WhnfExitMaterialize ==
    /\ spineLen > 0
    /\ IF MutantUnmaterializedEscape /\ (\E i \in 1..spineLen : spineTag[i] = "thunk")
       THEN /\ unmaterializedEscaped' = TRUE
            /\ spineLen' = 0
            /\ spineTag' = [i \in 1..SpineCap |-> "empty"]
       ELSE /\ unmaterializedEscaped' = unmaterializedEscaped
            /\ spineLen' = 0
            /\ spineTag' = [i \in 1..SpineCap |-> "empty"]
    /\ UNCHANGED <<scratchGen, whTrips, envNext, envSlotKind, envMemoState, envMemoVal,
                   l2Valid, l2Key, l2Gen, l2Clean,
                   staleScratchHit, poisonedMemoObserved>>

\* Action 7: Store a clean complete scratch WHNF result into the 128K L2 cache
\* tagged with current K_SCRATCH_GEN (only when tripsDelta = 0).
StoreL2ScratchClean(e) ==
    /\ l2Valid' = TRUE
    /\ l2Key' = e
    /\ l2Gen' = scratchGen
    /\ l2Clean' = TRUE
    /\ UNCHANGED <<scratchGen, whTrips, envNext, envSlotKind, envMemoState, envMemoVal,
                   spineLen, spineTag,
                   unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

\* Action 8: Fuel-exhausted scratch WHNF attempt (tripsDelta > 0).
\* Verified kernel refuses to store; MutantPoisonedMemo caches the tripped result as complete.
StoreL2ScratchTripped(e) ==
    /\ whTrips < 2
    /\ whTrips' = whTrips + 1
    /\ IF MutantPoisonedMemo
       THEN /\ l2Valid' = TRUE
            /\ l2Key' = e
            /\ l2Gen' = scratchGen
            /\ l2Clean' = FALSE
            /\ poisonedMemoObserved' = TRUE
       ELSE /\ UNCHANGED <<l2Valid, l2Key, l2Gen, l2Clean, poisonedMemoObserved>>
    /\ UNCHANGED <<scratchGen, envNext, envSlotKind, envMemoState, envMemoVal,
                   spineLen, spineTag, unmaterializedEscaped, staleScratchHit>>

\* Action 9: Query the 128K L2 scratch WHNF cache for transient scratch expr e.
\* Verified kernel requires l2Gen = scratchGen /\ l2Clean; MutantStaleScratchCache ignores l2Gen.
LookupL2Scratch(e) ==
    /\ l2Valid
    /\ l2Key = e
    /\ LET exactHit == (l2Gen = scratchGen /\ l2Clean)
           staleHit == (MutantStaleScratchCache /\ l2Gen # scratchGen)
           poisonHit == (l2Gen = scratchGen /\ ~l2Clean)
       IN /\ (exactHit \/ staleHit \/ poisonHit)
          /\ staleScratchHit' = (staleScratchHit \/ staleHit)
          /\ poisonedMemoObserved' = (poisonedMemoObserved \/ poisonHit)
    /\ UNCHANGED <<scratchGen, whTrips, envNext, envSlotKind, envMemoState, envMemoVal,
                   spineLen, spineTag, l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped>>

\* Action 10: Bump K_SCRATCH_GEN on scratch arena rewind / declaration reset,
\* resetting bump-allocated env handles and invalidating prior L2 scratch cache entries.
BumpScratchGen ==
    /\ scratchGen < MaxGen
    /\ scratchGen' = scratchGen + 1
    /\ envNext' = 0
    /\ envSlotKind' = [h \in 1..EnvCap |-> "unalloc"]
    /\ envMemoState' = [h \in 1..EnvCap |-> "empty"]
    /\ envMemoVal' = [h \in 1..EnvCap |-> 0]
    /\ spineLen' = 0
    /\ spineTag' = [i \in 1..SpineCap |-> "empty"]
    /\ UNCHANGED <<whTrips, l2Valid, l2Key, l2Gen, l2Clean,
                   unmaterializedEscaped, staleScratchHit, poisonedMemoObserved>>

Next ==
    \/ SpEnvSnapshotPush
    \/ PushCanonicalArg
    \/ DiscardUnusedSpineArg
    \/ \E h \in 1..EnvCap : ForceThunkClean(h)
    \/ \E h \in 1..EnvCap : ForceThunkTripped(h)
    \/ WhnfExitMaterialize
    \/ \E e \in ScratchExprs : StoreL2ScratchClean(e)
    \/ \E e \in ScratchExprs : StoreL2ScratchTripped(e)
    \/ \E e \in ScratchExprs : LookupL2Scratch(e)
    \/ BumpScratchGen
    \/ UNCHANGED vars

\* Invariant 1: 32M-word sub-arena layout disjointness inside [300M .. 332M) and pointer bounds
ArenaBoundsAndDisjoint ==
    /\ OffArenaBase = OffWenvVal
    /\ OffWenvVal < OffWenvMemo
    /\ OffWenvMemo < OffWenvMeta
    /\ OffWenvMeta < OffL2ScratchWh
    /\ OffL2ScratchWh < OffArenaEnd
    /\ OffArenaEnd <= OffArenaLimit
    /\ OffArenaLimit < OffReservedEnd
    /\ 1 <= scratchGen /\ scratchGen <= MaxGen
    /\ envNext <= EnvCap
    /\ spineLen <= SpineCap

\* Invariant 2: No unmaterialized tagged thunk (bit 63 == 1) ever escapes whnf exit
NoUnmaterializedEscape ==
    ~unmaterializedEscaped

\* Invariant 3: K_SCRATCH_GEN bump invalidates stale L2 scratch WHNF cache entries
NoStaleScratchCacheHit ==
    ~staleScratchHit

\* Invariant 4: Fuel-exhausted reductions (K_WH_TRIPS delta > 0) never poison memo or L2 cache
NoPoisonedMemo ==
    /\ ~poisonedMemoObserved
    /\ l2Clean
    /\ \A h \in 1..EnvCap : envMemoState[h] # "poisoned"

\* Invariant 5: Call-by-need memo slot consistency for all allocated handles
MemoCallByNeedConsistency ==
    \A h \in 1..EnvCap :
        (envMemoState[h] = "clean") => (h <= envNext /\ envMemoVal[h] = h)

=============================================================================
