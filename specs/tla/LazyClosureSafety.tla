----------------------- MODULE LazyClosureSafety -----------------------
EXTENDS Naturals

\* Wave 12-C Zero-Eval Lazy Closure + Symbolic Plan + Free-BVar-Masked Cache Safety Model.
\* Models:
\*   1. Disjoint arena layout inside [300M .. 360M) < K_HEAP_WORDS (2,143,450,496).
\*   2. Flat bump-allocated closure environment frame stack push/pop (zero linked-list V_ENV).
\*   3. Bounded deferred argument-pair queue (<= DeferMax = 6), forcing FALLBACK on
\*      overflow or mismatch.
\*   4. Free-BVar-masked (bvarMask) context-reusable infer cache across alpha-equivalent
\*      contexts (forbidding hits on stale epoch or mismatched in-mask slots).
\*   5. Accept-only fallback isolation: fast checking and FALLBACK never mutate legacy
\*      kernel state or accept invalid declarations.
\*
\* Finite model bounds (documented for anti-vacuity):
\*   MaxEpoch = 2, EnvCap = 3, MaxDepth = 2, DeferMax = 6,
\*   ValDomain = {1, 2}, LegacyInitWords = 1.
\*
\* Negative mutants (all 3 must fail IronTLA with invariant violations):
\*   - MutantDeferOverflowAccept: accepts despite deferred queue overflow or mismatch.
\*   - MutantStaleBVarMask: reuses infer cache despite stale epoch or mismatched in-mask slot.
\*   - MutantDirtyFallback: mutates legacy kernel arena during FALLBACK transition.

CONSTANTS
    MutantDeferOverflowAccept,
    MutantStaleBVarMask,
    MutantDirtyFallback,
    MaxEpoch,
    EnvCap,
    MaxDepth,
    DeferMax,
    ValDomain,
    LegacyInitWords

VARIABLES
    declEpoch,
    phase,
    declRefValid,
    \* Flat bump-frame environment stack
    envTop,
    frameDepth,
    frameBase,
    envOverflow,
    \* Bounded deferred arg-pair queue (<= 6)
    deferLen,
    deferOverflow,
    deferMismatch,
    \* Free-BVar-masked (bvarMask) context-reusable infer cache (2 local slots)
    ctx,
    cacheValid,
    cacheMask,
    cacheCtx,
    cacheEpoch,
    badMaskCacheHit,
    \* Accept-only fallback isolation against legacy kernel arena
    legacyArenaBefore,
    legacyArenaWords,
    lazyDirtyKernel,
    finalAccepted

vars == <<declEpoch, phase, declRefValid,
          envTop, frameDepth, frameBase, envOverflow,
          deferLen, deferOverflow, deferMismatch,
          ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
          legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Scaled symbolic arena layout bounds matching Titanium/Kernel/LazyClosure.lean
OffLegacyEnd == 300
OffLazyBase == 300
OffLazyEnd == 354
OffExpEMap == 360
KHeapWords == 2143

\* 2-bit bvarMask helpers: mask 1 = {slot 1}, mask 2 = {slot 2}, mask 3 = {slot 1, slot 2}
MaskUsesSlot1(m) == (m = 1 \/ m = 3)
MaskUsesSlot2(m) == (m = 2 \/ m = 3)

MaskAgrees(m, c1, c2) ==
    /\ (MaskUsesSlot1(m) => c1[1] = c2[1])
    /\ (MaskUsesSlot2(m) => c1[2] = c2[2])

Init ==
    /\ declEpoch = 1
    /\ phase = "idle"
    /\ declRefValid = TRUE
    /\ envTop = 0
    /\ frameDepth = 0
    /\ frameBase = [d \in 1..MaxDepth |-> 0]
    /\ envOverflow = FALSE
    /\ deferLen = 0
    /\ deferOverflow = FALSE
    /\ deferMismatch = FALSE
    /\ ctx = [s \in 1..2 |-> 1]
    /\ cacheValid = FALSE
    /\ cacheMask = 0
    /\ cacheCtx = [s \in 1..2 |-> 1]
    /\ cacheEpoch = 0
    /\ badMaskCacheHit = FALSE
    /\ legacyArenaBefore = LegacyInitWords
    /\ legacyArenaWords = LegacyInitWords
    /\ lazyDirtyKernel = FALSE
    /\ finalAccepted = FALSE

\* Begin checking a declaration with ground-truth reference validity `valid`.
\* Advances declEpoch on subsequent declarations without clearing the bvarMask cache.
StartDecl(valid) ==
    /\ phase \in {"idle", "accepted", "ref_done"}
    /\ IF phase = "idle"
       THEN declEpoch' = declEpoch
       ELSE /\ declEpoch < MaxEpoch
            /\ declEpoch' = declEpoch + 1
    /\ phase' = "checking"
    /\ declRefValid' = valid
    /\ envTop' = 0
    /\ frameDepth' = 0
    /\ frameBase' = [d \in 1..MaxDepth |-> 0]
    /\ envOverflow' = FALSE
    /\ deferLen' = 0
    /\ deferOverflow' = FALSE
    /\ deferMismatch' = FALSE
    /\ ctx' = [s \in 1..2 |-> 1]
    /\ legacyArenaBefore' = legacyArenaWords
    /\ lazyDirtyKernel' = FALSE
    /\ finalAccepted' = FALSE
    /\ UNCHANGED <<cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaWords>>

\* Push a flat bump-allocated closure environment frame of `sz` slots (1 or 2).
\* On capacity overflow, trip envOverflow and transition cleanly to FALLBACK.
PushFrame(sz) ==
    /\ phase = "checking"
    /\ ~envOverflow
    /\ frameDepth < MaxDepth
    /\ IF envTop + sz <= EnvCap
       THEN /\ frameDepth' = frameDepth + 1
            /\ frameBase' = [frameBase EXCEPT ![frameDepth + 1] = envTop]
            /\ envTop' = envTop + sz
            /\ envOverflow' = FALSE
            /\ phase' = "checking"
       ELSE /\ envOverflow' = TRUE
            /\ phase' = "fallback"
            /\ UNCHANGED <<envTop, frameDepth, frameBase>>
    /\ UNCHANGED <<declEpoch, declRefValid, deferLen, deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* O(1) bump-pointer pop restoring envTop to the saved base of the active frame.
PopFrame ==
    /\ phase = "checking"
    /\ frameDepth > 0
    /\ envTop' = frameBase[frameDepth]
    /\ frameDepth' = frameDepth - 1
    /\ frameBase' = [frameBase EXCEPT ![frameDepth] = 0]
    /\ UNCHANGED <<declEpoch, phase, declRefValid, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Push a deferred argument pair onto the bounded queue (capacity DeferMax = 6).
\* Overflow (attempting a 7th pair) forces FALLBACK in the clean model.
DeferPush(matches) ==
    /\ phase = "checking"
    /\ ~envOverflow
    /\ ~deferOverflow
    /\ IF deferLen < DeferMax
       THEN /\ deferLen' = deferLen + 1
            /\ deferMismatch' = (deferMismatch \/ ~matches)
            /\ deferOverflow' = FALSE
            /\ phase' = "checking"
       ELSE /\ deferLen' = deferLen
            /\ deferOverflow' = TRUE
            /\ deferMismatch' = deferMismatch
            /\ phase' = IF MutantDeferOverflowAccept THEN "checking" ELSE "fallback"
    /\ UNCHANGED <<declEpoch, declRefValid, envTop, frameDepth, frameBase, envOverflow,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Drain one deferred argument pair from the queue; mismatch forces FALLBACK.
DeferDrain ==
    /\ phase = "checking"
    /\ deferLen > 0
    /\ deferLen' = deferLen - 1
    /\ phase' = IF deferMismatch /\ ~MutantDeferOverflowAccept
                THEN "fallback"
                ELSE "checking"
    /\ UNCHANGED <<declEpoch, declRefValid, envTop, frameDepth, frameBase, envOverflow,
                   deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Switch a local binder slot to model traversing into a sibling/alpha-equivalent context.
SwitchContextSlot(slot, val) ==
    /\ phase = "checking"
    /\ ctx[slot] # val
    /\ ctx' = [ctx EXCEPT ![slot] = val]
    /\ UNCHANGED <<declEpoch, phase, declRefValid,
                   envTop, frameDepth, frameBase, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Populate the bvarMask infer cache entry for mask `m` in the current context & epoch.
CacheStore(m) ==
    /\ phase = "checking"
    /\ ~envOverflow
    /\ cacheValid' = TRUE
    /\ cacheMask' = m
    /\ cacheCtx' = ctx
    /\ cacheEpoch' = declEpoch
    /\ UNCHANGED <<declEpoch, phase, declRefValid,
                   envTop, frameDepth, frameBase, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   ctx, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Probe the bvarMask infer cache for mask `m`.
\* Clean model permits reuse across alpha-equivalent contexts whenever cacheEpoch = declEpoch
\* AND MaskAgrees(m, ctx, cacheCtx) (even when slots outside `m` differ!).
\* MutantStaleBVarMask hits even when cacheEpoch is stale or an in-mask slot differs.
CacheLookup(m) ==
    /\ phase = "checking"
    /\ ~envOverflow
    /\ cacheValid
    /\ cacheMask = m
    /\ LET safeHit == (cacheEpoch = declEpoch /\ MaskAgrees(m, ctx, cacheCtx))
           unsafeHit == (MutantStaleBVarMask /\ ~safeHit)
       IN /\ (safeHit \/ unsafeHit)
          /\ badMaskCacheHit' = (badMaskCacheHit \/ unsafeHit)
    /\ UNCHANGED <<declEpoch, phase, declRefValid,
                   envTop, frameDepth, frameBase, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel, finalAccepted>>

\* Fast lazy-closure ACCEPT decision.
\* Clean model requires balanced stack, drained queue, zero overflow/mismatch, and declRefValid.
FastAccept ==
    /\ phase = "checking"
    /\ ~envOverflow
    /\ frameDepth = 0
    /\ envTop = 0
    /\ ((deferLen = 0 /\ ~deferOverflow /\ ~deferMismatch) \/ MutantDeferOverflowAccept)
    /\ declRefValid
    /\ phase' = "accepted"
    /\ finalAccepted' = TRUE
    /\ UNCHANGED <<declEpoch, declRefValid,
                   envTop, frameDepth, frameBase, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, legacyArenaWords, lazyDirtyKernel>>

\* Fast lazy-closure FALLBACK transition.
\* Clean model leaves legacyArenaWords completely untouched; MutantDirtyFallback dirties it.
FastFallback ==
    /\ phase = "checking"
    /\ phase' = "fallback"
    /\ finalAccepted' = FALSE
    /\ IF MutantDirtyFallback
       THEN /\ legacyArenaWords' = legacyArenaWords + 1
            /\ lazyDirtyKernel' = TRUE
       ELSE /\ legacyArenaWords' = legacyArenaWords
            /\ lazyDirtyKernel' = FALSE
    /\ UNCHANGED <<declEpoch, declRefValid,
                   envTop, frameDepth, frameBase, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore>>

\* Verified reference kernel runs from scratch after FALLBACK.
RunRefKernel ==
    /\ phase = "fallback"
    /\ phase' = "ref_done"
    /\ finalAccepted' = declRefValid
    /\ legacyArenaWords' = IF declRefValid THEN legacyArenaWords + 1 ELSE legacyArenaWords
    /\ UNCHANGED <<declEpoch, declRefValid,
                   envTop, frameDepth, frameBase, envOverflow,
                   deferLen, deferOverflow, deferMismatch,
                   ctx, cacheValid, cacheMask, cacheCtx, cacheEpoch, badMaskCacheHit,
                   legacyArenaBefore, lazyDirtyKernel>>

Next ==
    \/ \E valid \in {TRUE, FALSE} : StartDecl(valid)
    \/ \E sz \in {1, 2} : PushFrame(sz)
    \/ PopFrame
    \/ \E matches \in {TRUE, FALSE} : DeferPush(matches)
    \/ DeferDrain
    \/ \E slot \in 1..2, val \in ValDomain : SwitchContextSlot(slot, val)
    \/ \E m \in {1, 2, 3} : CacheStore(m)
    \/ \E m \in {1, 2, 3} : CacheLookup(m)
    \/ FastAccept
    \/ FastFallback
    \/ RunRefKernel
    \/ UNCHANGED vars

\* Invariant 1: Disjoint [300M .. 360M) layout bounds within K_HEAP_WORDS and epoch bounds.
LayoutAndBounds ==
    /\ OffLegacyEnd <= OffLazyBase
    /\ OffLazyBase < OffLazyEnd
    /\ OffLazyEnd <= OffExpEMap
    /\ OffExpEMap < KHeapWords
    /\ 1 <= declEpoch /\ declEpoch <= MaxEpoch
    /\ cacheValid => (1 <= cacheEpoch /\ cacheEpoch <= declEpoch)

\* Invariant 2: Flat bump-frame stack discipline (strict nesting and exact base restore).
FlatFrameStackSafety ==
    /\ 0 <= envTop /\ envTop <= EnvCap
    /\ 0 <= frameDepth /\ frameDepth <= MaxDepth
    /\ (frameDepth = 0) => (envTop = 0)
    /\ (frameDepth > 0) => (frameBase[frameDepth] < envTop)
    /\ (frameDepth = 2) => (frameBase[1] < frameBase[2])

\* Invariant 3: Bounded deferred arg-pair queue (<= 6); overflow or mismatch never accepts.
DeferredQueueSoundness ==
    /\ 0 <= deferLen /\ deferLen <= DeferMax
    /\ (deferOverflow \/ deferMismatch) => (phase # "accepted")
    /\ (phase = "accepted") => (deferLen = 0 /\ ~deferOverflow /\ ~deferMismatch)

\* Invariant 4: Free-BVar-masked cache never hits on stale epoch or mismatched in-mask slot.
BVarMaskCacheSoundness ==
    ~badMaskCacheHit

\* Invariant 5: Accept-only soundness and fallback isolation (no dirty legacy kernel state).
FallbackIsolation ==
    /\ (phase = "accepted") => (declRefValid /\ ~envOverflow)
    /\ (phase = "ref_done") => (finalAccepted = declRefValid)
    /\ (phase \in {"checking", "fallback"}) =>
         (legacyArenaWords = legacyArenaBefore /\ ~lazyDirtyKernel)

=============================================================================
