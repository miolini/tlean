--------------------------- MODULE FlatNbESafety ---------------------------
EXTENDS Naturals

\* Wave 14-A + 14-B Persistent-Session Flat-Spine Hash-Consed NbE Safety Model.
\* Models:
\*   1. Persistent cross-declaration session (VALS, VAL_HT, MEMO, EQS) reused across
\*      multiple declarations within the same sessionEpoch.
\*   2. Bounded VALS_KEEP session reset (madvise MADV_DONTNEED when valsTop > ValsKeep):
\*      atomically wipes VALS, VAL_HT, MEMO, and EQS together so zero stale ValIds
\*      survive a session reset.
\*   3. VErased elimination guard: Rec/Proj elimination on singleton VErased
\*      immediately forces FALLBACK (never ACCEPT).
\*   4. Parse-time shared-bit memo gating: only shared expressions (shared = TRUE)
\*      access or populate MEMO; unshared nodes bypass MEMO completely.
\*   5. Accept-only dual-engine isolation: fast engine may only ACCEPT valid
\*      declarations or FALLBACK with zero dirty state in the reference kernel arena.
\*
\* Finite model bounds (documented for anti-vacuity):
\*   MaxSessionEpoch = 2, MaxDecls = 3, ValsKeep = 2, ValsMax = 3, RefInitWords = 1.
\*
\* Negative mutants (all 3 must fail IronTLA with invariant violations):
\*   - MutantStaleValAfterReset: SessionReset resets VALS/VAL_HT but leaves stale
\*     MEMO/EQS entries from a prior sessionEpoch alive across reset.
\*   - MutantErasedElimAccept: Rec/Proj elimination on VErased stays on fast path
\*     instead of forcing FALLBACK, allowing ACCEPT.
\*   - MutantUncheckedRejectAccept: fast engine accepts an invalid declaration
\*     (declRefValid = FALSE) instead of falling back to the reference kernel.

CONSTANTS
    MutantStaleValAfterReset,
    MutantErasedElimAccept,
    MutantUncheckedRejectAccept,
    MaxSessionEpoch,
    MaxDecls,
    ValsKeep,
    ValsMax,
    RefInitWords

VARIABLES
    sessionEpoch,
    declCount,
    phase,
    declRefValid,
    valsTop,
    arenaOverflow,
    \* Persistent hash-cons, memo, and EQS tables carrying sessionEpoch tags
    valHtPresent,
    valHtEpoch,
    memoPresent,
    memoEpoch,
    memoFromShared,
    eqsPresent,
    eqsEpoch,
    \* Safety latches
    staleValHit,
    erasedElimSeen,
    unsharedMemoTouch,
    \* Reference kernel arena isolation
    refArenaBefore,
    refArenaWords,
    fastTouchedRef,
    \* Dual-engine verdict
    finalAccepted,
    refRan

vars == <<sessionEpoch, declCount, phase, declRefValid, valsTop, arenaOverflow,
          valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
          eqsPresent, eqsEpoch,
          staleValHit, erasedElimSeen, unsharedMemoTouch,
          refArenaBefore, refArenaWords, fastTouchedRef,
          finalAccepted, refRan>>

Init ==
    /\ sessionEpoch = 1
    /\ declCount = 0
    /\ phase = "idle"
    /\ declRefValid = TRUE
    /\ valsTop = 0
    /\ arenaOverflow = FALSE
    /\ valHtPresent = FALSE
    /\ valHtEpoch = 0
    /\ memoPresent = FALSE
    /\ memoEpoch = 0
    /\ memoFromShared = TRUE
    /\ eqsPresent = FALSE
    /\ eqsEpoch = 0
    /\ staleValHit = FALSE
    /\ erasedElimSeen = FALSE
    /\ unsharedMemoTouch = FALSE
    /\ refArenaBefore = RefInitWords
    /\ refArenaWords = RefInitWords
    /\ fastTouchedRef = FALSE
    /\ finalAccepted = FALSE
    /\ refRan = FALSE

\* Start checking a new declaration while keeping VALS, VAL_HT, MEMO, EQS persistent
\* across declarations whenever valsTop <= ValsKeep.
StartDecl(valid) ==
    /\ phase \in {"idle", "accepted", "ref_done"}
    /\ declCount < MaxDecls
    /\ valsTop <= ValsKeep
    /\ declCount' = declCount + 1
    /\ phase' = "checking"
    /\ declRefValid' = valid
    /\ arenaOverflow' = FALSE
    /\ erasedElimSeen' = FALSE
    /\ refArenaBefore' = refArenaWords
    /\ fastTouchedRef' = FALSE
    /\ finalAccepted' = FALSE
    /\ refRan' = FALSE
    /\ UNCHANGED <<sessionEpoch, valsTop,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, staleValHit, unsharedMemoTouch, refArenaWords>>

\* Bounded session reset when valsTop > ValsKeep between declarations.
\* Clean model atomically wipes VALS, VAL_HT, MEMO, and EQS together.
\* MutantStaleValAfterReset leaves stale MEMO/EQS entries from the old sessionEpoch.
SessionReset ==
    /\ phase \in {"accepted", "ref_done"}
    /\ valsTop > ValsKeep
    /\ sessionEpoch < MaxSessionEpoch
    /\ sessionEpoch' = sessionEpoch + 1
    /\ valsTop' = 0
    /\ valHtPresent' = FALSE
    /\ valHtEpoch' = 0
    /\ IF MutantStaleValAfterReset
       THEN UNCHANGED <<memoPresent, memoEpoch, memoFromShared, eqsPresent, eqsEpoch>>
       ELSE /\ memoPresent' = FALSE
            /\ memoEpoch' = 0
            /\ memoFromShared' = TRUE
            /\ eqsPresent' = FALSE
            /\ eqsEpoch' = 0
    /\ UNCHANGED <<declCount, phase, declRefValid, arenaOverflow,
                   staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* Allocate and hash-cons a flat Val into persistent VALS and VAL_HT.
\* On exceeding ValsMax, trips arenaOverflow without touching refArenaWords.
AllocFlatVal ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ IF valsTop < ValsMax
       THEN /\ valsTop' = valsTop + 1
            /\ valHtPresent' = TRUE
            /\ valHtEpoch' = sessionEpoch
            /\ arenaOverflow' = FALSE
       ELSE /\ arenaOverflow' = TRUE
            /\ UNCHANGED <<valsTop, valHtPresent, valHtEpoch>>
    /\ UNCHANGED <<sessionEpoch, declCount, phase, declRefValid,
                   memoPresent, memoEpoch, memoFromShared, eqsPresent, eqsEpoch,
                   staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* shared-gated MEMO store: writes only when isShared = TRUE and VALS is non-empty.
\* Unshared nodes (isShared = FALSE) bypass MEMO completely.
MemoStore(isShared) ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ valsTop > 0
    /\ IF isShared
       THEN /\ memoPresent' = TRUE
            /\ memoEpoch' = sessionEpoch
            /\ memoFromShared' = TRUE
       ELSE UNCHANGED <<memoPresent, memoEpoch, memoFromShared>>
    /\ UNCHANGED <<sessionEpoch, declCount, phase, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, eqsPresent, eqsEpoch,
                   staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* shared-gated MEMO lookup: probes only when isShared = TRUE and memoPresent.
\* Detects any stale ValId carried over from a previous sessionEpoch.
MemoLookup(isShared) ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ isShared
    /\ memoPresent
    /\ staleValHit' = (staleValHit \/ (memoEpoch # sessionEpoch))
    /\ UNCHANGED <<sessionEpoch, declCount, phase, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* Store a packed 64-bit EQS result for ValIds allocated in the current sessionEpoch.
EqsStore ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ valsTop > 0
    /\ eqsPresent' = TRUE
    /\ eqsEpoch' = sessionEpoch
    /\ UNCHANGED <<sessionEpoch, declCount, phase, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* Probe EQS cache and detect any stale ValId from a previous sessionEpoch.
EqsLookup ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ eqsPresent
    /\ staleValHit' = (staleValHit \/ (eqsEpoch # sessionEpoch))
    /\ UNCHANGED <<sessionEpoch, declCount, phase, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* Encounter Rec or Proj elimination on singleton VErased.
\* Clean model immediately forces FALLBACK; MutantErasedElimAccept stays in checking.
ElimVErased ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ ~erasedElimSeen
    /\ erasedElimSeen' = TRUE
    /\ IF MutantErasedElimAccept
       THEN phase' = "checking"
       ELSE phase' = "fallback"
    /\ UNCHANGED <<sessionEpoch, declCount, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, staleValHit, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef,
                   finalAccepted, refRan>>

\* Accept-only fast-engine ACCEPT decision.
FastAccept ==
    /\ phase = "checking"
    /\ ~arenaOverflow
    /\ (~erasedElimSeen \/ MutantErasedElimAccept)
    /\ (declRefValid \/ MutantUncheckedRejectAccept)
    /\ phase' = "accepted"
    /\ finalAccepted' = TRUE
    /\ UNCHANGED <<sessionEpoch, declCount, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef, refRan>>

\* Fast-engine FALLBACK transition (overflow, VErased elim, unsupported rule, or mismatch).
\* Leaves refArenaWords completely untouched for the verified reference kernel.
FastFallback ==
    /\ phase = "checking"
    /\ phase' = "fallback"
    /\ finalAccepted' = FALSE
    /\ UNCHANGED <<sessionEpoch, declCount, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, refArenaWords, fastTouchedRef, refRan>>

\* Verified reference kernel checks the declaration from scratch on the untouched arena.
RunRefKernel ==
    /\ phase = "fallback"
    /\ phase' = "ref_done"
    /\ refRan' = TRUE
    /\ finalAccepted' = declRefValid
    /\ refArenaWords' = IF declRefValid THEN refArenaWords + 1 ELSE refArenaWords
    /\ UNCHANGED <<sessionEpoch, declCount, declRefValid, valsTop, arenaOverflow,
                   valHtPresent, valHtEpoch, memoPresent, memoEpoch, memoFromShared,
                   eqsPresent, eqsEpoch, staleValHit, erasedElimSeen, unsharedMemoTouch,
                   refArenaBefore, fastTouchedRef>>

Next ==
    \/ \E valid \in {TRUE, FALSE} : StartDecl(valid)
    \/ SessionReset
    \/ AllocFlatVal
    \/ \E isShared \in {TRUE, FALSE} : MemoStore(isShared)
    \/ \E isShared \in {TRUE, FALSE} : MemoLookup(isShared)
    \/ EqsStore
    \/ EqsLookup
    \/ ElimVErased
    \/ FastAccept
    \/ FastFallback
    \/ RunRefKernel
    \/ UNCHANGED vars

\* Invariant 1: Session and arena bounds stay within configured limits.
SessionBounds ==
    /\ 1 <= sessionEpoch /\ sessionEpoch <= MaxSessionEpoch
    /\ 0 <= declCount /\ declCount <= MaxDecls
    /\ 0 <= valsTop /\ valsTop <= ValsMax

\* Invariant 2: No stale ValId survives a VALS_KEEP session reset in VAL_HT, MEMO, or EQS.
NoStaleValAfterReset ==
    /\ ~staleValHit
    /\ valHtPresent => (valHtEpoch = sessionEpoch)
    /\ memoPresent => (memoEpoch = sessionEpoch)
    /\ eqsPresent => (eqsEpoch = sessionEpoch)

\* Invariant 3: VErased elimination in Rec or Proj always forces FALLBACK (never ACCEPT).
ErasedElimForcesFallback ==
    erasedElimSeen => (phase \in {"fallback", "ref_done"})

\* Invariant 4: shared-bit memo gating prevents unshared expressions from touching MEMO.
SharedBitMemoGating ==
    /\ ~unsharedMemoTouch
    /\ memoPresent => memoFromShared

\* Invariant 5: Accept-only soundness (fast engine never accepts an invalid declaration;
\* fallback reference kernel decides exact ground-truth validity).
AcceptOnlySoundness ==
    /\ (phase = "accepted") => declRefValid
    /\ (phase = "ref_done") => (finalAccepted = declRefValid)

\* Invariant 6: Fast checking and FALLBACK preserve the reference kernel arena untouched,
\* and arena overflow can never produce ACCEPT.
FallbackIsolation ==
    /\ (phase \in {"checking", "fallback"}) =>
         (refArenaWords = refArenaBefore /\ ~fastTouchedRef)
    /\ arenaOverflow => (phase # "accepted")

=============================================================================
