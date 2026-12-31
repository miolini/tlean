----------------------- MODULE NbEAcceptOnlySafety -----------------------
EXTENDS Naturals

\* Wave 12-B Accept-Only Hash-Consed Value NbE Fast Engine Safety Model.
\* Models:
\*   1. Disjoint arena bounds inside [300M .. 360M) ([OFF_NBE_BASE .. OFF_NBE_LIMIT)).
\*   2. Epoch-tagged hash-consing (nbeEpoch): O(1) per-decl reset without zeroing V_HC.
\*   3. Accept-only dual-engine composition: fast NbE may only ACCEPT or FALLBACK,
\*      never reject; every invalid declaration must go through FALLBACK -> legacy ref.
\*   4. FALLBACK isolation: fast NbE execution and FALLBACK transitions leave the
\*      verified legacy kernel arena completely untouched.
\*   5. VProof elimination safety: attempting Rec or Proj elimination on a VProof
\*      value immediately forces FALLBACK (never ACCEPT).
\*
\* Finite model bounds (documented for anti-vacuity):
\*   MaxEpoch = 2, ValCap = 3, KeyDomain = {1, 2}, LegacyInitWords = 1.
\*
\* Mutants (all 3 must fail IronTLA with invariant violations):
\*   - MutantAcceptReject: fast engine accepts an invalid declaration (refValid = FALSE).
\*   - MutantEpochLeak: V_HC lookup hits a stale entry from a prior nbeEpoch.
\*   - MutantProofElim: VProof elimination in Rec/Proj stays on fast path instead of FALLBACK.

CONSTANTS
    MutantAcceptReject,
    MutantEpochLeak,
    MutantProofElim,
    MaxEpoch,
    ValCap,
    KeyDomain,
    LegacyInitWords

VARIABLES
    nbeEpoch,
    phase,
    declRefValid,
    valNext,
    nbeOverflow,
    \* Single-bucket epoch-tagged V_HC entry (persists across ResetDecl without memset)
    hcValid,
    hcKey,
    hcVal,
    hcEpoch,
    \* Safety latches
    staleEpochHit,
    proofElimSeen,
    \* Legacy kernel arena word count and per-decl snapshot
    legacyArenaBefore,
    legacyArenaWords,
    nbeTouchedLegacy,
    \* Final dual-engine outcome
    finalAccepted,
    refRan

vars == <<nbeEpoch, phase, declRefValid, valNext, nbeOverflow,
          hcValid, hcKey, hcVal, hcEpoch,
          staleEpochHit, proofElimSeen,
          legacyArenaBefore, legacyArenaWords, nbeTouchedLegacy,
          finalAccepted, refRan>>

\* Scaled symbolic arena layout bounds matching Titanium/Kernel/NbE.lean ([300M .. 360M))
OffEUmaskEnd == 278
OffNbeBase == 300
OffNbeEnd == 312
OffExpEMap == 360

Init ==
    /\ nbeEpoch = 1
    /\ phase = "idle"
    /\ declRefValid = TRUE
    /\ valNext = 1
    /\ nbeOverflow = FALSE
    /\ hcValid = FALSE
    /\ hcKey = 0
    /\ hcVal = 0
    /\ hcEpoch = 0
    /\ staleEpochHit = FALSE
    /\ proofElimSeen = FALSE
    /\ legacyArenaBefore = LegacyInitWords
    /\ legacyArenaWords = LegacyInitWords
    /\ nbeTouchedLegacy = FALSE
    /\ finalAccepted = FALSE
    /\ refRan = FALSE

\* Begin checking a new declaration with ground-truth reference validity `valid`.
\* Advances nbeEpoch when restarting after a completed declaration; V_HC is NOT cleared.
StartDecl(valid) ==
    /\ phase \in {"idle", "accepted", "ref_done"}
    /\ IF phase = "idle"
       THEN nbeEpoch' = nbeEpoch
       ELSE /\ nbeEpoch < MaxEpoch
            /\ nbeEpoch' = nbeEpoch + 1
    /\ phase' = "checking"
    /\ declRefValid' = valid
    /\ valNext' = 1
    /\ nbeOverflow' = FALSE
    /\ proofElimSeen' = FALSE
    /\ legacyArenaBefore' = legacyArenaWords
    /\ nbeTouchedLegacy' = FALSE
    /\ finalAccepted' = FALSE
    /\ refRan' = FALSE
    /\ UNCHANGED <<hcValid, hcKey, hcVal, hcEpoch, staleEpochHit, legacyArenaWords>>

\* Intern a neutral NbE value with key `k` into V_AOS and epoch-tagged V_HC.
\* On capacity exhaustion, trips nbeOverflow without touching legacyArenaWords.
HashConsIntern(k) ==
    /\ phase = "checking"
    /\ ~nbeOverflow
    /\ IF valNext <= ValCap
       THEN /\ hcValid' = TRUE
            /\ hcKey' = k
            /\ hcVal' = valNext
            /\ hcEpoch' = nbeEpoch
            /\ valNext' = valNext + 1
            /\ nbeOverflow' = FALSE
       ELSE /\ nbeOverflow' = TRUE
            /\ UNCHANGED <<hcValid, hcKey, hcVal, hcEpoch, valNext>>
    /\ UNCHANGED <<nbeEpoch, phase, declRefValid, staleEpochHit, proofElimSeen,
                   legacyArenaBefore, legacyArenaWords, nbeTouchedLegacy,
                   finalAccepted, refRan>>

\* Probe V_HC for key `k` in the current nbeEpoch.
\* Clean model requires hcEpoch = nbeEpoch; MutantEpochLeak hits stale epochs.
HashConsLookup(k) ==
    /\ phase = "checking"
    /\ ~nbeOverflow
    /\ hcValid
    /\ LET freshHit == (hcKey = k /\ hcEpoch = nbeEpoch)
           staleHit == (MutantEpochLeak /\ hcKey = k /\ hcEpoch # nbeEpoch)
       IN /\ (freshHit \/ staleHit)
          /\ staleEpochHit' = (staleEpochHit \/ staleHit)
    /\ UNCHANGED <<nbeEpoch, phase, declRefValid, valNext, nbeOverflow,
                   hcValid, hcKey, hcVal, hcEpoch, proofElimSeen,
                   legacyArenaBefore, legacyArenaWords, nbeTouchedLegacy,
                   finalAccepted, refRan>>

\* Encounter Rec or Proj elimination on a canonical VProof value.
\* Clean model forces immediate FALLBACK; MutantProofElim stays in checking.
ElimVProof ==
    /\ phase = "checking"
    /\ ~nbeOverflow
    /\ ~proofElimSeen
    /\ proofElimSeen' = TRUE
    /\ IF MutantProofElim
       THEN phase' = "checking"
       ELSE phase' = "fallback"
    /\ UNCHANGED <<nbeEpoch, declRefValid, valNext, nbeOverflow,
                   hcValid, hcKey, hcVal, hcEpoch, staleEpochHit,
                   legacyArenaBefore, legacyArenaWords, nbeTouchedLegacy,
                   finalAccepted, refRan>>

\* Fast NbE ACCEPT decision.
\* Clean model requires ~nbeOverflow, ~proofElimSeen, and declRefValid.
FastAccept ==
    /\ phase = "checking"
    /\ ~nbeOverflow
    /\ (~proofElimSeen \/ MutantProofElim)
    /\ (declRefValid \/ MutantAcceptReject)
    /\ phase' = "accepted"
    /\ finalAccepted' = TRUE
    /\ UNCHANGED <<nbeEpoch, declRefValid, valNext, nbeOverflow,
                   hcValid, hcKey, hcVal, hcEpoch, staleEpochHit, proofElimSeen,
                   legacyArenaBefore, legacyArenaWords, nbeTouchedLegacy, refRan>>

\* Fast NbE FALLBACK transition (overflow, budget exhaustion, unsupported rule, or mismatch).
\* Leaves legacyArenaWords completely untouched for the verified reference kernel.
FastFallback ==
    /\ phase = "checking"
    /\ phase' = "fallback"
    /\ finalAccepted' = FALSE
    /\ UNCHANGED <<nbeEpoch, declRefValid, valNext, nbeOverflow,
                   hcValid, hcKey, hcVal, hcEpoch, staleEpochHit, proofElimSeen,
                   legacyArenaBefore, legacyArenaWords, nbeTouchedLegacy, refRan>>

\* Verified legacy reference kernel runs from scratch on the untouched legacy arena.
RunRefKernel ==
    /\ phase = "fallback"
    /\ phase' = "ref_done"
    /\ refRan' = TRUE
    /\ finalAccepted' = declRefValid
    /\ legacyArenaWords' = IF declRefValid THEN legacyArenaWords + 1 ELSE legacyArenaWords
    /\ UNCHANGED <<nbeEpoch, declRefValid, valNext, nbeOverflow,
                   hcValid, hcKey, hcVal, hcEpoch, staleEpochHit, proofElimSeen,
                   legacyArenaBefore, nbeTouchedLegacy>>

Next ==
    \/ \E valid \in {TRUE, FALSE} : StartDecl(valid)
    \/ \E k \in KeyDomain : HashConsIntern(k)
    \/ \E k \in KeyDomain : HashConsLookup(k)
    \/ ElimVProof
    \/ FastAccept
    \/ FastFallback
    \/ RunRefKernel
    \/ UNCHANGED vars

\* Invariant 1: Disjoint [300M .. 360M) layout bounds and bump/epoch bounds.
LayoutAndBounds ==
    /\ OffEUmaskEnd <= OffNbeBase
    /\ OffNbeBase < OffNbeEnd
    /\ OffNbeEnd <= OffExpEMap
    /\ 1 <= nbeEpoch /\ nbeEpoch <= MaxEpoch
    /\ 1 <= valNext /\ valNext <= ValCap + 1
    /\ hcValid => (1 <= hcEpoch /\ hcEpoch <= nbeEpoch)

\* Invariant 2: Accept-only soundness (fast engine never accepts an invalid decl;
\* fallback reference kernel decides exact ground-truth validity).
AcceptOnlySoundness ==
    /\ (phase = "accepted") => declRefValid
    /\ (phase = "ref_done") => (finalAccepted = declRefValid)

\* Invariant 3: Epoch isolation prevents cross-epoch hash-cons collisions.
NoCrossEpochLeak ==
    ~staleEpochHit

\* Invariant 4: VProof elimination in Rec/Proj always forces FALLBACK (never ACCEPT).
VProofElimForcesFallback ==
    proofElimSeen => (phase \in {"fallback", "ref_done"})

\* Invariant 5: Fast checking and FALLBACK leave legacy kernel arena untouched,
\* and overflow can never produce ACCEPT.
FallbackPreservesLegacyArena ==
    /\ (phase \in {"checking", "fallback"}) =>
         (legacyArenaWords = legacyArenaBefore /\ ~nbeTouchedLegacy)
    /\ nbeOverflow => (phase # "accepted")

=============================================================================
