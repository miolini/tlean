--------------------------- MODULE ExportHeap ---------------------------
EXTENDS Naturals

\* One export stream and one mapping, plus the split Committed/Scratch
\* contiguous 4-word (32-byte) AoS expression arena layout bounds and
\* non-overlap with the type cache.
\* Phases are allocation (0), reading (1), release (2) and terminal (3).
\* Reader codes are 0, 1 and 2.
CONSTANTS IgnoreFailure, OverlapMutant, CommitCap, ECap, AosStride, FVarCap, FVarMemoCap, FVarMemoStride
VARIABLES phase, live, reader, released, verdict, commitNext, enext, lastSlot, lastWord, fvarNext, lastFVar, lastMemoSlot, lastMemoWord
vars == <<phase, live, reader, released, verdict, commitNext, enext, lastSlot, lastWord, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

AosBase == 8
TyCacheBase == IF OverlapMutant THEN AosBase + ECap * AosStride - 1 ELSE AosBase + ECap * AosStride
FVarTyBase == TyCacheBase + ECap
FVarValBase == FVarTyBase + FVarCap
FVarMemoBase == FVarValBase + FVarCap
HeapWords == FVarMemoBase + FVarMemoCap * FVarMemoStride

Init == /\ phase = 0 /\ live = FALSE /\ reader = 2
        /\ released = FALSE /\ verdict = 2
        /\ commitNext = 1 /\ enext = CommitCap /\ lastSlot = 0 /\ lastWord = 0
        /\ fvarNext = 1 /\ lastFVar = 0
        /\ lastMemoSlot = 0 /\ lastMemoWord = 0

Allocate(ok) == /\ phase = 0
                /\ phase' = IF ok \/ IgnoreFailure THEN 1 ELSE 3
                /\ live' = ok
                /\ UNCHANGED <<reader, released, verdict, commitNext, enext, lastSlot, lastWord, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

Read(rc) == /\ phase = 1 /\ phase' = 2
            /\ reader' = rc
            /\ UNCHANGED <<live, released, verdict, commitNext, enext, lastSlot, lastWord, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

AllocCommitExpr(w) == /\ phase = 1 /\ live
                      /\ commitNext < CommitCap
                      /\ commitNext' = commitNext + 1
                      /\ lastSlot' = commitNext
                      /\ lastWord' = w
                      /\ UNCHANGED <<phase, live, reader, released, verdict, enext, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

AllocExpr(w) == /\ phase = 1 /\ live
                /\ enext < ECap
                /\ enext' = enext + 1
                /\ lastSlot' = enext
                /\ lastWord' = w
                /\ UNCHANGED <<phase, live, reader, released, verdict, commitNext, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

ResetScratch == /\ phase = 1 /\ live
                /\ enext > CommitCap
                /\ enext' = CommitCap
                /\ fvarNext' = 1
                /\ lastSlot' = 0
                /\ lastFVar' = 0
                /\ UNCHANGED <<phase, live, reader, released, verdict, commitNext, lastWord, lastMemoSlot, lastMemoWord>>

InspectExpr(s, w) == /\ phase = 1 /\ live
                     /\ (s < commitNext \/ (CommitCap <= s /\ s < enext))
                     /\ lastSlot' = s
                     /\ lastWord' = w
                     /\ UNCHANGED <<phase, live, reader, released, verdict, commitNext, enext, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

AllocFVar == /\ phase = 1 /\ live
             /\ fvarNext < FVarCap
             /\ fvarNext' = fvarNext + 1
             /\ lastFVar' = fvarNext
             /\ UNCHANGED <<phase, live, reader, released, verdict, commitNext, enext, lastSlot, lastWord, lastMemoSlot, lastMemoWord>>

InspectFVar(f) == /\ phase = 1 /\ live
                  /\ f < fvarNext
                  /\ lastFVar' = f
                  /\ UNCHANGED <<phase, live, reader, released, verdict, commitNext, enext, lastSlot, lastWord, fvarNext, lastMemoSlot, lastMemoWord>>

TouchFVarMemo(ms, mw) == /\ phase = 1 /\ live
                         /\ lastMemoSlot' = ms
                         /\ lastMemoWord' = mw
                         /\ UNCHANGED <<phase, live, reader, released, verdict, commitNext, enext, lastSlot, lastWord, fvarNext, lastFVar>>

Release(ok) == /\ phase = 2 /\ phase' = 3
               /\ live' = FALSE /\ released' = ok
               /\ verdict' = IF ok THEN reader ELSE 2
               /\ UNCHANGED <<reader, commitNext, enext, lastSlot, lastWord, fvarNext, lastFVar, lastMemoSlot, lastMemoWord>>

Next == \/ \E ok \in BOOLEAN : Allocate(ok)
        \/ \E rc \in 0..2 : Read(rc)
        \/ \E w \in 0..(AosStride - 1) : AllocCommitExpr(w)
        \/ \E w \in 0..(AosStride - 1) : AllocExpr(w)
        \/ ResetScratch
        \/ \E s \in 0..(ECap - 1), w \in 0..(AosStride - 1) : InspectExpr(s, w)
        \/ AllocFVar
        \/ \E f \in 0..(FVarCap - 1) : InspectFVar(f)
        \/ \E ms \in 0..(FVarMemoCap - 1), mw \in 0..(FVarMemoStride - 1) : TouchFVarMemo(ms, mw)
        \/ \E ok \in BOOLEAN : Release(ok)
        \/ /\ phase = 3 /\ UNCHANGED vars

CanRead == phase \in 1..2 => live
Finished == phase = 3 => ~live
Preserve == released => (phase = 3 /\ verdict = reader)
FailClosed == ~released => verdict = 2

AoSLayoutDisjoint ==
    /\ AosStride = 4
    /\ FVarMemoStride = 5
    /\ 1 <= CommitCap /\ CommitCap < ECap
    /\ AosBase + ECap * AosStride <= TyCacheBase
    /\ TyCacheBase + ECap <= FVarTyBase
    /\ FVarTyBase + FVarCap <= FVarValBase
    /\ FVarValBase + FVarCap <= FVarMemoBase
    /\ FVarMemoBase + FVarMemoCap * FVarMemoStride <= HeapWords

AoSSlotInRange ==
    /\ 1 <= commitNext /\ commitNext <= CommitCap
    /\ CommitCap <= enext /\ enext <= ECap
    /\ commitNext <= enext
    /\ lastSlot < ECap
    /\ lastWord < AosStride
    /\ fvarNext <= FVarCap
    /\ lastFVar < FVarCap
    /\ lastMemoSlot < FVarMemoCap
    /\ lastMemoWord < FVarMemoStride
    /\ AosBase + lastSlot * AosStride + lastWord < TyCacheBase
    /\ TyCacheBase + lastSlot < FVarTyBase
    /\ FVarTyBase + lastFVar < FVarValBase
    /\ FVarValBase + lastFVar < FVarMemoBase
    /\ FVarMemoBase + lastMemoSlot * FVarMemoStride + lastMemoWord < HeapWords
=============================================================================
