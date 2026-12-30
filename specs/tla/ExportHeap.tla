--------------------------- MODULE ExportHeap ---------------------------
EXTENDS Naturals

\* One export stream and one mapping, plus the contiguous 4-word (32-byte)
\* AoS expression arena layout bounds and non-overlap with the type cache.
\* Phases are allocation (0), reading (1), release (2) and terminal (3).
\* Reader codes are 0, 1 and 2.
CONSTANTS IgnoreFailure, OverlapMutant, ECap, AosStride, FVarCap
VARIABLES phase, live, reader, released, verdict, enext, lastSlot, lastWord, fvarNext, lastFVar
vars == <<phase, live, reader, released, verdict, enext, lastSlot, lastWord, fvarNext, lastFVar>>

AosBase == 8
TyCacheBase == IF OverlapMutant THEN AosBase + ECap * AosStride - 1 ELSE AosBase + ECap * AosStride
FVarTyBase == TyCacheBase + ECap
FVarValBase == FVarTyBase + FVarCap
HeapWords == FVarValBase + FVarCap

Init == /\ phase = 0 /\ live = FALSE /\ reader = 2
        /\ released = FALSE /\ verdict = 2
        /\ enext = 1 /\ lastSlot = 0 /\ lastWord = 0
        /\ fvarNext = 1 /\ lastFVar = 0

Allocate(ok) == /\ phase = 0
                /\ phase' = IF ok \/ IgnoreFailure THEN 1 ELSE 3
                /\ live' = ok
                /\ UNCHANGED <<reader, released, verdict, enext, lastSlot, lastWord, fvarNext, lastFVar>>

Read(rc) == /\ phase = 1 /\ phase' = 2
            /\ reader' = rc
            /\ UNCHANGED <<live, released, verdict, enext, lastSlot, lastWord, fvarNext, lastFVar>>

AllocExpr(w) == /\ phase = 1 /\ live
                /\ enext < ECap
                /\ enext' = enext + 1
                /\ lastSlot' = enext
                /\ lastWord' = w
                /\ UNCHANGED <<phase, live, reader, released, verdict, fvarNext, lastFVar>>

InspectExpr(s, w) == /\ phase = 1 /\ live
                     /\ s < enext
                     /\ lastSlot' = s
                     /\ lastWord' = w
                     /\ UNCHANGED <<phase, live, reader, released, verdict, enext, fvarNext, lastFVar>>

AllocFVar == /\ phase = 1 /\ live
             /\ fvarNext < FVarCap
             /\ fvarNext' = fvarNext + 1
             /\ lastFVar' = fvarNext
             /\ UNCHANGED <<phase, live, reader, released, verdict, enext, lastSlot, lastWord>>

InspectFVar(f) == /\ phase = 1 /\ live
                  /\ f < fvarNext
                  /\ lastFVar' = f
                  /\ UNCHANGED <<phase, live, reader, released, verdict, enext, lastSlot, lastWord, fvarNext>>

Release(ok) == /\ phase = 2 /\ phase' = 3
               /\ live' = FALSE /\ released' = ok
               /\ verdict' = IF ok THEN reader ELSE 2
               /\ UNCHANGED <<reader, enext, lastSlot, lastWord, fvarNext, lastFVar>>

Next == \/ \E ok \in BOOLEAN : Allocate(ok)
        \/ \E rc \in 0..2 : Read(rc)
        \/ \E w \in 0..(AosStride - 1) : AllocExpr(w)
        \/ \E s \in 0..(ECap - 1), w \in 0..(AosStride - 1) : InspectExpr(s, w)
        \/ AllocFVar
        \/ \E f \in 0..(FVarCap - 1) : InspectFVar(f)
        \/ \E ok \in BOOLEAN : Release(ok)
        \/ /\ phase = 3 /\ UNCHANGED vars

CanRead == phase \in 1..2 => live
Finished == phase = 3 => ~live
Preserve == released => (phase = 3 /\ verdict = reader)
FailClosed == ~released => verdict = 2

AoSLayoutDisjoint ==
    /\ AosStride = 4
    /\ AosBase + ECap * AosStride <= TyCacheBase
    /\ TyCacheBase + ECap <= FVarTyBase
    /\ FVarTyBase + FVarCap <= FVarValBase
    /\ FVarValBase + FVarCap <= HeapWords

AoSSlotInRange ==
    /\ enext <= ECap
    /\ lastSlot < ECap
    /\ lastWord < AosStride
    /\ fvarNext <= FVarCap
    /\ lastFVar < FVarCap
    /\ AosBase + lastSlot * AosStride + lastWord < TyCacheBase
    /\ TyCacheBase + lastSlot < FVarTyBase
    /\ FVarTyBase + lastFVar < FVarValBase
    /\ FVarValBase + lastFVar < HeapWords
=============================================================================