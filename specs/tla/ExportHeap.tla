--------------------------- MODULE ExportHeap ---------------------------
EXTENDS Naturals

\* One export stream and one mapping. Phases are allocation (0), reading
\* (1), release (2) and terminal (3). Reader codes are 0, 1 and 2.
CONSTANT IgnoreFailure
VARIABLES phase, live, reader, released, verdict
vars == <<phase, live, reader, released, verdict>>

Init == /\ phase = 0 /\ live = FALSE /\ reader = 2
        /\ released = FALSE /\ verdict = 2

Allocate(ok) == /\ phase = 0
                /\ phase' = IF ok \/ IgnoreFailure THEN 1 ELSE 3
                /\ live' = ok
                /\ UNCHANGED <<reader, released, verdict>>

Read(rc) == /\ phase = 1 /\ phase' = 2
            /\ reader' = rc
            /\ UNCHANGED <<live, released, verdict>>

Release(ok) == /\ phase = 2 /\ phase' = 3
               /\ live' = FALSE /\ released' = ok
               /\ verdict' = IF ok THEN reader ELSE 2
               /\ UNCHANGED reader

Next == \/ \E ok \in BOOLEAN : Allocate(ok)
        \/ \E rc \in 0..2 : Read(rc)
        \/ \E ok \in BOOLEAN : Release(ok)
        \/ /\ phase = 3 /\ UNCHANGED vars

CanRead == phase \in 1..2 => live
Finished == phase = 3 => ~live
Preserve == released => (phase = 3 /\ verdict = reader)
FailClosed == ~released => verdict = 2
=============================================================================
