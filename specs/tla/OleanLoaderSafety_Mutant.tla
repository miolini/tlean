---- MODULE OleanLoaderSafety_Mutant ----
EXTENDS Naturals

CONSTANTS MaxPtrs

VARIABLES phase, version, ptrCount, allInBounds, countsMatch, constLoaded

vars == <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded>>

Init ==
  /\ phase = "Init"
  /\ version \in {2, 4}
  /\ ptrCount = 0
  /\ allInBounds = TRUE
  /\ countsMatch = FALSE
  /\ constLoaded = 0

MutantUncheckedDeref ==
  /\ phase = "Header"
  /\ allInBounds' = FALSE
  /\ ptrCount' = ptrCount + 1
  /\ phase' = "Root"
  /\ UNCHANGED <<version, countsMatch, constLoaded>>

Next ==
  \/ (phase = "Init" /\ phase' = "Header" /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded>>)
  \/ MutantUncheckedDeref
  \/ UNCHANGED vars

TypeOK ==
  /\ phase \in {"Init", "Header", "Root", "Arrays", "Done", "Error"}
  /\ version \in {2, 4}
  /\ ptrCount \in 0..MaxPtrs
  /\ allInBounds \in BOOLEAN
  /\ countsMatch \in BOOLEAN
  /\ constLoaded \in 0..MaxPtrs

HeaderValidBeforeDeref == (ptrCount > 0) => (phase /= "Init")
NoOutOfBoundsDeref == allInBounds = TRUE
ConstArrayParity == (phase \in {"Arrays", "Done"}) => (countsMatch = TRUE)
====
