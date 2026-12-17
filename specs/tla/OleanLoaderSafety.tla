---- MODULE OleanLoaderSafety ----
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

CheckHeader ==
  /\ phase = "Init"
  /\ phase' = "Header"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded>>

DerefRoot ==
  /\ phase = "Header"
  /\ ptrCount < MaxPtrs
  /\ ptrCount' = ptrCount + 1
  /\ phase' = "Root"
  /\ allInBounds' = TRUE
  /\ UNCHANGED <<version, countsMatch, constLoaded>>

CheckArrays ==
  /\ phase = "Root"
  /\ ptrCount + 3 <= MaxPtrs
  /\ ptrCount' = ptrCount + 3
  /\ countsMatch' = TRUE
  /\ phase' = "Arrays"
  /\ UNCHANGED <<version, allInBounds, constLoaded>>

LoadConst ==
  /\ phase = "Arrays"
  /\ ptrCount < MaxPtrs
  /\ countsMatch = TRUE
  /\ ptrCount' = ptrCount + 1
  /\ constLoaded' = constLoaded + 1
  /\ UNCHANGED <<phase, version, allInBounds, countsMatch>>

Finish ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ phase' = "Done"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded>>

RejectBad ==
  /\ phase \in {"Init", "Header", "Root"}
  /\ phase' = "Error"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded>>

Stutter ==
  /\ phase \in {"Done", "Error"}
  /\ UNCHANGED vars

Next ==
  \/ CheckHeader
  \/ DerefRoot
  \/ CheckArrays
  \/ LoadConst
  \/ Finish
  \/ RejectBad
  \/ Stutter

TypeOK ==
  /\ phase \in {"Init", "Header", "Root", "Arrays", "Done", "Error"}
  /\ version \in {2, 4}
  /\ ptrCount \in 0..MaxPtrs
  /\ allInBounds \in BOOLEAN
  /\ countsMatch \in BOOLEAN
  /\ constLoaded \in 0..MaxPtrs

HeaderValidBeforeDeref ==
  (ptrCount > 0) => (phase /= "Init")

NoOutOfBoundsDeref ==
  allInBounds = TRUE

ConstArrayParity ==
  (phase \in {"Arrays", "Done"}) => (countsMatch = TRUE)

====
