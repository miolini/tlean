---- MODULE OleanLoaderSafety ----
EXTENDS Naturals

CONSTANTS MaxPtrs, MaxImportDepth, MaxExprNodes

VARIABLES phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
          importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount

vars == <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
          importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

Init ==
  /\ phase = "Init"
  /\ version \in {2, 4}
  /\ ptrCount = 0
  /\ allInBounds = TRUE
  /\ countsMatch = FALSE
  /\ constLoaded = 0
  /\ importDepth = 0
  /\ exprNodes = 0
  /\ dagMemoHits = 0
  /\ verifyMode \in BOOLEAN
  /\ thmDecoded = 0
  /\ impHTCount = 0

CheckHeader ==
  /\ phase = "Init"
  /\ phase' = "Header"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

DerefRoot ==
  /\ phase = "Header"
  /\ ptrCount < MaxPtrs
  /\ ptrCount' = ptrCount + 1
  /\ phase' = "Root"
  /\ allInBounds' = TRUE
  /\ UNCHANGED <<version, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

CheckArrays ==
  /\ phase = "Root"
  /\ ptrCount + 3 <= MaxPtrs
  /\ ptrCount' = ptrCount + 3
  /\ countsMatch' = TRUE
  /\ phase' = "Arrays"
  /\ UNCHANGED <<version, allInBounds, constLoaded,
                 importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

LoadImport ==
  /\ phase = "Arrays"
  /\ importDepth < MaxImportDepth
  /\ impHTCount < MaxPtrs
  /\ ptrCount < MaxPtrs
  /\ importDepth' = importDepth + 1
  /\ impHTCount' = impHTCount + 1
  /\ ptrCount' = ptrCount + 1
  /\ UNCHANGED <<phase, version, allInBounds, countsMatch, constLoaded,
                 exprNodes, dagMemoHits, verifyMode, thmDecoded>>

DecodeExprNode ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ exprNodes < MaxExprNodes
  /\ exprNodes' = exprNodes + 1
  /\ UNCHANGED <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

DecodeExprMemoHit ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ exprNodes > 0
  /\ dagMemoHits < MaxExprNodes
  /\ dagMemoHits' = dagMemoHits + 1
  /\ UNCHANGED <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, verifyMode, thmDecoded, impHTCount>>

LoadConst ==
  /\ phase = "Arrays"
  /\ ptrCount < MaxPtrs
  /\ countsMatch = TRUE
  /\ ptrCount' = ptrCount + 1
  /\ constLoaded' = constLoaded + 1
  /\ thmDecoded' = IF verifyMode THEN thmDecoded + 1 ELSE thmDecoded
  /\ UNCHANGED <<phase, version, allInBounds, countsMatch,
                 importDepth, exprNodes, dagMemoHits, verifyMode, impHTCount>>

LoadOpaqueThm ==
  /\ phase = "Arrays"
  /\ verifyMode = FALSE
  /\ ptrCount < MaxPtrs
  /\ countsMatch = TRUE
  /\ ptrCount' = ptrCount + 1
  /\ constLoaded' = constLoaded + 1
  /\ UNCHANGED <<phase, version, allInBounds, countsMatch,
                 importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

Finish ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ phase' = "Done"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

RejectBad ==
  /\ phase \in {"Init", "Header", "Root"}
  /\ phase' = "Error"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits, verifyMode, thmDecoded, impHTCount>>

Stutter ==
  /\ phase \in {"Done", "Error"}
  /\ UNCHANGED vars

Next ==
  \/ CheckHeader
  \/ DerefRoot
  \/ CheckArrays
  \/ LoadImport
  \/ DecodeExprNode
  \/ DecodeExprMemoHit
  \/ LoadConst
  \/ LoadOpaqueThm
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
  /\ importDepth \in 0..MaxImportDepth
  /\ exprNodes \in 0..MaxExprNodes
  /\ dagMemoHits \in 0..MaxExprNodes
  /\ verifyMode \in BOOLEAN
  /\ thmDecoded \in 0..MaxPtrs
  /\ impHTCount \in 0..MaxPtrs

HeaderValidBeforeDeref ==
  (ptrCount > 0) => (phase /= "Init")

NoOutOfBoundsDeref ==
  allInBounds = TRUE

ConstArrayParity ==
  (phase \in {"Arrays", "Done"}) => (countsMatch = TRUE)

ImportDepthBounded ==
  importDepth <= MaxImportDepth

ExprNodesBounded ==
  exprNodes <= MaxExprNodes

OpaqueThmSkipped ==
  (verifyMode = FALSE) => (thmDecoded = 0)

ImportHTConsistent ==
  impHTCount >= importDepth

====
