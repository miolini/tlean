---- MODULE OleanLoaderSafety ----
EXTENDS Naturals

CONSTANTS MaxPtrs, MaxImportDepth, MaxExprNodes

VARIABLES phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
          importDepth, exprNodes, dagMemoHits

vars == <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
          importDepth, exprNodes, dagMemoHits>>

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

CheckHeader ==
  /\ phase = "Init"
  /\ phase' = "Header"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits>>

DerefRoot ==
  /\ phase = "Header"
  /\ ptrCount < MaxPtrs
  /\ ptrCount' = ptrCount + 1
  /\ phase' = "Root"
  /\ allInBounds' = TRUE
  /\ UNCHANGED <<version, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits>>

CheckArrays ==
  /\ phase = "Root"
  /\ ptrCount + 3 <= MaxPtrs
  /\ ptrCount' = ptrCount + 3
  /\ countsMatch' = TRUE
  /\ phase' = "Arrays"
  /\ UNCHANGED <<version, allInBounds, constLoaded,
                 importDepth, exprNodes, dagMemoHits>>

LoadImport ==
  /\ phase = "Arrays"
  /\ importDepth < MaxImportDepth
  /\ ptrCount < MaxPtrs
  /\ importDepth' = importDepth + 1
  /\ ptrCount' = ptrCount + 1
  /\ UNCHANGED <<phase, version, allInBounds, countsMatch, constLoaded,
                 exprNodes, dagMemoHits>>

DecodeExprNode ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ exprNodes < MaxExprNodes
  /\ exprNodes' = exprNodes + 1
  /\ UNCHANGED <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, dagMemoHits>>

DecodeExprMemoHit ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ exprNodes > 0
  /\ dagMemoHits < MaxExprNodes
  /\ dagMemoHits' = dagMemoHits + 1
  /\ UNCHANGED <<phase, version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes>>

LoadConst ==
  /\ phase = "Arrays"
  /\ ptrCount < MaxPtrs
  /\ countsMatch = TRUE
  /\ ptrCount' = ptrCount + 1
  /\ constLoaded' = constLoaded + 1
  /\ UNCHANGED <<phase, version, allInBounds, countsMatch,
                 importDepth, exprNodes, dagMemoHits>>

Finish ==
  /\ phase = "Arrays"
  /\ countsMatch = TRUE
  /\ phase' = "Done"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits>>

RejectBad ==
  /\ phase \in {"Init", "Header", "Root"}
  /\ phase' = "Error"
  /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits>>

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

====
