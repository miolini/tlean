---- MODULE OleanLoaderSafety_Mutant ----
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

MutantUncheckedDeref ==
  /\ phase = "Header"
  /\ allInBounds' = FALSE
  /\ ptrCount' = ptrCount + 1
  /\ phase' = "Root"
  /\ UNCHANGED <<version, countsMatch, constLoaded,
                 importDepth, exprNodes, dagMemoHits>>

Next ==
  \/ (phase = "Init" /\ phase' = "Header" /\ UNCHANGED <<version, ptrCount, allInBounds, countsMatch, constLoaded, importDepth, exprNodes, dagMemoHits>>)
  \/ MutantUncheckedDeref
  \/ UNCHANGED vars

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

HeaderValidBeforeDeref == (ptrCount > 0) => (phase /= "Init")
NoOutOfBoundsDeref == allInBounds = TRUE
ConstArrayParity == (phase \in {"Arrays", "Done"}) => (countsMatch = TRUE)
ImportDepthBounded == importDepth <= MaxImportDepth
ExprNodesBounded == exprNodes <= MaxExprNodes
====
