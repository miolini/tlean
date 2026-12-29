--------------------------- MODULE NDJsonBuffer ---------------------------
EXTENDS Naturals

\* Finite model of file reads after the opening brace. The buffer may
\* return a short block. An I/O error never reports a complete stream.
CONSTANTS MaxBytes, ChunkSize, DropLast
VARIABLES total, fetched, pos, count, delivered, failed, done
vars == <<total, fetched, pos, count, delivered, failed, done>>

Init ==
  /\ total \in 0..MaxBytes
  /\ fetched = 0 /\ pos = 0 /\ count = 0 /\ delivered = 0
  /\ failed = FALSE /\ done = FALSE

Refill(n) ==
  /\ ~done /\ pos = count /\ fetched + n <= total
  /\ fetched' = fetched + n /\ pos' = 0
  /\ count' = IF DropLast THEN n - 1 ELSE n
  /\ UNCHANGED <<total, delivered, failed, done>>

\* The eight-byte branch leaves one byte for the scalar transition.
Take(n) ==
  /\ ~done /\ pos < count /\ (n = 1 \/ (n = 8 /\ pos + n < count))
  /\ pos' = pos + n /\ delivered' = delivered + n
  /\ UNCHANGED <<total, fetched, count, failed, done>>

End(error) ==
  /\ ~done /\ pos = count /\ (error \/ fetched = total)
  /\ failed' = error /\ done' = TRUE
  /\ UNCHANGED <<total, fetched, pos, count, delivered>>

Next ==
  \/ \E n \in 1..ChunkSize : Refill(n)
  \/ Take(1)
  \/ Take(8)
  \/ \E err \in BOOLEAN : End(err)
  \/ done /\ UNCHANGED vars

Bounds == pos <= count /\ count <= ChunkSize /\ delivered <= fetched /\ fetched <= total
NoByteLost == delivered + count = fetched + pos
Complete == (done /\ ~failed) => delivered = total
=============================================================================
