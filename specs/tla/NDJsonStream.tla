--------------------------- MODULE NDJsonStream ---------------------------
EXTENDS Naturals

CONSTANTS MaxLines, MaxExpr, ClearOnSuccess
VARIABLES line, header, exprs, checked, failed, sawBad, accepted, done, marker
vars == <<line, header, exprs, checked, failed, sawBad, accepted, done, marker>>

Init ==
  /\ line = 0 /\ exprs = 0 /\ checked = 0
  /\ header = FALSE /\ failed = FALSE /\ sawBad = FALSE
  /\ accepted = FALSE /\ done = FALSE /\ marker = FALSE

ReadHeader ==
  /\ ~done /\ line = 0
  /\ line' = 1 /\ header' = TRUE
  /\ UNCHANGED <<exprs, checked, failed, sawBad, accepted, done, marker>>

ReadExpr ==
  /\ ~done /\ header /\ line < MaxLines /\ exprs < MaxExpr
  /\ line' = line + 1 /\ exprs' = exprs + 1
  /\ UNCHANGED <<header, checked, failed, sawBad, accepted, done, marker>>

ReadDecl(id, valid) ==
  /\ ~done /\ header /\ line < MaxLines
  /\ id \in 0..MaxExpr /\ valid \in BOOLEAN
  /\ line' = line + 1
  /\ failed' = IF valid /\ id < exprs THEN (failed /\ ~ClearOnSuccess) ELSE TRUE
  /\ sawBad' = (sawBad \/ ~valid \/ id >= exprs)
  /\ checked' = IF valid /\ id < exprs /\ ~failed THEN checked + 1 ELSE checked
  /\ UNCHANGED <<header, exprs, accepted, done, marker>>

\* An unused placeholder is metadata. It cannot establish a declaration,
\* be repeated, or supply a term. Any reference is a BadLine.
ReadMarker ==
  /\ ~done /\ header /\ line < MaxLines /\ exprs > 0
  /\ line' = line + 1 /\ marker' = TRUE
  /\ failed' = (failed \/ marker) /\ sawBad' = (sawBad \/ marker)
  /\ UNCHANGED <<header, exprs, checked, accepted, done>>

BadLine ==
  /\ ~done /\ line < MaxLines
  /\ line' = line + 1 /\ failed' = TRUE /\ sawBad' = TRUE
  /\ UNCHANGED <<header, exprs, checked, accepted, done, marker>>

Finish ==
  /\ ~done /\ done' = TRUE
  /\ accepted' = (header /\ ~failed /\ checked > 0)
  /\ UNCHANGED <<line, header, exprs, checked, failed, sawBad, marker>>

Next ==
  \/ ReadHeader
  \/ ReadExpr
  \/ ReadMarker
  \/ \E i \in 0..MaxExpr, ok \in BOOLEAN : ReadDecl(i, ok)
  \/ BadLine
  \/ Finish
  \/ done /\ UNCHANGED vars

Bounds == line \in 0..MaxLines /\ exprs \in 0..MaxExpr /\ checked \in 0..line
Acceptance == accepted => done /\ header /\ checked > 0 /\ ~sawBad
=============================================================================
