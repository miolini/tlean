--------------------------- MODULE NDJsonStream ---------------------------
EXTENDS Naturals

CONSTANTS MaxLines, MaxExpr, ClearOnSuccess
VARIABLES line, header, exprs, checked, failed, sawBad, accepted, done
vars == <<line, header, exprs, checked, failed, sawBad, accepted, done>>

Init ==
  /\ line = 0 /\ exprs = 0 /\ checked = 0
  /\ header = FALSE /\ failed = FALSE /\ sawBad = FALSE
  /\ accepted = FALSE /\ done = FALSE

ReadHeader ==
  /\ ~done /\ line = 0
  /\ line' = 1 /\ header' = TRUE
  /\ UNCHANGED <<exprs, checked, failed, sawBad, accepted, done>>

ReadExpr ==
  /\ ~done /\ header /\ line < MaxLines /\ exprs < MaxExpr
  /\ line' = line + 1 /\ exprs' = exprs + 1
  /\ UNCHANGED <<header, checked, failed, sawBad, accepted, done>>

ReadDecl(id, valid) ==
  /\ ~done /\ header /\ line < MaxLines
  /\ id \in 0..MaxExpr /\ valid \in BOOLEAN
  /\ line' = line + 1
  /\ failed' = IF valid /\ id < exprs THEN (failed /\ ~ClearOnSuccess) ELSE TRUE
  /\ sawBad' = (sawBad \/ ~valid \/ id >= exprs)
  /\ checked' = IF valid /\ id < exprs /\ ~failed THEN checked + 1 ELSE checked
  /\ UNCHANGED <<header, exprs, accepted, done>>

BadLine ==
  /\ ~done /\ line < MaxLines
  /\ line' = line + 1 /\ failed' = TRUE /\ sawBad' = TRUE
  /\ UNCHANGED <<header, exprs, checked, accepted, done>>

Finish ==
  /\ ~done /\ done' = TRUE
  /\ accepted' = (header /\ ~failed /\ checked > 0)
  /\ UNCHANGED <<line, header, exprs, checked, failed, sawBad>>

Next ==
  \/ ReadHeader
  \/ ReadExpr
  \/ \E i \in 0..MaxExpr, ok \in BOOLEAN : ReadDecl(i, ok)
  \/ BadLine
  \/ Finish
  \/ done /\ UNCHANGED vars

Bounds == line \in 0..MaxLines /\ exprs \in 0..MaxExpr /\ checked \in 0..line
Acceptance == accepted => done /\ header /\ checked > 0 /\ ~sawBad
=============================================================================
