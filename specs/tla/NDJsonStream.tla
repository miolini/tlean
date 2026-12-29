--------------------------- MODULE NDJsonStream ---------------------------
EXTENDS Naturals

CONSTANTS MaxLines, MaxExpr, ClearOnSuccess
VARIABLES line, header, exprs, checked, failed, sawBad, accepted, done, marker, phase
vars == <<line, header, exprs, checked, failed, sawBad, accepted, done, marker, phase>>

Init ==
  /\ line = 0 /\ exprs = 0 /\ checked = 0
  /\ header = FALSE /\ failed = FALSE /\ sawBad = FALSE
  /\ accepted = FALSE /\ done = FALSE /\ marker = FALSE /\ phase = 0

ReadHeader ==
  /\ ~done /\ line = 0
  /\ line' = 1 /\ header' = TRUE
  /\ UNCHANGED <<exprs, checked, failed, sawBad, accepted, done, marker, phase>>

ReadExpr ==
  /\ ~done /\ phase = 0 /\ header /\ line < MaxLines /\ exprs < MaxExpr
  /\ line' = line + 1 /\ exprs' = exprs + 1
  /\ UNCHANGED <<header, checked, failed, sawBad, accepted, done, marker, phase>>

ReadDecl(id, valid) ==
  /\ ~done /\ phase = 0 /\ header /\ line < MaxLines
  /\ id \in 0..MaxExpr /\ valid \in BOOLEAN
  /\ line' = line + 1
  /\ failed' = IF valid /\ id < exprs THEN (failed /\ ~ClearOnSuccess) ELSE TRUE
  /\ sawBad' = (sawBad \/ ~valid \/ id >= exprs)
  /\ checked' = IF valid /\ id < exprs /\ ~failed THEN checked + 1 ELSE checked
  /\ UNCHANGED <<header, exprs, accepted, done, marker, phase>>

\* An unused placeholder is metadata. It cannot establish a declaration,
\* be repeated, or supply a term. Any reference is a BadLine.
ReadMarker ==
  /\ ~done /\ phase = 0 /\ header /\ line < MaxLines /\ exprs > 0
  /\ line' = line + 1 /\ marker' = TRUE
  /\ failed' = (failed \/ marker) /\ sawBad' = (sawBad \/ marker)
  /\ UNCHANGED <<header, exprs, checked, accepted, done, phase>>

BadLine ==
  /\ ~done /\ phase = 0 /\ line < MaxLines
  /\ line' = line + 1 /\ failed' = TRUE /\ sawBad' = TRUE
  /\ UNCHANGED <<header, exprs, checked, accepted, done, marker, phase>>

\* 1 = type headers, 2 = checked constructors, 3 = private rules.
\* Only publication can increment the declaration count.
OpenGroup ==
  /\ ~done /\ phase = 0 /\ header /\ ~failed /\ line < MaxLines /\ exprs > 0
  /\ line' = line + 1 /\ phase' = 1
  /\ UNCHANGED <<header, exprs, checked, failed, sawBad, accepted, done, marker>>

Advance ==
  /\ ~done /\ phase \in 1..2 /\ phase' = phase + 1
  /\ UNCHANGED <<line, header, exprs, checked, failed, sawBad, accepted, done, marker>>

RejectGroup ==
  /\ ~done /\ phase > 0 /\ phase' = 0 /\ failed' = TRUE /\ sawBad' = TRUE
  /\ UNCHANGED <<line, header, exprs, checked, accepted, done, marker>>

PublishGroup ==
  /\ ~done /\ phase = 3 /\ phase' = 0 /\ checked' = checked + 1
  /\ UNCHANGED <<line, header, exprs, failed, sawBad, accepted, done, marker>>

Finish ==
  /\ ~done /\ phase = 0 /\ done' = TRUE
  /\ accepted' = (header /\ ~failed /\ checked > 0)
  /\ UNCHANGED <<line, header, exprs, checked, failed, sawBad, marker, phase>>

Next ==
  \/ ReadHeader
  \/ ReadExpr
  \/ ReadMarker
  \/ \E i \in 0..MaxExpr, ok \in BOOLEAN : ReadDecl(i, ok)
  \/ OpenGroup
  \/ Advance
  \/ RejectGroup
  \/ PublishGroup
  \/ BadLine
  \/ Finish
  \/ done /\ UNCHANGED vars

Bounds == phase \in 0..3 /\ line \in 0..MaxLines /\ exprs \in 0..MaxExpr /\ checked \in 0..line
Acceptance == accepted => phase = 0 /\ done /\ header /\ checked > 0 /\ ~sawBad
=============================================================================
