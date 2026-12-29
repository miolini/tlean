-------------------------- MODULE StreamRelease --------------------------
EXTENDS Naturals

\* Input nodes occupy 1..(Mark-1). Scratch uses Mark after each commit.
\* Open-term binders use an increasing stamp supply (high).
\* Closed committed entries (< Mark, with value < Mark) preserve root across Release,
\* while scratch closed entries (in [Mark, stop)) are cleared on Release.
CONSTANTS Limit, Rounds, Mark, ReuseBinder
VARIABLES round, high, root, binder, endAt, saved, owner, scope, committed
vars == <<round, high, root, binder, endAt, saved, owner, scope, committed>>
Stamp == IF binder = 0 THEN root ELSE binder
Advance(n) == IF n < Limit THEN n+1 ELSE Limit

Init ==
  /\ round = 0 /\ high = 0 /\ root = 0 /\ binder = 0 /\ endAt = Mark
  /\ saved = Limit /\ owner = 0 /\ scope = 0 /\ committed = FALSE
Allocate ==
  /\ endAt = Mark /\ endAt' = Mark+1
  /\ UNCHANGED <<round, high, root, binder, saved, owner, scope, committed>>
Push ==
  /\ binder = 0 /\ high < Limit
  /\ binder' = Advance(high) /\ high' = Advance(high)
  /\ UNCHANGED <<round, root, endAt, saved, owner, scope, committed>>
Pop ==
  /\ binder > 0 /\ binder' = 0
  /\ UNCHANGED <<round, high, root, endAt, saved, owner, scope, committed>>
Remember ==
  /\ endAt > Mark /\ Stamp < Limit
  /\ saved' = Stamp /\ owner' = round /\ scope' = binder
  /\ committed' = (IF binder = 0 THEN TRUE ELSE committed)
  /\ UNCHANGED <<round, high, root, binder, endAt>>
Release ==
  /\ endAt > Mark /\ binder = 0 /\ round < Rounds
  /\ round' = round + 1 /\ endAt' = Mark
  /\ high' = Advance(high)
  /\ root' = IF ReuseBinder THEN Advance(root) ELSE root
  /\ saved' = IF scope = 0 THEN Limit ELSE saved
  /\ UNCHANGED <<binder, owner, scope, committed>>

Next == Allocate \/ Push \/ Pop \/ Remember \/ Release \/ UNCHANGED vars
Hit == endAt > Mark /\ Stamp < Limit /\ Stamp = saved
Bounds ==
  /\ round \in 0..Rounds /\ 0 < Mark /\ endAt \in Mark..(Mark+1)
  /\ root <= high /\ binder <= high /\ high <= Limit
  /\ owner <= round /\ saved <= Limit /\ scope <= Limit
  /\ committed \in BOOLEAN
NoReleasedHit == Hit => owner = round /\ scope = binder
NoRevival == root = Limit => ~Hit
CommittedPreserved == committed => root = 0
=========================================================================
