-------------------------- MODULE StreamRelease --------------------------
EXTENDS Naturals

\* Input nodes occupy 1..(Mark-1). Scratch uses Mark after each commit.
\* The root and every temporary binder share one increasing stamp supply.
\* Using only the previous root on release could revive an old binder.
CONSTANTS Limit, Rounds, Mark, ReuseBinder
VARIABLES round, high, root, binder, endAt, saved, owner, scope
vars == <<round, high, root, binder, endAt, saved, owner, scope>>
Stamp == IF binder = 0 THEN root ELSE binder
Advance(n) == IF n < Limit THEN n+1 ELSE Limit

Init ==
  /\ round = 0 /\ high = 0 /\ root = 0 /\ binder = 0 /\ endAt = Mark
  /\ saved = Limit /\ owner = 0 /\ scope = 0
Allocate ==
  /\ endAt = Mark /\ endAt' = Mark+1
  /\ UNCHANGED <<round, high, root, binder, saved, owner, scope>>
Push ==
  /\ binder = 0 /\ high < Limit
  /\ binder' = Advance(high) /\ high' = Advance(high)
  /\ UNCHANGED <<round, root, endAt, saved, owner, scope>>
Pop ==
  /\ binder > 0 /\ binder' = 0
  /\ UNCHANGED <<round, high, root, endAt, saved, owner, scope>>
Remember ==
  /\ endAt > Mark /\ Stamp < Limit
  /\ saved' = Stamp /\ owner' = round /\ scope' = binder
  /\ UNCHANGED <<round, high, root, binder, endAt>>
Release ==
  /\ endAt > Mark /\ binder = 0 /\ round < Rounds
  /\ round' = round + 1 /\ endAt' = Mark
  /\ high' = Advance(high)
  /\ root' = IF ReuseBinder THEN Advance(root) ELSE Advance(high)
  /\ UNCHANGED <<binder, saved, owner, scope>>

Next == Allocate \/ Push \/ Pop \/ Remember \/ Release \/ UNCHANGED vars
Hit == endAt > Mark /\ Stamp < Limit /\ Stamp = saved
Bounds ==
  /\ round \in 0..Rounds /\ 0 < Mark /\ endAt \in Mark..(Mark+1)
  /\ root <= high /\ binder <= high /\ high <= Limit
  /\ owner <= round /\ saved <= Limit /\ scope <= Limit
NoReleasedHit == Hit => owner = round /\ scope = binder
NoRevival == root = Limit => ~Hit
=========================================================================
