-------------------------- MODULE StreamRelease --------------------------
EXTENDS Naturals

\* Input nodes occupy 1..(Mark-1). Scratch uses Mark after each commit.
\* Open-term binders use an increasing stamp supply (high).
\* Closed committed entries (keyId < Mark /\ resId < Mark) preserve root across Release,
\* while entries referencing scratch IDs (keyId >= Mark \/ resId >= Mark) are scrubbed on Release.
CONSTANTS Limit, Rounds, Mark, ReuseBinder
VARIABLES round, high, root, binder, endAt, saved, owner, scope, keyId, resId, committed
vars == <<round, high, root, binder, endAt, saved, owner, scope, keyId, resId, committed>>
Stamp == IF binder = 0 THEN root ELSE binder
Advance(n) == IF n < Limit THEN n+1 ELSE Limit

Init ==
  /\ round = 0 /\ high = 0 /\ root = 0 /\ binder = 0 /\ endAt = Mark
  /\ saved = Limit /\ owner = 0 /\ scope = 0
  /\ keyId = Mark - 1 /\ resId = Mark - 1 /\ committed = FALSE
Allocate ==
  /\ endAt = Mark /\ endAt' = Mark+1
  /\ UNCHANGED <<round, high, root, binder, saved, owner, scope, keyId, resId, committed>>
Push ==
  /\ binder = 0 /\ high < Limit
  /\ binder' = Advance(high) /\ high' = Advance(high)
  /\ UNCHANGED <<round, root, endAt, saved, owner, scope, keyId, resId, committed>>
Pop ==
  /\ binder > 0 /\ binder' = 0
  /\ UNCHANGED <<round, high, root, endAt, saved, owner, scope, keyId, resId, committed>>
Remember ==
  /\ endAt > Mark /\ Stamp < Limit
  /\ \E k \in {Mark - 1, Mark}, r \in {Mark - 1, Mark} :
       /\ keyId' = k /\ resId' = r
       /\ saved' = Stamp /\ owner' = round /\ scope' = binder
       /\ committed' = (IF binder = 0 /\ k < Mark /\ r < Mark THEN TRUE ELSE committed)
  /\ UNCHANGED <<round, high, root, binder, endAt>>
Release ==
  /\ endAt > Mark /\ binder = 0 /\ round < Rounds
  /\ round' = round + 1 /\ endAt' = Mark
  /\ high' = Advance(high)
  /\ root' = IF ReuseBinder THEN Advance(root) ELSE root
  /\ saved' = IF keyId >= Mark \/ resId >= Mark THEN Limit ELSE saved
  /\ UNCHANGED <<binder, owner, scope, keyId, resId, committed>>

Next == Allocate \/ Push \/ Pop \/ Remember \/ Release \/ UNCHANGED vars
Hit == endAt > Mark /\ Stamp < Limit /\ Stamp = saved
Bounds ==
  /\ round \in 0..Rounds /\ 0 < Mark /\ endAt \in Mark..(Mark+1)
  /\ root <= high /\ binder <= high /\ high <= Limit
  /\ owner <= round /\ saved <= Limit /\ scope <= Limit
  /\ keyId \in {Mark - 1, Mark} /\ resId \in {Mark - 1, Mark}
  /\ committed \in BOOLEAN
NoReleasedHit == Hit => owner = round \/ (keyId < Mark /\ resId < Mark /\ scope = 0)
NoRevival == root = Limit => ~Hit
CommittedPreserved == committed => root = 0
=========================================================================
