-------------------------- MODULE StreamRelease --------------------------
EXTENDS Naturals

\* Split Committed/Scratch arena release protocol:
\* Committed nodes occupy 1..(Mark-1) monotonically and are never rewound.
\* Scratch nodes occupy Mark..(Mark+1) and persist across normal declarations
\* until either the scratch watermark is reached (Release) or a global builtin
\* registration bumps epochs (BuiltinBump).
\* Open-term binders use an increasing stamp supply (high).
\* Two-epoch mode: root >= 2, Perm = 1 for closed committed entries (keyId < Mark /\ resId < Mark /\ binder = 0 /\ ~hasFVar).
\* Release/BuiltinBump advances root in O(1) without table scans; Perm = 1 entries survive while scratch/open entries are invalidated.
\* Mutant (ReuseBinder = TRUE) allows Perm = 1 on scratch/open entries, violating NoReleasedHit.
CONSTANTS Limit, Rounds, Mark, ReuseBinder
VARIABLES round, high, root, binder, commitNext, endAt, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar
vars == <<round, high, root, binder, commitNext, endAt, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>
Perm == 1
Stamp == IF binder = 0 THEN root ELSE binder
Advance(n) == IF n < Limit THEN n+1 ELSE Limit

Init ==
  /\ round = 0 /\ high = 2 /\ root = 2 /\ binder = 0 /\ commitNext = 1 /\ endAt = Mark
  /\ saved = Limit /\ owner = 0 /\ scope = 0
  /\ keyId = Mark - 1 /\ resId = Mark - 1 /\ committed = FALSE
  /\ hasFVar = FALSE /\ keyHasFVar = FALSE
CommitDecl ==
  /\ commitNext < Mark /\ binder = 0
  /\ commitNext' = commitNext + 1
  /\ UNCHANGED <<round, high, root, binder, endAt, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>
Allocate ==
  /\ endAt = Mark /\ endAt' = Mark+1
  /\ UNCHANGED <<round, high, root, binder, commitNext, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>
Push ==
  /\ binder = 0 /\ high < Limit
  /\ binder' = Advance(high) /\ high' = Advance(high)
  /\ UNCHANGED <<round, root, commitNext, endAt, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>
Pop ==
  /\ binder > 0 /\ binder' = 0
  /\ UNCHANGED <<round, high, root, commitNext, endAt, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>
Remember ==
  /\ endAt > Mark /\ Stamp < Limit
  /\ \E k \in {Mark - 1, Mark}, r \in {Mark - 1, Mark}, hf \in BOOLEAN :
       /\ keyId' = k /\ resId' = r /\ hasFVar' = hf /\ keyHasFVar' = hf
       /\ saved' = (IF binder = 0 /\ k < Mark /\ r < Mark /\ ~hf THEN 1 ELSE (IF ReuseBinder THEN 1 ELSE Stamp))
       /\ owner' = round /\ scope' = binder
       /\ committed' = (IF binder = 0 /\ k < Mark /\ r < Mark /\ ~hf THEN TRUE ELSE FALSE)
  /\ UNCHANGED <<round, high, root, binder, commitNext, endAt>>
Release ==
  /\ endAt > Mark /\ binder = 0 /\ round < Rounds
  /\ round' = round + 1 /\ endAt' = Mark
  /\ root' = Advance(high)
  /\ high' = Advance(Advance(high))
  /\ UNCHANGED <<binder, commitNext, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>
BuiltinBump ==
  /\ binder = 0 /\ round < Rounds
  /\ round' = round + 1
  /\ root' = Advance(high)
  /\ high' = Advance(Advance(high))
  /\ UNCHANGED <<binder, commitNext, endAt, saved, owner, scope, keyId, resId, committed, hasFVar, keyHasFVar>>

Next == CommitDecl \/ Allocate \/ Push \/ Pop \/ Remember \/ Release \/ BuiltinBump \/ UNCHANGED vars
Hit == endAt > Mark /\ Stamp < Limit /\ (saved = Perm \/ Stamp = saved)
Bounds ==
  /\ round \in 0..Rounds /\ 0 < Mark /\ commitNext \in 1..Mark /\ endAt \in Mark..(Mark+1)
  /\ commitNext <= endAt
  /\ root <= high /\ binder <= high /\ high <= Limit
  /\ owner <= round /\ saved <= Limit /\ scope <= Limit
  /\ keyId \in {Mark - 1, Mark} /\ resId \in {Mark - 1, Mark}
  /\ committed \in BOOLEAN /\ hasFVar \in BOOLEAN /\ keyHasFVar \in BOOLEAN
NoReleasedHit == Hit => owner = round \/ (keyId < Mark /\ resId < Mark /\ scope = 0 /\ ~keyHasFVar)
NoRevival == root = Limit => ~Hit
CommittedPreserved == committed => (saved = Perm /\ keyId < Mark /\ resId < Mark /\ scope = 0 /\ ~keyHasFVar)
=========================================================================
