---- MODULE InstanceHeadSafety ----
EXTENDS Naturals
CONSTANTS TypeCount, MaxHead, DropReset
VARIABLES ty, current, key, code, answer
vars == <<ty, current, key, code, answer>>
Types == 1..TypeCount
Heads == 0..MaxHead
Init ==
  /\ ty = 0 /\ current = 0 /\ key = 0 /\ code = 0 /\ answer = 0
\* One registry slot. An arena index may name a new type after reuse.
Register ==
  \E t \in Types, h \in Heads :
    /\ ty' = t /\ current' = h
    /\ key' = IF DropReset THEN key ELSE 0
    /\ code' = IF DropReset THEN code ELSE 0
    /\ answer' = 0
\* The absent code is zero. Class head zero (a wildcard) is encoded as one.
Read ==
  /\ ty # 0
  /\ UNCHANGED <<ty, current>>
  /\ key' = ty
  /\ code' = IF key = ty /\ code # 0 THEN code ELSE current + 1
  /\ answer' = code'
Fail ==
  /\ ty # 0
  /\ UNCHANGED <<ty, current, key, code>>
  /\ answer' = 0
Next == Register \/ Read \/ Fail
Spec == Init /\ [][Next]_vars
InBounds == ty \in 0..TypeCount /\ current \in Heads /\
            key \in 0..TypeCount /\ code \in 0..(MaxHead + 1) /\
            answer \in 0..(MaxHead + 1)
NoStaleHead == key # ty \/ code = 0 \/ code = current + 1
CorrectAnswer == answer = 0 \/ answer = current + 1
====
