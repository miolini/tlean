------------------------ MODULE ConversionContext ------------------------
EXTENDS Naturals

\* A context is identified by its last binder, whose identity is fresh
\* on each push. Popping restores the existing identity of the parent.
\* UseDepth models the old behavior. Limit is a disabled key.
CONSTANTS MaxDepth, MaxPushes, Limit, UseDepth
VARIABLES depth, pushes, slots, saved, key, valid, pending
vars == <<depth, pushes, slots, saved, key, valid, pending>>
Active == slots[depth] < Limit
Tag == IF UseDepth THEN depth ELSE slots[depth]

Init ==
  /\ depth = 0 /\ pushes = 0
  /\ slots = [i \in 0..MaxDepth |-> 0]
  /\ key = 0 /\ saved = 0 /\ valid = FALSE /\ pending = 0

Push ==
  /\ depth < MaxDepth /\ pushes < MaxPushes
  /\ depth' = depth + 1 /\ pushes' = pushes + 1
  /\ slots' = [slots EXCEPT ![depth+1] = pushes+1]
  /\ UNCHANGED <<saved, key, valid>>

Pop ==
  /\ depth > 0 /\ depth' = depth - 1
  /\ UNCHANGED <<slots, pushes, saved, key, valid>>

Remember ==
  /\ Active /\ key' = Tag /\ saved' = slots[depth] /\ valid' = TRUE
  /\ UNCHANGED <<depth, pushes, slots>>

Codomain ==
  /\ depth > 0 /\ pending' = slots[depth]
  /\ UNCHANGED <<depth, pushes, slots, saved, key, valid>>
Expose ==
  /\ pending > 0 /\ pending' = 0
  /\ UNCHANGED <<depth, pushes, slots, saved, key, valid>>
Next == IF pending > 0 THEN Expose ELSE
          Codomain \/ ((Push \/ Pop \/ Remember) /\ UNCHANGED pending) \/ UNCHANGED vars
Bounds ==
  /\ depth \in 0..MaxDepth /\ pushes \in 0..MaxPushes
  /\ slots[0] = 0 /\ saved <= pushes /\ key < Limit
  /\ (pending = 0 \/ (depth > 0 /\ slots[depth] = pending))
Hit == valid /\ Active /\ Tag = key
NoSiblingReuse == Hit => saved = slots[depth]
NoWrap == slots[depth] >= Limit => ~Hit
=============================================================================
