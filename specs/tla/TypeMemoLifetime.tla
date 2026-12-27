---- MODULE TypeMemoLifetime ----
EXTENDS Naturals
CONSTANTS Radix, SkipAdvance
VARIABLES epoch, actual, word, warm
vars == <<epoch, actual, word, warm>>
Ids == 1..(Radix - 1)
Init ==
  /\ epoch = 0 /\ actual \in Ids /\ word = 0 /\ warm = FALSE
Store ==
  /\ epoch < Radix
  /\ word' = epoch * Radix + actual
  /\ warm' = TRUE
  /\ UNCHANGED <<epoch, actual>>
\* A mark or forwarding pointer is untagged. The same expression slot can
\* now have a different type, even if its old type ID is still in bounds.
Release ==
  /\ epoch' = IF SkipAdvance \/ epoch = Radix THEN epoch ELSE epoch + 1
  /\ actual' \in Ids
  /\ word' \in ({word} \cup (0..(Radix - 1)))
  /\ warm' = FALSE
Next == Store \/ Release
Spec == Init /\ [][Next]_vars
Hit == epoch < Radix /\ word \div Radix = epoch /\ word % Radix \in Ids
Bounds == epoch \in 0..Radix /\ actual \in Ids /\ word \in 0..(Radix * Radix - 1)
NoStaleHit == Hit => warm /\ word % Radix = actual
WarmHit == warm => Hit
Disabled == epoch = Radix => ~Hit
====
