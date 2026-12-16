---- MODULE InductiveKernelSafety ----
EXTENDS Integers, FiniteSets

CONSTANTS MaxInds

VARIABLES inds, ctors, recs, largeElim, posChecked, quotReady

IndIds == 1..MaxInds

\* Ind 1 = Or-like Prop inductive (2 ctors); Ind 2 = False-like Prop inductive (0 ctors)
CtorCount(i) == IF i = 1 THEN 2 ELSE 0

TypeOK ==
    /\ inds \subseteq IndIds
    /\ ctors \subseteq IndIds
    /\ recs \subseteq IndIds
    /\ largeElim \in [IndIds -> BOOLEAN]
    /\ posChecked \subseteq IndIds
    /\ quotReady \in BOOLEAN

CtorRequiresInd ==
    ctors \subseteq inds

RecRequiresCtor ==
    recs \subseteq ctors

IndRequiresPositivity ==
    inds \subseteq posChecked

NoUnsoundLargeElim ==
    \A i \in recs : largeElim[i] => (CtorCount(i) <= 1)

Init ==
    /\ inds = {}
    /\ ctors = {}
    /\ recs = {}
    /\ largeElim = [i \in IndIds |-> FALSE]
    /\ posChecked = {}
    /\ quotReady = FALSE

PassPositivity(i) ==
    /\ i \in IndIds
    /\ ~(i \in posChecked)
    /\ posChecked' = posChecked \cup {i}
    /\ UNCHANGED <<inds, ctors, recs, largeElim, quotReady>>

AddInd(i) ==
    /\ i \in posChecked
    /\ ~(i \in inds)
    /\ inds' = inds \cup {i}
    /\ UNCHANGED <<ctors, recs, largeElim, posChecked, quotReady>>

AddCtors(i) ==
    /\ i \in inds
    /\ ~(i \in ctors)
    /\ ctors' = ctors \cup {i}
    /\ UNCHANGED <<inds, recs, largeElim, posChecked, quotReady>>

AddRec(i, allowLarge) ==
    /\ i \in ctors
    /\ ~(i \in recs)
    /\ allowLarge \in BOOLEAN
    /\ allowLarge => (CtorCount(i) <= 1)
    /\ recs' = recs \cup {i}
    /\ largeElim' = [largeElim EXCEPT ![i] = allowLarge]
    /\ UNCHANGED <<inds, ctors, posChecked, quotReady>>

InitQuot ==
    /\ ~quotReady
    /\ quotReady' = TRUE
    /\ UNCHANGED <<inds, ctors, recs, largeElim, posChecked>>

Done ==
    /\ recs = IndIds
    /\ quotReady
    /\ UNCHANGED <<inds, ctors, recs, largeElim, posChecked, quotReady>>

Next ==
    \/ (\E i \in IndIds : PassPositivity(i) \/ AddInd(i) \/ AddCtors(i))
    \/ (\E i \in IndIds, allowLarge \in BOOLEAN : AddRec(i, allowLarge))
    \/ InitQuot
    \/ Done

Spec == Init /\ [][Next]_<<inds, ctors, recs, largeElim, posChecked, quotReady>>

====
