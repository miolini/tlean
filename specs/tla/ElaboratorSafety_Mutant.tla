---- MODULE ElaboratorSafety_Mutant ----
EXTENDS Naturals

CONSTANTS MaxMVar, MaxDepth

VARIABLES nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted

vars == <<nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted>>

Init ==
  /\ nmvar = 0
  /\ assigned = [i \in 1..MaxMVar |-> FALSE]
  /\ target = [i \in 1..MaxMVar |-> 0]
  /\ saveDepth = 0
  /\ savedNmvar = [d \in 1..MaxDepth |-> 0]
  /\ savedAssigned = [d \in 1..MaxDepth |-> [i \in 1..MaxMVar |-> FALSE]]
  /\ savedTarget = [d \in 1..MaxDepth |-> [i \in 1..MaxMVar |-> 0]]
  /\ submitted = FALSE

AllocMVar ==
  /\ ~submitted
  /\ nmvar < MaxMVar
  /\ nmvar' = nmvar + 1
  /\ assigned' = [assigned EXCEPT ![nmvar + 1] = FALSE]
  /\ target' = [target EXCEPT ![nmvar + 1] = 0]
  /\ UNCHANGED <<saveDepth, savedNmvar, savedAssigned, savedTarget, submitted>>

MutantUncheckedSubmit ==
  /\ ~submitted
  /\ nmvar > 0
  /\ submitted' = TRUE
  /\ UNCHANGED <<nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget>>

Next ==
  \/ AllocMVar
  \/ MutantUncheckedSubmit
  \/ UNCHANGED vars

TypeOK ==
  /\ nmvar \in 0..MaxMVar
  /\ assigned \in [1..MaxMVar -> BOOLEAN]
  /\ target \in [1..MaxMVar -> 0..MaxMVar]
  /\ saveDepth \in 0..MaxDepth
  /\ savedNmvar \in [1..MaxDepth -> 0..MaxMVar]
  /\ submitted \in BOOLEAN

NoCyclicMVar ==
  \A m \in 1..MaxMVar :
    ~assigned[m] \/ (target[m] /= m /\ (IF target[m] = 0 THEN TRUE ELSE (~assigned[target[m]] \/ target[target[m]] /= m)))

NoMVarEscapesToKernel ==
  submitted => (\A m \in 1..MaxMVar : (m <= nmvar => assigned[m]))

BacktrackSafe ==
  /\ saveDepth \in 0..MaxDepth
  /\ \A d \in 1..saveDepth : savedNmvar[d] <= nmvar

====
