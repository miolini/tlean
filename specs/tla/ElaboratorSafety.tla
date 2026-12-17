---- MODULE ElaboratorSafety ----
EXTENDS Naturals

CONSTANTS MaxMVar, MaxDepth

VARIABLES nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted, parsePos, parseStuck

vars == <<nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted, parsePos, parseStuck>>

Init ==
  /\ nmvar = 0
  /\ assigned = [i \in 1..MaxMVar |-> FALSE]
  /\ target = [i \in 1..MaxMVar |-> 0]
  /\ saveDepth = 0
  /\ savedNmvar = [d \in 1..MaxDepth |-> 0]
  /\ savedAssigned = [d \in 1..MaxDepth |-> [i \in 1..MaxMVar |-> FALSE]]
  /\ savedTarget = [d \in 1..MaxDepth |-> [i \in 1..MaxMVar |-> 0]]
  /\ submitted = FALSE
  /\ parsePos = 0
  /\ parseStuck = FALSE

AllocMVar ==
  /\ ~submitted
  /\ nmvar < MaxMVar
  /\ nmvar' = nmvar + 1
  /\ assigned' = [assigned EXCEPT ![nmvar + 1] = FALSE]
  /\ target' = [target EXCEPT ![nmvar + 1] = 0]
  /\ UNCHANGED <<saveDepth, savedNmvar, savedAssigned, savedTarget, submitted, parsePos, parseStuck>>

AssignMVar(m, t) ==
  /\ ~submitted
  /\ m \in 1..nmvar
  /\ ~assigned[m]
  /\ t \in 0..nmvar
  /\ t /= m
  /\ IF t = 0 THEN TRUE ELSE target[t] /= m
  /\ assigned' = [assigned EXCEPT ![m] = TRUE]
  /\ target' = [target EXCEPT ![m] = t]
  /\ UNCHANGED <<nmvar, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted, parsePos, parseStuck>>

TryInstance ==
  /\ ~submitted
  /\ saveDepth < MaxDepth
  /\ saveDepth' = saveDepth + 1
  /\ savedNmvar' = [savedNmvar EXCEPT ![saveDepth + 1] = nmvar]
  /\ savedAssigned' = [savedAssigned EXCEPT ![saveDepth + 1] = assigned]
  /\ savedTarget' = [savedTarget EXCEPT ![saveDepth + 1] = target]
  /\ UNCHANGED <<nmvar, assigned, target, submitted, parsePos, parseStuck>>

CommitInstance ==
  /\ ~submitted
  /\ saveDepth > 0
  /\ saveDepth' = saveDepth - 1
  /\ UNCHANGED <<nmvar, assigned, target, savedNmvar, savedAssigned, savedTarget, submitted, parsePos, parseStuck>>

BacktrackInstance ==
  /\ ~submitted
  /\ saveDepth > 0
  /\ nmvar' = savedNmvar[saveDepth]
  /\ assigned' = savedAssigned[saveDepth]
  /\ target' = savedTarget[saveDepth]
  /\ saveDepth' = saveDepth - 1
  /\ UNCHANGED <<savedNmvar, savedAssigned, savedTarget, submitted, parsePos, parseStuck>>

SubmitToKernel ==
  /\ ~submitted
  /\ \A i \in 1..nmvar : assigned[i]
  /\ submitted' = TRUE
  /\ UNCHANGED <<nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, parsePos, parseStuck>>

ParserAdvance ==
  /\ ~submitted
  /\ ~parseStuck
  /\ parsePos < MaxDepth
  /\ parsePos' = parsePos + 1
  /\ UNCHANGED <<nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted, parseStuck>>

ParserStop ==
  /\ ~submitted
  /\ ~parseStuck
  /\ parseStuck' = FALSE
  /\ UNCHANGED <<nmvar, assigned, target, saveDepth, savedNmvar, savedAssigned, savedTarget, submitted, parsePos>>

Stutter ==
  /\ submitted
  /\ UNCHANGED vars

Next ==
  \/ AllocMVar
  \/ \E m \in 1..MaxMVar, t \in 0..MaxMVar : AssignMVar(m, t)
  \/ TryInstance
  \/ CommitInstance
  \/ BacktrackInstance
  \/ ParserAdvance
  \/ ParserStop
  \/ SubmitToKernel
  \/ Stutter

TypeOK ==
  /\ nmvar \in 0..MaxMVar
  /\ assigned \in [1..MaxMVar -> BOOLEAN]
  /\ target \in [1..MaxMVar -> 0..MaxMVar]
  /\ saveDepth \in 0..MaxDepth
  /\ savedNmvar \in [1..MaxDepth -> 0..MaxMVar]
  /\ submitted \in BOOLEAN
  /\ parsePos \in 0..MaxDepth
  /\ parseStuck \in BOOLEAN

ParserNoNonAdvancingLoop ==
  parseStuck = FALSE

NoCyclicMVar ==
  \A m \in 1..MaxMVar :
    ~assigned[m] \/ (target[m] /= m /\ (IF target[m] = 0 THEN TRUE ELSE (~assigned[target[m]] \/ target[target[m]] /= m)))

NoMVarEscapesToKernel ==
  submitted => (\A m \in 1..MaxMVar : (m <= nmvar => assigned[m]))

BacktrackSafe ==
  /\ saveDepth \in 0..MaxDepth
  /\ \A d \in 1..saveDepth : savedNmvar[d] <= nmvar

====
