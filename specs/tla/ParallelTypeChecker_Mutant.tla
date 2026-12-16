---- MODULE ParallelTypeChecker_Mutant ----
EXTENDS Integers, FiniteSets

CONSTANTS NumWorkers, MaxTasks

VARIABLES workerTask, taskState, committed

Workers == 1..NumWorkers
Tasks == 1..MaxTasks

Pending == 0
Running == 1
Verified == 2
Committed == 3

DepsOf(t) ==
    IF t = 1 THEN {}
    ELSE IF t = 2 THEN {}
    ELSE {1, 2}

TypeOK ==
    /\ workerTask \in [Workers -> 0..MaxTasks]
    /\ taskState \in [Tasks -> 0..3]
    /\ committed \subseteq Tasks

DepsCommittedBeforeRun ==
    \A t \in Tasks :
        (taskState[t] # Pending) => (DepsOf(t) \subseteq committed)

Init ==
    /\ workerTask = [w \in Workers |-> 0]
    /\ taskState = [t \in Tasks |-> Pending]
    /\ committed = {}

\* Intentional mutation: omits DepsOf(t) \subseteq committed guard.
MutantClaimTask(w, t) ==
    /\ workerTask[w] = 0
    /\ taskState[t] = Pending
    /\ workerTask' = [workerTask EXCEPT ![w] = t]
    /\ taskState' = [taskState EXCEPT ![t] = Running]
    /\ UNCHANGED committed

Next ==
    \E w \in Workers, t \in Tasks : MutantClaimTask(w, t)

Spec == Init /\ [][Next]_<<workerTask, taskState, committed>>

====
