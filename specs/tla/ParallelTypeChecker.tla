---- MODULE ParallelTypeChecker ----
EXTENDS Integers, FiniteSets

CONSTANTS NumWorkers, MaxTasks

VARIABLES workerTask, taskState, committed

Workers == 1..NumWorkers
Tasks == 1..MaxTasks

Pending == 0
Running == 1
Verified == 2
Committed == 3

\* Diamond-ready DAG: 1 -> {}, 2 -> {}, 3 -> {1, 2} (allows genuine parallel execution of 1 & 2)
DepsOf(t) ==
    IF t = 1 THEN {}
    ELSE IF t = 2 THEN {}
    ELSE {1, 2}

TypeOK ==
    /\ workerTask \in [Workers -> 0..MaxTasks]
    /\ taskState \in [Tasks -> 0..3]
    /\ committed \subseteq Tasks

NoRaceOnTask ==
    \A w1 \in Workers, w2 \in Workers :
        (w1 # w2 /\ workerTask[w1] # 0) => (workerTask[w1] # workerTask[w2])

DepsCommittedBeforeRun ==
    \A t \in Tasks :
        (taskState[t] # Pending) => (DepsOf(t) \subseteq committed)

CommittedMatchesState ==
    \A t \in Tasks :
        (t \in committed) <=> (taskState[t] = Committed)

RunningHasOwner ==
    \A t \in Tasks :
        (taskState[t] = Running) => (\E w \in Workers : workerTask[w] = t)

Init ==
    /\ workerTask = [w \in Workers |-> 0]
    /\ taskState = [t \in Tasks |-> Pending]
    /\ committed = {}

ClaimTask(w, t) ==
    /\ workerTask[w] = 0
    /\ taskState[t] = Pending
    /\ DepsOf(t) \subseteq committed
    /\ workerTask' = [workerTask EXCEPT ![w] = t]
    /\ taskState' = [taskState EXCEPT ![t] = Running]
    /\ UNCHANGED committed

FinishVerify(w) ==
    /\ workerTask[w] # 0
    /\ taskState[workerTask[w]] = Running
    /\ taskState' = [taskState EXCEPT ![workerTask[w]] = Verified]
    /\ UNCHANGED <<workerTask, committed>>

CommitTask(w) ==
    /\ workerTask[w] # 0
    /\ taskState[workerTask[w]] = Verified
    /\ taskState' = [taskState EXCEPT ![workerTask[w]] = Committed]
    /\ committed' = committed \cup {workerTask[w]}
    /\ workerTask' = [workerTask EXCEPT ![w] = 0]

AbortTask(w) ==
    /\ workerTask[w] # 0
    /\ taskState[workerTask[w]] = Running
    /\ taskState' = [taskState EXCEPT ![workerTask[w]] = Pending]
    /\ workerTask' = [workerTask EXCEPT ![w] = 0]
    /\ UNCHANGED committed

Done ==
    /\ committed = Tasks
    /\ UNCHANGED <<workerTask, taskState, committed>>

Next ==
    \/ (\E w \in Workers, t \in Tasks : ClaimTask(w, t))
    \/ (\E w \in Workers : FinishVerify(w) \/ CommitTask(w) \/ AbortTask(w))
    \/ Done

Spec == Init /\ [][Next]_<<workerTask, taskState, committed>>

====
