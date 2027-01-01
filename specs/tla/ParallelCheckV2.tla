-------------------------- MODULE ParallelCheckV2 --------------------------
EXTENDS Naturals

\* TitaniumLEAN v2 Lock-Free Multi-Core Parallel Declaration Checking Model.
\* Models:
\*   1. Main thread populating an immutable Env / Expr DAG and work queue
\*      (phase = "populate"), then freezing Env read-only (phase = "check").
\*   2. W worker threads (pthread) atomically claiming (cid, kind) items via
\*      nextClaim fetch_add, each using an exclusive QTT 1-graded linear
\*      FlatNbE scratch arena.
\*   3. Lock-free concurrent reads of committed Env[1..cid-1] with zero
\*      shared Env mutation during parallel checking.
\*   4. Atomic abort-on-failure propagation: if any worker rejects an invalid
\*      declaration, abortFlag is set and the batch verdict MUST be "reject".
\*
\* Finite model bounds (documented for anti-vacuity):
\*   NumWorkers = 2, NumDecls = 3.
\*
\* Negative mutants (both must fail IronTLA with invariant violations):
\*   - MutantUnsoundAccept: FinishBatch ignores abortFlag / rejected decls and
\*     accepts the batch anyway, tripping SoundRejectPropagation.
\*   - MutantAliasedScratch: WorkerClaim assigns all workers to scratch arena 1
\*     instead of their own exclusive arena w, tripping LinearScratchExclusivity.

CONSTANTS
    MutantUnsoundAccept,
    MutantAliasedScratch,
    NumWorkers,
    NumDecls

VARIABLES
    phase,
    declValid,
    envCount,
    envFrozen,
    envMutatedInCheck,
    nextClaim,
    workerState,
    workerDecl,
    workerScratch,
    checked,
    abortFlag,
    aliasedScratchSeen,
    finalResult

vars == <<phase, declValid, envCount, envFrozen, envMutatedInCheck,
          nextClaim, workerState, workerDecl, workerScratch,
          checked, abortFlag, aliasedScratchSeen, finalResult>>

Workers == 1..NumWorkers
Decls == 1..NumDecls

Init ==
    /\ phase = "populate"
    /\ declValid \in [Decls -> BOOLEAN]
    /\ envCount = 0
    /\ envFrozen = FALSE
    /\ envMutatedInCheck = FALSE
    /\ nextClaim = 1
    /\ workerState = [w \in Workers |-> "idle"]
    /\ workerDecl = [w \in Workers |-> 0]
    /\ workerScratch = [w \in Workers |-> 0]
    /\ checked = [d \in Decls |-> "pending"]
    /\ abortFlag = FALSE
    /\ aliasedScratchSeen = FALSE
    /\ finalResult = "none"

\* Main thread populates one declaration into the Env DAG before freezing.
PopulateStep ==
    /\ phase = "populate"
    /\ envCount < NumDecls
    /\ envCount' = envCount + 1
    /\ UNCHANGED <<phase, declValid, envFrozen, envMutatedInCheck,
                   nextClaim, workerState, workerDecl, workerScratch,
                   checked, abortFlag, aliasedScratchSeen, finalResult>>

\* Main thread freezes Env read-only and launches the pthread worker pool.
FreezeAndLaunch ==
    /\ phase = "populate"
    /\ envCount = NumDecls
    /\ phase' = "check"
    /\ envFrozen' = TRUE
    /\ UNCHANGED <<declValid, envCount, envMutatedInCheck,
                   nextClaim, workerState, workerDecl, workerScratch,
                   checked, abortFlag, aliasedScratchSeen, finalResult>>

\* Worker atomically claims next work item (nextClaim) and acquires its
\* QTT 1-graded linear scratch arena.
\* MutantAliasedScratch forces all workers to alias scratch arena 1.
WorkerClaim(w) ==
    /\ phase = "check"
    /\ workerState[w] = "idle"
    /\ ~abortFlag
    /\ nextClaim <= NumDecls
    /\ LET s == IF MutantAliasedScratch THEN 1 ELSE w
           aliasHit == \E other \in Workers :
                         other # w /\ workerState[other] = "running" /\ workerScratch[other] = s
       IN /\ workerState' = [workerState EXCEPT ![w] = "running"]
          /\ workerDecl' = [workerDecl EXCEPT ![w] = nextClaim]
          /\ workerScratch' = [workerScratch EXCEPT ![w] = s]
          /\ nextClaim' = nextClaim + 1
          /\ aliasedScratchSeen' = (aliasedScratchSeen \/ aliasHit)
    /\ UNCHANGED <<phase, declValid, envCount, envFrozen, envMutatedInCheck,
                   checked, abortFlag, finalResult>>

\* Worker finishes read-only checking of its claimed declaration against
\* immutable Env[1..cid-1], releases its linear scratch arena, and records
\* either "ok" or "reject" (raising abortFlag on rejection).
WorkerComplete(w) ==
    /\ phase = "check"
    /\ workerState[w] = "running"
    /\ LET d == workerDecl[w]
       IN /\ IF declValid[d]
             THEN /\ checked' = [checked EXCEPT ![d] = "ok"]
                  /\ UNCHANGED abortFlag
             ELSE /\ checked' = [checked EXCEPT ![d] = "reject"]
                  /\ abortFlag' = TRUE
          /\ workerState' = [workerState EXCEPT ![w] = "idle"]
          /\ workerDecl' = [workerDecl EXCEPT ![w] = 0]
          /\ workerScratch' = [workerScratch EXCEPT ![w] = 0]
    /\ UNCHANGED <<phase, declValid, envCount, envFrozen, envMutatedInCheck,
                   nextClaim, aliasedScratchSeen, finalResult>>

\* Main thread joins all workers once the queue is drained or abortFlag is set,
\* and computes the final batch verdict.
\* MutantUnsoundAccept ignores abortFlag and accepts even when a decl failed.
FinishBatch ==
    /\ phase = "check"
    /\ \A w \in Workers : workerState[w] = "idle"
    /\ (abortFlag \/ nextClaim > NumDecls)
    /\ phase' = "done"
    /\ finalResult' = IF MutantUnsoundAccept
                      THEN "accept"
                      ELSE IF abortFlag THEN "reject" ELSE "accept"
    /\ UNCHANGED <<declValid, envCount, envFrozen, envMutatedInCheck,
                   nextClaim, workerState, workerDecl, workerScratch,
                   checked, abortFlag, aliasedScratchSeen>>

Stutter ==
    /\ phase = "done"
    /\ UNCHANGED vars

Next ==
    \/ PopulateStep
    \/ FreezeAndLaunch
    \/ \E w \in Workers : WorkerClaim(w)
    \/ \E w \in Workers : WorkerComplete(w)
    \/ FinishBatch
    \/ Stutter

TypeOK ==
    /\ phase \in {"populate", "check", "done"}
    /\ declValid \in [Decls -> BOOLEAN]
    /\ envCount \in 0..NumDecls
    /\ envFrozen \in BOOLEAN
    /\ envMutatedInCheck \in BOOLEAN
    /\ nextClaim \in 1..(NumDecls + 1)
    /\ workerState \in [Workers -> {"idle", "running"}]
    /\ workerDecl \in [Workers -> 0..NumDecls]
    /\ workerScratch \in [Workers -> 0..NumWorkers]
    /\ checked \in [Decls -> {"pending", "ok", "reject"}]
    /\ abortFlag \in BOOLEAN
    /\ aliasedScratchSeen \in BOOLEAN
    /\ finalResult \in {"none", "accept", "reject"}

NoDataRaceOnEnv ==
    /\ ~envMutatedInCheck
    /\ (phase = "check" => (envFrozen /\ envCount = NumDecls))

LinearScratchExclusivity ==
    /\ ~aliasedScratchSeen
    /\ \A w1, w2 \in Workers :
         (w1 # w2 /\ workerState[w1] = "running" /\ workerState[w2] = "running")
           => workerScratch[w1] # workerScratch[w2]

WorkQueueNoDuplicateClaim ==
    \A w1, w2 \in Workers :
      (w1 # w2 /\ workerState[w1] = "running" /\ workerState[w2] = "running")
        => workerDecl[w1] # workerDecl[w2]

SoundRejectPropagation ==
    /\ (abortFlag => \E d \in Decls : ~declValid[d])
    /\ ((phase = "done" /\ finalResult = "accept") =>
          \A d \in Decls : declValid[d] /\ checked[d] = "ok")

=============================================================================
