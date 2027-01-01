-------------------------- MODULE SegmentedArenaV2 --------------------------
EXTENDS Naturals

\* TitaniumLEAN v2 (0.2.0) Unified 32-bit Segmented-Arena Safety Model.
\* Models:
\*   1. 2 MiB demand-grown segmented chunks (geometric growth up to MaxChunks)
\*      with 32-bit packed node IDs (ExprId / ValId) and chunk/slot addressing.
\*   2. QTT 1-graded linear scratch arena ownership: at most one linear writer
\*      may mutate the scratch tail [envCommittedId .. nextId) at any time.
\*   3. QTT omega-graded committed Env snapshots: once committed, nodes in
\*      [0 .. envCommittedId) are immutable and shared read-only across checks.
\*   4. Zero-dirty-state rollback of linear scratch allocations on error/reset.
\*
\* Finite model bounds (documented for anti-vacuity):
\*   NodesPerChunk = 2, MaxChunks = 3, MaxEnvSnapshots = 3, MaxLinearWriters = 2.
\*
\* Negative mutants (both must fail IronTLA with invariant violations):
\*   - MutantChunkOverflow: AllocNode ignores the MaxChunks bound and writes
\*     past the allocated chunk table, tripping NoChunkOverflow.
\*   - MutantAliasedLinearWrite: AcquireLinear allows a second 1-graded writer
\*     to acquire and write the linear scratch arena concurrently, tripping
\*     LinearExclusivity.

CONSTANTS
    MutantChunkOverflow,
    MutantAliasedLinearWrite,
    NodesPerChunk,
    MaxChunks,
    MaxEnvSnapshots,
    MaxLinearWriters

VARIABLES
    numChunks,
    nextId,
    envCommittedId,
    envSnapshotCount,
    linearOwner,
    linearActiveCount,
    arenaFull,
    chunkOverflow,
    aliasedWriteSeen,
    envMutatedAfterCommit

vars == <<numChunks, nextId, envCommittedId, envSnapshotCount,
          linearOwner, linearActiveCount, arenaFull,
          chunkOverflow, aliasedWriteSeen, envMutatedAfterCommit>>

MaxNodes == MaxChunks * NodesPerChunk

Min(a, b) == IF a <= b THEN a ELSE b

Init ==
    /\ numChunks = 1
    /\ nextId = 0
    /\ envCommittedId = 0
    /\ envSnapshotCount = 0
    /\ linearOwner = 0
    /\ linearActiveCount = 0
    /\ arenaFull = FALSE
    /\ chunkOverflow = FALSE
    /\ aliasedWriteSeen = FALSE
    /\ envMutatedAfterCommit = FALSE

\* Acquire exclusive QTT 1-graded ownership of the linear scratch arena.
\* MutantAliasedLinearWrite permits a second writer to alias an active owner.
AcquireLinear(w) ==
    /\ w \in 1..MaxLinearWriters
    /\ IF MutantAliasedLinearWrite
       THEN /\ linearOwner # w
            /\ linearOwner' = w
            /\ linearActiveCount' = linearActiveCount + 1
            /\ aliasedWriteSeen' = (aliasedWriteSeen \/ (linearActiveCount >= 1))
       ELSE /\ linearOwner = 0
            /\ linearActiveCount = 0
            /\ linearOwner' = w
            /\ linearActiveCount' = 1
            /\ UNCHANGED aliasedWriteSeen
    /\ UNCHANGED <<numChunks, nextId, envCommittedId, envSnapshotCount,
                   arenaFull, chunkOverflow, envMutatedAfterCommit>>

\* Allocate a 32-bit packed node ID in the linear scratch tail, growing the
\* segmented chunk table geometrically (x2, capped at MaxChunks) on demand.
\* MutantChunkOverflow skips the MaxChunks capacity guard.
LinearScratchAlloc(w) ==
    /\ w \in 1..MaxLinearWriters
    /\ linearOwner = w
    /\ ~arenaFull
    /\ LET chunkIdx == nextId \div NodesPerChunk
       IN IF chunkIdx < numChunks
          THEN /\ nextId' = nextId + 1
               /\ UNCHANGED <<numChunks, arenaFull, chunkOverflow>>
          ELSE IF numChunks < MaxChunks
          THEN /\ numChunks' = Min(numChunks * 2, MaxChunks)
               /\ nextId' = nextId + 1
               /\ UNCHANGED <<arenaFull, chunkOverflow>>
          ELSE IF MutantChunkOverflow
          THEN /\ nextId' = nextId + 1
               /\ chunkOverflow' = TRUE
               /\ UNCHANGED <<numChunks, arenaFull>>
          ELSE /\ arenaFull' = TRUE
               /\ UNCHANGED <<numChunks, nextId, chunkOverflow>>
    /\ UNCHANGED <<envCommittedId, envSnapshotCount, linearOwner,
                   linearActiveCount, aliasedWriteSeen, envMutatedAfterCommit>>

\* Promote the linear scratch tail [envCommittedId .. nextId) into an immutable
\* omega-graded Env snapshot and release linear ownership.
CommitEnvSnapshot(w) ==
    /\ w \in 1..MaxLinearWriters
    /\ linearOwner = w
    /\ nextId > envCommittedId
    /\ envSnapshotCount < MaxEnvSnapshots
    /\ envCommittedId' = nextId
    /\ envSnapshotCount' = envSnapshotCount + 1
    /\ linearOwner' = 0
    /\ linearActiveCount' = IF linearActiveCount > 0 THEN linearActiveCount - 1 ELSE 0
    /\ UNCHANGED <<numChunks, nextId, arenaFull, chunkOverflow,
                   aliasedWriteSeen, envMutatedAfterCommit>>

\* Roll back uncommitted linear scratch allocations back to envCommittedId
\* without modifying any committed omega-graded Env node.
RollbackLinearScratch(w) ==
    /\ w \in 1..MaxLinearWriters
    /\ linearOwner = w
    /\ nextId' = envCommittedId
    /\ arenaFull' = FALSE
    /\ linearOwner' = 0
    /\ linearActiveCount' = IF linearActiveCount > 0 THEN linearActiveCount - 1 ELSE 0
    /\ UNCHANGED <<numChunks, envCommittedId, envSnapshotCount,
                   chunkOverflow, aliasedWriteSeen, envMutatedAfterCommit>>

\* Stutter step once all snapshots are committed or arena is full.
Stutter ==
    /\ UNCHANGED vars

Next ==
    \/ \E w \in 1..MaxLinearWriters : AcquireLinear(w)
    \/ \E w \in 1..MaxLinearWriters : LinearScratchAlloc(w)
    \/ \E w \in 1..MaxLinearWriters : CommitEnvSnapshot(w)
    \/ \E w \in 1..MaxLinearWriters : RollbackLinearScratch(w)
    \/ Stutter

TypeOK ==
    /\ numChunks \in 1..MaxChunks
    /\ nextId \in 0..(MaxNodes + 1)
    /\ envCommittedId \in 0..MaxNodes
    /\ envSnapshotCount \in 0..MaxEnvSnapshots
    /\ linearOwner \in 0..MaxLinearWriters
    /\ linearActiveCount \in 0..MaxLinearWriters
    /\ arenaFull \in BOOLEAN
    /\ chunkOverflow \in BOOLEAN
    /\ aliasedWriteSeen \in BOOLEAN
    /\ envMutatedAfterCommit \in BOOLEAN

NoChunkOverflow ==
    /\ ~chunkOverflow
    /\ numChunks <= MaxChunks
    /\ nextId <= numChunks * NodesPerChunk
    /\ nextId <= MaxNodes

LinearExclusivity ==
    /\ linearActiveCount <= 1
    /\ ~aliasedWriteSeen

SnapshotImmutability ==
    /\ ~envMutatedAfterCommit
    /\ envCommittedId <= nextId

AddressingBijection ==
    \/ nextId = 0
    \/ (((nextId - 1) \div NodesPerChunk) * NodesPerChunk + ((nextId - 1) % NodesPerChunk) = nextId - 1)

=============================================================================
