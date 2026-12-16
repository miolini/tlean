---- MODULE KernelEnvLifecycle_Mutant ----
EXTENDS Integers, FiniteSets

CONSTANTS MaxDecls, MaxArena

VARIABLES decls, deps, arenaAlive, arenaRefCount, checking

DeclIds == 1..MaxDecls
ArenaIds == 1..MaxArena

TypeOK ==
    /\ decls \subseteq DeclIds
    /\ deps \in [DeclIds -> SUBSET DeclIds]
    /\ arenaAlive \subseteq ArenaIds
    /\ arenaRefCount \in [ArenaIds -> 0..MaxArena]
    /\ checking \in BOOLEAN

NoUseAfterFree ==
    \A n \in ArenaIds : arenaRefCount[n] > 0 => n \in arenaAlive

Init ==
    /\ decls = {}
    /\ deps = [d \in DeclIds |-> {}]
    /\ arenaAlive = {}
    /\ arenaRefCount = [n \in ArenaIds |-> 0]
    /\ checking = FALSE

AllocNode(n) ==
    /\ n \in ArenaIds
    /\ ~(n \in arenaAlive)
    /\ arenaAlive' = arenaAlive \cup {n}
    /\ arenaRefCount' = [arenaRefCount EXCEPT ![n] = 1]
    /\ UNCHANGED <<decls, deps, checking>>

\* Intentional mutation: frees node from arenaAlive while arenaRefCount[n] stays > 0.
MutantFreeLiveNode(n) ==
    /\ n \in arenaAlive
    /\ arenaRefCount[n] > 0
    /\ arenaAlive' = arenaAlive \ {n}
    /\ UNCHANGED <<decls, deps, arenaRefCount, checking>>

Next ==
    \E n \in ArenaIds : AllocNode(n) \/ MutantFreeLiveNode(n)

Spec == Init /\ [][Next]_<<decls, deps, arenaAlive, arenaRefCount, checking>>

====
