---- MODULE KernelEnvLifecycle ----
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

NoDuplicateOrSelfCycle ==
    \A d \in decls : ~(d \in deps[d])

NoTwoCycles ==
    \A a \in decls, b \in decls : (b \in deps[a]) => ~(a \in deps[b])

NoThreeCycles ==
    \A a \in decls, b \in decls, c \in decls : (b \in deps[a] /\ c \in deps[b]) => ~(a \in deps[c])

DepsExist ==
    \A d \in decls : deps[d] \subseteq decls

NoUseAfterFree ==
    \A n \in ArenaIds : arenaRefCount[n] > 0 => n \in arenaAlive

BoundedArena ==
    Cardinality(arenaAlive) <= MaxArena

Init ==
    /\ decls = {}
    /\ deps = [d \in DeclIds |-> {}]
    /\ arenaAlive = {}
    /\ arenaRefCount = [n \in ArenaIds |-> 0]
    /\ checking = FALSE

AllocNode(n) ==
    /\ n \in ArenaIds
    /\ ~(n \in arenaAlive)
    /\ Cardinality(arenaAlive) < MaxArena
    /\ arenaAlive' = arenaAlive \cup {n}
    /\ arenaRefCount' = [arenaRefCount EXCEPT ![n] = 1]
    /\ UNCHANGED <<decls, deps, checking>>

RetainNode(n) ==
    /\ n \in arenaAlive
    /\ arenaRefCount[n] < MaxArena
    /\ arenaRefCount' = [arenaRefCount EXCEPT ![n] = @ + 1]
    /\ UNCHANGED <<decls, deps, arenaAlive, checking>>

ReleaseNode(n) ==
    /\ n \in arenaAlive
    /\ arenaRefCount[n] > 0
    /\ IF arenaRefCount[n] = 1
       THEN /\ arenaRefCount' = [arenaRefCount EXCEPT ![n] = 0]
            /\ arenaAlive' = arenaAlive \ {n}
       ELSE /\ arenaRefCount' = [arenaRefCount EXCEPT ![n] = @ - 1]
            /\ UNCHANGED arenaAlive
    /\ UNCHANGED <<decls, deps, checking>>

StartCheck ==
    /\ ~checking
    /\ checking' = TRUE
    /\ UNCHANGED <<decls, deps, arenaAlive, arenaRefCount>>

CommitDecl(d, depSet) ==
    /\ checking
    /\ d \in DeclIds
    /\ ~(d \in decls)
    /\ ~(d \in depSet)
    /\ depSet \subseteq decls
    /\ Cardinality(decls) < MaxDecls
    /\ decls' = decls \cup {d}
    /\ deps' = [deps EXCEPT ![d] = depSet]
    /\ checking' = FALSE
    /\ UNCHANGED <<arenaAlive, arenaRefCount>>

AbortCheck ==
    /\ checking
    /\ checking' = FALSE
    /\ UNCHANGED <<decls, deps, arenaAlive, arenaRefCount>>

Next ==
    \/ (\E n \in ArenaIds : AllocNode(n) \/ RetainNode(n) \/ ReleaseNode(n))
    \/ StartCheck
    \/ (\E d \in DeclIds, depSet \in SUBSET decls : CommitDecl(d, depSet))
    \/ AbortCheck

Spec == Init /\ [][Next]_<<decls, deps, arenaAlive, arenaRefCount, checking>>

====
