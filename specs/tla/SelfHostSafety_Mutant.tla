---- MODULE SelfHostSafety_Mutant ----
EXTENDS Naturals

CONSTANTS MaxMods, MaxNodes, MaxStage

VARIABLES
  stage,
  loaded,
  heapUsed,
  auditOk,
  stageHash,
  errFlag

Init ==
  /\ stage = 0
  /\ loaded = [m \in 1..MaxMods |-> 0]
  /\ heapUsed = 0
  /\ auditOk = 0
  /\ stageHash = [s \in 1..MaxStage |-> 0]
  /\ errFlag = 0

LoadMod(m) ==
  /\ errFlag = 0
  /\ m \in 1..MaxMods
  /\ loaded[m] = 0
  /\ heapUsed < MaxNodes
  /\ \A d \in 1..MaxMods : (d < m) => (loaded[d] = 1)
  /\ loaded' = [loaded EXCEPT ![m] = 1]
  /\ heapUsed' = heapUsed + 1
  /\ UNCHANGED <<stage, auditOk, stageHash, errFlag>>

RunAuditOk ==
  /\ errFlag = 0
  /\ \A m \in 1..MaxMods : loaded[m] = 1
  /\ auditOk = 0
  /\ auditOk' = 1
  /\ UNCHANGED <<stage, loaded, heapUsed, stageHash, errFlag>>

\* MUTANT: Stage 2 emits drifted hash (2) instead of canonical Stage-1 hash (1)
EmitStage(s) ==
  /\ errFlag = 0
  /\ auditOk = 1
  /\ s \in 1..MaxStage
  /\ stage = s - 1
  /\ stage' = s
  /\ stageHash' = [stageHash EXCEPT ![s] = IF s = 2 THEN 2 ELSE 1]
  /\ loaded' = [m \in 1..MaxMods |-> 0]
  /\ heapUsed' = 0
  /\ UNCHANGED <<auditOk, errFlag>>

FailAudit ==
  /\ errFlag = 0
  /\ errFlag' = 1
  /\ UNCHANGED <<stage, loaded, heapUsed, auditOk, stageHash>>

Done ==
  /\ (errFlag = 1 \/ stage = MaxStage)
  /\ UNCHANGED <<stage, loaded, heapUsed, auditOk, stageHash, errFlag>>

Next ==
  \/ \E m \in 1..MaxMods : LoadMod(m)
  \/ RunAuditOk
  \/ \E s \in 1..MaxStage : EmitStage(s)
  \/ FailAudit
  \/ Done

BootstrapFixedPoint ==
  /\ (stage >= 2) => (stageHash[2] = stageHash[1])
  /\ (stage = 3) => (stageHash[3] = stageHash[2])

====
