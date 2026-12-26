---- MODULE RewriteIsolation ----
EXTENDS Naturals
CONSTANTS MaxValue, Alias
VARIABLES initial, value, probe, search, phase
vars == <<initial, value, probe, search, phase>>
Values == 0..MaxValue

\* One assignment slot. Zero denotes a hole. Both searches can bind it.
Init ==
  /\ initial \in Values /\ value = initial
  /\ probe = 0 /\ search = 0 /\ phase = "start"
Probe ==
  /\ phase = "start"
  /\ probe' = value /\ value' \in Values /\ phase' = "matched"
  /\ UNCHANGED <<initial, search>>
EnterClass ==
  /\ phase = "matched"
  /\ search' = value /\ probe' = IF Alias THEN value ELSE probe
  /\ value' \in Values /\ phase' = "nested"
  /\ UNCHANGED initial
ExitClass ==
  /\ phase = "nested"
  /\ value' \in {value, search} /\ phase' = "after"
  /\ UNCHANGED <<initial, probe, search>>
Reject ==
  /\ phase = "after"
  /\ value' = probe /\ phase' = "restored"
  /\ UNCHANGED <<initial, probe, search>>
Commit ==
  /\ phase = "after"
  /\ phase' = "kept"
  /\ UNCHANGED <<initial, value, probe, search>>
Next == Probe \/ EnterClass \/ ExitClass \/ Reject \/ Commit \/
        (phase \in {"restored", "kept"} /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars
Bounds == initial \in Values /\ value \in Values /\ probe \in Values /\ search \in Values
ProbeKept == phase # "start" => probe = initial
NoLeak == phase = "restored" => value = initial
====
