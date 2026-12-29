--------------------------- MODULE SpineReplay ---------------------------
EXTENDS Naturals
CONSTANTS Arity, Budget, Reverse
VARIABLES used, remain, replayed, phase, left, depth
vars == <<used, remain, replayed, phase, left, depth>>
Init ==
  /\ used \in 1..Arity
  /\ remain = Arity - used
  /\ replayed = <<>>
  /\ phase = 0
  /\ left = Budget
  /\ depth = Budget
Replay ==
  /\ phase = 0 /\ remain > 0
  /\ replayed' = [i \in 1..(Arity-used-remain+1) |->
        IF i <= Arity-used-remain THEN replayed[i]
        ELSE IF Reverse THEN used+remain ELSE Arity-remain+1]
  /\ remain' = remain - 1
  /\ UNCHANGED <<used, phase, left, depth>>
Resume ==
  /\ phase = 0 /\ remain = 0
  /\ phase' = 1
  /\ UNCHANGED <<used, remain, replayed, left, depth>>
NextStep ==
  /\ phase = 1 /\ left > 0
  /\ depth' = left - 1 /\ left' = left - 1
  /\ UNCHANGED <<used, remain, replayed, phase>>
Finish ==
  /\ phase = 1 /\ left = 0
  /\ phase' = 2
  /\ UNCHANGED <<used, remain, replayed, left, depth>>
Next == Replay \/ Resume \/ NextStep \/ Finish \/ (phase = 2 /\ UNCHANGED vars)
\* A scheduled reducer advances while an internal step is enabled.
\* The negative model permits an indefinitely idle scheduler.
IdleNext == Next \/ UNCHANGED vars
Unfair == Init /\ [][IdleNext]_vars
Spec == Init /\ [][IdleNext]_vars /\ WF_vars(Next)
Bounds == used \in 1..Arity /\ remain \in 0..(Arity-used) /\ left \in 0..Budget /\ depth = left
OuterOrder ==
  /\ DOMAIN replayed = 1..(Arity-used-remain)
  /\ \A j \in DOMAIN replayed : replayed[j] = used+j
NoEarlyResume == phase > 0 => remain = 0
Done == <>(phase = 2)
=============================================================================
