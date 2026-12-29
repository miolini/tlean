---------------------------- MODULE SymbolSlots ----------------------------
EXTENDS Naturals
CONSTANTS LastName, LastSlot, Steps, ReuseFirst
VARIABLES forward, reverse, fresh, anonymous, left, stopped
vars == <<forward, reverse, fresh, anonymous, left, stopped>>
Names == 1..LastName
Slots == 1..LastSlot
Init ==
    /\ forward = [i \in Names |-> 0]
    /\ reverse = [s \in Slots |-> 0]
    /\ fresh = 1
    /\ anonymous = FALSE
    /\ left = Steps
    /\ stopped = FALSE

UseAnonymous ==
    /\ anonymous' = (fresh <= LastSlot)
    /\ stopped' = (fresh > LastSlot)
    /\ UNCHANGED <<forward, reverse, fresh>>
UseName(i) ==
    IF forward[i] # 0
    THEN UNCHANGED <<forward, reverse, fresh, anonymous, stopped>>
    ELSE IF fresh > LastSlot \/ (anonymous /\ fresh = LastSlot)
         THEN /\ stopped' = TRUE
              /\ UNCHANGED <<forward, reverse, fresh, anonymous>>
         ELSE LET slot == IF ReuseFirst THEN 1 ELSE fresh
              IN /\ forward' = [forward EXCEPT ![i] = slot]
                 /\ reverse' = [reverse EXCEPT ![slot] = i]
                 /\ fresh' = fresh + 1
                 /\ UNCHANGED <<anonymous, stopped>>
Read ==
    /\ ~stopped
    /\ left > 0
    /\ left' = left - 1
    /\ (UseAnonymous \/ (\E i \in Names : UseName(i)))
Done == stopped \/ left = 0
Next == Read \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Read)
RoundTrip == \A i \in Names :
    forward[i] = 0 \/ (forward[i] \in Slots /\ reverse[forward[i]] = i)
Dense == /\ fresh \in 1..(LastSlot + 1)
         /\ \A s \in Slots : (s < fresh) <=> (reverse[s] # 0)
SeparateAnonymous == anonymous => (fresh <= LastSlot /\ reverse[LastSlot] = 0)
Complete == <>Done
=============================================================================
