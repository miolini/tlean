-------------------------- MODULE RebuildProbe --------------------------
EXTENDS Naturals
CONSTANTS Slots, Values, Hints, OnlyHint
VARIABLES frontier, payload, first, second
vars == <<frontier, payload, first, second>>
Radix == Slots+1
Hint(x) == x % Hints
Pack(x,i) == Hint(x)*Radix+i
Id(word) == word % Radix
Live(i) == 0 < i /\ i < frontier
Candidate(word,x) ==
  IF word \div Radix = Hint(x) /\ Live(Id(word))
     /\ (OnlyHint \/ payload[Id(word)] = x)
  THEN Id(word) ELSE 0
Probe(x) ==
  IF Candidate(first,x) # 0 THEN Candidate(first,x) ELSE Candidate(second,x)

Init ==
  /\ frontier = 1 /\ first = 0 /\ second = 0
  /\ payload = [i \in 0..Slots |-> 0]
Allocate(x) ==
  /\ frontier <= Slots
  /\ payload' = [payload EXCEPT ![frontier] = x]
  /\ first' = Pack(x,frontier) /\ second' = first
  /\ frontier' = frontier+1
Rewind ==
  /\ frontier > 1 /\ frontier' = frontier-1
  /\ UNCHANGED <<payload, first, second>>
Next == (\E x \in 1..Values : Allocate(x)) \/ Rewind \/ UNCHANGED vars
Bounds ==
  /\ frontier \in 1..Radix
  /\ first < Hints*Radix /\ second < Hints*Radix
ExactReuse ==
  \A x \in 1..Values : Probe(x) # 0 => Live(Probe(x)) /\ payload[Probe(x)] = x
=========================================================================
