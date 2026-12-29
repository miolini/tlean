------------------------------ MODULE HeadBudget ------------------------------
EXTENDS Naturals

\* A single caller may reach zero fuel itself or use an incomplete
\* child from the memo table. The exhausted flag is an independent
\* history variable. The implementation tests only trips and start.
CONSTANTS Limit, MaxFuel, MarkHit
VARIABLES active, fuel, trips, start, exhausted, stored, tag, incomplete
vars == <<active, fuel, trips, start, exhausted, stored, tag, incomplete>>
Bump == IF trips < Limit THEN trips + 1 ELSE Limit
Init ==
  /\ active = FALSE /\ fuel = 1 /\ trips = 0 /\ start = 0
  /\ exhausted = FALSE /\ stored = 0 /\ tag = 0 /\ incomplete = FALSE

Begin ==
  /\ ~active /\ active' = TRUE /\ fuel' \in 1..MaxFuel
  /\ start' = trips /\ exhausted' = FALSE
  /\ UNCHANGED <<trips, stored, tag, incomplete>>

Exhaust ==
  /\ active /\ trips' = Bump /\ exhausted' = TRUE
  /\ UNCHANGED <<active, fuel, start, stored, tag, incomplete>>

MissingType ==
  /\ active /\ trips' = IF MarkHit THEN Bump ELSE trips
  /\ exhausted' = TRUE
  /\ UNCHANGED <<active, fuel, start, stored, tag, incomplete>>

ReuseChild ==
  /\ active /\ stored > 0 /\ (tag = 0 \/ tag < fuel)
  /\ trips' = IF MarkHit /\ tag > 0 THEN Bump ELSE trips
  /\ exhausted' = (exhausted \/ incomplete)
  /\ UNCHANGED <<active, fuel, start, stored, tag, incomplete>>

Publish ==
  /\ active /\ active' = FALSE /\ stored' = fuel
  /\ tag' = IF start = trips /\ start < Limit THEN 0 ELSE fuel
  /\ incomplete' = exhausted
  /\ UNCHANGED <<fuel, trips, start, exhausted>>

Next == Begin \/ Exhaust \/ MissingType \/ ReuseChild \/ Publish
Bounds ==
  /\ fuel \in 1..MaxFuel /\ start <= trips /\ trips <= Limit
  /\ tag \in 0..MaxFuel /\ stored \in 0..MaxFuel
PartialBudget == incomplete => (tag = stored /\ stored > 0)
NoWrap == (start = Limit /\ ~active) => tag = stored
=============================================================================
