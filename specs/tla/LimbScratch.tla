------------------------- MODULE LimbScratch -------------------------
EXTENDS Naturals

\* In power mode A,B hold the base and accumulator, C,D their writes.
\* P,N are the two product scratch columns. In division mode A,P
\* exchange remainder roles, B is the divisor, C the quotient and
\* D the aligned divisor. Slots are numbered A=1 through N=6.
CONSTANTS Exp, Value, AliasWrite
VARIABLES mode, a, b, c, d, p, left, input, divisor, q, r, last
vars == <<mode,a,b,c,d,p,left,input,divisor,q,r,last>>
Init ==
  /\ a = 1 /\ b = 2 /\ c = 3 /\ d = 4 /\ p = 5
  /\ q = 0 /\ last = Value+1
  /\ ( \/ /\ mode = 1 /\ left \in 0..Exp
          /\ input = 0 /\ divisor = 0 /\ r = 0
       \/ /\ mode = 2 /\ left = 0
          /\ input \in 0..Value /\ divisor \in 1..Value /\ r = input )
Power ==
  /\ mode = 1 /\ left > 0
  /\ left' = left \div 2
  /\ a' = IF left > 1 THEN c ELSE a
  /\ c' = IF left > 1 /\ ~AliasWrite THEN a ELSE c
  /\ b' = IF left % 2 = 1 THEN d ELSE b
  /\ d' = IF left % 2 = 1 THEN b ELSE d
  /\ UNCHANGED <<mode,p,input,divisor,q,r,last>>
Subtract ==
  /\ mode = 2 /\ divisor <= r
  /\ \E step \in {1,2,4,8,16} :
       /\ divisor * step <= r /\ r < 2 * divisor * step
       /\ q' = q + step /\ r' = r - divisor * step /\ last' = step
  /\ a' = p /\ p' = a
  /\ UNCHANGED <<mode,b,c,d,left,input,divisor>>
Done == (mode = 1 /\ left = 0) \/ (mode = 2 /\ r < divisor)
Next == Power \/ Subtract \/ (Done /\ UNCHANGED vars)
Separate ==
  /\ a # b /\ a # c /\ a # d /\ a # p
  /\ b # c /\ b # d /\ b # p /\ c # d /\ c # p /\ d # p
  /\ {a,b,c,d,p} \subseteq 1..5
ProductScratch == mode = 1 => p = 5
DivisionScratch == mode = 2 => b = 2 /\ c = 3 /\ d = 4
Remainder ==
  mode = 2 => input = q * divisor + r /\ r < divisor * last
======================================================================
