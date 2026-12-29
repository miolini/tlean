-------------------------- MODULE LiteralZero --------------------------
EXTENDS Naturals, Sequences
CONSTANTS Limit, StopAtZero
VARIABLES literal, src, pos, buf, out, phase
vars == <<literal, src, pos, buf, out, phase>>
\* Input units model bytes of validated UTF-8 or the escaped zero.
\* 255 represents an invalid byte at the input boundary.
Samples == {0, 65, 244, 255}
Allowed(b) == b < 245 /\ (literal \/ b # 0)
Init ==
  /\ literal \in BOOLEAN /\ src \in [1..Limit -> Samples]
  /\ pos = 1 /\ buf = <<>> /\ out = <<>> /\ phase = "compact"
Compact ==
  /\ phase = "compact"
  /\ LET b == src[pos]
         ok == Allowed(b)
     IN /\ buf' = IF ok THEN Append(buf, IF b = 0 THEN 255 ELSE b) ELSE buf
        /\ phase' = IF ~ok THEN "reject" ELSE IF pos = Limit THEN "read" ELSE "compact"
        /\ pos' = IF pos = Limit \/ ~ok THEN 1 ELSE pos + 1
  /\ UNCHANGED <<src, literal, out>>
Read ==
  /\ phase = "read"
  /\ LET b == buf[pos]
         endNow == StopAtZero /\ b = 255
     IN /\ out' = IF endNow THEN out ELSE Append(out, IF b = 255 THEN 0 ELSE b)
        /\ phase' = IF endNow \/ pos = Limit THEN "done" ELSE "read"
        /\ pos' = IF endNow \/ pos = Limit THEN 1 ELSE pos + 1
  /\ UNCHANGED <<src, literal, buf>>
Step == Compact \/ Read
Next == Step \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
NoTerminator == \A i \in 1..Len(buf) : buf[i] \in 1..255
ExactText == phase = "done" => out = src /\ \A i \in 1..Limit : Allowed(src[i])
NoFalseRejection == phase = "reject" => \E i \in 1..Limit : ~Allowed(src[i])
Complete == <>(phase \in {"reject", "done"})
========================================================================
