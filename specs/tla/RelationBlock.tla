--------------------------- MODULE RelationBlock ---------------------------
EXTENDS Naturals
CONSTANT OmitCall
VARIABLES modern, headers, motives, fields, hypotheses, results, signatures,
          equations, ruleCount, phase, staged, visible

input == <<modern, headers, motives, fields, hypotheses, results,
           signatures, equations, ruleCount>>
vars == <<input, phase, staged, visible>>
Init ==
  /\ modern \in BOOLEAN
  /\ headers \in BOOLEAN
  /\ motives \in BOOLEAN
  /\ fields \in BOOLEAN
  /\ hypotheses \in BOOLEAN
  /\ results \in BOOLEAN
  /\ signatures \in BOOLEAN
  /\ equations \in BOOLEAN
  /\ ruleCount \in 0..3
  /\ phase = "checking"
  /\ staged = FALSE
  /\ visible = FALSE
Ready == headers /\ motives /\ fields /\ hypotheses /\ results /\ signatures
CountOK == ruleCount = (IF modern THEN 0 ELSE 2)
Stage ==
  /\ phase = "checking"
  /\ staged' = (Ready /\ CountOK)
  /\ phase' = "checkingRules"
  /\ UNCHANGED <<input, visible>>
Finish ==
  /\ phase = "checkingRules"
  /\ visible' = (staged /\ (modern \/ equations \/ OmitCall))
  /\ staged' = FALSE
  /\ phase' = "done"
  /\ UNCHANGED input
Next == Stage \/ Finish \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
OnlyComplete == visible => phase = "done" /\ Ready /\ CountOK /\ ~staged
ExactCalls == visible /\ ~modern => equations
AllAccepted == phase = "done" /\ Ready /\ CountOK /\ (modern \/ equations) => visible
Complete == <>(phase = "done")
=============================================================================
