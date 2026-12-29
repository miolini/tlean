--------------------------- MODULE RelationBlock ---------------------------
EXTENDS Naturals
CONSTANT OmitCall
VARIABLES modern, dataBlock, headers, motives, fields, hypotheses, results, signatures,
          equations, ruleCount, hasFunction, reflexive, phase, mark, staged, visible

input == <<modern, dataBlock, headers, motives, fields, hypotheses, results,
           signatures, equations, ruleCount, hasFunction, reflexive>>
vars == <<input, phase, mark, staged, visible>>
Init ==
  /\ modern \in BOOLEAN
  /\ dataBlock \in BOOLEAN
  /\ headers \in BOOLEAN
  /\ motives \in BOOLEAN
  /\ fields \in BOOLEAN
  /\ hypotheses \in BOOLEAN
  /\ results \in BOOLEAN
  /\ signatures \in BOOLEAN
  /\ equations \in BOOLEAN
  /\ ruleCount \in 0..3
  /\ hasFunction \in BOOLEAN
  /\ reflexive \in BOOLEAN
  /\ phase = "checking"
  /\ mark = 0
  /\ staged = FALSE
  /\ visible = FALSE
Ready == headers /\ motives /\ fields /\ hypotheses /\ results /\ signatures
Erased == modern /\ ~dataBlock
CountOK == ruleCount = (IF Erased THEN 0 ELSE 2)
FieldMark == IF hasFunction THEN 2 ELSE 1
FlagsOK == modern \/ (reflexive = hasFunction)
Stage ==
  /\ phase = "checking"
  /\ mark' = IF fields THEN FieldMark ELSE 0
  /\ staged' = (Ready /\ CountOK)
  /\ phase' = "checkingRules"
  /\ UNCHANGED <<input, visible>>
Finish ==
  /\ phase = "checkingRules"
  /\ visible' = (staged /\ mark > 0 /\ (modern \/ (reflexive = (mark = 2)))
                    /\ (Erased \/ equations \/ OmitCall))
  /\ staged' = FALSE
  /\ phase' = "done"
  /\ UNCHANGED <<input, mark>>
Next == Stage \/ Finish \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
OnlyComplete == visible => phase = "done" /\ Ready /\ CountOK /\ FlagsOK
                          /\ mark = FieldMark /\ ~staged
ExactCalls == visible /\ ~Erased => equations
AllAccepted == phase = "done" /\ Ready /\ CountOK /\ FlagsOK /\ (Erased \/ equations) => visible
Complete == <>(phase = "done")
=============================================================================
