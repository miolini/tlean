-- Adversarial negative differential oracle test: non-strictly-positive inductive MUST be rejected.
inductive BadPos : Type where
  | mk : (BadPos → Prop) → BadPos
