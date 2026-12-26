import Mathlib.GroupTheory.QuotientGroup.Basic

def leftProp (p : Prop) : Prop := p
def rightProp (p : Prop) : Prop := p

theorem both (p q r : Prop) (h : p ↔ r) : leftProp p ↔ rightProp q := by
  rw [leftProp, rightProp, h]
