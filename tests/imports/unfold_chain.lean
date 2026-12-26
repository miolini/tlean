import Mathlib.GroupTheory.QuotientGroup.Basic

def diagonalPair (p : Prop) : Prop := p ∧ p

theorem chain (p q r : Prop) (hp : p ↔ q) (hr : r ↔ q ∧ q) :
    diagonalPair p ↔ r := by
  rw [diagonalPair, hp, hr]
