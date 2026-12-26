import Mathlib.GroupTheory.QuotientGroup.Basic

def diagonalPair (p : Prop) : Prop := p ∧ p

theorem chain (p q r s : Prop) (hp : p ↔ q) (hr : r ↔ q ∧ q) :
    diagonalPair p ↔ s := by
  rw [diagonalPair, hp, hr]
