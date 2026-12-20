-- Positive test for Bool if-then-else compatibility and dependent application.

def boolIfTest (b : Bool) : Nat :=
  if b then 1 else 2

theorem boolIfEq : boolIfTest true = 1 := rfl
theorem boolIfFalseEq : boolIfTest false = 2 := rfl
