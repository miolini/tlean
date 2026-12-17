-- Negative differential test for Task 102:
-- Missing Add instance for MyC must be rejected by both Lean 4 and tlean.

structure MyC where
  re : Nat
  im : Nat

def badAdd (x y : MyC) : MyC := x + y
