import Mathlib

theorem residueViaHom (N : ℕ) (h : 4 ∣ 2 ^ N) :
    (ZMod.castHom h (ZMod 4)) ((5 : ℕ) : ZMod (2 ^ N)) = 1 := by
  rw [map_natCast]
  decide
