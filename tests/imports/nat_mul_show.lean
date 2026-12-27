import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem padicShown (p : ℕ) [Fact p.Prime] :
    padicValNat p (2 ^ 3 * 3) = padicValNat p (2 ^ 3) + padicValNat p 3 := by
  rw [padicValNat.mul (show 2 ^ 3 ≠ 0 by norm_num) (show 3 ≠ 0 by norm_num)]
