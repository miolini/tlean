import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
theorem chooseOne (N : ℕ) (a : ℤ) : orderOf (a : ZMod (2 ^ N)) = (if (a : ZMod (2 ^ N)) = 1 then 1 else orderOf (a : ZMod (2 ^ N))) := by
  split_ifs with h1
  · rw [h1, orderOf_one]
  · rfl
