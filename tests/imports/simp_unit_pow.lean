import Mathlib.Data.ZMod.Units

def tleanUnitMod (m a : ℕ) (h : Nat.Coprime a m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime a h

theorem tleanUnitPowerIff (m a j : ℕ) (h : Nat.Coprime a m) :
    tleanUnitMod m a h ^ j = 1 ↔ a ^ j ≡ 1 [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Units.ext_iff]
  simp [tleanUnitMod]
