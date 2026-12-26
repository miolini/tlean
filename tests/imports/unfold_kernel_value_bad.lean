import Mathlib.GroupTheory.QuotientGroup.Basic

abbrev SourcePair := ℤˣ × ℤˣ

def rightKernel (_ : ℕ) : Subgroup SourcePair :=
  (MonoidHom.snd ℤˣ ℤˣ).ker

theorem wrongElement (n : ℕ) : ((1, -1) : SourcePair) ∈ rightKernel n := by
  rw [rightKernel, MonoidHom.mem_ker]
  rfl
