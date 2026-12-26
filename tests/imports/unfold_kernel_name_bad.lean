import Mathlib.GroupTheory.QuotientGroup.Basic

abbrev SourcePair := ℤˣ × ℤˣ

def rightKernel (_ : ℕ) : Subgroup SourcePair :=
  (MonoidHom.snd ℤˣ ℤˣ).ker

def otherKernel : Subgroup SourcePair := (MonoidHom.fst ℤˣ ℤˣ).ker

theorem wrongName (n : ℕ) : ((-1, 1) : SourcePair) ∈ rightKernel n := by
  rw [otherKernel, MonoidHom.mem_ker]
  rfl
