import Titanium.Codegen.Lower

namespace Titanium.Metatheory

open Titanium.Codegen

/-- Lowered `tlean_level_max` computes `Nat.max a b`. -/
theorem eval_lowerLevelMax (a b : Nat) :
    evalFunc [] lowerLevelMax [a, b] = Nat.max a b := by
  by_cases h : b < a
  · have h1 : evalFunc [] lowerLevelMax [a, b] = a := by
      simp [evalFunc, evalFuncFuel, lowerLevelMax, evalOps, regSet, regGet, evalPred, h]
    rw [h1]; simp [Nat.max_def]; omega
  · have h1 : evalFunc [] lowerLevelMax [a, b] = b := by
      simp [evalFunc, evalFuncFuel, lowerLevelMax, evalOps, regSet, regGet, evalPred, h]
    rw [h1]; simp [Nat.max_def]; omega

/-- Lowered `tlean_level_imax` computes `if b == 0 then 0 else Nat.max a b`. -/
theorem eval_lowerLevelIMax (a b : Nat) :
    evalFunc [("tlean_level_max", lowerLevelMax)] lowerLevelIMax [a, b] =
      (if b == 0 then 0 else Nat.max a b) := by
  by_cases hb : b = 0
  · subst hb; rfl
  · by_cases h : b < a
    · have h1 : evalFunc [("tlean_level_max", lowerLevelMax)] lowerLevelIMax [a, b] = a := by
        simp [evalFunc, evalFuncFuel, lowerLevelIMax, lowerLevelMax, evalOps, lookupFunc,
          regSet, regGet, evalPred, hb, h]
      simp [h1, hb, Nat.max_def]
      omega
    · have h1 : evalFunc [("tlean_level_max", lowerLevelMax)] lowerLevelIMax [a, b] = b := by
        simp [evalFunc, evalFuncFuel, lowerLevelIMax, lowerLevelMax, evalOps, lookupFunc,
          regSet, regGet, evalPred, hb, h]
      simp [h1, hb, Nat.max_def]
      omega

/-- Lowered `tlean_env_can_commit` accepts valid declaration commits. -/
theorem eval_lowerEnvCanCommit_valid :
    evalFunc [] lowerEnvCanCommit [1, 1, 2, 1, 3] = 1 := rfl

/-- Lowered `tlean_env_can_commit` rejects duplicate declaration commits. -/
theorem eval_lowerEnvCanCommit_rejects_dup :
    evalFunc [] lowerEnvCanCommit [3, 1, 2, 2, 3] = 0 := rfl

/-- Lowered `tlean_env_can_commit` rejects self-cyclic declaration commits. -/
theorem eval_lowerEnvCanCommit_rejects_self_cycle :
    evalFunc [] lowerEnvCanCommit [1, 2, 2, 1, 3] = 0 := rfl

/-- Lowered `tlean_env_can_commit` rejects commits when capacity is full (`count == cap`). -/
theorem eval_lowerEnvCanCommit_rejects_cap :
    evalFunc [] lowerEnvCanCommit [1, 1, 2, 3, 3] = 0 := rfl

end Titanium.Metatheory
