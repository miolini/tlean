import Titanium.Codegen.Lower

namespace Titanium.Metatheory

open Titanium.Codegen
open Titanium.Kernel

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

/-- Lowered `tlean_tc_sort_type` computes `u + 1` (`Sort u : Sort (u + 1)`). -/
theorem eval_lowerSortType (u : Nat) :
    evalFunc [] lowerSortType [u] = u + 1 := rfl

/-- Lowered `tlean_tc_forall_sort` computes `if u2 == 0 then 0 else Nat.max u1 u2`. -/
theorem eval_lowerForallSort (u1 u2 : Nat) :
    evalFunc [("tlean_level_max", lowerLevelMax), ("tlean_level_imax", lowerLevelIMax)]
      lowerForallSort [u1, u2] = (if u2 == 0 then 0 else Nat.max u1 u2) := by
  by_cases h2 : u2 = 0
  · subst h2; rfl
  · by_cases h : u2 < u1
    · have h1 : evalFunc [("tlean_level_max", lowerLevelMax), ("tlean_level_imax", lowerLevelIMax)]
          lowerForallSort [u1, u2] = u1 := by
        simp [evalFunc, evalFuncFuel, lowerForallSort, lowerLevelIMax, lowerLevelMax, evalOps,
          lookupFunc, regSet, regGet, evalPred, h2, h]
      simp [h1, h2, Nat.max_def]; omega
    · have h1 : evalFunc [("tlean_level_max", lowerLevelMax), ("tlean_level_imax", lowerLevelIMax)]
          lowerForallSort [u1, u2] = u2 := by
        simp [evalFunc, evalFuncFuel, lowerForallSort, lowerLevelIMax, lowerLevelMax, evalOps,
          lookupFunc, regSet, regGet, evalPred, h2, h]
      simp [h1, h2, Nat.max_def]; omega

/-- AST-compiled `compiledLevelExample` matches `Level.eval` on `.max (.succ (.param 0)) (.param 1)`. -/
theorem eval_compiledLevelExample (p0 p1 : Nat) :
    evalFunc [("tlean_level_max", lowerLevelMax)] compiledLevelExample [p0, p1] =
      Level.eval (fun i => if i == 0 then p0 else p1) (.max (.succ (.param 0)) (.param 1)) := by
  have hstruct : compiledLevelExample =
      { name := "tlean_compiled_level_max_succ"
        params := [("p0", .i64), ("p1", .i64)]
        retTy := .i64
        ops :=
          [ .constI64 "lv_0" 1
          , .addi64 "lv_1" "p0" "lv_0"
          , .callI64 "lv_2" "tlean_level_max" ["lv_1", "p1"]
          ]
        retVal := "lv_2" } := rfl
  rw [hstruct]
  by_cases h : p1 < p0 + 1
  · have h1 : evalFunc [("tlean_level_max", lowerLevelMax)]
        { name := "tlean_compiled_level_max_succ"
          params := [("p0", .i64), ("p1", .i64)]
          retTy := .i64
          ops :=
            [ .constI64 "lv_0" 1
            , .addi64 "lv_1" "p0" "lv_0"
            , .callI64 "lv_2" "tlean_level_max" ["lv_1", "p1"]
            ]
          retVal := "lv_2" } [p0, p1] = p0 + 1 := by
      simp [evalFunc, evalFuncFuel, lowerLevelMax, evalOps, lookupFunc, regSet, regGet, evalPred, h]
    simp [h1, Level.eval, Nat.max_def]; omega
  · have h1 : evalFunc [("tlean_level_max", lowerLevelMax)]
        { name := "tlean_compiled_level_max_succ"
          params := [("p0", .i64), ("p1", .i64)]
          retTy := .i64
          ops :=
            [ .constI64 "lv_0" 1
            , .addi64 "lv_1" "p0" "lv_0"
            , .callI64 "lv_2" "tlean_level_max" ["lv_1", "p1"]
            ]
          retVal := "lv_2" } [p0, p1] = p1 := by
      simp [evalFunc, evalFuncFuel, lowerLevelMax, evalOps, lookupFunc, regSet, regGet, evalPred, h]
    simp [h1, Level.eval, Nat.max_def]; omega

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
