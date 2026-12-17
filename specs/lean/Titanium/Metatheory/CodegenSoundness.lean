import Titanium.Codegen.Lower
import Titanium.Kernel.Bytecode
import Titanium.Kernel.ExprArena

namespace Titanium.Metatheory

open Titanium.Codegen
open Titanium.Kernel
open Titanium.Kernel.Bytecode
open Titanium.Kernel.ExprArena

private def kernelFnEnv : List (String × MLIRFunc) :=
  [("tlean_level_max", lowerLevelMax), ("tlean_level_imax", lowerLevelIMax)]

/-- Lowered `tlean_level_max` computes `Nat.max a b` for all `a, b`. -/
theorem eval_lowerLevelMax_fuel (cf a b : Nat) :
    evalFuncFuel cf [] lowerLevelMax [a, b] = Nat.max a b := by
  by_cases h : b < a
  · have h1 : evalFuncFuel cf [] lowerLevelMax [a, b] = a := by
      unfold evalFuncFuel
      simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, h]
    rw [h1]; simp [Nat.max_def]; omega
  · have h1 : evalFuncFuel cf [] lowerLevelMax [a, b] = b := by
      unfold evalFuncFuel
      simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, h]
    rw [h1]; simp [Nat.max_def]; omega

theorem eval_lowerLevelMax (a b : Nat) :
    evalFunc [] lowerLevelMax [a, b] = Nat.max a b :=
  eval_lowerLevelMax_fuel 16 a b

/-- Lowered `tlean_level_imax` computes `if b == 0 then 0 else Nat.max a b` for all `a, b`. -/
theorem eval_lowerLevelIMax_fuel (cf a b : Nat) :
    evalFuncFuel (cf + 1) kernelFnEnv lowerLevelIMax [a, b] =
      (if b == 0 then 0 else Nat.max a b) := by
  by_cases hb : b = 0
  · subst hb
    unfold evalFuncFuel
    simp [lowerLevelIMax, evalOpsWith, regSet, regGet, evalPred]
  · by_cases h : b < a
    · have h1 : evalFuncFuel (cf + 1) kernelFnEnv lowerLevelIMax [a, b] = a := by
        unfold evalFuncFuel
        simp only [kernelFnEnv, lowerLevelIMax, evalOpsWith, lookupFunc, regSet, regGet, evalPred,
          List.map, List.zip, List.zipWith, List.reverse, Reg.named.injEq, String.reduceEq,
          ↓reduceIte]
        unfold evalFuncFuel
        simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, hb, h]
      simp [h1, hb, Nat.max_def]; omega
    · have h1 : evalFuncFuel (cf + 1) kernelFnEnv lowerLevelIMax [a, b] = b := by
        unfold evalFuncFuel
        simp only [kernelFnEnv, lowerLevelIMax, evalOpsWith, lookupFunc, regSet, regGet, evalPred,
          List.map, List.zip, List.zipWith, List.reverse, Reg.named.injEq, String.reduceEq,
          ↓reduceIte]
        unfold evalFuncFuel
        simp [lowerLevelMax, evalOpsWith, regSet, regGet, evalPred, hb, h]
      simp [h1, hb, Nat.max_def]; omega

theorem eval_lowerLevelIMax (a b : Nat) :
    evalFunc kernelFnEnv lowerLevelIMax [a, b] =
      (if b == 0 then 0 else Nat.max a b) :=
  eval_lowerLevelIMax_fuel 15 a b

/-- Lowered `tlean_tc_sort_type` computes `u + 1` (`Sort u : Sort (u + 1)`). -/
theorem eval_lowerSortType (u : Nat) :
    evalFunc [] lowerSortType [u] = u + 1 := rfl

/-- Lowered `tlean_tc_forall_sort` computes `if u2 == 0 then 0 else Nat.max u1 u2`. -/
theorem eval_lowerForallSort (u1 u2 : Nat) :
    evalFunc kernelFnEnv lowerForallSort [u1, u2] =
      (if u2 == 0 then 0 else Nat.max u1 u2) := by
  have h : evalFunc kernelFnEnv lowerForallSort [u1, u2] =
      evalFuncFuel 15 kernelFnEnv lowerLevelIMax [u1, u2] := by
    unfold evalFunc evalFuncFuel
    simp only [lowerForallSort, evalOpsWith, regSet, regGet, lookupFunc, kernelFnEnv,
      List.map, List.zip, List.zipWith, List.reverse, ↓reduceIte]
    rfl
  rw [h]
  exact eval_lowerLevelIMax_fuel 14 u1 u2

/-- Universal correctness of `lowerEnvCanCommit` over arbitrary `(e, d, b, c, k : Nat)`. -/
theorem eval_lowerEnvCanCommit (e d b c k : Nat) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] =
      (if ((e &&& b == 0) && (d &&& b == 0) && ((d &&& e) == d) && decide (c < k)) then 1 else 0) := by
  unfold evalFunc evalFuncFuel
  simp [lowerEnvCanCommit, evalOpsWith, regSet, regGet, evalPred]
  by_cases h1 : (e &&& b == 0) = true <;>
  by_cases h2 : (d &&& b == 0) = true <;>
  by_cases h3 : ((d &&& e) == d) = true <;>
  by_cases h4 : c < k <;>
  simp [h4, and_assoc]

/-- Universal rejection: any duplicate declaration (`e &&& b != 0`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_dup (e d b c k : Nat) (h : (e &&& b == 0) = false) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Universal rejection: any self-cycle (`d &&& b != 0`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_self_cycle (e d b c k : Nat) (h : (d &&& b == 0) = false) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Universal rejection: any missing dependency (`d &&& e != d`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_missing_dep (e d b c k : Nat) (h : ((d &&& e) == d) = false) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Universal rejection: any capacity overflow (`c >= k`) is rejected. -/
theorem eval_lowerEnvCanCommit_rejects_any_cap_overflow (e d b c k : Nat) (h : ¬(c < k)) :
    evalFunc [] lowerEnvCanCommit [e, d, b, c, k] = 0 := by
  simp [eval_lowerEnvCanCommit, h]

/-- Sequential compositionality of `evalOpsWith` over `ops1 ++ ops2`. -/
theorem evalOpsWith_append (evalCall : String → List Nat → Nat)
    (ops1 ops2 : List MLIROp) (regs : List (Reg × Nat)) :
    evalOpsWith evalCall (ops1 ++ ops2) regs =
      evalOpsWith evalCall ops2 (evalOpsWith evalCall ops1 regs) := by
  induction ops1 generalizing regs with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, evalOpsWith]
    exact ih _

private theorem regGet_regSet_ne (regs : List (Reg × Nat)) {r1 r2 : Reg} (v : Nat) (h : r1 ≠ r2) :
    regGet (regSet regs r1 v) r2 = regGet regs r2 := by
  simp [regGet, regSet, h]

private theorem lowerLevelExpr_nextId_le (l : Level) (nextId : Nat) :
    nextId ≤ (lowerLevelExpr l nextId).2.2 := by
  induction l generalizing nextId with
  | zero => simp [lowerLevelExpr]
  | succ inner ih =>
    simp only [lowerLevelExpr]
    exact Nat.le_trans (ih nextId) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | max l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr]
    exact Nat.le_trans (ih1 nextId) (Nat.le_trans (ih2 _) (Nat.le_succ _))
  | imax l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr]
    exact Nat.le_trans (ih1 nextId) (Nat.le_trans (ih2 _) (Nat.le_succ _))
  | param _ => simp [lowerLevelExpr]

private def isFreshAbove (nextId : Nat) : Reg → Prop
  | .tmp j => nextId ≤ j
  | .named _ => False
  | .param _ => False
  | .proj _ _ => False

private theorem lowerLevelExpr_ret_not_fresh (l : Level) (nextId : Nat) :
    ¬isFreshAbove (lowerLevelExpr l nextId).2.2 (lowerLevelExpr l nextId).2.1 := by
  cases l <;> simp [lowerLevelExpr, isFreshAbove]

private theorem lowerLevelExpr_preserves_non_fresh (evalCall : String → List Nat → Nat)
    (l : Level) (nextId : Nat) (regs : List (Reg × Nat)) (r : Reg)
    (hr : ¬isFreshAbove nextId r) :
    regGet (evalOpsWith evalCall (lowerLevelExpr l nextId).1 regs) r = regGet regs r := by
  induction l generalizing nextId regs with
  | zero =>
    simp only [lowerLevelExpr, evalOpsWith]
    have hne : Reg.tmp nextId ≠ r := by
      intro h; subst h; exact hr (Nat.le_refl nextId)
    exact regGet_regSet_ne regs 0 hne
  | succ inner ih =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hle : nextId ≤ (lowerLevelExpr inner nextId).2.2 := lowerLevelExpr_nextId_le inner nextId
    have hne1 : Reg.tmp (lowerLevelExpr inner nextId).2.2 ≠ r := by
      intro h; rw [← h] at hr; exact hr hle
    have hne2 : Reg.tmp ((lowerLevelExpr inner nextId).2.2 + 1) ≠ r := by
      intro h; rw [← h] at hr; exact hr (Nat.le_trans hle (Nat.le_succ _))
    rw [regGet_regSet_ne _ _ hne2, regGet_regSet_ne _ _ hne1]
    exact ih nextId regs hr
  | max l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hle1 : nextId ≤ (lowerLevelExpr l1 nextId).2.2 := lowerLevelExpr_nextId_le l1 nextId
    have hle2 : (lowerLevelExpr l1 nextId).2.2 ≤ (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 :=
      lowerLevelExpr_nextId_le l2 (lowerLevelExpr l1 nextId).2.2
    have hne : Reg.tmp (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 ≠ r := by
      intro h; rw [← h] at hr; exact hr (Nat.le_trans hle1 hle2)
    have hr1 : ¬isFreshAbove (lowerLevelExpr l1 nextId).2.2 r := by
      cases r with
      | tmp j => simp [isFreshAbove] at hr ⊢; omega
      | named _ => simp [isFreshAbove]
      | param _ => simp [isFreshAbove]
      | proj _ _ => simp [isFreshAbove]
    rw [regGet_regSet_ne _ _ hne, ih2 (lowerLevelExpr l1 nextId).2.2 _ hr1, ih1 nextId regs hr]
  | imax l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hle1 : nextId ≤ (lowerLevelExpr l1 nextId).2.2 := lowerLevelExpr_nextId_le l1 nextId
    have hle2 : (lowerLevelExpr l1 nextId).2.2 ≤ (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 :=
      lowerLevelExpr_nextId_le l2 (lowerLevelExpr l1 nextId).2.2
    have hne : Reg.tmp (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.2 ≠ r := by
      intro h; rw [← h] at hr; exact hr (Nat.le_trans hle1 hle2)
    have hr1 : ¬isFreshAbove (lowerLevelExpr l1 nextId).2.2 r := by
      cases r with
      | tmp j => simp [isFreshAbove] at hr ⊢; omega
      | named _ => simp [isFreshAbove]
      | param _ => simp [isFreshAbove]
      | proj _ _ => simp [isFreshAbove]
    rw [regGet_regSet_ne _ _ hne, ih2 (lowerLevelExpr l1 nextId).2.2 _ hr1, ih1 nextId regs hr]
  | param _ => rfl

/-- Unbounded soundness of `lowerLevelExpr`: for ANY `l : Level`, executing its lowered
    MLIR ops evaluates to `Level.eval v l` in the returned register. -/
theorem eval_lowerLevelExpr_sound (cf : Nat) (v : Nat → Nat) (l : Level)
    (nextId : Nat) (regs : List (Reg × Nat))
    (hParams : ∀ id, regGet regs (.param id) = v id) :
    regGet (evalOps (cf + 2) kernelFnEnv (lowerLevelExpr l nextId).1 regs)
      (lowerLevelExpr l nextId).2.1 = Level.eval v l := by
  simp only [evalOps]
  induction l generalizing nextId regs with
  | zero =>
    simp [lowerLevelExpr, evalOpsWith, regGet, regSet, Level.eval]
  | succ inner ih =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hrf : ¬isFreshAbove (lowerLevelExpr inner nextId).2.2 (lowerLevelExpr inner nextId).2.1 :=
      lowerLevelExpr_ret_not_fresh inner nextId
    have hne_r1 : Reg.tmp (lowerLevelExpr inner nextId).2.2 ≠ (lowerLevelExpr inner nextId).2.1 := by
      intro h; rw [← h] at hrf; exact hrf (Nat.le_refl _)
    have h1 := ih nextId regs hParams
    simp only [regGet, regSet, ↓reduceIte, hne_r1, Level.eval]
    rw [h1]
  | max l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hParams1 : ∀ id, regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (.param id) = v id := fun id => by
      rw [lowerLevelExpr_preserves_non_fresh _ l1 nextId regs (.param id) (by simp [isFreshAbove])]
      exact hParams id
    have h1 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (lowerLevelExpr l1 nextId).2.1 = Level.eval v l1 :=
      ih1 nextId regs hParams
    have h2 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).1
        (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
          (lowerLevelExpr l1 nextId).1 regs))
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.1 = Level.eval v l2 :=
      ih2 (lowerLevelExpr l1 nextId).2.2 _ hParams1
    have hpres1 := lowerLevelExpr_preserves_non_fresh
      (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
      l2 (lowerLevelExpr l1 nextId).2.2
      (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs)
      (lowerLevelExpr l1 nextId).2.1 (lowerLevelExpr_ret_not_fresh l1 nextId)
    simp only [regGet, regSet, ↓reduceIte, List.map]
    erw [hpres1, h1, h2]
    simp only [lookupFunc, kernelFnEnv, beq_iff_eq, ↓reduceIte]
    exact eval_lowerLevelMax_fuel (cf + 1) (Level.eval v l1) (Level.eval v l2)
  | imax l1 l2 ih1 ih2 =>
    simp only [lowerLevelExpr, evalOpsWith_append, evalOpsWith]
    have hParams1 : ∀ id, regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (.param id) = v id := fun id => by
      rw [lowerLevelExpr_preserves_non_fresh _ l1 nextId regs (.param id) (by simp [isFreshAbove])]
      exact hParams id
    have h1 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs) (lowerLevelExpr l1 nextId).2.1 = Level.eval v l1 :=
      ih1 nextId regs hParams
    have h2 : regGet (evalOpsWith
        (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).1
        (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
          | none => 0
          | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
          (lowerLevelExpr l1 nextId).1 regs))
        (lowerLevelExpr l2 (lowerLevelExpr l1 nextId).2.2).2.1 = Level.eval v l2 :=
      ih2 (lowerLevelExpr l1 nextId).2.2 _ hParams1
    have hpres1 := lowerLevelExpr_preserves_non_fresh
      (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
      l2 (lowerLevelExpr l1 nextId).2.2
      (evalOpsWith (fun callee args => match lookupFunc kernelFnEnv callee with
        | none => 0
        | some g => evalFuncFuel (cf + 1) kernelFnEnv g args)
        (lowerLevelExpr l1 nextId).1 regs)
      (lowerLevelExpr l1 nextId).2.1 (lowerLevelExpr_ret_not_fresh l1 nextId)
    simp only [regGet, regSet, ↓reduceIte, List.map]
    erw [hpres1, h1, h2]
    simp only [lookupFunc, kernelFnEnv, beq_iff_eq, ↓reduceIte]
    exact eval_lowerLevelIMax_fuel cf (Level.eval v l1) (Level.eval v l2)
  | param id =>
    simp [lowerLevelExpr, evalOpsWith, Level.eval, hParams id]

/-- Unbounded corollary: `compileLevelFunc` preserves `Level.eval` for any `l : Level`. -/
theorem eval_compileLevelFunc (name : String) (paramCount : Nat) (l : Level)
    (v : Nat → Nat) (argVals : List Nat)
    (hArgs : ∀ id, regGet (((List.range paramCount).map fun i => (Reg.param i, MLIRType.i64)).map Prod.fst |>.zip argVals).reverse (.param id) = v id) :
    evalFunc kernelFnEnv (compileLevelFunc name paramCount l) argVals = Level.eval v l :=
  eval_lowerLevelExpr_sound 14 v l 0 _ hArgs

/-- Universal correctness of `lowerAllowLargeElim` over all `(isProp, numCtors, allFieldsProp, targetLvl : Nat)`. -/
theorem eval_lowerAllowLargeElim (isProp numCtors allFieldsProp targetLvl : Nat) :
    evalFunc [] lowerAllowLargeElim [isProp, numCtors, allFieldsProp, targetLvl] =
      (if ((isProp == 0) || (targetLvl == 0) || (numCtors == 0) || ((numCtors == 1) && (0 < allFieldsProp))) then 1 else 0) := by
  unfold evalFunc evalFuncFuel
  simp [lowerAllowLargeElim, evalOpsWith, regSet, regGet, evalPred]
  by_cases h1 : isProp = 0 <;>
  by_cases h2 : targetLvl = 0 <;>
  by_cases h3 : numCtors = 0 <;>
  by_cases h4 : numCtors = 1 <;>
  by_cases h5 : 0 < allFieldsProp <;>
  simp [h1, h2, h3, h4, h5]
  all_goals omega

/-- Universal soundness corollary: multi-constructor `Prop` inductives cannot eliminate into `Type`. -/
theorem eval_lowerAllowLargeElim_rejects_multi_ctor_prop
    (isProp numCtors allFieldsProp targetLvl : Nat)
    (hp : isProp ≠ 0) (hc : 2 ≤ numCtors) (ht : targetLvl ≠ 0) :
    evalFunc [] lowerAllowLargeElim [isProp, numCtors, allFieldsProp, targetLvl] = 0 := by
  rw [eval_lowerAllowLargeElim]
  have h1 : (isProp == 0) = false := beq_false_of_ne hp
  have h2 : (targetLvl == 0) = false := beq_false_of_ne ht
  have h3 : (numCtors == 0) = false := beq_false_of_ne (by omega)
  have h4 : (numCtors == 1) = false := beq_false_of_ne (by omega)
  simp [h1, h2, h3, h4]

/-- Universal correctness of `lowerProofIrrelRule` over all `(structEq, typesEq, typeSortLvl : Nat)`. -/
theorem eval_lowerProofIrrelRule (structEq typesEq typeSortLvl : Nat) :
    evalFunc [] lowerProofIrrelRule [structEq, typesEq, typeSortLvl] =
      (if ((0 < structEq) || ((0 < typesEq) && (typeSortLvl == 0))) then 1 else 0) := by
  unfold evalFunc evalFuncFuel
  simp [lowerProofIrrelRule, evalOpsWith, regSet, regGet, evalPred]
  by_cases h1 : 0 < structEq <;>
  by_cases h2 : 0 < typesEq <;>
  by_cases h3 : typeSortLvl = 0 <;>
  simp [h1, h2, h3]
  all_goals omega

private def vmFnEnv : List (String × MLIRFunc) :=
  [ ("tlean_level_max", lowerLevelMax)
  , ("tlean_level_imax", lowerLevelIMax)
  , ("tlean_env_can_commit", lowerEnvCanCommit)
  , ("tlean_tc_sort_type", lowerSortType)
  , ("tlean_ind_allow_large_elim", lowerAllowLargeElim)
  , ("tlean_defeq_proof_irrel", lowerProofIrrelRule)
  ]

private def toStdin (bytes : List Nat) : List Int :=
  bytes.map Int.ofNat

section BytecodeVMProofs

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on empty EOF (`0`). -/
theorem eval_lowerBytecodeVM_empty_eof :
    evalFuncStateful 2 vmFnEnv lowerBytecodeVM [] [] =
      Int.ofNat (runBytecodeBytes []) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on `.push 7, .halt` (`0`). -/
theorem eval_lowerBytecodeVM_validPushHalt :
    evalFuncStateful 3 vmFnEnv lowerBytecodeVM [] (toStdin (encodeProgram [.push 7, .halt])) =
      Int.ofNat (runBytecodeBytes (encodeProgram [.push 7, .halt])) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on unknown opcode `[9, 0]` (`1`). -/
theorem eval_lowerBytecodeVM_rejectBadOpcode :
    evalFuncStateful 2 vmFnEnv lowerBytecodeVM [] (toStdin [9, 0]) =
      Int.ofNat (runBytecodeBytes [9, 0]) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on truncated odd byte `[1]` (`1`). -/
theorem eval_lowerBytecodeVM_rejectTruncatedEOF :
    evalFuncStateful 2 vmFnEnv lowerBytecodeVM [] (toStdin [1]) =
      Int.ofNat (runBytecodeBytes [1]) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerBytecodeVM` matches `Bytecode.runBytecodeBytes` on `progRejectStackUnderflow` (`1`). -/
theorem eval_lowerBytecodeVM_rejectStackUnderflow :
    evalFuncStateful 4 vmFnEnv lowerBytecodeVM [] (toStdin (encodeProgram progRejectStackUnderflow)) =
      Int.ofNat (runBytecodeBytes (encodeProgram progRejectStackUnderflow)) :=
  rfl

/-- `evalPredInt .ult` treats `-1 : i64` as `2^64 - 1`, matching LLVM `icmp ult`. -/
theorem evalPredInt_ult_neg_one :
    evalPredInt .ult (-1) 9 = 0 :=
  rfl

private def stepInitRegs (sp : Nat) : List (Reg × Int) :=
  [ (Reg.named "sp", Int.ofNat sp)
  , (Reg.named "err", 0)
  , (Reg.named "done", 0)
  , (Reg.named "c0", 0)
  , (Reg.named "c1", 1)
  , (Reg.named "c2", 2)
  , (Reg.named "c3", 3)
  , (Reg.named "c4", 4)
  , (Reg.named "c5", 5)
  , (Reg.named "c6", 6)
  , (Reg.named "c7", 7)
  , (Reg.named "c8", 8)
  , (Reg.named "c9", 9)
  , (Reg.named "c256", 256)
  ]

private def bytecodeStepSummary (st : VMExecState) : Int × Int × Int × Int × Int :=
  match st with
  | ⟨regs, mem, _⟩ =>
    ( regGetInt regs (Reg.named "err_next")
    , regGetInt regs (Reg.named "done_next")
    , regGetInt regs (Reg.named "sp_next")
    , listGetInt (memGet mem (Reg.named "stack")) 0
    , listGetInt (memGet mem (Reg.named "stack")) 256
    )

set_option maxRecDepth 20000 in
/-- Single-step theorem on `lowerBytecodeStepOps`: EOF (`stdin = []`) halts cleanly with `err = 0`. -/
theorem eval_lowerBytecodeStep_eof :
    bytecodeStepSummary (evalOpsStateful 2 2 vmFnEnv lowerBytecodeStepOps
      ⟨stepInitRegs 0, [(Reg.named "stack", [(256, 0)])], []⟩) = (0, 1, 0, 0, 0) :=
  rfl

set_option maxRecDepth 20000 in
/-- Single-step theorem on `lowerBytecodeStepOps`: `OP_HALT` (`[0, 0]`) halts cleanly and keeps sink `256` at `0`. -/
theorem eval_lowerBytecodeStep_halt :
    bytecodeStepSummary (evalOpsStateful 2 2 vmFnEnv lowerBytecodeStepOps
      ⟨stepInitRegs 0, [(Reg.named "stack", [(256, 0)])], [0, 0]⟩) = (0, 1, 0, 0, 0) :=
  rfl

set_option maxRecDepth 20000 in
/-- Single-step theorem on `lowerBytecodeStepOps`: `OP_PUSH 42` pushes `42` to `stack[0]` and preserves sink `256 = 0`. -/
theorem eval_lowerBytecodeStep_push :
    bytecodeStepSummary (evalOpsStateful 2 2 vmFnEnv lowerBytecodeStepOps
      ⟨stepInitRegs 0, [(Reg.named "stack", [(256, 0)])], [1, 42]⟩) = (0, 0, 1, 42, 0) :=
  rfl

end BytecodeVMProofs

section ExprArenaVMProofs

set_option maxRecDepth 20000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on empty EOF (`0`). -/
theorem eval_lowerExprArenaChecker_empty_eof :
    evalFuncStateful 2 vmFnEnv lowerExprArenaChecker [] [] =
      Int.ofNat (runArenaBytes []) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on unknown opcode `[7, 0, 0, 0]` (`1`). -/
theorem eval_lowerExprArenaChecker_rejectBadOpcode :
    evalFuncStateful 2 vmFnEnv lowerExprArenaChecker [] (toStdin [7, 0, 0, 0]) =
      Int.ofNat (runArenaBytes [7, 0, 0, 0]) :=
  rfl

theorem evalOpsStateful_andi64_neg_one :
    regGetInt (evalOpsStateful 2 2 vmFnEnv
      [ .constI64 (Reg.named "z") 0
      , .constI64 (Reg.named "one") 1
      , .subi64 (Reg.named "x") (Reg.named "z") (Reg.named "one")
      , .constI64 (Reg.named "m") 255
      , .andi64 (Reg.named "res") (Reg.named "x") (Reg.named "m")
      ] ⟨[], [], []⟩).regs (Reg.named "res") = 255 :=
  rfl

private def arenaInitRegs (nid csp curSc nextSc nconst : Nat) : List (Reg × Int) :=
  [ (Reg.named "nid", Int.ofNat nid)
  , (Reg.named "csp", Int.ofNat csp)
  , (Reg.named "cur_sc", Int.ofNat curSc)
  , (Reg.named "next_sc", Int.ofNat nextSc)
  , (Reg.named "nconst", Int.ofNat nconst)
  , (Reg.named "err", 0)
  , (Reg.named "done", 0)
  , (Reg.named "c0", 0)
  , (Reg.named "c1", 1)
  , (Reg.named "c2", 2)
  , (Reg.named "c3", 3)
  , (Reg.named "c4", 4)
  , (Reg.named "c5", 5)
  , (Reg.named "c6", 6)
  , (Reg.named "c7", 7)
  , (Reg.named "c8", 8)
  , (Reg.named "c16", 16)
  , (Reg.named "c64", 64)
  , (Reg.named "c255", 255)
  , (Reg.named "c256", 256)
  ]

private def arenaInitMem : List (Reg × List (Nat × Int)) :=
  [ (Reg.named "n_tag", [(256, 0)])
  , (Reg.named "n_a", [(256, 0)])
  , (Reg.named "n_b", [(256, 0)])
  , (Reg.named "n_c", [(256, 0)])
  , (Reg.named "n_val", [(256, 0)])
  , (Reg.named "n_sc", [(256, 0)])
  , (Reg.named "t_tag", [(256, 0)])
  , (Reg.named "t_a", [(256, 0)])
  , (Reg.named "t_b", [(256, 0)])
  , (Reg.named "t_c", [(256, 0)])
  , (Reg.named "w_tag", [(256, 0)])
  , (Reg.named "w_a", [(256, 0)])
  , (Reg.named "ctx", [(256, 0)])
  , (Reg.named "ctx_sc", [(256, 0)])
  , (Reg.named "sc_par", [(0, 0), (256, 0)])
  , (Reg.named "sc_dom", [(0, 256), (256, 0)])
  , (Reg.named "const_ty", [(256, 0)])
  ]

private def arenaStepSummary (st : VMExecState) : Int × Int × Int × Int × Int × Int :=
  match st with
  | ⟨regs, mem, _⟩ =>
    ( regGetInt regs (Reg.named "err_next")
    , regGetInt regs (Reg.named "done_next")
    , regGetInt regs (Reg.named "nid_next")
    , listGetInt (memGet mem (Reg.named "n_val")) 0
    , listGetInt (memGet mem (Reg.named "t_a")) 0
    , listGetInt (memGet mem (Reg.named "n_val")) 256
    )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `allocNode Sort 0` allocates valid `Sort 0 : Sort 1` at index `0`. -/
theorem eval_lowerExprArenaStep_allocSort0 :
    arenaStepSummary (evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 0 0 0 0 0, arenaInitMem, [1, 0, 0, 0]⟩) = (0, 0, 1, 1, 1, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `checkType 0 0 0` on empty arena fails with `err_next = 1`. -/
theorem eval_lowerExprArenaStep_checkTypeOOB :
    arenaStepSummary (evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 0 0 0 0 0, arenaInitMem, [6, 0, 0, 0]⟩) = (1, 1, 0, 0, 0, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on `progArenaSort0` (`0`). -/
theorem eval_lowerExprArenaChecker_validSort0 :
    evalFuncStateful 4 vmFnEnv lowerExprArenaChecker [] (toStdin (encodeArenaProgram progArenaSort0)) =
      Int.ofNat (runArenaBytes (encodeArenaProgram progArenaSort0)) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on `progArenaRejectUnboundBVar` (`1`). -/
theorem eval_lowerExprArenaChecker_rejectUnboundBVar :
    evalFuncStateful 4 vmFnEnv lowerExprArenaChecker []
      (toStdin (encodeArenaProgram progArenaRejectUnboundBVar)) =
      Int.ofNat (runArenaBytes (encodeArenaProgram progArenaRejectUnboundBVar)) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `checkType` on escaped node `1` (`n_sc[1] = 1`) fails (`err_next = 1, done_next = 1`). -/
theorem eval_lowerExprArenaStep_rejectEscapedBVar :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_val", [(0, 1), (1, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (1, 1), (256, 0)])
      , (Reg.named "t_tag", [(0, 0), (1, 0), (256, 0)])
      , (Reg.named "t_a", [(0, 1), (1, 0), (256, 0)])
      ] ++ arenaInitMem
    let st := evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 2 0 0 1 0, mem0, [6, 1, 0, 0]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: binder-forging `Lam Type0 body` where
    `body` has `scope = 1` with `sc_dom[1] = 0` (`Prop != Type0`) marks `n_val = 0`. -/
theorem eval_lowerExprArenaStep_rejectBinderForge :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_tag", [(0, 0), (1, 1), (2, 0), (256, 0)])
      , (Reg.named "n_a", [(0, 0), (1, 0), (2, 1), (256, 0)])
      , (Reg.named "n_b", [(0, 0), (1, 0), (2, 0), (256, 0)])
      , (Reg.named "n_c", [(0, 0), (1, 0), (2, 0), (256, 0)])
      , (Reg.named "n_val", [(0, 1), (1, 1), (2, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (1, 1), (2, 0), (256, 0)])
      , (Reg.named "t_tag", [(0, 0), (1, 0), (2, 0), (256, 0)])
      , (Reg.named "t_a", [(0, 1), (1, 0), (2, 2), (256, 0)])
      , (Reg.named "t_b", [(0, 0), (1, 0), (2, 0), (256, 0)])
      , (Reg.named "t_c", [(0, 0), (1, 0), (2, 0), (256, 0)])
      , (Reg.named "w_tag", [(0, 0), (1, 1), (2, 0), (256, 0)])
      , (Reg.named "w_a", [(0, 0), (1, 0), (2, 1), (256, 0)])
      , (Reg.named "ctx", [(256, 0)])
      , (Reg.named "ctx_sc", [(256, 0)])
      , (Reg.named "sc_par", [(0, 0), (1, 0), (256, 0)])
      , (Reg.named "sc_dom", [(0, 256), (1, 0), (256, 0)])
      , (Reg.named "const_ty", [(256, 0)])
      ]
    let st := evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 3 0 0 1 0, mem0, [1, 4, 2, 1]⟩
    listGetInt (memGet st.mem (Reg.named "n_val")) 3 = 0 :=
  rfl

theorem evalStmtStateful_ifI64_true :
    regGetInt (evalStmtStatefulWith vmFnEnv (fun _ _ s => (0, s)) 2
      (.ifI64 (Reg.named "out") (Reg.named "cond")
        [.ops [.constI64 (Reg.named "t") 7]] (Reg.named "t")
        [.ops [.constI64 (Reg.named "f") 9]] (Reg.named "f"))
      ⟨[(Reg.named "cond", 1)], [], []⟩).regs (Reg.named "out") = 7 :=
  rfl

theorem evalStmtStateful_ifI64_false :
    regGetInt (evalStmtStatefulWith vmFnEnv (fun _ _ s => (0, s)) 2
      (.ifI64 (Reg.named "out") (Reg.named "cond")
        [.ops [.constI64 (Reg.named "t") 7]] (Reg.named "t")
        [.ops [.constI64 (Reg.named "f") 9]] (Reg.named "f"))
      ⟨[(Reg.named "cond", 0)], [], []⟩).regs (Reg.named "out") = 9 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `commitConst 0` stores `const_ty[0] = 0` and increments `nconst`. -/
theorem eval_lowerExprArenaStep_commitConst :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_val", [(0, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (256, 0)])
      , (Reg.named "t_tag", [(0, 0), (256, 0)])
      , (Reg.named "const_ty", [(256, 0)])
      ] ++ arenaInitMem
    let st := evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 1 0 0 0 0, mem0, [7, 0, 0, 0]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "nconst_next"),
     listGetInt (memGet st.mem (Reg.named "const_ty")) 0) = (0, 1, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `allocNode (Const 0)` sets `t_tag = 1` (`NodeRef`) and `t_a = 1`. -/
theorem eval_lowerExprArenaStep_allocConst :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_val", [(0, 1), (1, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (1, 0), (256, 0)])
      , (Reg.named "w_tag", [(0, 0), (1, 5), (256, 0)])
      , (Reg.named "const_ty", [(0, 1), (256, 0)])
      ] ++ arenaInitMem
    let st := evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 2 0 0 0 1, mem0, [1, 2, 0, 0]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "n_val")) 2,
     listGetInt (memGet st.mem (Reg.named "t_tag")) 2,
     listGetInt (memGet st.mem (Reg.named "t_a")) 2) = (0, 1, 1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: higher-order mismatch applying `Const 0 : (Prop -> Prop) -> Prop`
    to `Lam Prop Type0` (`Prop -> Type 1`) marks `n_val = 0`. -/
theorem eval_lowerExprArenaStep_rejectHigherOrderMismatch :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_tag", [(0, 0), (1, 5), (2, 5), (3, 2), (4, 0), (5, 4), (256, 0)])
      , (Reg.named "n_a", [(0, 0), (1, 0), (2, 1), (3, 0), (4, 1), (5, 0), (256, 0)])
      , (Reg.named "n_b", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 4), (256, 0)])
      , (Reg.named "n_val", [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (5, 0), (256, 0)])
      , (Reg.named "t_tag", [(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 2), (256, 0)])
      , (Reg.named "t_a", [(0, 1), (1, 0), (2, 0), (3, 2), (4, 2), (5, 0), (256, 0)])
      , (Reg.named "t_b", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (256, 0)])
      , (Reg.named "t_c", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 2), (256, 0)])
      , (Reg.named "w_tag", [(0, 0), (1, 5), (2, 5), (3, 2), (4, 0), (5, 4), (256, 0)])
      , (Reg.named "w_a", [(0, 0), (1, 0), (2, 1), (3, 0), (4, 1), (5, 0), (256, 0)])
      , (Reg.named "ctx", [(256, 0)])
      , (Reg.named "ctx_sc", [(256, 0)])
      , (Reg.named "sc_par", [(0, 0), (1, 0), (256, 0)])
      , (Reg.named "sc_dom", [(0, 256), (1, 0), (256, 0)])
      , (Reg.named "const_ty", [(0, 2), (256, 0)])
      ]
    let st := evalOpsStateful 2 2 vmFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 6 0 0 1 1, mem0, [1, 3, 3, 5]⟩
    listGetInt (memGet st.mem (Reg.named "n_val")) 6 = 0 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF` type mismatch (`val` of type `Sort 2`
    against expected `ty` `Sort 0`) triggers `err_next = 1` on newline (`ch = 10`). -/
theorem eval_lowerExportStep_rejectDefMismatch :
    let regs0 : List (Reg × Int) :=
      [ (Reg.named "in_tag", 0), (Reg.named "tag_code", 0), (Reg.named "line_tag", 4262)
      , (Reg.named "cur_num", 2), (Reg.named "has_num", 1), (Reg.named "ntok", 2)
      , (Reg.named "err", 0), (Reg.named "done", 0)
      , (Reg.named "c0", 0), (Reg.named "c1", 1), (Reg.named "c2", 2), (Reg.named "c3", 3)
      , (Reg.named "c4", 4), (Reg.named "c5", 5), (Reg.named "c8", 8), (Reg.named "c9", 9)
      , (Reg.named "c10", 10), (Reg.named "c13", 13), (Reg.named "c32", 32), (Reg.named "c35", 35)
      , (Reg.named "c46", 46), (Reg.named "c48", 48), (Reg.named "c56", 56), (Reg.named "c58", 58)
      , (Reg.named "c64", 64), (Reg.named "c65", 65), (Reg.named "c91", 91), (Reg.named "c99", 99)
      , (Reg.named "c161", 161), (Reg.named "c163", 163), (Reg.named "c176", 176), (Reg.named "c179", 179)
      , (Reg.named "c256", 256), (Reg.named "c467", 467), (Reg.named "c685", 685)
      , (Reg.named "c691", 691), (Reg.named "c4262", 4262), (Reg.named "c21805", 21805)
      ]
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 1), (256, 0)])
      , (Reg.named "u_val", [(0, 0), (256, 0)])
      , (Reg.named "u_def", [(0, 1), (256, 0)])
      , (Reg.named "e_tag", [(1, 0), (2, 0), (256, 0)])
      , (Reg.named "e_a", [(1, 0), (2, 1), (256, 0)])
      , (Reg.named "e_b", [(256, 0)])
      , (Reg.named "e_tt", [(1, 0), (2, 0), (256, 0)])
      , (Reg.named "e_ta", [(1, 1), (2, 2), (256, 0)])
      , (Reg.named "e_def", [(1, 1), (2, 1), (256, 0)])
      , (Reg.named "c_ty", [(256, 0)])
      , (Reg.named "c_def", [(256, 0)])
      ]
    let st := evalOpsStateful 2 2 vmFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨regs0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

end ExprArenaVMProofs

end Titanium.Metatheory
