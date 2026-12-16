import Titanium.Kernel.Bytecode

namespace Titanium.Metatheory

open Titanium.Kernel
open Titanium.Kernel.Bytecode

theorem runBytecode_progValidLevelIMax :
    runBytecodeBytes (encodeProgram progValidLevelIMax) = 0 :=
  rfl

theorem runBytecode_progValidEnvAndInd :
    runBytecodeBytes (encodeProgram progValidEnvAndInd) = 0 :=
  rfl

theorem runBytecode_progValidProofIrrel :
    runBytecodeBytes (encodeProgram progValidProofIrrel) = 0 :=
  rfl

theorem runBytecode_progRejectDupCommit :
    runBytecodeBytes (encodeProgram progRejectDupCommit) = 1 :=
  rfl

theorem runBytecode_progRejectUnsoundLargeElim :
    runBytecodeBytes (encodeProgram progRejectUnsoundLargeElim) = 1 :=
  rfl

theorem runBytecode_progRejectStackUnderflow :
    runBytecodeBytes (encodeProgram progRejectStackUnderflow) = 1 :=
  rfl

private theorem stepBytecode_done_or_err (st : VMState) (op arg : Nat)
    (h : (st.done || st.err) = true) :
    stepBytecode st op arg = st := by
  simp [stepBytecode, h]

private theorem runBytesFrom_done_or_err (st : VMState) (bytes : List Nat)
    (h : (st.done || st.err) = true) :
    runBytesFrom st bytes = st := by
  unfold runBytesFrom
  simp [h]

private theorem runBytesFrom_cons2 (st : VMState) (op arg : Nat) (rest : List Nat) :
    runBytesFrom st (op :: arg :: rest) = runBytesFrom (stepBytecode st op arg) rest := by
  by_cases h : (st.done || st.err) = true
  · rw [runBytesFrom_done_or_err st _ h, stepBytecode_done_or_err st _ _ h, runBytesFrom_done_or_err st _ h]
  · have hfalse : (st.done || st.err) = false := Bool.eq_false_iff.mpr h
    conv => lhs; unfold runBytesFrom
    simp [hfalse]

private theorem runBytesFrom_encode_append (st : VMState) (p1 p2 : List Instr) :
    runBytesFrom st (encodeProgram (p1 ++ p2)) =
      runBytesFrom (runBytesFrom st (encodeProgram p1)) (encodeProgram p2) := by
  induction p1 generalizing st with
  | nil =>
    simp [encodeProgram]
    by_cases h : (st.done || st.err) = true
    · rw [runBytesFrom_done_or_err st [] h, runBytesFrom_done_or_err st (encodeProgram p2) h]
    · have hf : (st.done || st.err) = false := Bool.eq_false_iff.mpr h
      have hnil : runBytesFrom st [] = st := by
        conv => lhs; unfold runBytesFrom
        simp [hf]
      rw [hnil]
  | cons i rest ih =>
    cases i <;>
    · simp only [List.cons_append, encodeProgram, encodeInstr, List.nil_append]
      rw [runBytesFrom_cons2, runBytesFrom_cons2, ih]

/-- Stack headroom bound needed to evaluate `compileLevelToBytecode val l`. -/
def levelMaxStack : Level → Nat
  | .zero => 1
  | .succ l => levelMaxStack l
  | .max l1 l2 => Nat.max (levelMaxStack l1) (1 + levelMaxStack l2)
  | .imax l1 l2 => Nat.max (levelMaxStack l1) (1 + levelMaxStack l2)
  | .param _ => 1

/-- Unbounded compiler soundness: compiling any `Level` AST to bytecode evaluates to `Level.eval val l`
    on the VM stack (provided `val id < 256` and stack headroom >= `levelMaxStack l`). -/
theorem compileLevelToBytecode_sound (val : Nat → Nat) (hval : ∀ id, val id < 256)
    (l : Level) (stk : List Nat) (hcap : stk.length + levelMaxStack l ≤ 256) :
    runBytesFrom { stack := stk, err := false, done := false }
      (encodeProgram (compileLevelToBytecode val l)) =
      { stack := Level.eval val l :: stk, err := false, done := false } := by
  induction l generalizing stk with
  | zero =>
    simp only [compileLevelToBytecode, encodeProgram, encodeInstr, List.append_nil,
      levelMaxStack] at *
    rw [runBytesFrom_cons2]
    have hlt : ¬(stk.length ≥ 256) := by omega
    simp [stepBytecode, hlt, Level.eval, runBytesFrom]
  | succ inner ih =>
    simp only [compileLevelToBytecode, levelMaxStack] at *
    rw [runBytesFrom_encode_append, ih stk hcap]
    simp only [encodeProgram, encodeInstr, List.append_nil]
    rw [runBytesFrom_cons2]
    simp [stepBytecode, Level.eval, runBytesFrom]
  | max l1 l2 ih1 ih2 =>
    simp only [compileLevelToBytecode, levelMaxStack] at *
    have hm1 : levelMaxStack l1 ≤ Nat.max (levelMaxStack l1) (1 + levelMaxStack l2) :=
      Nat.le_max_left _ _
    have hm2 : 1 + levelMaxStack l2 ≤ Nat.max (levelMaxStack l1) (1 + levelMaxStack l2) :=
      Nat.le_max_right _ _
    rw [List.append_assoc, runBytesFrom_encode_append]
    have hcap1 : stk.length + levelMaxStack l1 ≤ 256 := by omega
    rw [ih1 stk hcap1]
    rw [runBytesFrom_encode_append]
    have hcap2 : (Level.eval val l1 :: stk).length + levelMaxStack l2 ≤ 256 := by
      simp; omega
    rw [ih2 (Level.eval val l1 :: stk) hcap2]
    simp only [encodeProgram, encodeInstr, List.append_nil]
    rw [runBytesFrom_cons2]
    simp [stepBytecode, Level.eval, runBytesFrom]
  | imax l1 l2 ih1 ih2 =>
    simp only [compileLevelToBytecode, levelMaxStack] at *
    have hm1 : levelMaxStack l1 ≤ Nat.max (levelMaxStack l1) (1 + levelMaxStack l2) :=
      Nat.le_max_left _ _
    have hm2 : 1 + levelMaxStack l2 ≤ Nat.max (levelMaxStack l1) (1 + levelMaxStack l2) :=
      Nat.le_max_right _ _
    rw [List.append_assoc, runBytesFrom_encode_append]
    have hcap1 : stk.length + levelMaxStack l1 ≤ 256 := by omega
    rw [ih1 stk hcap1]
    rw [runBytesFrom_encode_append]
    have hcap2 : (Level.eval val l1 :: stk).length + levelMaxStack l2 ≤ 256 := by
      simp; omega
    rw [ih2 (Level.eval val l1 :: stk) hcap2]
    simp only [encodeProgram, encodeInstr, List.append_nil]
    rw [runBytesFrom_cons2]
    simp [stepBytecode, Level.eval, runBytesFrom]
  | param id =>
    simp only [compileLevelToBytecode, encodeProgram, encodeInstr, List.append_nil,
      levelMaxStack] at *
    rw [runBytesFrom_cons2]
    have hlt : ¬(stk.length ≥ 256) := by omega
    have hmod : val id % 256 = val id := Nat.mod_eq_of_lt (hval id)
    simp [stepBytecode, hlt, hmod, Level.eval, runBytesFrom]

end Titanium.Metatheory