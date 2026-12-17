import Titanium.Codegen.Lower
import Titanium.Kernel.ExprArena

namespace Titanium.Metatheory

open Titanium.Codegen
open Titanium.Kernel.ExprArena

private def arenaFnEnv : List (String × MLIRFunc) :=
  [ ("tlean_level_max", lowerLevelMax)
  , ("tlean_level_imax", lowerLevelIMax)
  , ("tlean_env_can_commit", lowerEnvCanCommit)
  , ("tlean_tc_sort_type", lowerSortType)
  , ("tlean_ind_allow_large_elim", lowerAllowLargeElim)
  , ("tlean_defeq_proof_irrel", lowerProofIrrelRule)
  ]

private def toArenaStdin (bytes : List Nat) : List Int :=
  bytes.map Int.ofNat

set_option maxRecDepth 20000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on empty EOF (`0`). -/
theorem eval_lowerExprArenaChecker_empty_eof :
    evalFuncStateful 2 arenaFnEnv lowerExprArenaChecker [] [] =
      Int.ofNat (runArenaBytes []) :=
  rfl

set_option maxRecDepth 20000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on unknown opcode `[9, 0, 0, 0]` (`1`). -/
theorem eval_lowerExprArenaChecker_rejectBadOpcode :
    evalFuncStateful 2 arenaFnEnv lowerExprArenaChecker [] (toArenaStdin [9, 0, 0, 0]) =
      Int.ofNat (runArenaBytes [9, 0, 0, 0]) :=
  rfl

theorem evalOpsStateful_andi64_neg_one :
    regGetInt (evalOpsStateful 2 2 arenaFnEnv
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
  , (Reg.named "c9", 9)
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
    arenaStepSummary (evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 0 0 0 0 0, arenaInitMem, [1, 0, 0, 0]⟩) = (0, 0, 1, 1, 1, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `checkType 0 0 0` on empty arena fails with `err_next = 1`. -/
theorem eval_lowerExprArenaStep_checkTypeOOB :
    arenaStepSummary (evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 0 0 0 0 0, arenaInitMem, [6, 0, 0, 0]⟩) = (1, 1, 0, 0, 0, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on `progArenaSort0` (`0`). -/
theorem eval_lowerExprArenaChecker_validSort0 :
    evalFuncStateful 4 arenaFnEnv lowerExprArenaChecker [] (toArenaStdin (encodeArenaProgram progArenaSort0)) =
      Int.ofNat (runArenaBytes (encodeArenaProgram progArenaSort0)) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Lowered `lowerExprArenaChecker` matches `ExprArena.runArenaBytes` on `progArenaRejectUnboundBVar` (`1`). -/
theorem eval_lowerExprArenaChecker_rejectUnboundBVar :
    evalFuncStateful 4 arenaFnEnv lowerExprArenaChecker []
      (toArenaStdin (encodeArenaProgram progArenaRejectUnboundBVar)) =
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
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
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
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 3 0 0 1 0, mem0, [1, 4, 2, 1]⟩
    listGetInt (memGet st.mem (Reg.named "n_val")) 3 = 0 :=
  rfl

theorem evalStmtStateful_ifI64_true :
    regGetInt (evalStmtStatefulWith arenaFnEnv (fun _ _ s => (0, s)) 2
      (.ifI64 (Reg.named "out") (Reg.named "cond")
        [.ops [.constI64 (Reg.named "t") 7]] (Reg.named "t")
        [.ops [.constI64 (Reg.named "f") 9]] (Reg.named "f"))
      ⟨[(Reg.named "cond", 1)], [], []⟩).regs (Reg.named "out") = 7 :=
  rfl

theorem evalStmtStateful_ifI64_false :
    regGetInt (evalStmtStatefulWith arenaFnEnv (fun _ _ s => (0, s)) 2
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
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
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
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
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
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 6 0 0 1 1, mem0, [1, 3, 3, 5]⟩
    listGetInt (memGet st.mem (Reg.named "n_val")) 6 = 0 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `checkHasType` (`op = 8`) accepts `(λ (p : Prop) => p) : (Prop -> Prop)`. -/
theorem eval_lowerExprArenaStep_checkHasType_ok :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_tag", [(0, 0), (1, 5), (2, 1), (3, 4), (256, 0)])
      , (Reg.named "n_a", [(0, 0), (1, 0), (2, 0), (3, 0), (256, 0)])
      , (Reg.named "n_b", [(0, 0), (1, 0), (2, 0), (3, 2), (256, 0)])
      , (Reg.named "n_val", [(0, 1), (1, 1), (2, 1), (3, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (1, 0), (2, 1), (3, 0), (256, 0)])
      , (Reg.named "t_tag", [(0, 0), (1, 0), (2, 0), (3, 2), (256, 0)])
      , (Reg.named "t_a", [(0, 1), (1, 0), (2, 0), (3, 0), (256, 0)])
      , (Reg.named "t_b", [(0, 0), (1, 0), (2, 0), (3, 0), (256, 0)])
      , (Reg.named "t_c", [(0, 0), (1, 0), (2, 0), (3, 0), (256, 0)])
      , (Reg.named "w_tag", [(0, 0), (1, 5), (2, 1), (3, 4), (256, 0)])
      , (Reg.named "w_a", [(0, 0), (1, 0), (2, 0), (3, 0), (256, 0)])
      ] ++ arenaInitMem
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 4 0 0 1 0, mem0, [8, 1, 3, 0]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (0, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Single-step theorem on `lowerExprArenaStepOps`: `checkHasType` (`op = 8`) rejects `(λ (p : Prop) => Type 0) : (Prop -> Prop)`. -/
theorem eval_lowerExprArenaStep_checkHasType_reject :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "n_tag", [(0, 0), (1, 0), (2, 5), (3, 0), (4, 4), (256, 0)])
      , (Reg.named "n_a", [(0, 0), (1, 1), (2, 0), (3, 1), (4, 0), (256, 0)])
      , (Reg.named "n_b", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 3), (256, 0)])
      , (Reg.named "n_val", [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (256, 0)])
      , (Reg.named "n_sc", [(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (256, 0)])
      , (Reg.named "t_tag", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 2), (256, 0)])
      , (Reg.named "t_a", [(0, 1), (1, 2), (2, 0), (3, 2), (4, 0), (256, 0)])
      , (Reg.named "t_b", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (256, 0)])
      , (Reg.named "t_c", [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (256, 0)])
      , (Reg.named "w_tag", [(0, 0), (1, 0), (2, 5), (3, 0), (4, 4), (256, 0)])
      , (Reg.named "w_a", [(0, 0), (1, 1), (2, 0), (3, 1), (4, 0), (256, 0)])
      ] ++ arenaInitMem
    let st := evalOpsStateful 2 2 arenaFnEnv lowerExprArenaStepOps
      ⟨arenaInitRegs 5 0 0 1 0, mem0, [8, 2, 4, 0]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

end Titanium.Metatheory
