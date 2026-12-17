import Titanium.Codegen.Lower

namespace Titanium.Metatheory

open Titanium.Codegen

private def exportFnEnv : List (String × MLIRFunc) :=
  [ ("tlean_level_max", lowerLevelMax)
  , ("tlean_level_imax", lowerLevelIMax)
  , ("tlean_tc_sort_type", lowerSortType)
  ]

private def exportInitRegs (inTag tagCode lineTag curNum hasNum ntok pastL0 badCh seenDot tagPos quotInit : Nat) :
    List (Reg × Int) :=
  [ (Reg.named "in_tag", Int.ofNat inTag)
  , (Reg.named "tag_code", Int.ofNat tagCode)
  , (Reg.named "line_tag", Int.ofNat lineTag)
  , (Reg.named "cur_num", Int.ofNat curNum)
  , (Reg.named "has_num", Int.ofNat hasNum)
  , (Reg.named "ntok", Int.ofNat ntok)
  , (Reg.named "past_l0", Int.ofNat pastL0)
  , (Reg.named "bad_ch", Int.ofNat badCh)
  , (Reg.named "seen_dot", Int.ofNat seenDot)
  , (Reg.named "tag_pos", Int.ofNat tagPos)
  , (Reg.named "quot_init", Int.ofNat quotInit)
  , (Reg.named "err", 0)
  , (Reg.named "done", 0)
  , (Reg.named "c0", 0), (Reg.named "c1", 1), (Reg.named "c2", 2), (Reg.named "c3", 3)
  , (Reg.named "c4", 4), (Reg.named "c5", 5), (Reg.named "c6", 6), (Reg.named "c8", 8), (Reg.named "c9", 9)
  , (Reg.named "c10", 10), (Reg.named "c13", 13), (Reg.named "c32", 32), (Reg.named "c35", 35)
  , (Reg.named "c46", 46), (Reg.named "c48", 48), (Reg.named "c56", 56), (Reg.named "c58", 58)
  , (Reg.named "c64", 64), (Reg.named "c65", 65), (Reg.named "c67", 67), (Reg.named "c68", 68)
  , (Reg.named "c73", 73), (Reg.named "c83", 83), (Reg.named "c91", 91)
  , (Reg.named "c161", 161), (Reg.named "c163", 163), (Reg.named "c172", 172)
  , (Reg.named "c176", 176), (Reg.named "c179", 179), (Reg.named "c182", 182)
  , (Reg.named "c186", 186), (Reg.named "c457", 457), (Reg.named "c467", 467)
  , (Reg.named "c685", 685), (Reg.named "c691", 691), (Reg.named "c4096", 4096)
  , (Reg.named "c4262", 4262), (Reg.named "c21805", 21805), (Reg.named "c579060", 579060)
  ]

private def exportInitMem : List (Reg × List (Nat × Int)) :=
  [ (Reg.named "tok", [(4096, 0)])
  , (Reg.named "u_val", [(0, 0), (4096, 0)])
  , (Reg.named "u_def", [(0, 1), (4096, 0)])
  , (Reg.named "e_tag", [(4096, 0)])
  , (Reg.named "e_a", [(4096, 0)])
  , (Reg.named "e_b", [(4096, 0)])
  , (Reg.named "e_tt", [(4096, 0)])
  , (Reg.named "e_tc", [(4096, 0)])
  , (Reg.named "e_ta", [(4096, 0)])
  , (Reg.named "e_def", [(4096, 0)])
  , (Reg.named "c_ty", [(4096, 0)])
  , (Reg.named "c_def", [(4096, 0)])
  ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF` type mismatch (`val` of type `Sort 2`
    against expected `ty` `Sort 0`) triggers `err_next = 1` on newline (`ch = 10`). -/
theorem eval_lowerExportStep_rejectDefMismatch :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 1), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (2, 0), (4096, 0)])
      , (Reg.named "e_a", [(1, 0), (2, 1), (4096, 0)])
      , (Reg.named "e_tt", [(1, 0), (2, 0), (4096, 0)])
      , (Reg.named "e_ta", [(1, 1), (2, 2), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (2, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 2 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF 5000 2 1` (`t0 = 5000 >= 4096`) fails with `err_next = 1`
    and leaves `c_def[5000]` untouched (`0`). -/
theorem eval_lowerExportStep_rejectDefOOB :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 5000), (1, 2), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (2, 0), (4096, 0)])
      , (Reg.named "e_a", [(1, 0), (2, 1), (4096, 0)])
      , (Reg.named "e_tt", [(1, 0), (2, 0), (4096, 0)])
      , (Reg.named "e_ta", [(1, 1), (2, 2), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (2, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 1 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next"),
     listGetInt (memGet st.mem (Reg.named "c_def")) 5000) = (1, 1, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: overwriting already-defined expr `1` (`1 #ES 0`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectOverwriteExpr :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 179 0 1 1 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `'.'` after line 0 (`past_l0 = 1`) sets `bad_ch_next = 1`. -/
theorem eval_lowerExportStep_rejectDotBypass :
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 2 1 2 1 0 0 0 0, exportInitMem, [46]⟩
    regGetInt st.regs (Reg.named "bad_ch_next") = 1 :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF 1 2 4` with `4` (`LamPi(1, Sort 0)`)
    against `2` (`ForallE 1 1`) succeeds (`err_next = 0`, `c_def[1] = 1`). -/
theorem eval_lowerExportStep_acceptLamDef :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 2), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (2, 5), (4, 4), (4096, 0)])
      , (Reg.named "e_a", [(1, 0), (2, 1), (4, 1), (4096, 0)])
      , (Reg.named "e_b", [(2, 1), (4, 3), (4096, 0)])
      , (Reg.named "e_tt", [(1, 0), (2, 0), (4, 2), (4096, 0)])
      , (Reg.named "e_tc", [(4, 0), (4096, 0)])
      , (Reg.named "e_ta", [(1, 1), (2, 0), (4, 0), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (2, 1), (4, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 4 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "c_def")) 1) = (0, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#EC` with extra universe arg (`2 #EC 1 0`, `ntok_mid = 3`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectEcUnivArgs :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 2), (1, 1), (4096, 0)])
      , (Reg.named "c_ty", [(1, 1), (4096, 0)])
      , (Reg.named "c_def", [(1, 1), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 163 0 1 2 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `1 #DEF 2 1` (`tag_pos = 1` on `#DEF`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectBadTagPos :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 2), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (2, 0), (4096, 0)])
      , (Reg.named "e_a", [(1, 0), (2, 1), (4096, 0)])
      , (Reg.named "e_tt", [(1, 0), (2, 0), (4096, 0)])
      , (Reg.named "e_ta", [(1, 1), (2, 2), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (2, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 1 1 2 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: version header with 2 tokens (`0.1.0 999`, `ntok_mid = 2`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectVerExtraTok :
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 0 999 1 1 0 0 1 0 0, exportInitMem, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#BD` inside `#EP` pushes `0` into `tok[1]` and increments `ntok_next = 2`. -/
theorem eval_lowerExportStep_acceptBinderInfoBD :
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 1 68 176 0 0 1 1 0 0 1 0, exportInitMem, [32]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "ntok_next"),
     listGetInt (memGet st.mem (Reg.named "tok")) 1) = (0, 2, 0) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#QUOT` sets `quot_init_next = 1` with `err_next = 0`. -/
theorem eval_lowerExportStep_acceptQuot :
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 579060 0 0 0 1 0 0 0 0, exportInitMem, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "quot_init_next")) = (0, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: duplicate `#QUOT` (`quot_init = 1`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectDupQuot :
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 579060 0 0 0 1 0 0 0 1, exportInitMem, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

end Titanium.Metatheory
