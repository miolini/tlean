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
  , (Reg.named "nat_nid", 0)
  , (Reg.named "ns_word", 0)
  , (Reg.named "c0", 0), (Reg.named "c1", 1), (Reg.named "c2", 2), (Reg.named "c3", 3)
  , (Reg.named "c4", 4), (Reg.named "c5", 5), (Reg.named "c6", 6), (Reg.named "c7", 7), (Reg.named "c8", 8), (Reg.named "c9", 9)
  , (Reg.named "c10", 10), (Reg.named "c13", 13), (Reg.named "c32", 32), (Reg.named "c35", 35)
  , (Reg.named "c46", 46), (Reg.named "c48", 48), (Reg.named "c56", 56), (Reg.named "c58", 58)
  , (Reg.named "c64", 64), (Reg.named "c65", 65), (Reg.named "c67", 67), (Reg.named "c68", 68)
  , (Reg.named "c73", 73), (Reg.named "c83", 83), (Reg.named "c91", 91)
  , (Reg.named "c161", 161), (Reg.named "c163", 163), (Reg.named "c170", 170), (Reg.named "c172", 172), (Reg.named "c174", 174)
  , (Reg.named "c176", 176), (Reg.named "c179", 179), (Reg.named "c182", 182)
  , (Reg.named "c186", 186), (Reg.named "c457", 457), (Reg.named "c467", 467)
  , (Reg.named "c685", 685), (Reg.named "c688", 688), (Reg.named "c691", 691), (Reg.named "c4096", 4096)
  , (Reg.named "c4262", 4262), (Reg.named "c9668", 9668), (Reg.named "c21805", 21805)
  , (Reg.named "c65536", 65536), (Reg.named "c579060", 579060), (Reg.named "c5136756", 5136756), (Reg.named "c16777215", 16777215)
  ]

private def exportInitMem : List (Reg × List (Nat × Int)) :=
  [ (Reg.named "tok", [(4096, 0)])
  , (Reg.named "u_val", [(0, 0), (4096, 0)])
  , (Reg.named "u_is_param", [(4096, 0)])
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
  , (Reg.named "c_nparams", [(4096, 0)])
  , (Reg.named "c_val", [(4096, 0)])
  , (Reg.named "c_hasval", [(4096, 0)])
  , (Reg.named "s_def", [(4096, 0)])
  , (Reg.named "s_nfields", [(4096, 0)])
  , (Reg.named "s_f0", [(4096, 0)])
  , (Reg.named "s_f1", [(4096, 0)])
  , (Reg.named "s_isprop", [(4096, 0)])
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `3 #EV 1` succeeds and stores `e_tag[3] = 1`, `e_a[3] = 1`, `e_tt[3] = 3`. -/
theorem eval_lowerExportStep_acceptBVar1 :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 3), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 182 1 1 1 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "e_tag")) 3,
     listGetInt (memGet st.mem (Reg.named "e_a")) 3,
     listGetInt (memGet st.mem (Reg.named "e_tt")) 3) = (0, 1, 1, 3) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF 1 10 20` for `K : Prop -> Prop -> Prop` (`LamPi2` with `e_tc = 1`) succeeds (`err_next = 0`, `c_def[1] = 1`). -/
theorem eval_lowerExportStep_acceptDefK :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 10), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (10, 5), (11, 5), (19, 4), (20, 4), (4096, 0)])
      , (Reg.named "e_a", [(1, 0), (10, 1), (11, 1), (19, 1), (20, 1), (4096, 0)])
      , (Reg.named "e_b", [(10, 11), (11, 1), (19, 3), (20, 19), (4096, 0)])
      , (Reg.named "e_tt", [(1, 0), (10, 0), (11, 0), (19, 4), (20, 5), (4096, 0)])
      , (Reg.named "e_tc", [(20, 1), (4096, 0)])
      , (Reg.named "e_ta", [(1, 1), (10, 0), (11, 0), (19, 0), (20, 19), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (10, 1), (11, 1), (19, 1), (20, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 20 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "c_def")) 1) = (0, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF 1 10 20` for `(A : Type) -> A -> A` (`DepIdLam`) succeeds (`err_next = 0`, `c_def[1] = 1`). -/
theorem eval_lowerExportStep_acceptDefPolyId :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 10), (4096, 0)])
      , (Reg.named "e_tag", [(2, 0), (10, 5), (11, 5), (20, 4), (4096, 0)])
      , (Reg.named "e_a", [(2, 1), (10, 2), (20, 2), (4096, 0)])
      , (Reg.named "e_b", [(10, 11), (4096, 0)])
      , (Reg.named "e_tt", [(2, 0), (10, 0), (11, 6), (20, 8), (4096, 0)])
      , (Reg.named "e_ta", [(2, 2), (10, 1), (20, 1), (4096, 0)])
      , (Reg.named "e_def", [(2, 1), (10, 1), (11, 1), (20, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 20 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "c_def")) 1) = (0, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#AX 1 11` with open `OpenDepArrow` (`e_tt = 6`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectOpenDepAx :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (4096, 0)])
      , (Reg.named "e_tt", [(11, 6), (4096, 0)])
      , (Reg.named "e_def", [(11, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 56 11 1 1 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF 1 10 20` with `DepIdLam` at wrong universe level (`0 != 1`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectPolyIdWrongLevel :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (1, 10), (4096, 0)])
      , (Reg.named "e_tag", [(2, 0), (10, 5), (11, 5), (20, 4), (4096, 0)])
      , (Reg.named "e_a", [(2, 1), (10, 2), (20, 2), (4096, 0)])
      , (Reg.named "e_b", [(10, 11), (4096, 0)])
      , (Reg.named "e_tt", [(2, 0), (10, 0), (11, 6), (20, 8), (4096, 0)])
      , (Reg.named "e_ta", [(2, 2), (10, 1), (20, 0), (4096, 0)])
      , (Reg.named "e_def", [(2, 1), (10, 1), (11, 1), (20, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 20 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `1 #UP 1` sets `u_def[1] = 1` and `u_is_param[1] = 1`. -/
theorem eval_lowerExportStep_acceptUp :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 688 1 1 1 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "u_def")) 1,
     listGetInt (memGet st.mem (Reg.named "u_is_param")) 1) = (0, 1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: polymorphic `#EC` (`4 #EC 10 2`) with `c_nparams[10] = 1` succeeds and instantiates level `1`. -/
theorem eval_lowerExportStep_acceptPolyEc :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 4), (1, 10), (4096, 0)])
      , (Reg.named "u_val", [(2, 1), (4096, 0)])
      , (Reg.named "u_def", [(0, 1), (2, 1), (4096, 0)])
      , (Reg.named "c_ty", [(10, 1), (4096, 0)])
      , (Reg.named "c_def", [(10, 1), (4096, 0)])
      , (Reg.named "c_nparams", [(10, 1), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (4096, 0)])
      , (Reg.named "e_a", [(1, 0), (4096, 0)])
      , (Reg.named "e_tc", [(1, 1), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 163 2 1 2 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "e_tt")) 4,
     listGetInt (memGet st.mem (Reg.named "e_ta")) 4) = (0, 0, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#EC` missing required universe arg (`4 #EC 10` with `c_nparams[10] = 1`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectPolyEcMissingArg :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 4), (4096, 0)])
      , (Reg.named "c_ty", [(10, 1), (4096, 0)])
      , (Reg.named "c_def", [(10, 1), (4096, 0)])
      , (Reg.named "c_nparams", [(10, 1), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 163 10 1 1 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#IND` rejects non-strictly-positive `(Bad -> Prop) -> Bad` (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectNonPositiveInd :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 0), (1, 1), (2, 1), (3, 1), (4, 2), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (2, 2), (3, 5), (4, 5), (4096, 0)])
      , (Reg.named "e_a", [(2, 1), (3, 2), (4, 3), (4096, 0)])
      , (Reg.named "e_b", [(3, 1), (4, 2), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (2, 1), (3, 1), (4, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 9668 4 1 5 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#EJ` rejects out-of-bounds field index (`t2 >= s_nfields`) (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectProjOOB :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 7), (1, 1), (2, 1), (4096, 0)])
      , (Reg.named "s_def", [(1, 1), (4096, 0)])
      , (Reg.named "s_nfields", [(1, 1), (4096, 0)])
      , (Reg.named "e_tag", [(5, 2), (4096, 0)])
      , (Reg.named "e_a", [(5, 1), (4096, 0)])
      , (Reg.named "e_tt", [(6, 1), (4096, 0)])
      , (Reg.named "e_ta", [(6, 5), (4096, 0)])
      , (Reg.named "e_def", [(5, 1), (6, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 170 6 1 3 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#EJ` rejects projecting a `Type`-valued field from a `Prop` structure (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectProjPropToType :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 7), (1, 1), (2, 0), (4096, 0)])
      , (Reg.named "s_def", [(1, 1), (4096, 0)])
      , (Reg.named "s_nfields", [(1, 1), (4096, 0)])
      , (Reg.named "s_f0", [(1, 2), (4096, 0)])
      , (Reg.named "s_isprop", [(1, 1), (4096, 0)])
      , (Reg.named "e_tag", [(2, 0), (5, 2), (4096, 0)])
      , (Reg.named "e_a", [(2, 1), (5, 1), (4096, 0)])
      , (Reg.named "e_tt", [(6, 1), (4096, 0)])
      , (Reg.named "e_ta", [(6, 5), (4096, 0)])
      , (Reg.named "e_def", [(2, 1), (5, 1), (6, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 170 6 1 3 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#EN` fails when `Nat` has not been declared (`nat_nid = 0`) (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectNatLitUndeclared :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 3), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 174 42 1 1 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#DEF` unfolds 1-step delta alias `c_hasval[alias] = 1` (`err_next = 0`, `c_def[11] = 1`). -/
theorem eval_lowerExportStep_acceptDeltaAliasDef :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 11), (1, 5), (4096, 0)])
      , (Reg.named "c_val", [(10, 1), (4096, 0)])
      , (Reg.named "c_hasval", [(10, 1), (4096, 0)])
      , (Reg.named "e_tag", [(1, 0), (5, 2), (6, 0), (4096, 0)])
      , (Reg.named "e_a", [(1, 1), (5, 10), (6, 0), (4096, 0)])
      , (Reg.named "e_tt", [(1, 0), (5, 0), (6, 0), (4096, 0)])
      , (Reg.named "e_ta", [(1, 2), (5, 1), (6, 1), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (5, 1), (6, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4262 6 1 2 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "c_def")) 11) = (0, 1) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: forward `#EC 53` (`c_def[53] = 0`)
    records `FwdConst` (`e_tt = 10`, `e_ta = 53`) with `err_next = 0`. -/
theorem eval_lowerExportStep_acceptFwdEc :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 33), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 163 53 1 1 1 0 0 1 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     listGetInt (memGet st.mem (Reg.named "e_tt")) 33,
     listGetInt (memGet st.mem (Reg.named "e_ta")) 33) = (0, 10, 53) :=
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Single-step theorem on `lowerExportStepOpsWith`: `#AX 1 1` referencing unresolved
    `FwdConst` `1` (`e_tt[1] = 10`, `e_ta[1] = 99`, `c_def[99] = 0`) fails (`err_next = 1`). -/
theorem eval_lowerExportStep_rejectUnboundFwdAx :
    let mem0 : List (Reg × List (Nat × Int)) :=
      [ (Reg.named "tok", [(0, 1), (4096, 0)])
      , (Reg.named "e_tag", [(1, 2), (4096, 0)])
      , (Reg.named "e_a", [(1, 99), (4096, 0)])
      , (Reg.named "e_tt", [(1, 10), (4096, 0)])
      , (Reg.named "e_ta", [(1, 99), (4096, 0)])
      , (Reg.named "e_def", [(1, 1), (4096, 0)])
      ] ++ exportInitMem
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨exportInitRegs 0 0 4279 1 1 1 1 0 0 0 0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

end Titanium.Metatheory
