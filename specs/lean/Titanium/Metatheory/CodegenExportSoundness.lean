import Titanium.Codegen.Lower

namespace Titanium.Metatheory

open Titanium.Codegen

private def exportFnEnv : List (String × MLIRFunc) :=
  [ ("tlean_level_max", lowerLevelMax)
  , ("tlean_level_imax", lowerLevelIMax)
  , ("tlean_tc_sort_type", lowerSortType)
  ]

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
    let st := evalOpsStateful 2 2 exportFnEnv (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
      ⟨regs0, mem0, [10]⟩
    (regGetInt st.regs (Reg.named "err_next"),
     regGetInt st.regs (Reg.named "done_next")) = (1, 1) :=
  rfl

end Titanium.Metatheory
