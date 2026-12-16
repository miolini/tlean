import Titanium.Kernel.Level
import Titanium.Codegen.MLIR
import Titanium.Codegen.SHA256

namespace Titanium.Codegen

open Titanium.Kernel

private abbrev R := Reg.named

/-- Lower `Titanium.Kernel.Level.eval (.max)` to a typed `MLIRFunc`. -/
def lowerLevelMax : MLIRFunc :=
  { name := "tlean_level_max"
    params := [(R "a", .i64), (R "b", .i64)]
    retTy := .i64
    ops :=
      [ .cmpi64 (R "cmp") .ugt (R "a") (R "b")
      , .selectI64 (R "res") (R "cmp") (R "a") (R "b")
      ]
    retVal := R "res"
  }

/-- Lower `Titanium.Kernel.Level.eval (.imax)` to a typed `MLIRFunc`. -/
def lowerLevelIMax : MLIRFunc :=
  { name := "tlean_level_imax"
    params := [(R "a", .i64), (R "b", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .cmpi64 (R "is_zero") .eq (R "b") (R "c0")
      , .callI64 (R "mx") "tlean_level_max" [R "a", R "b"]
      , .selectI64 (R "res") (R "is_zero") (R "c0") (R "mx")
      ]
    retVal := R "res"
  }

/-- Lower `Titanium.Kernel.Env.addDecl` & `KernelEnvLifecycle.tla` `CommitDecl` guard.
    Uses unsigned `ult` for capacity comparison. -/
def lowerEnvCanCommit : MLIRFunc :=
  { name := "tlean_env_can_commit"
    params :=
      [ (R "exists_mask", .i64)
      , (R "dep_mask", .i64)
      , (R "decl_bit", .i64)
      , (R "count", .i64)
      , (R "cap", .i64)
      ]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "c1") 1
      , .andi64 (R "dup_bits") (R "exists_mask") (R "decl_bit")
      , .cmpi64 (R "not_dup") .eq (R "dup_bits") (R "c0")
      , .andi64 (R "self_bits") (R "dep_mask") (R "decl_bit")
      , .cmpi64 (R "not_self") .eq (R "self_bits") (R "c0")
      , .andi64 (R "present_deps") (R "dep_mask") (R "exists_mask")
      , .cmpi64 (R "deps_ok") .eq (R "present_deps") (R "dep_mask")
      , .cmpi64 (R "cap_ok") .ult (R "count") (R "cap")
      , .andi1 (R "ok1") (R "not_dup") (R "not_self")
      , .andi1 (R "ok2") (R "deps_ok") (R "cap_ok")
      , .andi1 (R "ok") (R "ok1") (R "ok2")
      , .selectI64 (R "res") (R "ok") (R "c1") (R "c0")
      ]
    retVal := R "res"
  }

/-- Lower `TypeCheck.inferType (.sort u)` rule (`Sort u : Sort (u + 1)`). -/
def lowerSortType : MLIRFunc :=
  { name := "tlean_tc_sort_type"
    params := [(R "u", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 (R "c1") 1
      , .addi64 (R "res") (R "u") (R "c1")
      ]
    retVal := R "res"
  }

/-- Lower `TypeCheck.inferType (.forallE dom body)` rule (`imax u1 u2`). -/
def lowerForallSort : MLIRFunc :=
  { name := "tlean_tc_forall_sort"
    params := [(R "u1", .i64), (R "u2", .i64)]
    retTy := .i64
    ops :=
      [ .callI64 (R "res") "tlean_level_imax" [R "u1", R "u2"]
      ]
    retVal := R "res"
  }

/-- General recursive compiler from an arbitrary `Titanium.Kernel.Level` AST to typed `MLIROp`s. -/
def lowerLevelExpr (l : Level) (nextId : Nat) : List MLIROp × Reg × Nat :=
  match l with
  | .zero =>
    let r := Reg.tmp nextId
    ([.constI64 r 0], r, nextId + 1)
  | .succ inner =>
    let (ops1, r1, n1) := lowerLevelExpr inner nextId
    let c := Reg.tmp n1
    let r := Reg.tmp (n1 + 1)
    (ops1 ++ [.constI64 c 1, .addi64 r r1 c], r, n1 + 2)
  | .max l1 l2 =>
    let (ops1, r1, n1) := lowerLevelExpr l1 nextId
    let (ops2, r2, n2) := lowerLevelExpr l2 n1
    let r := Reg.tmp n2
    (ops1 ++ ops2 ++ [.callI64 r "tlean_level_max" [r1, r2]], r, n2 + 1)
  | .imax l1 l2 =>
    let (ops1, r1, n1) := lowerLevelExpr l1 nextId
    let (ops2, r2, n2) := lowerLevelExpr l2 n1
    let r := Reg.tmp n2
    (ops1 ++ ops2 ++ [.callI64 r "tlean_level_imax" [r1, r2]], r, n2 + 1)
  | .param id =>
    ([], Reg.param id, nextId)

/-- Compile a `Titanium.Kernel.Level` AST into a standalone `MLIRFunc`. -/
def compileLevelFunc (name : String) (paramCount : Nat) (l : Level) : MLIRFunc :=
  let params := (List.range paramCount).map fun i => (Reg.param i, MLIRType.i64)
  let (ops, retReg, _) := lowerLevelExpr l 0
  { name := name
    params := params
    retTy := .i64
    ops := ops
    retVal := retReg
  }

/-- Compiled `Level` AST instance: `max (succ (param 0)) (param 1)`. -/
def compiledLevelExample : MLIRFunc :=
  compileLevelFunc "tlean_compiled_level_max_succ" 2 (.max (.succ (.param 0)) (.param 1))

/-- Lower `Titanium.Kernel.Inductive.allowLargeElim` guard to a typed `MLIRFunc`. -/
def lowerAllowLargeElim : MLIRFunc :=
  { name := "tlean_ind_allow_large_elim"
    params :=
      [ (R "is_prop", .i64)
      , (R "num_ctors", .i64)
      , (R "all_fields_prop", .i64)
      , (R "target_level", .i64)
      ]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "c1") 1
      , .cmpi64 (R "not_prop") .eq (R "is_prop") (R "c0")
      , .cmpi64 (R "to_prop") .eq (R "target_level") (R "c0")
      , .cmpi64 (R "zero_ctors") .eq (R "num_ctors") (R "c0")
      , .cmpi64 (R "one_ctor") .eq (R "num_ctors") (R "c1")
      , .cmpi64 (R "fields_ok") .ugt (R "all_fields_prop") (R "c0")
      , .andi1 (R "subsingleton") (R "one_ctor") (R "fields_ok")
      , .ori1 (R "o1") (R "not_prop") (R "to_prop")
      , .ori1 (R "o2") (R "zero_ctors") (R "subsingleton")
      , .ori1 (R "ok") (R "o1") (R "o2")
      , .selectI64 (R "res") (R "ok") (R "c1") (R "c0")
      ]
    retVal := R "res"
  }

/-- Lower `Titanium.Kernel.TypeCheck.isDefEqCtx` proof-irrelevance rule to a typed `MLIRFunc`. -/
def lowerProofIrrelRule : MLIRFunc :=
  { name := "tlean_defeq_proof_irrel"
    params :=
      [ (R "struct_eq", .i64)
      , (R "types_eq", .i64)
      , (R "type_sort_lvl", .i64)
      ]
    retTy := .i64
    ops :=
      [ .constI64 (R "c0") 0
      , .constI64 (R "c1") 1
      , .cmpi64 (R "seq") .ugt (R "struct_eq") (R "c0")
      , .cmpi64 (R "teq") .ugt (R "types_eq") (R "c0")
      , .cmpi64 (R "is_p") .eq (R "type_sort_lvl") (R "c0")
      , .andi1 (R "pirrel") (R "teq") (R "is_p")
      , .ori1 (R "ok") (R "seq") (R "pirrel")
      , .selectI64 (R "res") (R "ok") (R "c1") (R "c0")
      ]
    retVal := R "res"
  }

/-- Single loop-body step ops for `lowerBytecodeVM` (0 axioms). -/
def lowerBytecodeStepOps : List MLIROp :=
          [ .callExternI32 (R "op32") "getchar"
          , .extsi32to64 (R "op") (R "op32")
          , .cmpi64 (R "is_eof_op") .slt (R "op") (R "c0")
          , .selectI64 (R "eof_op64") (R "is_eof_op") (R "c1") (R "c0")
          , .cmpi64 (R "not_eof_op") .eq (R "eof_op64") (R "c0")
          , .callExternI32 (R "arg32") "getchar"
          , .extsi32to64 (R "arg") (R "arg32")
          , .cmpi64 (R "is_eof_arg") .slt (R "arg") (R "c0")
          , .andi1 (R "trunc_eof") (R "not_eof_op") (R "is_eof_arg")
          , .cmpi64 (R "has1") .ugt (R "sp") (R "c0")
          , .subi64 (R "sp_m1") (R "sp") (R "c1")
          , .selectI64 (R "i0") (R "has1") (R "sp_m1") (R "c256")
          , .bufLoad (R "s0") (R "stack") (R "i0") 257 "s0"
          , .cmpi64 (R "has2") .ugt (R "sp") (R "c1")
          , .subi64 (R "sp_m2") (R "sp") (R "c2")
          , .selectI64 (R "i1") (R "has2") (R "sp_m2") (R "c256")
          , .bufLoad (R "s1") (R "stack") (R "i1") 257 "s1"
          , .cmpi64 (R "has3") .ugt (R "sp") (R "c2")
          , .subi64 (R "sp_m3") (R "sp") (R "c3")
          , .selectI64 (R "i2") (R "has3") (R "sp_m3") (R "c256")
          , .bufLoad (R "s2") (R "stack") (R "i2") 257 "s2"
          , .cmpi64 (R "has4") .ugt (R "sp") (R "c3")
          , .subi64 (R "sp_m4") (R "sp") (R "c4")
          , .selectI64 (R "i3") (R "has4") (R "sp_m4") (R "c256")
          , .bufLoad (R "s3") (R "stack") (R "i3") 257 "s3"
          , .cmpi64 (R "has5") .ugt (R "sp") (R "c4")
          , .subi64 (R "sp_m5") (R "sp") (R "c5")
          , .selectI64 (R "i4") (R "has5") (R "sp_m5") (R "c256")
          , .bufLoad (R "s4") (R "stack") (R "i4") 257 "s4"
          , .cmpi64 (R "is_op0") .eq (R "op") (R "c0")
          , .cmpi64 (R "is_op1") .eq (R "op") (R "c1")
          , .cmpi64 (R "is_op2") .eq (R "op") (R "c2")
          , .cmpi64 (R "is_op3") .eq (R "op") (R "c3")
          , .cmpi64 (R "is_op4") .eq (R "op") (R "c4")
          , .cmpi64 (R "is_op5") .eq (R "op") (R "c5")
          , .cmpi64 (R "is_op6") .eq (R "op") (R "c6")
          , .cmpi64 (R "is_op7") .eq (R "op") (R "c7")
          , .cmpi64 (R "is_op8") .eq (R "op") (R "c8")
          , .cmpi64 (R "valid_op") .ult (R "op") (R "c9")
          , .selectI64 (R "bad_op64") (R "valid_op") (R "c0") (R "c1")
          , .cmpi64 (R "bad_op") .eq (R "bad_op64") (R "c1")
          , .callI64 (R "res_succ") "tlean_tc_sort_type" [R "s0"]
          , .callI64 (R "res_max") "tlean_level_max" [R "s1", R "s0"]
          , .callI64 (R "res_imax") "tlean_level_imax" [R "s1", R "s0"]
          , .callI64 (R "res_commit") "tlean_env_can_commit" [R "s4", R "s3", R "s2", R "s1", R "s0"]
          , .callI64 (R "res_ind") "tlean_ind_allow_large_elim" [R "s3", R "s2", R "s1", R "s0"]
          , .callI64 (R "res_pirrel") "tlean_defeq_proof_irrel" [R "s2", R "s1", R "s0"]
          , .cmpi64 (R "eq8") .eq (R "s1") (R "s0")
          , .selectI64 (R "neq8_64") (R "eq8") (R "c0") (R "c1")
          , .cmpi64 (R "neq8") .eq (R "neq8_64") (R "c1")
          , .cmpi64 (R "has_room") .ult (R "sp") (R "c256")
          , .selectI64 (R "no_room64") (R "has_room") (R "c0") (R "c1")
          , .cmpi64 (R "no_room") .eq (R "no_room64") (R "c1")
          , .selectI64 (R "no1_64") (R "has1") (R "c0") (R "c1")
          , .cmpi64 (R "no1") .eq (R "no1_64") (R "c1")
          , .selectI64 (R "no2_64") (R "has2") (R "c0") (R "c1")
          , .cmpi64 (R "no2") .eq (R "no2_64") (R "c1")
          , .selectI64 (R "no3_64") (R "has3") (R "c0") (R "c1")
          , .cmpi64 (R "no3") .eq (R "no3_64") (R "c1")
          , .selectI64 (R "no4_64") (R "has4") (R "c0") (R "c1")
          , .cmpi64 (R "no4") .eq (R "no4_64") (R "c1")
          , .selectI64 (R "no5_64") (R "has5") (R "c0") (R "c1")
          , .cmpi64 (R "no5") .eq (R "no5_64") (R "c1")
          , .ori1 (R "w34") (R "is_op3") (R "is_op4")
          , .ori1 (R "need2") (R "w34") (R "is_op8")
          , .andi1 (R "err_1") (R "is_op1") (R "no_room")
          , .andi1 (R "err_2") (R "is_op2") (R "no1")
          , .andi1 (R "err_need2") (R "need2") (R "no2")
          , .andi1 (R "err_5") (R "is_op5") (R "no5")
          , .andi1 (R "err_6") (R "is_op6") (R "no4")
          , .andi1 (R "err_7") (R "is_op7") (R "no3")
          , .andi1 (R "err_8") (R "is_op8") (R "neq8")
          , .ori1 (R "ea") (R "err_1") (R "err_2")
          , .ori1 (R "eb") (R "err_need2") (R "err_5")
          , .ori1 (R "ec") (R "err_6") (R "err_7")
          , .ori1 (R "ed") (R "err_8") (R "bad_op")
          , .ori1 (R "eab") (R "ea") (R "eb")
          , .ori1 (R "ecd") (R "ec") (R "ed")
          , .ori1 (R "eabcd") (R "eab") (R "ecd")
          , .ori1 (R "raw_err") (R "eabcd") (R "trunc_eof")
          , .andi1 (R "err_step") (R "not_eof_op") (R "raw_err")
          , .selectI64 (R "err_next") (R "err_step") (R "c1") (R "c0")
          , .ori1 (R "done_raw") (R "is_eof_op") (R "is_op0")
          , .ori1 (R "done_i1") (R "done_raw") (R "err_step")
          , .selectI64 (R "done_next") (R "done_i1") (R "c1") (R "c0")
          , .ori1 (R "w12") (R "is_op1") (R "is_op2")
          , .ori1 (R "w56") (R "is_op5") (R "is_op6")
          , .ori1 (R "w14") (R "w12") (R "w34")
          , .ori1 (R "w57") (R "w56") (R "is_op7")
          , .ori1 (R "w_any") (R "w14") (R "w57")
          , .selectI64 (R "not_err64") (R "err_step") (R "c0") (R "c1")
          , .cmpi64 (R "not_err") .eq (R "not_err64") (R "c1")
          , .andi1 (R "ok_step") (R "not_eof_op") (R "not_err")
          , .andi1 (R "do_write") (R "w_any") (R "ok_step")
          , .selectI64 (R "wi_a") (R "is_op1") (R "sp") (R "sp_m1")
          , .selectI64 (R "wi_b") (R "need2") (R "sp_m2") (R "wi_a")
          , .selectI64 (R "wi_c") (R "is_op5") (R "sp_m5") (R "wi_b")
          , .selectI64 (R "wi_d") (R "is_op6") (R "sp_m4") (R "wi_c")
          , .selectI64 (R "wi_e") (R "is_op7") (R "sp_m3") (R "wi_d")
          , .selectI64 (R "actual_widx") (R "do_write") (R "wi_e") (R "c256")
          , .selectI64 (R "wv_a") (R "is_op1") (R "arg") (R "res_succ")
          , .selectI64 (R "wv_b") (R "is_op3") (R "res_max") (R "wv_a")
          , .selectI64 (R "wv_c") (R "is_op4") (R "res_imax") (R "wv_b")
          , .selectI64 (R "wv_d") (R "is_op5") (R "res_commit") (R "wv_c")
          , .selectI64 (R "wv_e") (R "is_op6") (R "res_ind") (R "wv_d")
          , .selectI64 (R "wval") (R "is_op7") (R "res_pirrel") (R "wv_e")
          , .selectI64 (R "actual_wval") (R "do_write") (R "wval") (R "c0")
          , .bufStore (R "actual_wval") (R "stack") (R "actual_widx") 257 "push"
          , .addi64 (R "sp_p1") (R "sp") (R "c1")
          , .selectI64 (R "sp_w0") (R "is_op1") (R "sp_p1") (R "sp")
          , .selectI64 (R "sp_w1") (R "w34") (R "sp_m1") (R "sp_w0")
          , .selectI64 (R "sp_w2") (R "is_op5") (R "sp_m4") (R "sp_w1")
          , .selectI64 (R "sp_w3") (R "is_op6") (R "sp_m3") (R "sp_w2")
          , .selectI64 (R "sp_w4") (R "is_op7") (R "sp_m2") (R "sp_w3")
          , .selectI64 (R "sp_w5") (R "is_op8") (R "sp_m2") (R "sp_w4")
          , .selectI64 (R "sp_next") (R "ok_step") (R "sp_w5") (R "sp")
          ]

/-- Lower `Titanium.Kernel.Bytecode` VM to `scf.while` + `memref<257xi64>` + `@getchar()`. -/
def lowerBytecodeVM : MLIRFunc :=
  { name := "tlean_run_bytecode"
    params := []
    retTy := .i64
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c3") 3
          , .constI64 (R "c4") 4
          , .constI64 (R "c5") 5
          , .constI64 (R "c6") 6
          , .constI64 (R "c7") 7
          , .constI64 (R "c8") 8
          , .constI64 (R "c9") 9
          , .constI64 (R "c256") 256
          , .bufAlloca (R "stack") 257
          , .bufStore (R "c0") (R "stack") (R "c256") 257 "init_sink"
          ]
      , .whileI64 "vm" [R "c0", R "c0", R "c0"]
          [R "c_sp", R "c_err", R "c_done"]
          [ .cmpi64 (R "not_done") .eq (R "c_done") (R "c0")
          , .cmpi64 (R "no_err") .eq (R "c_err") (R "c0")
          , .andi1 (R "keep_going") (R "not_done") (R "no_err")
          ]
          (R "keep_going")
          [R "sp", R "err", R "done"]
          lowerBytecodeStepOps
          [R "sp_next", R "err_next", R "done_next"]
      , .ops
          [ .cmpi64 (R "err_is_zero") .eq (Reg.proj "vm" 1) (R "c0")
          , .selectI64 (R "ret_code") (R "err_is_zero") (R "c0") (R "c1")
          ]
      ]
    retVal := R "ret_code"
  }

/-- Lower CLI entrypoint `@main(%argc: i32) -> i32` supporting self-check (`argc=1`),
    differential mode dispatch (`argc=2..9`), and stdin bytecode VM (`argc=10`). -/
def lowerMainCLI : MLIRFunc :=
  { name := "main"
    params := [(R "argc", .i32)]
    retTy := .i32
    ops := []
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
      , .constI64 (R "c1") 1
      , .constI64 (R "c2") 2
      , .constI64 (R "c3") 3
      , .constI64 (R "c4") 4
      , .constI64 (R "c5") 5
      , .constI32 (R "a1") 1
      , .constI32 (R "a2") 2
      , .constI32 (R "a3") 3
      , .constI32 (R "a4") 4
      , .constI32 (R "a5") 5
      , .constI32 (R "a6") 6
      , .constI32 (R "a7") 7
      , .constI32 (R "a8") 8
      , .constI32 (R "a9") 9
      , .constI32 (R "a10") 10
      , .constI32 (R "rc0") 0
      , .constI32 (R "rc1") 1
      , .constI32 (R "rc2") 2
      , .constI32 (R "rc3") 3
      , .callI64 (R "r_imax_z") "tlean_level_imax" [R "c3", R "c0"]
      , .cmpi64 (R "ok_imax_z") .eq (R "r_imax_z") (R "c0")
      , .callI64 (R "r_imax_nz") "tlean_level_imax" [R "c3", R "c2"]
      , .cmpi64 (R "ok_imax_nz") .eq (R "r_imax_nz") (R "c3")
      , .callI64 (R "r_max") "tlean_level_max" [R "c2", R "c5"]
      , .cmpi64 (R "ok_max") .eq (R "r_max") (R "c5")
      , .callI64 (R "r_commit_ok") "tlean_env_can_commit" [R "c1", R "c1", R "c2", R "c1", R "c3"]
      , .cmpi64 (R "ok_commit") .eq (R "r_commit_ok") (R "c1")
      , .callI64 (R "r_dup") "tlean_env_can_commit" [R "c3", R "c1", R "c2", R "c2", R "c3"]
      , .cmpi64 (R "ok_dup") .eq (R "r_dup") (R "c0")
      , .callI64 (R "r_cyc") "tlean_env_can_commit" [R "c1", R "c2", R "c2", R "c1", R "c3"]
      , .cmpi64 (R "ok_cyc") .eq (R "r_cyc") (R "c0")
      , .callI64 (R "r_dep") "tlean_env_can_commit" [R "c1", R "c4", R "c2", R "c1", R "c3"]
      , .cmpi64 (R "ok_dep") .eq (R "r_dep") (R "c0")
      , .callI64 (R "r_sort0") "tlean_tc_sort_type" [R "c0"]
      , .cmpi64 (R "ok_sort0") .eq (R "r_sort0") (R "c1")
      , .callI64 (R "r_forall_prop") "tlean_tc_forall_sort" [R "c2", R "c0"]
      , .cmpi64 (R "ok_forall_prop") .eq (R "r_forall_prop") (R "c0")
      , .callI64 (R "r_forall_type") "tlean_tc_forall_sort" [R "c2", R "c1"]
      , .cmpi64 (R "ok_forall_type") .eq (R "r_forall_type") (R "c2")
      , .callI64 (R "r_comp_lvl") "tlean_compiled_level_max_succ" [R "c2", R "c1"]
      , .cmpi64 (R "ok_comp_lvl") .eq (R "r_comp_lvl") (R "c3")
      , .callI64 (R "r_false_type") "tlean_ind_allow_large_elim" [R "c1", R "c0", R "c0", R "c1"]
      , .cmpi64 (R "ok_false_type") .eq (R "r_false_type") (R "c1")
      , .callI64 (R "r_or_prop") "tlean_ind_allow_large_elim" [R "c1", R "c2", R "c0", R "c0"]
      , .cmpi64 (R "ok_or_prop") .eq (R "r_or_prop") (R "c1")
      , .callI64 (R "r_or_type") "tlean_ind_allow_large_elim" [R "c1", R "c2", R "c0", R "c1"]
      , .cmpi64 (R "ok_or_type") .eq (R "r_or_type") (R "c0")
      , .callI64 (R "r_pirrel") "tlean_defeq_proof_irrel" [R "c0", R "c1", R "c0"]
      , .cmpi64 (R "ok_pirrel") .eq (R "r_pirrel") (R "c1")
      , .callI64 (R "r_non_pirrel") "tlean_defeq_proof_irrel" [R "c0", R "c1", R "c1"]
      , .cmpi64 (R "ok_non_pirrel") .eq (R "r_non_pirrel") (R "c0")
      , .andi1 (R "s1") (R "ok_imax_z") (R "ok_imax_nz")
      , .andi1 (R "s2") (R "ok_max") (R "ok_commit")
      , .andi1 (R "s3") (R "ok_dup") (R "ok_cyc")
      , .andi1 (R "s4") (R "ok_dep") (R "ok_sort0")
      , .andi1 (R "s5") (R "ok_forall_prop") (R "ok_forall_type")
      , .andi1 (R "s6") (R "ok_comp_lvl") (R "ok_false_type")
      , .andi1 (R "s7") (R "ok_or_prop") (R "ok_or_type")
      , .andi1 (R "s8") (R "ok_pirrel") (R "ok_non_pirrel")
      , .andi1 (R "t1") (R "s1") (R "s2")
      , .andi1 (R "t2") (R "s3") (R "s4")
      , .andi1 (R "t3") (R "s5") (R "s6")
      , .andi1 (R "t4") (R "s7") (R "s8")
      , .andi1 (R "u1") (R "t1") (R "t2")
      , .andi1 (R "u2") (R "t3") (R "t4")
      , .andi1 (R "all_ok") (R "u1") (R "u2")
      , .selectI32 (R "self_rc") (R "all_ok") (R "rc0") (R "rc1")
      , .selectI32 (R "imax0_rc") (R "ok_imax_z") (R "rc0") (R "rc1")
      , .selectI32 (R "imax32_rc") (R "ok_imax_nz") (R "rc3") (R "rc1")
      , .selectI32 (R "commit_ok_rc") (R "ok_commit") (R "rc0") (R "rc1")
      , .selectI32 (R "commit_dup_rc") (R "ok_dup") (R "rc1") (R "rc0")
      , .selectI32 (R "sort0_rc") (R "ok_sort0") (R "rc1") (R "rc0")
      , .selectI32 (R "forall_prop_rc") (R "ok_forall_prop") (R "rc0") (R "rc1")
      , .selectI32 (R "or_type_rc") (R "ok_or_type") (R "rc1") (R "rc0")
      , .selectI32 (R "pirrel_rc") (R "ok_pirrel") (R "rc0") (R "rc1")
      , .cmpi32 (R "is_a1") .eq (R "argc") (R "a1")
      , .cmpi32 (R "is_a2") .eq (R "argc") (R "a2")
      , .cmpi32 (R "is_a3") .eq (R "argc") (R "a3")
      , .cmpi32 (R "is_a4") .eq (R "argc") (R "a4")
      , .cmpi32 (R "is_a5") .eq (R "argc") (R "a5")
      , .cmpi32 (R "is_a6") .eq (R "argc") (R "a6")
      , .cmpi32 (R "is_a7") .eq (R "argc") (R "a7")
      , .cmpi32 (R "is_a8") .eq (R "argc") (R "a8")
      , .cmpi32 (R "is_a9") .eq (R "argc") (R "a9")
      , .cmpi32 (R "is_a10") .eq (R "argc") (R "a10")
          ]
      , .whileI64 "bc_guard" [R "c2", R "c0"]
          [R "g_rc", R "g_ran"]
          [ .cmpi64 (R "not_ran") .eq (R "g_ran") (R "c0")
          , .andi1 (R "run_bc") (R "is_a10") (R "not_ran")
          ]
          (R "run_bc")
          [R "b_rc", R "b_ran"]
          [ .callI64 (R "bc_res") "tlean_run_bytecode" []
          ]
          [R "bc_res", R "c1"]
      , .ops
          [ .cmpi64 (R "bc_ok") .eq (Reg.proj "bc_guard" 0) (R "c0")
          , .selectI32 (R "bc_rc") (R "bc_ok") (R "rc0") (R "rc1")
          , .selectI32 (R "d10") (R "is_a10") (R "bc_rc") (R "rc2")
          , .selectI32 (R "d9") (R "is_a9") (R "pirrel_rc") (R "d10")
          , .selectI32 (R "d8") (R "is_a8") (R "or_type_rc") (R "d9")
          , .selectI32 (R "d7") (R "is_a7") (R "forall_prop_rc") (R "d8")
          , .selectI32 (R "d6") (R "is_a6") (R "sort0_rc") (R "d7")
          , .selectI32 (R "d5") (R "is_a5") (R "commit_dup_rc") (R "d6")
          , .selectI32 (R "d4") (R "is_a4") (R "commit_ok_rc") (R "d5")
          , .selectI32 (R "d3") (R "is_a3") (R "imax32_rc") (R "d4")
          , .selectI32 (R "d2") (R "is_a2") (R "imax0_rc") (R "d3")
          , .selectI32 (R "exit_code") (R "is_a1") (R "self_rc") (R "d2")
          ]
      ]
    retVal := R "exit_code"
  }

/-- Build the complete typed `MLIRModule` with SHA-256 provenance metadata for all specs. -/
def buildKernelModule
    (levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec
     tlaEnvSpec tlaParSpec tlaIndSpec : String) : MLIRModule :=
  { provenance :=
      [ "AUTO-GENERATED FROM MODEL SPECS - DO NOT EDIT BY HAND"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Level.lean {sha256Hex levelSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Expr.lean {sha256Hex exprSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Env.lean {sha256Hex envSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Reduce.lean {sha256Hex reduceSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/TypeCheck.lean {sha256Hex tcSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Inductive.lean {sha256Hex indSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Bytecode.lean {sha256Hex bytecodeSpec}"
      , s!"Spec-SHA256: specs/tla/KernelEnvLifecycle.tla {sha256Hex tlaEnvSpec}"
      , s!"Spec-SHA256: specs/tla/ParallelTypeChecker.tla {sha256Hex tlaParSpec}"
      , s!"Spec-SHA256: specs/tla/InductiveKernelSafety.tla {sha256Hex tlaIndSpec}"
      , "Toolchain: leanprover/lean4:v4.37.0-rc2 -> LLVM/MLIR 23"
      ]
    externs :=
      [ { name := "getchar", params := [], retTy := .i32 }
      ]
    funcs :=
      [ lowerLevelMax
      , lowerLevelIMax
      , lowerEnvCanCommit
      , lowerSortType
      , lowerForallSort
      , compiledLevelExample
      , lowerAllowLargeElim
      , lowerProofIrrelRule
      , lowerBytecodeVM
      , lowerMainCLI
      ]
  }

end Titanium.Codegen
