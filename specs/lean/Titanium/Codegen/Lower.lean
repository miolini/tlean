import Titanium.Kernel.Level
import Titanium.Codegen.MLIR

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

/-- Single loop-body step ops for `Bytecode` VM, parameterized by byte reader (0 axioms). -/
def lowerBytecodeStepOpsWith (readByteOp : Reg → MLIROp) : List MLIROp :=
          [ readByteOp (R "op32")
          , .extsi32to64 (R "op") (R "op32")
          , .cmpi64 (R "is_eof_op") .slt (R "op") (R "c0")
          , .selectI64 (R "eof_op64") (R "is_eof_op") (R "c1") (R "c0")
          , .cmpi64 (R "not_eof_op") .eq (R "eof_op64") (R "c0")
          , readByteOp (R "arg32")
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

/-- Single loop-body step ops for `lowerBytecodeVM` over stdin `@getchar()` (0 axioms). -/
def lowerBytecodeStepOps : List MLIROp :=
  lowerBytecodeStepOpsWith (fun r => .callExternI32 r "getchar")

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

/-- Lower `Titanium.Kernel.Bytecode` VM over a file path (`@fopen`/`@fgetc`/`@fclose`). -/
def lowerBytecodeFileVM : MLIRFunc :=
  { name := "tlean_run_bytecode_file"
    params := [(R "path", .ptr)]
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
          , .addrOf (R "prb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "prb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "nullp")
          , .ptrNe (R "fp_ok") (R "fp") (R "nullp")
          ]
      , .ifI64 (R "file_rc") (R "fp_ok")
          [ .ops
              [ .bufAlloca (R "stack") 257
              , .bufStore (R "c0") (R "stack") (R "c256") 257 "f_init_sink"
              ]
          , .whileI64 "fvm" [R "c0", R "c0", R "c0"]
              [R "c_sp", R "c_err", R "c_done"]
              [ .cmpi64 (R "not_done") .eq (R "c_done") (R "c0")
              , .cmpi64 (R "no_err") .eq (R "c_err") (R "c0")
              , .andi1 (R "keep_going") (R "not_done") (R "no_err")
              ]
              (R "keep_going")
              [R "sp", R "err", R "done"]
              (lowerBytecodeStepOpsWith (fun r => .callExtern r "fgetc" [R "fp"] [.ptr] .i32))
              [R "sp_next", R "err_next", R "done_next"]
          , .ops
              [ .callExtern (R "fcl") "fclose" [R "fp"] [.ptr] .i32
              , .cmpi64 (R "err_is_zero") .eq (Reg.proj "fvm" 1) (R "c0")
              , .selectI64 (R "then_rc") (R "err_is_zero") (R "c0") (R "c1")
              ]
          ]
          (R "then_rc")
          []
          (R "c2")
      ]
    retVal := R "file_rc"
  }

private def emitNodeEqOps (isB : Bool) (rId1 rId2 : String) : List MLIROp :=
  let t (a b : String) : String := if isB then b else a
  [ .cmpi64 (R (t "dm_na_eq_id" "dm_nb_eq_id")) .eq (R rId1) (R rId2)
  , .cmpi64 (R (t "dm_na_l1" "dm_nb_l1")) .ult (R rId1) (R "nid")
  , .cmpi64 (R (t "dm_na_l2" "dm_nb_l2")) .ult (R rId2) (R "nid")
  , .selectI64 (R (t "dm_na_p1" "dm_nb_p1")) (R (t "dm_na_l1" "dm_nb_l1")) (R rId1) (R "c256")
  , .selectI64 (R (t "dm_na_p2" "dm_nb_p2")) (R (t "dm_na_l2" "dm_nb_l2")) (R rId2) (R "c256")
  , .bufLoad (R (t "dm_na_wt1" "dm_nb_wt1")) (R "w_tag") (R (t "dm_na_p1" "dm_nb_p1")) 257 (t "dm_na_wt1" "dm_nb_wt1")
  , .bufLoad (R (t "dm_na_wa1" "dm_nb_wa1")) (R "w_a") (R (t "dm_na_p1" "dm_nb_p1")) 257 (t "dm_na_wa1" "dm_nb_wa1")
  , .bufLoad (R (t "dm_na_tg1" "dm_nb_tg1")) (R "n_tag") (R (t "dm_na_p1" "dm_nb_p1")) 257 (t "dm_na_tg1" "dm_nb_tg1")
  , .bufLoad (R (t "dm_na_a1" "dm_nb_a1")) (R "n_a") (R (t "dm_na_p1" "dm_nb_p1")) 257 (t "dm_na_a1" "dm_nb_a1")
  , .bufLoad (R (t "dm_na_wt2" "dm_nb_wt2")) (R "w_tag") (R (t "dm_na_p2" "dm_nb_p2")) 257 (t "dm_na_wt2" "dm_nb_wt2")
  , .bufLoad (R (t "dm_na_wa2" "dm_nb_wa2")) (R "w_a") (R (t "dm_na_p2" "dm_nb_p2")) 257 (t "dm_na_wa2" "dm_nb_wa2")
  , .bufLoad (R (t "dm_na_tg2" "dm_nb_tg2")) (R "n_tag") (R (t "dm_na_p2" "dm_nb_p2")) 257 (t "dm_na_tg2" "dm_nb_tg2")
  , .bufLoad (R (t "dm_na_a2" "dm_nb_a2")) (R "n_a") (R (t "dm_na_p2" "dm_nb_p2")) 257 (t "dm_na_a2" "dm_nb_a2")
  , .cmpi64 (R (t "dm_na_wt10" "dm_nb_wt10")) .eq (R (t "dm_na_wt1" "dm_nb_wt1")) (R "c0")
  , .cmpi64 (R (t "dm_na_wt20" "dm_nb_wt20")) .eq (R (t "dm_na_wt2" "dm_nb_wt2")) (R "c0")
  , .cmpi64 (R (t "dm_na_waeq" "dm_nb_waeq")) .eq (R (t "dm_na_wa1" "dm_nb_wa1")) (R (t "dm_na_wa2" "dm_nb_wa2"))
  , .andi1 (R (t "dm_na_w0" "dm_nb_w0")) (R (t "dm_na_wt10" "dm_nb_wt10")) (R (t "dm_na_wt20" "dm_nb_wt20"))
  , .andi1 (R (t "dm_na_weq" "dm_nb_weq")) (R (t "dm_na_w0" "dm_nb_w0")) (R (t "dm_na_waeq" "dm_nb_waeq"))
  , .cmpi64 (R (t "dm_na_tg12" "dm_nb_tg12")) .eq (R (t "dm_na_tg1" "dm_nb_tg1")) (R "c2")
  , .cmpi64 (R (t "dm_na_tg22" "dm_nb_tg22")) .eq (R (t "dm_na_tg2" "dm_nb_tg2")) (R "c2")
  , .cmpi64 (R (t "dm_na_aeq" "dm_nb_aeq")) .eq (R (t "dm_na_a1" "dm_nb_a1")) (R (t "dm_na_a2" "dm_nb_a2"))
  , .andi1 (R (t "dm_na_c2" "dm_nb_c2")) (R (t "dm_na_tg12" "dm_nb_tg12")) (R (t "dm_na_tg22" "dm_nb_tg22"))
  , .andi1 (R (t "dm_na_ceq" "dm_nb_ceq")) (R (t "dm_na_c2" "dm_nb_c2")) (R (t "dm_na_aeq" "dm_nb_aeq"))
  , .ori1 (R (t "dm_na_wceq" "dm_nb_wceq")) (R (t "dm_na_weq" "dm_nb_weq")) (R (t "dm_na_ceq" "dm_nb_ceq"))
  , .ori1 (R (t "dm_na_eq" "dm_nb_eq")) (R (t "dm_na_eq_id" "dm_nb_eq_id")) (R (t "dm_na_wceq" "dm_nb_wceq"))
  ]

private def emitDomMatchesOps (rDomId rArgTT rArgTA rArgTB rArgTC : String) : List MLIROp :=
  [ .cmpi64 (R "dm_dlt") .ult (R rDomId) (R "nid")
  , .selectI64 (R "dm_rd") (R "dm_dlt") (R rDomId) (R "c256")
  , .bufLoad (R "dm_dtag") (R "n_tag") (R "dm_rd") 257 "dm_dtag"
  , .bufLoad (R "dm_da") (R "n_a") (R "dm_rd") 257 "dm_da"
  , .bufLoad (R "dm_db") (R "n_b") (R "dm_rd") 257 "dm_db"
  , .bufLoad (R "dm_dwt") (R "w_tag") (R "dm_rd") 257 "dm_dwt"
  , .bufLoad (R "dm_dwa") (R "w_a") (R "dm_rd") 257 "dm_dwa"
  , .cmpi64 (R "dm_alt") .ult (R rArgTA) (R "nid")
  , .selectI64 (R "dm_ra") (R "dm_alt") (R rArgTA) (R "c256")
  , .bufLoad (R "dm_atag") (R "n_tag") (R "dm_ra") 257 "dm_atag"
  , .bufLoad (R "dm_aa") (R "n_a") (R "dm_ra") 257 "dm_aa"
  , .bufLoad (R "dm_ab") (R "n_b") (R "dm_ra") 257 "dm_ab"
  , .bufLoad (R "dm_awt") (R "w_tag") (R "dm_ra") 257 "dm_awt"
  , .bufLoad (R "dm_awa") (R "w_a") (R "dm_ra") 257 "dm_awa"
  , .cmpi64 (R "dm_dblt") .ult (R "dm_db") (R "nid")
  , .selectI64 (R "dm_rdc") (R "dm_dblt") (R "dm_db") (R "c256")
  , .bufLoad (R "dm_dcwt") (R "w_tag") (R "dm_rdc") 257 "dm_dcwt"
  , .bufLoad (R "dm_dcwa") (R "w_a") (R "dm_rdc") 257 "dm_dcwa"
  , .cmpi64 (R "dm_att0") .eq (R rArgTT) (R "c0")
  , .cmpi64 (R "dm_att1") .eq (R rArgTT) (R "c1")
  , .cmpi64 (R "dm_att2") .eq (R rArgTT) (R "c2")
  , .selectI64 (R "dm_rhs_a") (R "dm_att1") (R "dm_aa") (R rArgTA)
  , .selectI64 (R "dm_rhs_b") (R "dm_att1") (R "dm_ab") (R rArgTC)
  ]
  ++ emitNodeEqOps false "dm_da" "dm_rhs_a"
  ++ emitNodeEqOps true "dm_db" "dm_rhs_b"
  ++
  [ .cmpi64 (R "dm_dwt0") .eq (R "dm_dwt") (R "c0")
  , .selectI64 (R "dm_ndwt64") (R "dm_dwt0") (R "c0") (R "c1")
  , .cmpi64 (R "dm_ndwt0") .eq (R "dm_ndwt64") (R "c1")
  , .cmpi64 (R "dm_dp5") .eq (R "dm_dtag") (R "c5")
  , .selectI64 (R "dm_ndp5_64") (R "dm_dp5") (R "c0") (R "c1")
  , .cmpi64 (R "dm_ndp5") .eq (R "dm_ndp5_64") (R "c1")
  -- Sort case:
  , .cmpi64 (R "dm_s0eq") .eq (R rArgTA) (R "dm_dwa")
  , .andi1 (R "dm_s0") (R "dm_att0") (R "dm_s0eq")
  , .cmpi64 (R "dm_awt0") .eq (R "dm_awt") (R "c0")
  , .cmpi64 (R "dm_s1eq") .eq (R "dm_awa") (R "dm_dwa")
  , .andi1 (R "dm_s1a") (R "dm_att1") (R "dm_awt0")
  , .andi1 (R "dm_s1") (R "dm_s1a") (R "dm_s1eq")
  , .ori1 (R "dm_sort_ok") (R "dm_s0") (R "dm_s1")
  -- Higher-order Pi case:
  , .cmpi64 (R "dm_ho_ref") .eq (R rArgTA) (R rDomId)
  , .cmpi64 (R "dm_at5") .eq (R "dm_atag") (R "c5")
  , .andi1 (R "dm_ho1a") (R "dm_at5") (R "dm_na_eq")
  , .andi1 (R "dm_ho1b") (R "dm_ho1a") (R "dm_nb_eq")
  , .ori1 (R "dm_ho1c") (R "dm_ho_ref") (R "dm_ho1b")
  , .andi1 (R "dm_ho_nref") (R "dm_att1") (R "dm_ho1c")
  , .cmpi64 (R "dm_dc0") .eq (R "dm_dcwt") (R "c0")
  , .selectI64 (R "dm_ndc0_64") (R "dm_dc0") (R "c0") (R "c1")
  , .cmpi64 (R "dm_ndc0") .eq (R "dm_ndc0_64") (R "c1")
  , .cmpi64 (R "dm_tb0") .eq (R rArgTB) (R "c0")
  , .cmpi64 (R "dm_tceq") .eq (R rArgTC) (R "dm_dcwa")
  , .andi1 (R "dm_lca") (R "dm_tb0") (R "dm_tceq")
  , .cmpi64 (R "dm_tb1") .eq (R rArgTB) (R "c1")
  , .andi1 (R "dm_lcb") (R "dm_tb1") (R "dm_nb_eq")
  , .andi1 (R "dm_lc1") (R "dm_dc0") (R "dm_lca")
  , .andi1 (R "dm_lc2") (R "dm_ndc0") (R "dm_lcb")
  , .ori1 (R "dm_lc_s") (R "dm_lc1") (R "dm_lc2")
  , .andi1 (R "dm_ho2a") (R "dm_att2") (R "dm_na_eq")
  , .andi1 (R "dm_ho_lam") (R "dm_ho2a") (R "dm_lc_s")
  , .ori1 (R "dm_ho_ok") (R "dm_ho_nref") (R "dm_ho_lam")
  -- Neutral/atomic domain case (inline nodeShallowEq(rDomId, rArgTA)):
  , .andi1 (R "dm_n_w0") (R "dm_dwt0") (R "dm_awt0")
  , .cmpi64 (R "dm_n_waeq") .eq (R "dm_dwa") (R "dm_awa")
  , .andi1 (R "dm_n_weq") (R "dm_n_w0") (R "dm_n_waeq")
  , .cmpi64 (R "dm_n_dtg2") .eq (R "dm_dtag") (R "c2")
  , .cmpi64 (R "dm_n_atg2") .eq (R "dm_atag") (R "c2")
  , .cmpi64 (R "dm_n_aeq") .eq (R "dm_da") (R "dm_aa")
  , .andi1 (R "dm_n_c2") (R "dm_n_dtg2") (R "dm_n_atg2")
  , .andi1 (R "dm_n_ceq") (R "dm_n_c2") (R "dm_n_aeq")
  , .ori1 (R "dm_n_wc") (R "dm_n_weq") (R "dm_n_ceq")
  , .ori1 (R "dm_n5_eq") (R "dm_ho_ref") (R "dm_n_wc")
  , .andi1 (R "dm_neu_ok") (R "dm_att1") (R "dm_n5_eq")
  -- Combine via pure i1 gates:
  , .andi1 (R "dm_ns1") (R "dm_dp5") (R "dm_ho_ok")
  , .andi1 (R "dm_ns2") (R "dm_ndp5") (R "dm_neu_ok")
  , .ori1 (R "dm_non_sort") (R "dm_ns1") (R "dm_ns2")
  , .andi1 (R "dm_f1") (R "dm_dwt0") (R "dm_sort_ok")
  , .andi1 (R "dm_f2") (R "dm_ndwt0") (R "dm_non_sort")
  , .ori1 (R "dm_ok") (R "dm_f1") (R "dm_f2")
  ]

/-- Single loop-body step ops for `ExprArena`, parameterized by byte reader (0 axioms). -/
def lowerExprArenaStepOpsWith (readByteOp : Reg → MLIROp) : List MLIROp :=
          [ readByteOp (R "op32")
          , .extsi32to64 (R "op") (R "op32")
          , .cmpi64 (R "is_eof_op") .slt (R "op") (R "c0")
          , .selectI64 (R "eof_op64") (R "is_eof_op") (R "c1") (R "c0")
          , .cmpi64 (R "not_eof_op") .eq (R "eof_op64") (R "c0")
          , readByteOp (R "a32")
          , .extsi32to64 (R "a") (R "a32")
          , readByteOp (R "b32")
          , .extsi32to64 (R "b") (R "b32")
          , readByteOp (R "c32")
          , .extsi32to64 (R "c") (R "c32")
          , .cmpi64 (R "eof_a") .slt (R "a") (R "c0")
          , .cmpi64 (R "eof_b") .slt (R "b") (R "c0")
          , .cmpi64 (R "eof_c") .slt (R "c") (R "c0")
          , .ori1 (R "eof_ab") (R "eof_a") (R "eof_b")
          , .ori1 (R "eof_abc") (R "eof_ab") (R "eof_c")
          , .andi1 (R "trunc_eof") (R "not_eof_op") (R "eof_abc")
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
          , .ori1 (R "is_alloc") (R "is_op1") (R "is_op2")
          , .ori1 (R "use_ab") (R "is_op2") (R "is_op8")
          , .selectI64 (R "ntag") (R "is_op2") (R "c6") (R "a")
          , .selectI64 (R "na") (R "use_ab") (R "a") (R "b")
          , .selectI64 (R "nb") (R "use_ab") (R "b") (R "c")
          , .selectI64 (R "nc") (R "is_op2") (R "c") (R "c0")
          , .cmpi64 (R "is_t0") .eq (R "ntag") (R "c0")
          , .cmpi64 (R "is_t1") .eq (R "ntag") (R "c1")
          , .cmpi64 (R "is_t2") .eq (R "ntag") (R "c2")
          , .cmpi64 (R "is_t3") .eq (R "ntag") (R "c3")
          , .cmpi64 (R "is_t4") .eq (R "ntag") (R "c4")
          , .cmpi64 (R "is_t5") .eq (R "ntag") (R "c5")
          , .cmpi64 (R "is_t6") .eq (R "ntag") (R "c6")
          , .cmpi64 (R "has_room") .ult (R "nid") (R "c256")
          , .selectI64 (R "no_room64") (R "has_room") (R "c0") (R "c1")
          , .cmpi64 (R "no_room") .eq (R "no_room64") (R "c1")
          , .andi1 (R "err_alloc_full") (R "is_alloc") (R "no_room")
          , .cmpi64 (R "a_lt_nid") .ult (R "na") (R "nid")
          , .cmpi64 (R "b_lt_nid") .ult (R "nb") (R "nid")
          , .cmpi64 (R "c_lt_nid") .ult (R "nc") (R "nid")
          , .selectI64 (R "ra") (R "a_lt_nid") (R "na") (R "c256")
          , .selectI64 (R "rb") (R "b_lt_nid") (R "nb") (R "c256")
          , .selectI64 (R "rc") (R "c_lt_nid") (R "nc") (R "c256")
          , .bufLoad (R "a_tag") (R "n_tag") (R "ra") 257 "a_tag"
          , .bufLoad (R "a_a") (R "n_a") (R "ra") 257 "a_a"
          , .bufLoad (R "a_b") (R "n_b") (R "ra") 257 "a_b"
          , .bufLoad (R "a_val") (R "n_val") (R "ra") 257 "a_val"
          , .bufLoad (R "a_sc") (R "n_sc") (R "ra") 257 "a_sc"
          , .bufLoad (R "a_tt") (R "t_tag") (R "ra") 257 "a_tt"
          , .bufLoad (R "a_ta") (R "t_a") (R "ra") 257 "a_ta"
          , .bufLoad (R "a_tb") (R "t_b") (R "ra") 257 "a_tb"
          , .bufLoad (R "a_tc") (R "t_c") (R "ra") 257 "a_tc"
          , .bufLoad (R "a_wt") (R "w_tag") (R "ra") 257 "a_wt"
          , .bufLoad (R "a_wa") (R "w_a") (R "ra") 257 "a_wa"
          , .bufLoad (R "b_val") (R "n_val") (R "rb") 257 "b_val"
          , .bufLoad (R "b_sc") (R "n_sc") (R "rb") 257 "b_sc"
          , .bufLoad (R "b_tt") (R "t_tag") (R "rb") 257 "b_tt"
          , .bufLoad (R "b_ta") (R "t_a") (R "rb") 257 "b_ta"
          , .bufLoad (R "b_tb") (R "t_b") (R "rb") 257 "b_tb"
          , .bufLoad (R "b_tc") (R "t_c") (R "rb") 257 "b_tc"
          , .bufLoad (R "b_wt") (R "w_tag") (R "rb") 257 "b_wt"
          , .bufLoad (R "b_wa") (R "w_a") (R "rb") 257 "b_wa"
          , .bufLoad (R "c_tag") (R "n_tag") (R "rc") 257 "c_tag"
          , .bufLoad (R "c_a") (R "n_a") (R "rc") 257 "c_a"
          , .bufLoad (R "c_val") (R "n_val") (R "rc") 257 "c_val"
          , .bufLoad (R "c_sc") (R "n_sc") (R "rc") 257 "c_sc"
          , .bufLoad (R "c_tt") (R "t_tag") (R "rc") 257 "c_tt"
          , .bufLoad (R "c_ta") (R "t_a") (R "rc") 257 "c_ta"
          , .bufLoad (R "c_tb") (R "t_b") (R "rc") 257 "c_tb"
          , .bufLoad (R "c_tc") (R "t_c") (R "rc") 257 "c_tc"
          , .bufLoad (R "c_wt") (R "w_tag") (R "rc") 257 "c_wt"
          , .bufLoad (R "c_wa") (R "w_a") (R "rc") 257 "c_wa"
          , .cmpi64 (R "a_ok") .ugt (R "a_val") (R "c0")
          , .cmpi64 (R "b_ok") .ugt (R "b_val") (R "c0")
          , .cmpi64 (R "c_ok") .ugt (R "c_val") (R "c0")
          -- Scope accessibility checks
          , .cmpi64 (R "a_sc0") .eq (R "a_sc") (R "c0")
          , .cmpi64 (R "a_scc") .eq (R "a_sc") (R "cur_sc")
          , .ori1 (R "a_sc_ok") (R "a_sc0") (R "a_scc")
          , .cmpi64 (R "b_sc0") .eq (R "b_sc") (R "c0")
          , .cmpi64 (R "b_scc") .eq (R "b_sc") (R "cur_sc")
          , .ori1 (R "b_sc_ok") (R "b_sc0") (R "b_scc")
          , .cmpi64 (R "b_sc_lt") .ult (R "b_sc") (R "c256")
          , .selectI64 (R "rb_sc") (R "b_sc_lt") (R "b_sc") (R "c256")
          , .bufLoad (R "b_sc_par") (R "sc_par") (R "rb_sc") 257 "b_sc_par"
          , .bufLoad (R "b_sc_dom") (R "sc_dom") (R "rb_sc") 257 "b_sc_dom"
          , .cmpi64 (R "b_par_ok") .eq (R "b_sc_par") (R "cur_sc")
          , .cmpi64 (R "b_dom_ok") .eq (R "b_sc_dom") (R "na")
          , .andi1 (R "b_child_ok") (R "b_par_ok") (R "b_dom_ok")
          , .ori1 (R "b_body_ok") (R "b_sc0") (R "b_child_ok")
          , .cmpi64 (R "c_sc0") .eq (R "c_sc") (R "c0")
          , .cmpi64 (R "c_sc_lt") .ult (R "c_sc") (R "c256")
          , .selectI64 (R "rc_sc") (R "c_sc_lt") (R "c_sc") (R "c256")
          , .bufLoad (R "c_sc_par") (R "sc_par") (R "rc_sc") 257 "c_sc_par"
          , .bufLoad (R "c_sc_dom") (R "sc_dom") (R "rc_sc") 257 "c_sc_dom"
          , .cmpi64 (R "c_par_ok") .eq (R "c_sc_par") (R "cur_sc")
          , .cmpi64 (R "c_dom_ok") .eq (R "c_sc_dom") (R "na")
          , .andi1 (R "c_child_ok") (R "c_par_ok") (R "c_dom_ok")
          , .ori1 (R "c_body_ok") (R "c_sc0") (R "c_child_ok")
          -- BVar lookup: ctx[csp - 1 - na] + typeOfTypeNode
          , .cmpi64 (R "na_lt_csp") .ult (R "na") (R "csp")
          , .subi64 (R "csp_m1") (R "csp") (R "c1")
          , .subi64 (R "ctx_pos") (R "csp_m1") (R "na")
          , .selectI64 (R "rctx") (R "na_lt_csp") (R "ctx_pos") (R "c256")
          , .bufLoad (R "bv_tyN") (R "ctx") (R "rctx") 257 "bv_tyN"
          , .cmpi64 (R "bv_lt_nid") .ult (R "bv_tyN") (R "nid")
          , .andi1 (R "bv_in_bounds") (R "na_lt_csp") (R "bv_lt_nid")
          , .selectI64 (R "rbv") (R "bv_in_bounds") (R "bv_tyN") (R "c256")
          , .bufLoad (R "bv_val") (R "n_val") (R "rbv") 257 "bv_val"
          , .bufLoad (R "bv_wt") (R "w_tag") (R "rbv") 257 "bv_wt"
          , .bufLoad (R "bv_wa") (R "w_a") (R "rbv") 257 "bv_wa"
          , .cmpi64 (R "bv_wt0") .eq (R "bv_wt") (R "c0")
          , .selectI64 (R "bv_tt") (R "bv_wt0") (R "c0") (R "c1")
          , .selectI64 (R "bv_ta") (R "bv_wt0") (R "bv_wa") (R "bv_tyN")
          , .cmpi64 (R "bv_n_ok") .ugt (R "bv_val") (R "c0")
          , .andi1 (R "t1_valid") (R "bv_in_bounds") (R "bv_n_ok")
          -- Const lookup: const_ty[na] + typeOfTypeNode
          , .cmpi64 (R "na_lt_ncst") .ult (R "na") (R "nconst")
          , .cmpi64 (R "na_lt_64") .ult (R "na") (R "c64")
          , .andi1 (R "cst_idx_ok") (R "na_lt_ncst") (R "na_lt_64")
          , .selectI64 (R "rcst_idx") (R "cst_idx_ok") (R "na") (R "c256")
          , .bufLoad (R "cs_tyId") (R "const_ty") (R "rcst_idx") 257 "cs_tyId"
          , .cmpi64 (R "cs_lt_nid") .ult (R "cs_tyId") (R "nid")
          , .andi1 (R "cs_in_bounds") (R "cst_idx_ok") (R "cs_lt_nid")
          , .selectI64 (R "rcs") (R "cs_in_bounds") (R "cs_tyId") (R "c256")
          , .bufLoad (R "cs_val") (R "n_val") (R "rcs") 257 "cs_val"
          , .bufLoad (R "cs_wt") (R "w_tag") (R "rcs") 257 "cs_wt"
          , .bufLoad (R "cs_wa") (R "w_a") (R "rcs") 257 "cs_wa"
          , .cmpi64 (R "cs_wt0") .eq (R "cs_wt") (R "c0")
          , .selectI64 (R "cs_tt") (R "cs_wt0") (R "c0") (R "c1")
          , .selectI64 (R "cs_ta") (R "cs_wt0") (R "cs_wa") (R "cs_tyId")
          , .cmpi64 (R "cs_n_ok") .ugt (R "cs_val") (R "c0")
          , .andi1 (R "t2_valid") (R "cs_in_bounds") (R "cs_n_ok")
          -- App validity: NodeRef(ForallE) or LamPi, canonical domMatchesType, BVar 0 subst, closed codomain
          , .cmpi64 (R "ata_lt_nid") .ult (R "a_ta") (R "nid")
          , .selectI64 (R "r_api") (R "ata_lt_nid") (R "a_ta") (R "c256")
          , .bufLoad (R "api_tag") (R "n_tag") (R "r_api") 257 "api_tag"
          , .bufLoad (R "api_a") (R "n_a") (R "r_api") 257 "api_a"
          , .bufLoad (R "api_b") (R "n_b") (R "r_api") 257 "api_b"
          , .cmpi64 (R "a_tt_is1") .eq (R "a_tt") (R "c1")
          , .cmpi64 (R "a_tt_is2") .eq (R "a_tt") (R "c2")
          , .selectI64 (R "app_dom_id") (R "a_tt_is1") (R "api_a") (R "a_ta")
          , .ori1 (R "use_na_dom") (R "is_t6") (R "is_op8")
          , .selectI64 (R "dm_dom_id") (R "use_na_dom") (R "na") (R "app_dom_id")
          ]
          ++ emitDomMatchesOps "dm_dom_id" "b_tt" "b_ta" "b_tb" "b_tc"
          ++
          [ .selectI64 (R "app_cod_id_raw") (R "a_tt_is1") (R "api_b") (R "a_tc")
          , .cmpi64 (R "app_cid_lt") .ult (R "app_cod_id_raw") (R "nid")
          , .selectI64 (R "r_acod") (R "app_cid_lt") (R "app_cod_id_raw") (R "c256")
          , .bufLoad (R "acod_tag") (R "n_tag") (R "r_acod") 257 "acod_tag"
          , .bufLoad (R "acod_a") (R "n_a") (R "r_acod") 257 "acod_a"
          , .bufLoad (R "acod_val") (R "n_val") (R "r_acod") 257 "acod_val"
          , .bufLoad (R "acod_sc") (R "n_sc") (R "r_acod") 257 "acod_sc"
          , .bufLoad (R "acod_tt") (R "t_tag") (R "r_acod") 257 "acod_tt"
          , .bufLoad (R "acod_ta") (R "t_a") (R "r_acod") 257 "acod_ta"
          , .bufLoad (R "acod_tb") (R "t_b") (R "r_acod") 257 "acod_tb"
          , .bufLoad (R "acod_tc") (R "t_c") (R "r_acod") 257 "acod_tc"
          , .bufLoad (R "acod_wt") (R "w_tag") (R "r_acod") 257 "acod_wt"
          , .bufLoad (R "acod_wa") (R "w_a") (R "r_acod") 257 "acod_wa"
          , .cmpi64 (R "acod_is_bv") .eq (R "acod_tag") (R "c1")
          , .cmpi64 (R "acod_a0") .eq (R "acod_a") (R "c0")
          , .andi1 (R "acod_bv0") (R "acod_is_bv") (R "acod_a0")
          , .cmpi64 (R "acod_wt0") .eq (R "acod_wt") (R "c0")
          , .cmpi64 (R "acod_sc0") .eq (R "acod_sc") (R "c0")
          , .cmpi64 (R "b_wt0") .eq (R "b_wt") (R "c0")
          , .selectI64 (R "sub_tt") (R "b_wt0") (R "c0") (R "c1")
          , .selectI64 (R "sub_ta") (R "b_wt0") (R "b_wa") (R "nb")
          , .selectI64 (R "ncod_tt_w") (R "acod_wt0") (R "c0") (R "c1")
          , .selectI64 (R "ncod_ta_w") (R "acod_wt0") (R "acod_wa") (R "app_cod_id_raw")
          , .selectI64 (R "ncod_tt") (R "acod_bv0") (R "sub_tt") (R "ncod_tt_w")
          , .selectI64 (R "ncod_ta") (R "acod_bv0") (R "sub_ta") (R "ncod_ta_w")
          , .ori1 (R "ncod_ok_nbv") (R "acod_wt0") (R "acod_sc0")
          , .ori1 (R "ncod_ok") (R "acod_bv0") (R "ncod_ok_nbv")
          , .cmpi64 (R "atb_is0") .eq (R "a_tb") (R "c0")
          , .cmpi64 (R "atb_is1") .eq (R "a_tb") (R "c1")
          , .cmpi64 (R "atb_is2") .eq (R "a_tb") (R "c2")
          , .cmpi64 (R "acod_val_pos") .ugt (R "acod_val") (R "c0")
          , .cmpi64 (R "acod_tt_is2") .eq (R "acod_tt") (R "c2")
          , .andi1 (R "lam2_ok") (R "acod_val_pos") (R "acod_tt_is2")
          , .andi1 (R "lcod_v1") (R "atb_is1") (R "ncod_ok")
          , .andi1 (R "lcod_v2") (R "atb_is2") (R "lam2_ok")
          , .ori1 (R "lcod_v01") (R "atb_is0") (R "lcod_v1")
          , .ori1 (R "lcod_valid") (R "lcod_v01") (R "lcod_v2")
          , .cmpi64 (R "api_is5") .eq (R "api_tag") (R "c5")
          , .andi1 (R "c1_pi_ok") (R "a_tt_is1") (R "api_is5")
          , .andi1 (R "c1_ok") (R "c1_pi_ok") (R "ncod_ok")
          , .andi1 (R "c2_ok") (R "a_tt_is2") (R "lcod_valid")
          , .ori1 (R "app_ty_ok") (R "c1_ok") (R "c2_ok")
          , .andi1 (R "ab_lt") (R "a_lt_nid") (R "b_lt_nid")
          , .andi1 (R "ab_ok") (R "a_ok") (R "b_ok")
          , .andi1 (R "ab_sc") (R "a_sc_ok") (R "b_sc_ok")
          , .andi1 (R "app_ok1") (R "ab_lt") (R "ab_ok")
          , .andi1 (R "app_ok1s") (R "app_ok1") (R "ab_sc")
          , .andi1 (R "app_ok2") (R "app_ty_ok") (R "dm_ok")
          , .andi1 (R "t3_valid") (R "app_ok1s") (R "app_ok2")
          -- App result canonical type
          , .selectI64 (R "l2_tt") (R "atb_is2") (R "c2") (R "ncod_tt")
          , .selectI64 (R "l_tt") (R "atb_is0") (R "c0") (R "l2_tt")
          , .selectI64 (R "t3_tt") (R "a_tt_is1") (R "ncod_tt") (R "l_tt")
          , .selectI64 (R "l2_ta") (R "atb_is2") (R "acod_ta") (R "ncod_ta")
          , .selectI64 (R "l_ta") (R "atb_is0") (R "a_tc") (R "l2_ta")
          , .selectI64 (R "t3_ta") (R "a_tt_is1") (R "ncod_ta") (R "l_ta")
          , .selectI64 (R "t3_tb") (R "a_tt_is2") (R "acod_tb") (R "c0")
          , .selectI64 (R "t3_tc") (R "a_tt_is2") (R "acod_tc") (R "c0")
          , .selectI64 (R "t3_tb_fin") (R "atb_is2") (R "t3_tb") (R "c0")
          , .selectI64 (R "t3_tc_fin") (R "atb_is2") (R "t3_tc") (R "c0")
          , .cmpi64 (R "ab_lt_nid") .ult (R "a_b") (R "nid")
          , .selectI64 (R "rfnb") (R "ab_lt_nid") (R "a_b") (R "c256")
          , .bufLoad (R "fnb_tag") (R "n_tag") (R "rfnb") 257 "fnb_tag"
          , .bufLoad (R "fnb_a") (R "n_a") (R "rfnb") 257 "fnb_a"
          , .bufLoad (R "fnb_wt") (R "w_tag") (R "rfnb") 257 "fnb_wt"
          , .bufLoad (R "fnb_wa") (R "w_a") (R "rfnb") 257 "fnb_wa"
          , .cmpi64 (R "fn_is_lam") .eq (R "a_tag") (R "c4")
          , .cmpi64 (R "fnb_is_bv") .eq (R "fnb_tag") (R "c1")
          , .cmpi64 (R "fnb_is_0") .eq (R "fnb_a") (R "c0")
          , .andi1 (R "fnb_bv0") (R "fnb_is_bv") (R "fnb_is_0")
          , .selectI64 (R "beta_wt") (R "fnb_bv0") (R "b_wt") (R "fnb_wt")
          , .selectI64 (R "beta_wa") (R "fnb_bv0") (R "b_wa") (R "fnb_wa")
          , .selectI64 (R "t3_wt") (R "fn_is_lam") (R "beta_wt") (R "c3")
          , .selectI64 (R "t3_wa") (R "fn_is_lam") (R "beta_wa") (R "na")
          -- Lam validity (domain Sort-typed & accessible, body scope valid)
          , .cmpi64 (R "a_is_sort") .eq (R "a_tt") (R "c0")
          , .andi1 (R "lam_ok1") (R "app_ok1") (R "a_is_sort")
          , .andi1 (R "lam_ok2") (R "a_sc_ok") (R "b_body_ok")
          , .andi1 (R "t4_valid") (R "lam_ok1") (R "lam_ok2")
          , .cmpi64 (R "b_tt_is2") .eq (R "b_tt") (R "c2")
          , .selectI64 (R "lam_tc") (R "b_tt_is2") (R "nb") (R "b_ta")
          -- ForallE validity + imax
          , .cmpi64 (R "b_is_sort") .eq (R "b_tt") (R "c0")
          , .andi1 (R "t5_valid") (R "t4_valid") (R "b_is_sort")
          , .callI64 (R "pi_imax") "tlean_level_imax" [R "a_ta", R "b_ta"]
          -- LetE validity (domain Sort-typed, shared dm_ok, BVar 0 subst, closed body type)
          , .andi1 (R "abc_lt") (R "ab_lt") (R "c_lt_nid")
          , .andi1 (R "abc_ok") (R "ab_ok") (R "c_ok")
          , .andi1 (R "let_ok1") (R "abc_lt") (R "abc_ok")
          , .cmpi64 (R "c_tt_is0") .eq (R "c_tt") (R "c0")
          , .cmpi64 (R "c_tt_is1") .eq (R "c_tt") (R "c1")
          , .cmpi64 (R "c_tt_is2") .eq (R "c_tt") (R "c2")
          , .cmpi64 (R "c_ta_lt") .ult (R "c_ta") (R "nid")
          , .selectI64 (R "r_cbt") (R "c_ta_lt") (R "c_ta") (R "c256")
          , .bufLoad (R "cbt_tag") (R "n_tag") (R "r_cbt") 257 "cbt_tag"
          , .bufLoad (R "cbt_a") (R "n_a") (R "r_cbt") 257 "cbt_a"
          , .bufLoad (R "cbt_sc") (R "n_sc") (R "r_cbt") 257 "cbt_sc"
          , .bufLoad (R "cbt_wt") (R "w_tag") (R "r_cbt") 257 "cbt_wt"
          , .bufLoad (R "cbt_wa") (R "w_a") (R "r_cbt") 257 "cbt_wa"
          , .cmpi64 (R "cbt_is_bv") .eq (R "cbt_tag") (R "c1")
          , .cmpi64 (R "cbt_a0") .eq (R "cbt_a") (R "c0")
          , .andi1 (R "cbt_bv0") (R "cbt_is_bv") (R "cbt_a0")
          , .cmpi64 (R "cbt_wt0") .eq (R "cbt_wt") (R "c0")
          , .cmpi64 (R "cbt_sc0") .eq (R "cbt_sc") (R "c0")
          , .selectI64 (R "let_t1_tt_w") (R "cbt_wt0") (R "c0") (R "c1")
          , .selectI64 (R "let_t1_ta_w") (R "cbt_wt0") (R "cbt_wa") (R "c_ta")
          , .selectI64 (R "let_t1_tt") (R "cbt_bv0") (R "sub_tt") (R "let_t1_tt_w")
          , .selectI64 (R "let_t1_ta") (R "cbt_bv0") (R "sub_ta") (R "let_t1_ta_w")
          , .ori1 (R "let_t1_ok_nbv") (R "cbt_wt0") (R "cbt_sc0")
          , .ori1 (R "let_t1_ok") (R "cbt_bv0") (R "let_t1_ok_nbv")
          , .andi1 (R "let_t2_ok") (R "c_tt_is2") (R "c_sc0")
          , .andi1 (R "let_c1") (R "c_tt_is1") (R "let_t1_ok")
          , .ori1 (R "let_c01") (R "c_tt_is0") (R "let_c1")
          , .ori1 (R "let_c_ok") (R "let_c01") (R "let_t2_ok")
          , .andi1 (R "let_sc_ok") (R "ab_sc") (R "c_body_ok")
          , .andi1 (R "let_ok2") (R "a_is_sort") (R "dm_ok")
          , .andi1 (R "let_ok12") (R "let_ok1") (R "let_ok2")
          , .andi1 (R "let_ok123") (R "let_ok12") (R "let_sc_ok")
          , .andi1 (R "t6_valid") (R "let_ok123") (R "let_c_ok")
          , .selectI64 (R "t6_tt") (R "c_tt_is1") (R "let_t1_tt") (R "c_tt")
          , .selectI64 (R "t6_ta") (R "c_tt_is1") (R "let_t1_ta") (R "c_ta")
          , .selectI64 (R "t6_tb") (R "c_tt_is2") (R "c_tb") (R "c0")
          , .selectI64 (R "t6_tc") (R "c_tt_is2") (R "c_tc") (R "c0")
          , .cmpi64 (R "c_is_bv") .eq (R "c_tag") (R "c1")
          , .cmpi64 (R "c_is_0") .eq (R "c_a") (R "c0")
          , .andi1 (R "c_bv0") (R "c_is_bv") (R "c_is_0")
          , .selectI64 (R "t6_wt") (R "c_bv0") (R "b_wt") (R "c_wt")
          , .selectI64 (R "t6_wa") (R "c_bv0") (R "b_wa") (R "c_wa")
          -- Combine tag validity & outputs
          , .callI64 (R "sort_succ") "tlean_tc_sort_type" [R "na"]
          , .andi1 (R "v1") (R "is_t1") (R "t1_valid")
          , .andi1 (R "v2") (R "is_t2") (R "t2_valid")
          , .andi1 (R "v3") (R "is_t3") (R "t3_valid")
          , .andi1 (R "v4") (R "is_t4") (R "t4_valid")
          , .andi1 (R "v5") (R "is_t5") (R "t5_valid")
          , .andi1 (R "v6") (R "is_t6") (R "t6_valid")
          , .ori1 (R "v01") (R "is_t0") (R "v1")
          , .ori1 (R "v012") (R "v01") (R "v2")
          , .ori1 (R "v34") (R "v3") (R "v4")
          , .ori1 (R "v56") (R "v5") (R "v6")
          , .ori1 (R "v01234") (R "v012") (R "v34")
          , .ori1 (R "node_valid_i1") (R "v01234") (R "v56")
          , .selectI64 (R "node_valid") (R "node_valid_i1") (R "c1") (R "c0")
          -- res_tt (tyKind)
          , .selectI64 (R "tt_1") (R "is_t1") (R "bv_tt") (R "c0")
          , .selectI64 (R "tt_2") (R "is_t2") (R "cs_tt") (R "tt_1")
          , .selectI64 (R "tt_3") (R "is_t3") (R "t3_tt") (R "tt_2")
          , .selectI64 (R "tt_4") (R "is_t4") (R "c2") (R "tt_3")
          , .selectI64 (R "tt_5") (R "is_t5") (R "c0") (R "tt_4")
          , .selectI64 (R "raw_tt") (R "is_t6") (R "t6_tt") (R "tt_5")
          , .selectI64 (R "res_tt") (R "node_valid_i1") (R "raw_tt") (R "c0")
          -- res_ta (tyVal)
          , .selectI64 (R "ta_0") (R "is_t0") (R "sort_succ") (R "c0")
          , .selectI64 (R "ta_1") (R "is_t1") (R "bv_ta") (R "ta_0")
          , .selectI64 (R "ta_2") (R "is_t2") (R "cs_ta") (R "ta_1")
          , .selectI64 (R "ta_3") (R "is_t3") (R "t3_ta") (R "ta_2")
          , .selectI64 (R "ta_4") (R "is_t4") (R "na") (R "ta_3")
          , .selectI64 (R "ta_5") (R "is_t5") (R "pi_imax") (R "ta_4")
          , .selectI64 (R "raw_ta") (R "is_t6") (R "t6_ta") (R "ta_5")
          , .selectI64 (R "res_ta") (R "node_valid_i1") (R "raw_ta") (R "c0")
          -- res_tb (tyCodKind)
          , .selectI64 (R "tb_3") (R "is_t3") (R "t3_tb_fin") (R "c0")
          , .selectI64 (R "tb_4") (R "is_t4") (R "b_tt") (R "tb_3")
          , .selectI64 (R "tb_5") (R "is_t5") (R "c0") (R "tb_4")
          , .selectI64 (R "raw_tb") (R "is_t6") (R "t6_tb") (R "tb_5")
          , .selectI64 (R "res_tb") (R "node_valid_i1") (R "raw_tb") (R "c0")
          -- res_tc (tyCodVal)
          , .selectI64 (R "tc_3") (R "is_t3") (R "t3_tc_fin") (R "c0")
          , .selectI64 (R "tc_4") (R "is_t4") (R "lam_tc") (R "tc_3")
          , .selectI64 (R "tc_5") (R "is_t5") (R "c0") (R "tc_4")
          , .selectI64 (R "raw_tc") (R "is_t6") (R "t6_tc") (R "tc_5")
          , .selectI64 (R "res_tc") (R "node_valid_i1") (R "raw_tc") (R "c0")
          -- res_wt & res_wa
          , .selectI64 (R "wt_0") (R "is_t0") (R "c0") (R "c1")
          , .selectI64 (R "wt_2") (R "is_t2") (R "c2") (R "wt_0")
          , .selectI64 (R "wt_3") (R "is_t3") (R "t3_wt") (R "wt_2")
          , .selectI64 (R "wt_4") (R "is_t4") (R "c4") (R "wt_3")
          , .selectI64 (R "wt_5") (R "is_t5") (R "c5") (R "wt_4")
          , .selectI64 (R "raw_wt") (R "is_t6") (R "t6_wt") (R "wt_5")
          , .selectI64 (R "res_wt") (R "node_valid_i1") (R "raw_wt") (R "c0")
          , .selectI64 (R "wa_0") (R "is_t0") (R "na") (R "na")
          , .selectI64 (R "wa_3") (R "is_t3") (R "t3_wa") (R "wa_0")
          , .selectI64 (R "wa_4") (R "is_t4") (R "na") (R "wa_3")
          , .selectI64 (R "wa_5") (R "is_t5") (R "na") (R "wa_4")
          , .selectI64 (R "raw_wa") (R "is_t6") (R "t6_wa") (R "wa_5")
          , .selectI64 (R "res_wa") (R "node_valid_i1") (R "raw_wa") (R "c0")
          -- PushCtx / PopCtx / CheckWhnf / CheckType / CommitConst checks on node `a`
          , .cmpi64 (R "a_op_lt") .ult (R "a") (R "nid")
          , .selectI64 (R "ra_op") (R "a_op_lt") (R "a") (R "c256")
          , .bufLoad (R "aop_val") (R "n_val") (R "ra_op") 257 "aop_val"
          , .bufLoad (R "aop_sc") (R "n_sc") (R "ra_op") 257 "aop_sc"
          , .bufLoad (R "aop_tt") (R "t_tag") (R "ra_op") 257 "aop_tt"
          , .bufLoad (R "aop_ta") (R "t_a") (R "ra_op") 257 "aop_ta"
          , .bufLoad (R "aop_wt") (R "w_tag") (R "ra_op") 257 "aop_wt"
          , .bufLoad (R "aop_wa") (R "w_a") (R "ra_op") 257 "aop_wa"
          , .cmpi64 (R "aop_ok") .ugt (R "aop_val") (R "c0")
          , .cmpi64 (R "aop_sort") .eq (R "aop_tt") (R "c0")
          , .cmpi64 (R "aop_sc_closed") .eq (R "aop_sc") (R "c0")
          , .cmpi64 (R "aop_sc_cur") .eq (R "aop_sc") (R "cur_sc")
          , .ori1 (R "aop_sc_acc") (R "aop_sc_closed") (R "aop_sc_cur")
          , .cmpi64 (R "ctx_room") .ult (R "csp") (R "c16")
          , .cmpi64 (R "sc_room") .ult (R "next_sc") (R "c255")
          , .andi1 (R "p3_room") (R "ctx_room") (R "sc_room")
          , .andi1 (R "p3_ok1") (R "p3_room") (R "a_op_lt")
          , .andi1 (R "p3_ok2") (R "aop_ok") (R "aop_sort")
          , .andi1 (R "p3_ok12") (R "p3_ok1") (R "p3_ok2")
          , .andi1 (R "p3_ok") (R "p3_ok12") (R "aop_sc_acc")
          , .selectI64 (R "p3_bad64") (R "p3_ok") (R "c0") (R "c1")
          , .cmpi64 (R "p3_bad") .eq (R "p3_bad64") (R "c1")
          , .andi1 (R "err_op3") (R "is_op3") (R "p3_bad")
          , .cmpi64 (R "csp_pos") .ugt (R "csp") (R "c0")
          , .selectI64 (R "p4_bad64") (R "csp_pos") (R "c0") (R "c1")
          , .cmpi64 (R "p4_bad") .eq (R "p4_bad64") (R "c1")
          , .andi1 (R "err_op4") (R "is_op4") (R "p4_bad")
          , .cmpi64 (R "w_eq_t") .eq (R "aop_wt") (R "b")
          , .cmpi64 (R "w_eq_a") .eq (R "aop_wa") (R "c")
          , .andi1 (R "p5_ok0") (R "a_op_lt") (R "aop_ok")
          , .andi1 (R "p5_ok1") (R "p5_ok0") (R "aop_sc_closed")
          , .andi1 (R "p5_ok2") (R "w_eq_t") (R "w_eq_a")
          , .andi1 (R "p5_ok") (R "p5_ok1") (R "p5_ok2")
          , .selectI64 (R "p5_bad64") (R "p5_ok") (R "c0") (R "c1")
          , .cmpi64 (R "p5_bad") .eq (R "p5_bad64") (R "c1")
          , .andi1 (R "err_op5") (R "is_op5") (R "p5_bad")
          , .cmpi64 (R "aop_ta_lt") .ult (R "aop_ta") (R "nid")
          , .selectI64 (R "r_aop_tn") (R "aop_ta_lt") (R "aop_ta") (R "c256")
          , .bufLoad (R "aop_tn_tag") (R "n_tag") (R "r_aop_tn") 257 "aop_tn_tag"
          , .bufLoad (R "aop_tn_a") (R "n_a") (R "r_aop_tn") 257 "aop_tn_a"
          , .cmpi64 (R "b_is_0") .eq (R "b") (R "c0")
          , .cmpi64 (R "b_is_5") .eq (R "b") (R "c5")
          , .cmpi64 (R "aop_tt_is0") .eq (R "aop_tt") (R "c0")
          , .cmpi64 (R "aop_tt_is1") .eq (R "aop_tt") (R "c1")
          , .cmpi64 (R "aop_tt_is2") .eq (R "aop_tt") (R "c2")
          , .cmpi64 (R "aop_ta_eq_c") .eq (R "aop_ta") (R "c")
          , .andi1 (R "p6_sort_ok") (R "aop_tt_is0") (R "aop_ta_eq_c")
          , .cmpi64 (R "aop_tn_is5") .eq (R "aop_tn_tag") (R "c5")
          , .cmpi64 (R "aop_tn_aeqc") .eq (R "aop_tn_a") (R "c")
          , .andi1 (R "p6_pi_n1") (R "aop_tt_is1") (R "aop_tn_is5")
          , .andi1 (R "p6_pi_n") (R "p6_pi_n1") (R "aop_tn_aeqc")
          , .andi1 (R "p6_pi_l") (R "aop_tt_is2") (R "aop_ta_eq_c")
          , .ori1 (R "p6_pi_ok") (R "p6_pi_n") (R "p6_pi_l")
          , .cmpi64 (R "aop_tn_eqb") .eq (R "aop_tn_tag") (R "b")
          , .andi1 (R "p6_g1") (R "aop_tt_is1") (R "aop_tn_eqb")
          , .andi1 (R "p6_gen_ok") (R "p6_g1") (R "aop_tn_aeqc")
          , .ori1 (R "b_0or5") (R "b_is_0") (R "b_is_5")
          , .selectI64 (R "b_n05_64") (R "b_0or5") (R "c0") (R "c1")
          , .cmpi64 (R "b_not05") .eq (R "b_n05_64") (R "c1")
          , .andi1 (R "p6_b0") (R "b_is_0") (R "p6_sort_ok")
          , .andi1 (R "p6_b5") (R "b_is_5") (R "p6_pi_ok")
          , .andi1 (R "p6_bg") (R "b_not05") (R "p6_gen_ok")
          , .ori1 (R "p6_b05") (R "p6_b0") (R "p6_b5")
          , .ori1 (R "p6_ok2") (R "p6_b05") (R "p6_bg")
          , .andi1 (R "p6_ok") (R "p5_ok1") (R "p6_ok2")
          , .selectI64 (R "p6_bad64") (R "p6_ok") (R "c0") (R "c1")
          , .cmpi64 (R "p6_bad") .eq (R "p6_bad64") (R "c1")
          , .andi1 (R "err_op6") (R "is_op6") (R "p6_bad")
          , .cmpi64 (R "cur_sc_zero") .eq (R "cur_sc") (R "c0")
          , .cmpi64 (R "cst_room") .ult (R "nconst") (R "c64")
          , .andi1 (R "p7_ok1") (R "cur_sc_zero") (R "cst_room")
          , .andi1 (R "p7_ok2") (R "p5_ok1") (R "aop_sort")
          , .andi1 (R "p7_ok") (R "p7_ok1") (R "p7_ok2")
          , .selectI64 (R "p7_bad64") (R "p7_ok") (R "c0") (R "c1")
          , .cmpi64 (R "p7_bad") .eq (R "p7_bad64") (R "c1")
          , .andi1 (R "err_op7") (R "is_op7") (R "p7_bad")
          -- CheckHasType (op = 8): a (tyNode) closed Sort-typed, b (valNode) closed, domMatchesType a b
          , .andi1 (R "p8_sc") (R "a_sc0") (R "b_sc0")
          , .andi1 (R "p8_ok1") (R "ab_lt") (R "ab_ok")
          , .andi1 (R "p8_ok2") (R "p8_sc") (R "a_is_sort")
          , .andi1 (R "p8_ok12") (R "p8_ok1") (R "p8_ok2")
          , .andi1 (R "p8_ok") (R "p8_ok12") (R "dm_ok")
          , .selectI64 (R "p8_bad64") (R "p8_ok") (R "c0") (R "c1")
          , .cmpi64 (R "p8_bad") .eq (R "p8_bad64") (R "c1")
          , .andi1 (R "err_op8") (R "is_op8") (R "p8_bad")
          -- Combine error & done flags
          , .ori1 (R "ae1") (R "err_alloc_full") (R "err_op3")
          , .ori1 (R "ae2") (R "err_op4") (R "err_op5")
          , .ori1 (R "ae3") (R "err_op6") (R "err_op7")
          , .ori1 (R "ae4_0") (R "bad_op") (R "trunc_eof")
          , .ori1 (R "ae4") (R "ae4_0") (R "err_op8")
          , .ori1 (R "ae12") (R "ae1") (R "ae2")
          , .ori1 (R "ae34") (R "ae3") (R "ae4")
          , .ori1 (R "raw_err") (R "ae12") (R "ae34")
          , .andi1 (R "err_step") (R "not_eof_op") (R "raw_err")
          , .selectI64 (R "err_next") (R "err_step") (R "c1") (R "c0")
          , .ori1 (R "done_raw") (R "is_eof_op") (R "is_op0")
          , .ori1 (R "done_i1") (R "done_raw") (R "err_step")
          , .selectI64 (R "done_next") (R "done_i1") (R "c1") (R "c0")
          , .selectI64 (R "not_err64") (R "err_step") (R "c0") (R "c1")
          , .cmpi64 (R "not_err") .eq (R "not_err64") (R "c1")
          , .andi1 (R "ok_step") (R "not_eof_op") (R "not_err")
          , .andi1 (R "do_alloc") (R "is_alloc") (R "ok_step")
          , .andi1 (R "do_push") (R "is_op3") (R "ok_step")
          , .andi1 (R "do_pop") (R "is_op4") (R "ok_step")
          , .andi1 (R "do_cst") (R "is_op7") (R "ok_step")
          -- Safe clamped stores into node arena, ctx, scope tree, and const table
          , .selectI64 (R "wnid") (R "do_alloc") (R "nid") (R "c256")
          , .selectI64 (R "w_ntag") (R "do_alloc") (R "ntag") (R "c0")
          , .selectI64 (R "w_na") (R "do_alloc") (R "na") (R "c0")
          , .selectI64 (R "w_nb") (R "do_alloc") (R "nb") (R "c0")
          , .selectI64 (R "w_nc") (R "do_alloc") (R "nc") (R "c0")
          , .selectI64 (R "w_nval") (R "do_alloc") (R "node_valid") (R "c0")
          , .selectI64 (R "w_nsc") (R "do_alloc") (R "cur_sc") (R "c0")
          , .selectI64 (R "w_tt") (R "do_alloc") (R "res_tt") (R "c0")
          , .selectI64 (R "w_ta") (R "do_alloc") (R "res_ta") (R "c0")
          , .selectI64 (R "w_tb") (R "do_alloc") (R "res_tb") (R "c0")
          , .selectI64 (R "w_tc") (R "do_alloc") (R "res_tc") (R "c0")
          , .selectI64 (R "w_wt") (R "do_alloc") (R "res_wt") (R "c0")
          , .selectI64 (R "w_wa") (R "do_alloc") (R "res_wa") (R "c0")
          , .bufStore (R "w_ntag") (R "n_tag") (R "wnid") 257 "st_ntag"
          , .bufStore (R "w_na") (R "n_a") (R "wnid") 257 "st_na"
          , .bufStore (R "w_nb") (R "n_b") (R "wnid") 257 "st_nb"
          , .bufStore (R "w_nc") (R "n_c") (R "wnid") 257 "st_nc"
          , .bufStore (R "w_nval") (R "n_val") (R "wnid") 257 "st_nval"
          , .bufStore (R "w_nsc") (R "n_sc") (R "wnid") 257 "st_nsc"
          , .bufStore (R "w_tt") (R "t_tag") (R "wnid") 257 "st_tt"
          , .bufStore (R "w_ta") (R "t_a") (R "wnid") 257 "st_ta"
          , .bufStore (R "w_tb") (R "t_b") (R "wnid") 257 "st_tb"
          , .bufStore (R "w_tc") (R "t_c") (R "wnid") 257 "st_tc"
          , .bufStore (R "w_wt") (R "w_tag") (R "wnid") 257 "st_wt"
          , .bufStore (R "w_wa") (R "w_a") (R "wnid") 257 "st_wa"
          , .selectI64 (R "wcsp") (R "do_push") (R "csp") (R "c256")
          , .selectI64 (R "wctx_val") (R "do_push") (R "a") (R "c0")
          , .selectI64 (R "wctx_sc") (R "do_push") (R "cur_sc") (R "c0")
          , .bufStore (R "wctx_val") (R "ctx") (R "wcsp") 257 "st_ctx"
          , .bufStore (R "wctx_sc") (R "ctx_sc") (R "wcsp") 257 "st_ctx_sc"
          , .addi64 (R "new_sc") (R "next_sc") (R "c1")
          , .selectI64 (R "wnsc") (R "do_push") (R "new_sc") (R "c256")
          , .bufStore (R "wctx_sc") (R "sc_par") (R "wnsc") 257 "st_sc_par"
          , .bufStore (R "wctx_val") (R "sc_dom") (R "wnsc") 257 "st_sc_dom"
          , .selectI64 (R "wcst") (R "do_cst") (R "nconst") (R "c256")
          , .selectI64 (R "wcst_val") (R "do_cst") (R "a") (R "c0")
          , .bufStore (R "wcst_val") (R "const_ty") (R "wcst") 257 "st_cst"
          , .selectI64 (R "rpop_csp") (R "do_pop") (R "csp_m1") (R "c256")
          , .bufLoad (R "popped_sc") (R "ctx_sc") (R "rpop_csp") 257 "popped_sc"
          , .selectI64 (R "cur_sc_p") (R "do_push") (R "new_sc") (R "cur_sc")
          , .selectI64 (R "cur_sc_next") (R "do_pop") (R "popped_sc") (R "cur_sc_p")
          , .selectI64 (R "next_sc_next") (R "do_push") (R "new_sc") (R "next_sc")
          , .addi64 (R "ncst_p1") (R "nconst") (R "c1")
          , .selectI64 (R "nconst_next") (R "do_cst") (R "ncst_p1") (R "nconst")
          , .addi64 (R "nid_p1") (R "nid") (R "c1")
          , .selectI64 (R "nid_next") (R "do_alloc") (R "nid_p1") (R "nid")
          , .addi64 (R "csp_p1") (R "csp") (R "c1")
          , .selectI64 (R "csp_c1") (R "is_op3") (R "csp_p1") (R "csp")
          , .selectI64 (R "csp_c2") (R "is_op4") (R "csp_m1") (R "csp_c1")
          , .selectI64 (R "csp_next") (R "ok_step") (R "csp_c2") (R "csp")
          ]

/-- Single loop-body step ops for `lowerExprArenaChecker` over stdin `@getchar()` (0 axioms). -/
def lowerExprArenaStepOps : List MLIROp :=
  lowerExprArenaStepOpsWith (fun r => .callExternI32 r "getchar")

/-- Lower `Titanium.Kernel.ExprArena` to `scf.while` + `memref<257xi64>` + `@getchar()`. -/
def lowerExprArenaChecker : MLIRFunc :=
  { name := "tlean_check_expr_arena"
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
          , .constI64 (R "c16") 16
          , .constI64 (R "c64") 64
          , .constI64 (R "c255") 255
          , .constI64 (R "c256") 256
          , .bufAlloca (R "n_tag") 257
          , .bufAlloca (R "n_a") 257
          , .bufAlloca (R "n_b") 257
          , .bufAlloca (R "n_c") 257
          , .bufAlloca (R "n_val") 257
          , .bufAlloca (R "n_sc") 257
          , .bufAlloca (R "t_tag") 257
          , .bufAlloca (R "t_a") 257
          , .bufAlloca (R "t_b") 257
          , .bufAlloca (R "t_c") 257
          , .bufAlloca (R "w_tag") 257
          , .bufAlloca (R "w_a") 257
          , .bufAlloca (R "ctx") 257
          , .bufAlloca (R "ctx_sc") 257
          , .bufAlloca (R "sc_par") 257
          , .bufAlloca (R "sc_dom") 257
          , .bufAlloca (R "const_ty") 257
          , .bufStore (R "c0") (R "n_tag") (R "c256") 257 "is_nt"
          , .bufStore (R "c0") (R "n_a") (R "c256") 257 "is_na"
          , .bufStore (R "c0") (R "n_b") (R "c256") 257 "is_nb"
          , .bufStore (R "c0") (R "n_c") (R "c256") 257 "is_nc"
          , .bufStore (R "c0") (R "n_val") (R "c256") 257 "is_nv"
          , .bufStore (R "c0") (R "n_sc") (R "c256") 257 "is_nsc"
          , .bufStore (R "c0") (R "t_tag") (R "c256") 257 "is_tt"
          , .bufStore (R "c0") (R "t_a") (R "c256") 257 "is_ta"
          , .bufStore (R "c0") (R "t_b") (R "c256") 257 "is_tb"
          , .bufStore (R "c0") (R "t_c") (R "c256") 257 "is_tc"
          , .bufStore (R "c0") (R "w_tag") (R "c256") 257 "is_wt"
          , .bufStore (R "c0") (R "w_a") (R "c256") 257 "is_wa"
          , .bufStore (R "c0") (R "ctx") (R "c256") 257 "is_ctx"
          , .bufStore (R "c0") (R "ctx_sc") (R "c256") 257 "is_ctx_sc"
          , .bufStore (R "c0") (R "sc_par") (R "c0") 257 "is_scp0"
          , .bufStore (R "c0") (R "sc_par") (R "c256") 257 "is_scp"
          , .bufStore (R "c256") (R "sc_dom") (R "c0") 257 "is_scd0"
          , .bufStore (R "c0") (R "sc_dom") (R "c256") 257 "is_scd"
          , .bufStore (R "c0") (R "const_ty") (R "c256") 257 "is_cst"
          ]
      , .whileI64 "avm" [R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0"]
          [R "c_nid", R "c_csp", R "c_cur_sc", R "c_next_sc", R "c_nconst", R "c_err", R "c_done"]
          [ .cmpi64 (R "not_done") .eq (R "c_done") (R "c0")
          , .cmpi64 (R "no_err") .eq (R "c_err") (R "c0")
          , .andi1 (R "keep_going") (R "not_done") (R "no_err")
          ]
          (R "keep_going")
          [R "nid", R "csp", R "cur_sc", R "next_sc", R "nconst", R "err", R "done"]
          lowerExprArenaStepOps
          [R "nid_next", R "csp_next", R "cur_sc_next", R "next_sc_next", R "nconst_next", R "err_next", R "done_next"]
      , .ops
          [ .cmpi64 (R "err_is_zero") .eq (Reg.proj "avm" 5) (R "c0")
          , .selectI64 (R "ret_code") (R "err_is_zero") (R "c0") (R "c1")
          ]
      ]
    retVal := R "ret_code"
  }

/-- Lower `Titanium.Kernel.ExprArena` over a file path (`@fopen`/`@fgetc`/`@fclose`). -/
def lowerExprArenaFileChecker : MLIRFunc :=
  { name := "tlean_check_expr_arena_file"
    params := [(R "path", .ptr)]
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
          , .constI64 (R "c16") 16
          , .constI64 (R "c64") 64
          , .constI64 (R "c255") 255
          , .constI64 (R "c256") 256
          , .addrOf (R "prb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "prb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "nullp")
          , .ptrNe (R "fp_ok") (R "fp") (R "nullp")
          ]
      , .ifI64 (R "file_rc") (R "fp_ok")
          [ .ops
              [ .bufAlloca (R "n_tag") 257
              , .bufAlloca (R "n_a") 257
              , .bufAlloca (R "n_b") 257
              , .bufAlloca (R "n_c") 257
              , .bufAlloca (R "n_val") 257
              , .bufAlloca (R "n_sc") 257
              , .bufAlloca (R "t_tag") 257
              , .bufAlloca (R "t_a") 257
              , .bufAlloca (R "t_b") 257
              , .bufAlloca (R "t_c") 257
              , .bufAlloca (R "w_tag") 257
              , .bufAlloca (R "w_a") 257
              , .bufAlloca (R "ctx") 257
              , .bufAlloca (R "ctx_sc") 257
              , .bufAlloca (R "sc_par") 257
              , .bufAlloca (R "sc_dom") 257
              , .bufAlloca (R "const_ty") 257
              , .bufStore (R "c0") (R "n_tag") (R "c256") 257 "fis_nt"
              , .bufStore (R "c0") (R "n_a") (R "c256") 257 "fis_na"
              , .bufStore (R "c0") (R "n_b") (R "c256") 257 "fis_nb"
              , .bufStore (R "c0") (R "n_c") (R "c256") 257 "fis_nc"
              , .bufStore (R "c0") (R "n_val") (R "c256") 257 "fis_nv"
              , .bufStore (R "c0") (R "n_sc") (R "c256") 257 "fis_nsc"
              , .bufStore (R "c0") (R "t_tag") (R "c256") 257 "fis_tt"
              , .bufStore (R "c0") (R "t_a") (R "c256") 257 "fis_ta"
              , .bufStore (R "c0") (R "t_b") (R "c256") 257 "fis_tb"
              , .bufStore (R "c0") (R "t_c") (R "c256") 257 "fis_tc"
              , .bufStore (R "c0") (R "w_tag") (R "c256") 257 "fis_wt"
              , .bufStore (R "c0") (R "w_a") (R "c256") 257 "fis_wa"
              , .bufStore (R "c0") (R "ctx") (R "c256") 257 "fis_ctx"
              , .bufStore (R "c0") (R "ctx_sc") (R "c256") 257 "fis_ctx_sc"
              , .bufStore (R "c0") (R "sc_par") (R "c0") 257 "fis_scp0"
              , .bufStore (R "c0") (R "sc_par") (R "c256") 257 "fis_scp"
              , .bufStore (R "c256") (R "sc_dom") (R "c0") 257 "fis_scd0"
              , .bufStore (R "c0") (R "sc_dom") (R "c256") 257 "fis_scd"
              , .bufStore (R "c0") (R "const_ty") (R "c256") 257 "fis_cst"
              ]
          , .whileI64 "favm" [R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0"]
              [R "c_nid", R "c_csp", R "c_cur_sc", R "c_next_sc", R "c_nconst", R "c_err", R "c_done"]
              [ .cmpi64 (R "not_done") .eq (R "c_done") (R "c0")
              , .cmpi64 (R "no_err") .eq (R "c_err") (R "c0")
              , .andi1 (R "keep_going") (R "not_done") (R "no_err")
              ]
              (R "keep_going")
              [R "nid", R "csp", R "cur_sc", R "next_sc", R "nconst", R "err", R "done"]
              (lowerExprArenaStepOpsWith (fun r => .callExtern r "fgetc" [R "fp"] [.ptr] .i32))
              [R "nid_next", R "csp_next", R "cur_sc_next", R "next_sc_next", R "nconst_next", R "err_next", R "done_next"]
          , .ops
              [ .callExtern (R "fcl") "fclose" [R "fp"] [.ptr] .i32
              , .cmpi64 (R "err_is_zero") .eq (Reg.proj "favm" 5) (R "c0")
              , .selectI64 (R "then_rc") (R "err_is_zero") (R "c0") (R "c1")
              ]
          ]
          (R "then_rc")
          []
          (R "c2")
      ]
    retVal := R "file_rc"
  }

/-- Single character step ops for `lowerExportFileChecker` (`lean4export` ASCII subset, 0 axioms). -/
def lowerExportStepOpsWith (readByteOp : Reg → MLIROp) : List MLIROp :=
  [ readByteOp (R "ch32")
  , .extsi32to64 (R "ch") (R "ch32")
  , .cmpi64 (R "is_eof") .slt (R "ch") (R "c0")
  , .cmpi64 (R "is_nl") .eq (R "ch") (R "c10")
  , .cmpi64 (R "is_cr") .eq (R "ch") (R "c13")
  , .cmpi64 (R "is_sp") .eq (R "ch") (R "c32")
  , .cmpi64 (R "is_tab") .eq (R "ch") (R "c9")
  , .ori1 (R "is_ws1") (R "is_sp") (R "is_tab")
  , .ori1 (R "is_ws") (R "is_ws1") (R "is_cr")
  , .ori1 (R "is_eol") (R "is_nl") (R "is_eof")
  , .ori1 (R "is_sep") (R "is_ws") (R "is_eol")
  , .cmpi64 (R "is_dot") .eq (R "ch") (R "c46")
  , .cmpi64 (R "is_hash") .eq (R "ch") (R "c35")
  , .cmpi64 (R "lt_48") .ult (R "ch") (R "c48")
  , .selectI64 (R "ge48_64") (R "lt_48") (R "c0") (R "c1")
  , .cmpi64 (R "ge_48") .eq (R "ge48_64") (R "c1")
  , .cmpi64 (R "lt_58") .ult (R "ch") (R "c58")
  , .andi1 (R "is_dig") (R "ge_48") (R "lt_58")
  , .cmpi64 (R "lt_65") .ult (R "ch") (R "c65")
  , .selectI64 (R "ge65_64") (R "lt_65") (R "c0") (R "c1")
  , .cmpi64 (R "ge_65") .eq (R "ge65_64") (R "c1")
  , .cmpi64 (R "lt_91") .ult (R "ch") (R "c91")
  , .andi1 (R "is_up") (R "ge_65") (R "lt_91")
  , .cmpi64 (R "in_tag_b") .eq (R "in_tag") (R "c1")
  , .cmpi64 (R "not_in_tag") .eq (R "in_tag") (R "c0")
  , .cmpi64 (R "has_num_b") .eq (R "has_num") (R "c1")
  , .cmpi64 (R "not_has_num") .eq (R "has_num") (R "c0")
  , .cmpi64 (R "is_l0") .eq (R "past_l0") (R "c0")
  , .cmpi64 (R "lt_is0") .eq (R "line_tag") (R "c0")
  , .cmpi64 (R "sd_is0") .eq (R "seen_dot") (R "c0")
  , .cmpi64 (R "in_ns_line") .eq (R "line_tag") (R "c467")
  , .cmpi64 (R "is_el_lt") .eq (R "line_tag") (R "c172")
  , .cmpi64 (R "is_ep_lt") .eq (R "line_tag") (R "c176")
  , .ori1 (R "in_binder_lt") (R "is_el_lt") (R "is_ep_lt")
  , .cmpi64 (R "ntok_is1") .eq (R "ntok") (R "c1")
  , .cmpi64 (R "ntok_is2") .eq (R "ntok") (R "c2")
  , .andi1 (R "add_dig") (R "is_dig") (R "not_in_tag")
  , .andi1 (R "add_up") (R "is_up") (R "in_tag_b")
  , .andi1 (R "ah1") (R "is_hash") (R "not_in_tag")
  , .andi1 (R "ah2") (R "not_has_num") (R "lt_is0")
  , .andi1 (R "ah12") (R "ah1") (R "ah2")
  , .andi1 (R "allow_hash") (R "ah12") (R "sd_is0")
  , .andi1 (R "ab1") (R "is_hash") (R "not_in_tag")
  , .andi1 (R "ab2") (R "not_has_num") (R "in_binder_lt")
  , .andi1 (R "ab12") (R "ab1") (R "ab2")
  , .andi1 (R "allow_bi_hash") (R "ab12") (R "ntok_is1")
  , .ori1 (R "any_allow_hash") (R "allow_hash") (R "allow_bi_hash")
  , .andi1 (R "ad1") (R "is_dot") (R "is_l0")
  , .andi1 (R "ad2") (R "not_in_tag") (R "lt_is0")
  , .andi1 (R "allow_dot") (R "ad1") (R "ad2")
  , .ori1 (R "c_ok1") (R "is_sep") (R "in_ns_line")
  , .ori1 (R "c_ok2") (R "any_allow_hash") (R "add_up")
  , .ori1 (R "c_ok3") (R "add_dig") (R "allow_dot")
  , .ori1 (R "c_ok12") (R "c_ok1") (R "c_ok2")
  , .ori1 (R "ch_ok") (R "c_ok12") (R "c_ok3")
  , .selectI64 (R "bad_ch_mid") (R "ch_ok") (R "bad_ch") (R "c1")
  , .selectI64 (R "seen_dot_mid") (R "allow_dot") (R "c1") (R "seen_dot")
  , .selectI64 (R "tag_pos_mid") (R "allow_hash") (R "ntok") (R "tag_pos")
  -- cur_num * 10 + (ch - 48) saturated at 4096
  , .addi64 (R "cn2") (R "cur_num") (R "cur_num")
  , .addi64 (R "cn4") (R "cn2") (R "cn2")
  , .addi64 (R "cn8") (R "cn4") (R "cn4")
  , .addi64 (R "cn10") (R "cn8") (R "cn2")
  , .subi64 (R "dval") (R "ch") (R "c48")
  , .addi64 (R "cn_dig") (R "cn10") (R "dval")
  , .cmpi64 (R "cn_lt4096") .ult (R "cn_dig") (R "c4096")
  , .selectI64 (R "cn_sat") (R "cn_lt4096") (R "cn_dig") (R "c4096")
  -- tag_code * 32 + (ch - 64)
  , .addi64 (R "tc2") (R "tag_code") (R "tag_code")
  , .addi64 (R "tc4") (R "tc2") (R "tc2")
  , .addi64 (R "tc8") (R "tc4") (R "tc4")
  , .addi64 (R "tc16") (R "tc8") (R "tc8")
  , .addi64 (R "tc32") (R "tc16") (R "tc16")
  , .subi64 (R "uval") (R "ch") (R "c64")
  , .addi64 (R "tc_up") (R "tc32") (R "uval")
  -- Token flush on separator (supports #BD/#BI/#BS/#BC binder info tokens as 0)
  , .andi1 (R "end_tag") (R "is_sep") (R "in_tag_b")
  , .selectI64 (R "lt_not0_64") (R "lt_is0") (R "c0") (R "c1")
  , .cmpi64 (R "lt_not0") .eq (R "lt_not0_64") (R "c1")
  , .andi1 (R "end_bi_tag") (R "end_tag") (R "lt_not0")
  , .cmpi64 (R "is_bi_bc") .eq (R "tag_code") (R "c67")
  , .cmpi64 (R "is_bi_bd") .eq (R "tag_code") (R "c68")
  , .cmpi64 (R "is_bi_bi") .eq (R "tag_code") (R "c73")
  , .cmpi64 (R "is_bi_bs") .eq (R "tag_code") (R "c83")
  , .ori1 (R "is_bi_cd") (R "is_bi_bc") (R "is_bi_bd")
  , .ori1 (R "is_bi_is") (R "is_bi_bi") (R "is_bi_bs")
  , .ori1 (R "is_bi_code") (R "is_bi_cd") (R "is_bi_is")
  , .selectI64 (R "not_bi_64") (R "is_bi_code") (R "c0") (R "c1")
  , .cmpi64 (R "not_bi_code") .eq (R "not_bi_64") (R "c1")
  , .andi1 (R "bad_bi_tag") (R "end_bi_tag") (R "not_bi_code")
  , .selectI64 (R "bad_ch_fin") (R "bad_bi_tag") (R "c1") (R "bad_ch_mid")
  , .andi1 (R "push_bi_zero") (R "end_bi_tag") (R "is_bi_code")
  , .andi1 (R "not_end_tag") (R "is_sep") (R "not_in_tag")
  , .andi1 (R "push_num") (R "not_end_tag") (R "has_num_b")
  , .ori1 (R "push_tok") (R "push_num") (R "push_bi_zero")
  , .cmpi64 (R "ntok_lt10") .ult (R "ntok") (R "c10")
  , .andi1 (R "do_push_tok") (R "push_tok") (R "ntok_lt10")
  , .selectI64 (R "wtok_idx") (R "do_push_tok") (R "ntok") (R "c4096")
  , .selectI64 (R "raw_tok_val") (R "push_num") (R "cur_num") (R "c0")
  , .selectI64 (R "wtok_val") (R "do_push_tok") (R "raw_tok_val") (R "c0")
  , .bufStore (R "wtok_val") (R "tok") (R "wtok_idx") 4097 "ex_st_tok"
  , .addi64 (R "ntok_p1") (R "ntok") (R "c1")
  , .selectI64 (R "ntok_mid") (R "push_tok") (R "ntok_p1") (R "ntok")
  , .andi1 (R "set_lt") (R "end_tag") (R "lt_is0")
  , .selectI64 (R "lt_mid") (R "set_lt") (R "tag_code") (R "line_tag")
  -- Load tok[0..7] for EOL processing
  , .bufLoad (R "t0") (R "tok") (R "c0") 4097 "ex_t0"
  , .bufLoad (R "t1") (R "tok") (R "c1") 4097 "ex_t1"
  , .bufLoad (R "t2") (R "tok") (R "c2") 4097 "ex_t2"
  , .bufLoad (R "t3") (R "tok") (R "c3") 4097 "ex_t3"
  , .bufLoad (R "t4") (R "tok") (R "c4") 4097 "ex_t4"
  , .bufLoad (R "t5") (R "tok") (R "c5") 4097 "ex_t5"
  , .bufLoad (R "t6") (R "tok") (R "c6") 4097 "ex_t6"
  , .bufLoad (R "t7") (R "tok") (R "c7") 4097 "ex_t7"
  , .cmpi64 (R "ntok_pos") .ugt (R "ntok_mid") (R "c0")
  , .cmpi64 (R "lt_pos") .ugt (R "lt_mid") (R "c0")
  , .cmpi64 (R "bad_ch_b") .ugt (R "bad_ch_fin") (R "c0")
  , .cmpi64 (R "no_bad_ch") .eq (R "bad_ch_fin") (R "c0")
  , .cmpi64 (R "seen_dot_b") .ugt (R "seen_dot_mid") (R "c0")
  , .ori1 (R "hl1") (R "ntok_pos") (R "lt_pos")
  , .ori1 (R "hl2") (R "bad_ch_b") (R "seen_dot_b")
  , .ori1 (R "has_line") (R "hl1") (R "hl2")
  , .andi1 (R "do_line") (R "is_eol") (R "has_line")
  -- Tag dispatch on lt_mid + tag_pos checks
  , .cmpi64 (R "lt_mid0") .eq (R "lt_mid") (R "c0")
  , .cmpi64 (R "nt_eq1") .eq (R "ntok_mid") (R "c1")
  , .cmpi64 (R "tp_is0") .eq (R "tag_pos_mid") (R "c0")
  , .cmpi64 (R "tp_is1") .eq (R "tag_pos_mid") (R "c1")
  , .andi1 (R "ver1") (R "is_l0") (R "seen_dot_b")
  , .andi1 (R "ver2") (R "lt_mid0") (R "nt_eq1")
  , .andi1 (R "ver_ok") (R "ver1") (R "ver2")
  , .cmpi64 (R "is_ns") .eq (R "lt_mid") (R "c467")
  , .cmpi64 (R "is_ni") .eq (R "lt_mid") (R "c457")
  , .cmpi64 (R "is_up_tag") .eq (R "lt_mid") (R "c688")
  , .cmpi64 (R "is_us") .eq (R "lt_mid") (R "c691")
  , .cmpi64 (R "is_um") .eq (R "lt_mid") (R "c685")
  , .cmpi64 (R "is_uim") .eq (R "lt_mid") (R "c21805")
  , .cmpi64 (R "is_es") .eq (R "lt_mid") (R "c179")
  , .cmpi64 (R "is_ec") .eq (R "lt_mid") (R "c163")
  , .cmpi64 (R "is_ea") .eq (R "lt_mid") (R "c161")
  , .cmpi64 (R "is_el") .eq (R "lt_mid") (R "c172")
  , .cmpi64 (R "is_ep") .eq (R "lt_mid") (R "c176")
  , .cmpi64 (R "is_ev") .eq (R "lt_mid") (R "c182")
  , .cmpi64 (R "is_ez") .eq (R "lt_mid") (R "c186")
  , .cmpi64 (R "is_ej") .eq (R "lt_mid") (R "c170")
  , .cmpi64 (R "is_en") .eq (R "lt_mid") (R "c174")
  , .cmpi64 (R "is_ax") .eq (R "lt_mid") (R "c56")
  , .cmpi64 (R "is_def") .eq (R "lt_mid") (R "c4262")
  , .cmpi64 (R "is_ind") .eq (R "lt_mid") (R "c9668")
  , .cmpi64 (R "is_quot") .eq (R "lt_mid") (R "c579060")
  , .ori1 (R "is_u_bin") (R "is_um") (R "is_uim")
  , .ori1 (R "is_u_sb") (R "is_us") (R "is_u_bin")
  , .ori1 (R "is_u_any") (R "is_up_tag") (R "is_u_sb")
  -- Bounds checks on t0..t7 (< 4096)
  , .cmpi64 (R "t0_lt") .ult (R "t0") (R "c4096")
  , .cmpi64 (R "t1_lt") .ult (R "t1") (R "c4096")
  , .cmpi64 (R "t2_lt") .ult (R "t2") (R "c4096")
  , .cmpi64 (R "t3_lt") .ult (R "t3") (R "c4096")
  , .cmpi64 (R "t4_lt") .ult (R "t4") (R "c4096")
  , .cmpi64 (R "t5_lt") .ult (R "t5") (R "c4096")
  , .cmpi64 (R "t6_lt") .ult (R "t6") (R "c4096")
  , .cmpi64 (R "t7_lt") .ult (R "t7") (R "c4096")
  , .selectI64 (R "rt0") (R "t0_lt") (R "t0") (R "c4096")
  , .selectI64 (R "rt1") (R "t1_lt") (R "t1") (R "c4096")
  , .selectI64 (R "rt2") (R "t2_lt") (R "t2") (R "c4096")
  , .selectI64 (R "rt3") (R "t3_lt") (R "t3") (R "c4096")
  , .selectI64 (R "rt4") (R "t4_lt") (R "t4") (R "c4096")
  , .selectI64 (R "rt5") (R "t5_lt") (R "t5") (R "c4096")
  , .selectI64 (R "rt6") (R "t6_lt") (R "t6") (R "c4096")
  , .selectI64 (R "rt7") (R "t7_lt") (R "t7") (R "c4096")
  -- Load universe, expr, const, struct slots
  , .bufLoad (R "u0_def") (R "u_def") (R "rt0") 4097 "ex_u0d"
  , .bufLoad (R "u1_def") (R "u_def") (R "rt1") 4097 "ex_u1d"
  , .bufLoad (R "u1_val") (R "u_val") (R "rt1") 4097 "ex_u1v"
  , .bufLoad (R "u1_uip") (R "u_is_param") (R "rt1") 4097 "ex_u1p"
  , .bufLoad (R "u2_def") (R "u_def") (R "rt2") 4097 "ex_u2d"
  , .bufLoad (R "u2_val") (R "u_val") (R "rt2") 4097 "ex_u2v"
  , .bufLoad (R "u2_uip") (R "u_is_param") (R "rt2") 4097 "ex_u2p"
  , .bufLoad (R "e0_def") (R "e_def") (R "rt0") 4097 "ex_e0d"
  , .bufLoad (R "e1_def") (R "e_def") (R "rt1") 4097 "ex_e1d"
  , .bufLoad (R "e1_tag") (R "e_tag") (R "rt1") 4097 "ex_e1tg"
  , .bufLoad (R "e1_a") (R "e_a") (R "rt1") 4097 "ex_e1a"
  , .bufLoad (R "e1_b") (R "e_b") (R "rt1") 4097 "ex_e1b"
  , .bufLoad (R "e1_tt") (R "e_tt") (R "rt1") 4097 "ex_e1tt"
  , .bufLoad (R "e1_tc") (R "e_tc") (R "rt1") 4097 "ex_e1tc"
  , .bufLoad (R "e1_ta") (R "e_ta") (R "rt1") 4097 "ex_e1ta"
  , .bufLoad (R "e2_def") (R "e_def") (R "rt2") 4097 "ex_e2d"
  , .bufLoad (R "e2_tag") (R "e_tag") (R "rt2") 4097 "ex_e2tg"
  , .bufLoad (R "e2_a") (R "e_a") (R "rt2") 4097 "ex_e2a"
  , .bufLoad (R "e2_tt") (R "e_tt") (R "rt2") 4097 "ex_e2tt"
  , .bufLoad (R "e2_tc") (R "e_tc") (R "rt2") 4097 "ex_e2tc"
  , .bufLoad (R "e2_ta") (R "e_ta") (R "rt2") 4097 "ex_e2ta"
  , .bufLoad (R "e3_def") (R "e_def") (R "rt3") 4097 "ex_e3d"
  , .bufLoad (R "e3_tag") (R "e_tag") (R "rt3") 4097 "ex_e3tg"
  , .bufLoad (R "e3_a") (R "e_a") (R "rt3") 4097 "ex_e3a"
  , .bufLoad (R "e3_tt") (R "e_tt") (R "rt3") 4097 "ex_e3tt"
  , .bufLoad (R "e3_ta") (R "e_ta") (R "rt3") 4097 "ex_e3ta"
  , .bufLoad (R "e4_def") (R "e_def") (R "rt4") 4097 "ex_e4d"
  , .bufLoad (R "e4_tag") (R "e_tag") (R "rt4") 4097 "ex_e4tg"
  , .bufLoad (R "e4_a") (R "e_a") (R "rt4") 4097 "ex_e4a"
  , .bufLoad (R "e4_b") (R "e_b") (R "rt4") 4097 "ex_e4b"
  , .bufLoad (R "e4_tt") (R "e_tt") (R "rt4") 4097 "ex_e4tt"
  , .bufLoad (R "e4_tc") (R "e_tc") (R "rt4") 4097 "ex_e4tc"
  , .bufLoad (R "e4_ta") (R "e_ta") (R "rt4") 4097 "ex_e4ta"
  , .bufLoad (R "c0_def") (R "c_def") (R "rt0") 4097 "ex_c0d"
  , .bufLoad (R "c1_def") (R "c_def") (R "rt1") 4097 "ex_c1d"
  , .bufLoad (R "c1_ty") (R "c_ty") (R "rt1") 4097 "ex_c1t"
  , .bufLoad (R "c1_np") (R "c_nparams") (R "rt1") 4097 "ex_c1np"
  , .cmpi64 (R "u0d_0") .eq (R "u0_def") (R "c0")
  , .cmpi64 (R "u1d_ok") .eq (R "u1_def") (R "c1")
  , .cmpi64 (R "u2d_ok") .eq (R "u2_def") (R "c1")
  , .cmpi64 (R "e0d_0") .eq (R "e0_def") (R "c0")
  , .cmpi64 (R "e1d_ok") .eq (R "e1_def") (R "c1")
  , .cmpi64 (R "e2d_ok") .eq (R "e2_def") (R "c1")
  , .cmpi64 (R "e3d_ok") .eq (R "e3_def") (R "c1")
  , .cmpi64 (R "e4d_ok") .eq (R "e4_def") (R "c1")
  , .cmpi64 (R "c0d_0") .eq (R "c0_def") (R "c0")
  , .cmpi64 (R "c1d_ok") .eq (R "c1_def") (R "c1")
  , .cmpi64 (R "nt_eq2") .eq (R "ntok_mid") (R "c2")
  , .cmpi64 (R "nt_eq3") .eq (R "ntok_mid") (R "c3")
  , .cmpi64 (R "nt_eq4") .eq (R "ntok_mid") (R "c4")
  , .cmpi64 (R "nt_eq5") .eq (R "ntok_mid") (R "c5")
  , .cmpi64 (R "nt_eq6") .eq (R "ntok_mid") (R "c6")
  , .cmpi64 (R "nt_eq8") .eq (R "ntok_mid") (R "c8")
  , .cmpi64 (R "nt_ge2") .ugt (R "ntok_mid") (R "c1")
  -- Level ops (#UP, #US, #UM, #UIM) with write-once protection & u_is_param propagation
  , .cmpi64 (R "t0_pos") .ugt (R "t0") (R "c0")
  , .andi1 (R "up_ok1") (R "nt_eq2") (R "t0_lt")
  , .andi1 (R "up_ok2") (R "t1_lt") (R "t0_pos")
  , .andi1 (R "up_ok3") (R "u0d_0") (R "tp_is1")
  , .andi1 (R "up_ok12") (R "up_ok1") (R "up_ok2")
  , .andi1 (R "up_ok") (R "up_ok12") (R "up_ok3")
  , .callI64 (R "ex_us") "tlean_tc_sort_type" [R "u1_val"]
  , .callI64 (R "ex_um") "tlean_level_max" [R "u1_val", R "u2_val"]
  , .callI64 (R "ex_uim") "tlean_level_imax" [R "u1_val", R "u2_val"]
  , .selectI64 (R "ex_u_bin") (R "is_um") (R "ex_um") (R "ex_uim")
  , .selectI64 (R "ex_u_sb") (R "is_us") (R "ex_us") (R "ex_u_bin")
  , .selectI64 (R "ex_u_res") (R "is_up_tag") (R "c0") (R "ex_u_sb")
  , .cmpi64 (R "u1_p_b") .eq (R "u1_uip") (R "c1")
  , .cmpi64 (R "u2_p_b") .eq (R "u2_uip") (R "c1")
  , .ori1 (R "u12_p_b") (R "u1_p_b") (R "u2_p_b")
  , .selectI64 (R "ex_uip_bin") (R "u12_p_b") (R "c1") (R "c0")
  , .selectI64 (R "ex_uip_sb") (R "is_us") (R "u1_uip") (R "ex_uip_bin")
  , .selectI64 (R "ex_uip_res") (R "is_up_tag") (R "c1") (R "ex_uip_sb")
  , .andi1 (R "us_ok1") (R "nt_eq2") (R "t0_lt")
  , .andi1 (R "us_ok2") (R "t1_lt") (R "u1d_ok")
  , .andi1 (R "u_arg1_ok") (R "us_ok1") (R "us_ok2")
  , .andi1 (R "u_arg_tp") (R "u_arg1_ok") (R "tp_is1")
  , .andi1 (R "us_ok") (R "u_arg_tp") (R "u0d_0")
  , .andi1 (R "ub_ok1") (R "nt_eq3") (R "t0_lt")
  , .andi1 (R "ub_ok2") (R "t1_lt") (R "t2_lt")
  , .andi1 (R "ub_ok3") (R "u1d_ok") (R "u2d_ok")
  , .andi1 (R "ub_ok12") (R "ub_ok1") (R "ub_ok2")
  , .andi1 (R "ub_ok123") (R "ub_ok12") (R "ub_ok3")
  , .andi1 (R "ub_ok4") (R "ub_ok123") (R "u0d_0")
  , .andi1 (R "ub_ok") (R "ub_ok4") (R "tp_is1")
  -- #ES
  , .andi1 (R "es_ok") (R "u_arg_tp") (R "e0d_0")
  , .addi64 (R "u1_p1") (R "u1_val") (R "c1")
  -- #EV (bvar 0 or bvar 1)
  , .cmpi64 (R "t1_lt2") .ult (R "t1") (R "c2")
  , .andi1 (R "ev_ok1") (R "nt_eq2") (R "t0_lt")
  , .andi1 (R "ev_ok2") (R "t1_lt2") (R "e0d_0")
  , .andi1 (R "ev_ok12") (R "ev_ok1") (R "ev_ok2")
  , .andi1 (R "ev_ok") (R "ev_ok12") (R "tp_is1")
  -- #EC (monomorphic ntok=2 or 1-univ-param ntok=3, with delta-alias type resolution)
  , .cmpi64 (R "cty_lt") .ult (R "c1_ty") (R "c4096")
  , .selectI64 (R "rcty") (R "cty_lt") (R "c1_ty") (R "c4096")
  , .bufLoad (R "cty_def") (R "e_def") (R "rcty") 4097 "ex_ctyd"
  , .bufLoad (R "cty_tag") (R "e_tag") (R "rcty") 4097 "ex_ctytg"
  , .bufLoad (R "cty_a") (R "e_a") (R "rcty") 4097 "ex_ctya"
  , .bufLoad (R "cty_tc") (R "e_tc") (R "rcty") 4097 "ex_ctytc"
  , .cmpi64 (R "ctya_lt") .ult (R "cty_a") (R "c4096")
  , .selectI64 (R "rctya") (R "ctya_lt") (R "cty_a") (R "c4096")
  , .bufLoad (R "ctya_hv") (R "c_hasval") (R "rctya") 4097 "ex_ctyahv"
  , .bufLoad (R "ctya_val") (R "c_val") (R "rctya") 4097 "ex_ctyav"
  , .cmpi64 (R "cty_is2") .eq (R "cty_tag") (R "c2")
  , .cmpi64 (R "ctya_hv1") .eq (R "ctya_hv") (R "c1")
  , .andi1 (R "cty_unfold") (R "cty_is2") (R "ctya_hv1")
  , .selectI64 (R "eff_cty_id") (R "cty_unfold") (R "ctya_val") (R "c1_ty")
  , .cmpi64 (R "ecty_lt") .ult (R "eff_cty_id") (R "c4096")
  , .selectI64 (R "recty") (R "ecty_lt") (R "eff_cty_id") (R "c4096")
  , .bufLoad (R "ecty_tag") (R "e_tag") (R "recty") 4097 "ex_ectytg"
  , .bufLoad (R "ecty_a") (R "e_a") (R "recty") 4097 "ex_ectya"
  , .bufLoad (R "ecty_tc") (R "e_tc") (R "recty") 4097 "ex_ectytc"
  , .cmpi64 (R "ctyd_ok") .eq (R "cty_def") (R "c1")
  , .cmpi64 (R "cty_is0") .eq (R "ecty_tag") (R "c0")
  , .cmpi64 (R "ecty_uip") .eq (R "ecty_tc") (R "c1")
  , .andi1 (R "ec_inst_p") (R "nt_eq3") (R "ecty_uip")
  , .addi64 (R "ec_inst_lvl") (R "u2_val") (R "ecty_a")
  , .selectI64 (R "ec_sort_lvl") (R "ec_inst_p") (R "ec_inst_lvl") (R "ecty_a")
  , .selectI64 (R "ec_tt") (R "cty_is0") (R "c0") (R "c1")
  , .selectI64 (R "ec_ta") (R "cty_is0") (R "ec_sort_lvl") (R "eff_cty_id")
  , .selectI64 (R "ec_nargs") (R "nt_eq3") (R "c1") (R "c0")
  , .cmpi64 (R "ec_arity_ok") .eq (R "ec_nargs") (R "c1_np")
  , .ori1 (R "ec_nt_ok") (R "nt_eq2") (R "nt_eq3")
  , .andi1 (R "ec_u2_need") (R "t2_lt") (R "u2d_ok")
  , .selectI64 (R "ec_u2_ok64") (R "nt_eq3") (R "c1") (R "c0")
  , .cmpi64 (R "ec_u2_need_b") .eq (R "ec_u2_ok64") (R "c1")
  , .andi1 (R "ec_u2_chk") (R "ec_u2_need_b") (R "ec_u2_need")
  , .ori1 (R "ec_u_ok") (R "nt_eq2") (R "ec_u2_chk")
  , .cmpi64 (R "ec_c1d_0") .eq (R "c1_def") (R "c0")
  , .andi1 (R "ec_fwd1") (R "nt_eq2") (R "t0_lt")
  , .andi1 (R "ec_fwd2") (R "t1_lt") (R "e0d_0")
  , .andi1 (R "ec_fwd3") (R "ec_c1d_0") (R "tp_is1")
  , .andi1 (R "ec_fwd12") (R "ec_fwd1") (R "ec_fwd2")
  , .andi1 (R "ec_fwd") (R "ec_fwd12") (R "ec_fwd3")
  , .selectI64 (R "ec_tt_w") (R "ec_fwd") (R "c10") (R "ec_tt")
  , .selectI64 (R "ec_ta_w") (R "ec_fwd") (R "t1") (R "ec_ta")
  , .andi1 (R "ec_ok1") (R "ec_nt_ok") (R "t0_lt")
  , .andi1 (R "ec_ok2") (R "t1_lt") (R "c1d_ok")
  , .andi1 (R "ec_ok3") (R "cty_lt") (R "ctyd_ok")
  , .andi1 (R "ec_ok4") (R "ec_ok3") (R "e0d_0")
  , .andi1 (R "ec_ok12") (R "ec_ok1") (R "ec_ok2")
  , .andi1 (R "ec_ok14") (R "ec_ok12") (R "ec_ok4")
  , .andi1 (R "ec_ok5") (R "ec_arity_ok") (R "ec_u_ok")
  , .andi1 (R "ec_ok6") (R "ec_ok14") (R "ec_ok5")
  , .andi1 (R "ec_ok_reg") (R "ec_ok6") (R "tp_is1")
  , .ori1 (R "ec_ok") (R "ec_ok_reg") (R "ec_fwd")
  -- Shared Sort/NodeRef/bvar0/bvar1/lam/odep helpers for e3 and e4
  , .cmpi64 (R "e3_s") .eq (R "e3_tt") (R "c0")
  , .cmpi64 (R "e3_tg0") .eq (R "e3_tag") (R "c0")
  , .cmpi64 (R "e3_tg1") .eq (R "e3_tag") (R "c1")
  , .cmpi64 (R "e3_a0") .eq (R "e3_a") (R "c0")
  , .andi1 (R "e3_is_bv0") (R "e3_tg1") (R "e3_a0")
  , .cmpi64 (R "e4_s") .eq (R "e4_tt") (R "c0")
  , .cmpi64 (R "e4_nr") .eq (R "e4_tt") (R "c1")
  , .ori1 (R "e4_closed") (R "e4_s") (R "e4_nr")
  , .cmpi64 (R "e4_tg1") .eq (R "e4_tag") (R "c1")
  , .cmpi64 (R "e4_a0") .eq (R "e4_a") (R "c0")
  , .cmpi64 (R "e4_a1") .eq (R "e4_a") (R "c1")
  , .andi1 (R "e4_is_bv0") (R "e4_tg1") (R "e4_a0")
  , .andi1 (R "e4_is_bv1") (R "e4_tg1") (R "e4_a1")
  , .ori1 (R "e4_body_ok") (R "e4_closed") (R "e4_is_bv0")
  , .cmpi64 (R "e4_is_odep_pi") .eq (R "e4_tt") (R "c6")
  , .cmpi64 (R "e4_is_lam1") .eq (R "e4_tt") (R "c2")
  , .cmpi64 (R "e4_is_olam1") .eq (R "e4_tt") (R "c4")
  , .cmpi64 (R "e4_is_odep_id") .eq (R "e4_tt") (R "c7")
  , .ori1 (R "e4_is_any_lam1") (R "e4_is_lam1") (R "e4_is_olam1")
  -- #EP (Sort-typed, dependent bvar 0, OpenDepArrow, closed outer forall, or forward #IND const)
  , .cmpi64 (R "e3_is_fwd") .eq (R "e3_tt") (R "c10")
  , .cmpi64 (R "e4_is_fwd") .eq (R "e4_tt") (R "c10")
  , .cmpi64 (R "e3f_lt") .ult (R "e3_ta") (R "c4096")
  , .selectI64 (R "re3f") (R "e3f_lt") (R "e3_ta") (R "c4096")
  , .bufLoad (R "e3_fdef") (R "c_def") (R "re3f") 4097 "ex_e3fd"
  , .bufLoad (R "e3_fty") (R "c_ty") (R "re3f") 4097 "ex_e3fty"
  , .cmpi64 (R "e3_fty_lt") .ult (R "e3_fty") (R "c4096")
  , .selectI64 (R "re3fty") (R "e3_fty_lt") (R "e3_fty") (R "c4096")
  , .bufLoad (R "e3_flvl") (R "e_a") (R "re3fty") 4097 "ex_e3flvl"
  , .cmpi64 (R "e3_fd1") .eq (R "e3_fdef") (R "c1")
  , .cmpi64 (R "e3_fd0") .eq (R "e3_fdef") (R "c0")
  , .andi1 (R "e3_fwd_res") (R "e3_is_fwd") (R "e3_fd1")
  , .andi1 (R "e3_fwd_pend") (R "e3_is_fwd") (R "e3_fd0")
  , .ori1 (R "e3_s_eff") (R "e3_s") (R "e3_fwd_res")
  , .selectI64 (R "e3_ta_eff") (R "e3_fwd_res") (R "e3_flvl") (R "e3_ta")
  , .cmpi64 (R "e4f_lt") .ult (R "e4_ta") (R "c4096")
  , .selectI64 (R "re4f") (R "e4f_lt") (R "e4_ta") (R "c4096")
  , .bufLoad (R "e4_fdef") (R "c_def") (R "re4f") 4097 "ex_e4fd"
  , .bufLoad (R "e4_fty") (R "c_ty") (R "re4f") 4097 "ex_e4fty"
  , .cmpi64 (R "e4_fty_lt") .ult (R "e4_fty") (R "c4096")
  , .selectI64 (R "re4fty") (R "e4_fty_lt") (R "e4_fty") (R "c4096")
  , .bufLoad (R "e4_flvl") (R "e_a") (R "re4fty") 4097 "ex_e4flvl"
  , .cmpi64 (R "e4_fd1") .eq (R "e4_fdef") (R "c1")
  , .cmpi64 (R "e4_fd0") .eq (R "e4_fdef") (R "c0")
  , .andi1 (R "e4_fwd_res") (R "e4_is_fwd") (R "e4_fd1")
  , .andi1 (R "e4_fwd_pend") (R "e4_is_fwd") (R "e4_fd0")
  , .ori1 (R "e4_s_eff") (R "e4_s") (R "e4_fwd_res")
  , .selectI64 (R "e4_ta_eff") (R "e4_fwd_res") (R "e4_flvl") (R "e4_ta")
  , .andi1 (R "ep_dep_ok") (R "e4_is_bv0") (R "e3_tg0")
  , .ori1 (R "ep_b_ok") (R "e4_s_eff") (R "ep_dep_ok")
  , .andi1 (R "ep_closed_case") (R "e3_s_eff") (R "ep_b_ok")
  , .andi1 (R "ep_is_odep") (R "e3_is_bv0") (R "e4_is_bv1")
  , .andi1 (R "ep_close_odep") (R "e3_tg0") (R "e4_is_odep_pi")
  , .andi1 (R "ep_fwd_l") (R "e3_s_eff") (R "e4_fwd_pend")
  , .andi1 (R "ep_fwd_r") (R "e3_fwd_pend") (R "e4_s_eff")
  , .cmpi64 (R "e34_fwd_eq") .eq (R "e3_ta") (R "e4_ta")
  , .andi1 (R "ep_fwd_b1") (R "e3_fwd_pend") (R "e4_fwd_pend")
  , .andi1 (R "ep_fwd_b") (R "ep_fwd_b1") (R "e34_fwd_eq")
  , .ori1 (R "ep_fwd_lr") (R "ep_fwd_l") (R "ep_fwd_r")
  , .ori1 (R "ep_fwd_case") (R "ep_fwd_lr") (R "ep_fwd_b")
  , .selectI64 (R "ep_fwd_nid") (R "e4_fwd_pend") (R "e4_ta") (R "e3_ta")
  , .ori1 (R "ep_use_e3a") (R "e4_is_bv0") (R "e4_is_odep_pi")
  , .selectI64 (R "ep_cod_lvl") (R "ep_use_e3a") (R "e3_a") (R "e4_ta_eff")
  , .callI64 (R "ep_imax") "tlean_level_imax" [R "e3_ta_eff", R "ep_cod_lvl"]
  , .selectI64 (R "ep_tt_nonodep") (R "ep_fwd_case") (R "c10") (R "c0")
  , .selectI64 (R "ep_tt") (R "ep_is_odep") (R "c6") (R "ep_tt_nonodep")
  , .selectI64 (R "ep_ta") (R "ep_fwd_case") (R "ep_fwd_nid") (R "ep_imax")
  , .andi1 (R "ep_ok1") (R "nt_eq5") (R "t0_lt")
  , .andi1 (R "ep_ok2") (R "t3_lt") (R "t4_lt")
  , .andi1 (R "ep_ok3") (R "e3d_ok") (R "e4d_ok")
  , .ori1 (R "ep_ok4a") (R "ep_closed_case") (R "ep_close_odep")
  , .ori1 (R "ep_ok4b") (R "ep_ok4a") (R "ep_is_odep")
  , .ori1 (R "ep_ok4") (R "ep_ok4b") (R "ep_fwd_case")
  , .andi1 (R "ep_ok12") (R "ep_ok1") (R "ep_ok2")
  , .andi1 (R "ep_ok34") (R "ep_ok3") (R "ep_ok4")
  , .andi1 (R "ep_ok14") (R "ep_ok12") (R "ep_ok34")
  , .andi1 (R "ep_ok15") (R "ep_ok14") (R "e0d_0")
  , .andi1 (R "ep_ok") (R "ep_ok15") (R "tp_is1")
  -- #EL (t0 #EL bi nid dom body): LamPi (2), OpenLamBv1 (4), LamPi2 (5), OpenDepIdLam (7), DepIdLam (8)
  , .selectI64 (R "el_bv_tc") (R "e3_tg0") (R "c0") (R "c1")
  , .selectI64 (R "el_bv_ta") (R "e3_tg0") (R "e3_a") (R "t3")
  , .selectI64 (R "el_tc") (R "e4_is_bv0") (R "el_bv_tc") (R "e4_tt")
  , .selectI64 (R "el_ta") (R "e4_is_bv0") (R "el_bv_ta") (R "e4_ta")
  , .andi1 (R "el_case1") (R "e3_s") (R "e4_body_ok")
  , .andi1 (R "el_is_olam1") (R "e3_s") (R "e4_is_bv1")
  , .andi1 (R "el_is_odep_id") (R "e3_is_bv0") (R "e4_is_bv0")
  , .andi1 (R "el_is_lam2") (R "e3_s") (R "e4_is_any_lam1")
  , .andi1 (R "el_is_dep_id") (R "e3_tg0") (R "e4_is_odep_id")
  , .selectI64 (R "el_tt_1") (R "el_is_olam1") (R "c4") (R "c2")
  , .selectI64 (R "el_tt_2") (R "el_is_odep_id") (R "c7") (R "el_tt_1")
  , .selectI64 (R "el_tt_3") (R "el_is_lam2") (R "c5") (R "el_tt_2")
  , .selectI64 (R "el_tt_out") (R "el_is_dep_id") (R "c8") (R "el_tt_3")
  , .selectI64 (R "el_l2_tc") (R "e4_is_olam1") (R "c1") (R "c0")
  , .ori1 (R "el_zero_tc1") (R "el_is_olam1") (R "el_is_odep_id")
  , .ori1 (R "el_zero_tc") (R "el_zero_tc1") (R "el_is_dep_id")
  , .selectI64 (R "el_tc_1") (R "el_is_lam2") (R "el_l2_tc") (R "el_tc")
  , .selectI64 (R "el_tc_out") (R "el_zero_tc") (R "c0") (R "el_tc_1")
  , .selectI64 (R "el_ta_1") (R "el_is_lam2") (R "t4") (R "el_ta")
  , .selectI64 (R "el_ta_2") (R "el_is_dep_id") (R "e3_a") (R "el_ta_1")
  , .selectI64 (R "el_ta_out") (R "el_zero_tc1") (R "c0") (R "el_ta_2")
  , .ori1 (R "el_ok4a") (R "el_case1") (R "el_is_olam1")
  , .ori1 (R "el_ok4b") (R "el_is_odep_id") (R "el_is_lam2")
  , .ori1 (R "el_ok4c") (R "el_ok4a") (R "el_ok4b")
  , .ori1 (R "el_ok4") (R "el_ok4c") (R "el_is_dep_id")
  , .andi1 (R "el_ok34") (R "ep_ok3") (R "el_ok4")
  , .andi1 (R "el_ok14") (R "ep_ok12") (R "el_ok34")
  , .andi1 (R "el_ok15") (R "el_ok14") (R "e0d_0")
  , .andi1 (R "el_ok") (R "el_ok15") (R "tp_is1")
  -- #EZ (t0 #EZ nid ty val body)
  , .cmpi64 (R "e2_s") .eq (R "e2_tt") (R "c0")
  , .cmpi64 (R "e2_tg0") .eq (R "e2_tag") (R "c0")
  , .cmpi64 (R "e3_nr") .eq (R "e3_tt") (R "c1")
  , .cmpi64 (R "ez_s_eq") .eq (R "e2_a") (R "e3_ta")
  , .andi1 (R "ez_m0a") (R "e2_tg0") (R "e3_s")
  , .andi1 (R "ez_m0") (R "ez_m0a") (R "ez_s_eq")
  , .cmpi64 (R "ez_r_eq") .eq (R "e3_ta") (R "t2")
  , .andi1 (R "ez_m1") (R "e3_nr") (R "ez_r_eq")
  , .ori1 (R "ez_m") (R "ez_m0") (R "ez_m1")
  , .selectI64 (R "ez_bv_tt") (R "e2_tg0") (R "c0") (R "c1")
  , .selectI64 (R "ez_bv_ta") (R "e2_tg0") (R "e2_a") (R "t2")
  , .selectI64 (R "ez_tt") (R "e4_is_bv0") (R "ez_bv_tt") (R "e4_tt")
  , .selectI64 (R "ez_ta") (R "e4_is_bv0") (R "ez_bv_ta") (R "e4_ta")
  , .andi1 (R "ez_ok1") (R "nt_eq5") (R "t0_lt")
  , .andi1 (R "ez_ok2a") (R "t2_lt") (R "t3_lt")
  , .andi1 (R "ez_ok2") (R "ez_ok2a") (R "t4_lt")
  , .andi1 (R "ez_ok3a") (R "e2d_ok") (R "e3d_ok")
  , .andi1 (R "ez_ok3") (R "ez_ok3a") (R "e4d_ok")
  , .andi1 (R "ez_ok4a") (R "e2_s") (R "ez_m")
  , .andi1 (R "ez_ok4") (R "ez_ok4a") (R "e4_body_ok")
  , .andi1 (R "ez_ok12") (R "ez_ok1") (R "ez_ok2")
  , .andi1 (R "ez_ok34") (R "ez_ok3") (R "ez_ok4")
  , .andi1 (R "ez_ok14") (R "ez_ok12") (R "ez_ok34")
  , .andi1 (R "ez_ok15") (R "ez_ok14") (R "e0d_0")
  , .andi1 (R "ez_ok") (R "ez_ok15") (R "tp_is1")
  -- #EA (supports ForallE node e1_tt==1 and LamPi e1_tt==2)
  , .cmpi64 (R "e1_tt1") .eq (R "e1_tt") (R "c1")
  , .cmpi64 (R "e1_tt2") .eq (R "e1_tt") (R "c2")
  , .cmpi64 (R "pi_lt") .ult (R "e1_ta") (R "c4096")
  , .selectI64 (R "rpi") (R "pi_lt") (R "e1_ta") (R "c4096")
  , .bufLoad (R "pi_tag") (R "e_tag") (R "rpi") 4097 "ex_pitg"
  , .bufLoad (R "pi_dom") (R "e_a") (R "rpi") 4097 "ex_pidom"
  , .bufLoad (R "pi_cod") (R "e_b") (R "rpi") 4097 "ex_picod"
  , .cmpi64 (R "pi_is5") .eq (R "pi_tag") (R "c5")
  , .selectI64 (R "ea_dom_id") (R "e1_tt1") (R "pi_dom") (R "e1_a")
  , .cmpi64 (R "dom_lt") .ult (R "ea_dom_id") (R "c4096")
  , .selectI64 (R "rdom") (R "dom_lt") (R "ea_dom_id") (R "c4096")
  , .bufLoad (R "dom_tag") (R "e_tag") (R "rdom") 4097 "ex_domtg"
  , .bufLoad (R "dom_a") (R "e_a") (R "rdom") 4097 "ex_doma"
  , .cmpi64 (R "dom_is0") .eq (R "dom_tag") (R "c0")
  , .cmpi64 (R "e2_tt0") .eq (R "e2_tt") (R "c0")
  , .cmpi64 (R "ea_s_eq") .eq (R "e2_ta") (R "dom_a")
  , .andi1 (R "ea_dm0a") (R "dom_is0") (R "e2_tt0")
  , .andi1 (R "ea_dm0") (R "ea_dm0a") (R "ea_s_eq")
  , .cmpi64 (R "e2_tt1") .eq (R "e2_tt") (R "c1")
  , .cmpi64 (R "ea_r_eq") .eq (R "e2_ta") (R "ea_dom_id")
  , .andi1 (R "ea_dm1") (R "e2_tt1") (R "ea_r_eq")
  , .cmpi64 (R "dom_is2") .eq (R "dom_tag") (R "c2")
  , .cmpi64 (R "dom_is_nat") .eq (R "dom_a") (R "nat_nid")
  , .cmpi64 (R "e2_tt9") .eq (R "e2_tt") (R "c9")
  , .andi1 (R "ea_dm2a") (R "dom_is2") (R "dom_is_nat")
  , .andi1 (R "ea_dm2") (R "ea_dm2a") (R "e2_tt9")
  , .ori1 (R "ea_dm01") (R "ea_dm0") (R "ea_dm1")
  , .ori1 (R "ea_dm") (R "ea_dm01") (R "ea_dm2")
  , .cmpi64 (R "cod_lt") .ult (R "pi_cod") (R "c4096")
  , .selectI64 (R "rcod") (R "cod_lt") (R "pi_cod") (R "c4096")
  , .bufLoad (R "cod_tag") (R "e_tag") (R "rcod") 4097 "ex_codtg"
  , .bufLoad (R "cod_a") (R "e_a") (R "rcod") 4097 "ex_coda"
  , .bufLoad (R "cod_tt") (R "e_tt") (R "rcod") 4097 "ex_codtt"
  , .cmpi64 (R "cod_is_bv0a") .eq (R "cod_tag") (R "c1")
  , .cmpi64 (R "cod_is_bv0b") .eq (R "cod_a") (R "c0")
  , .andi1 (R "cod_is_bv0") (R "cod_is_bv0a") (R "cod_is_bv0b")
  , .andi1 (R "cod_bv0_ok") (R "cod_is_bv0") (R "e2_tt0")
  , .cmpi64 (R "cod_is0") .eq (R "cod_tag") (R "c0")
  , .cmpi64 (R "cod_closed") .ult (R "cod_tt") (R "c2")
  , .ori1 (R "cod_ok") (R "cod_bv0_ok") (R "cod_closed")
  , .selectI64 (R "sub_ea_tt") (R "e2_tg0") (R "c0") (R "c1")
  , .selectI64 (R "sub_ea_ta") (R "e2_tg0") (R "e2_a") (R "t2")
  , .selectI64 (R "ea_n_tt") (R "cod_is0") (R "c0") (R "c1")
  , .selectI64 (R "ea_n_ta") (R "cod_is0") (R "cod_a") (R "pi_cod")
  , .selectI64 (R "ea_pi_tt") (R "cod_is_bv0") (R "sub_ea_tt") (R "ea_n_tt")
  , .selectI64 (R "ea_pi_ta") (R "cod_is_bv0") (R "sub_ea_ta") (R "ea_n_ta")
  , .selectI64 (R "ea_tt") (R "e1_tt1") (R "ea_pi_tt") (R "e1_tc")
  , .selectI64 (R "ea_ta") (R "e1_tt1") (R "ea_pi_ta") (R "e1_ta")
  , .andi1 (R "ea_c1a") (R "e1_tt1") (R "pi_is5")
  , .andi1 (R "ea_c1b") (R "cod_lt") (R "cod_ok")
  , .andi1 (R "ea_c1") (R "ea_c1a") (R "ea_c1b")
  , .ori1 (R "ea_fn_ok") (R "ea_c1") (R "e1_tt2")
  , .andi1 (R "ea_ok1") (R "nt_eq3") (R "t0_lt")
  , .andi1 (R "ea_ok2") (R "t1_lt") (R "t2_lt")
  , .andi1 (R "ea_ok3") (R "e1d_ok") (R "e2d_ok")
  , .andi1 (R "ea_ok4") (R "ea_fn_ok") (R "ea_dm")
  , .andi1 (R "ea_ok12") (R "ea_ok1") (R "ea_ok2")
  , .andi1 (R "ea_ok34") (R "ea_ok3") (R "ea_ok4")
  , .andi1 (R "ea_ok14") (R "ea_ok12") (R "ea_ok34")
  , .andi1 (R "ea_ok15") (R "ea_ok14") (R "e0d_0")
  , .andi1 (R "ea_ok") (R "ea_ok15") (R "tp_is1")
  -- #AX & #DEF (1-step delta unfolding on t1, 0/1 univ param, LamPi/LamPi2/DepIdLam/NatLit)
  , .cmpi64 (R "e1a_lt") .ult (R "e1_a") (R "c4096")
  , .selectI64 (R "re1a") (R "e1a_lt") (R "e1_a") (R "c4096")
  , .bufLoad (R "e1a_hv") (R "c_hasval") (R "re1a") 4097 "ex_e1ahv"
  , .bufLoad (R "e1a_val") (R "c_val") (R "re1a") 4097 "ex_e1aval"
  , .cmpi64 (R "e1_tag2") .eq (R "e1_tag") (R "c2")
  , .cmpi64 (R "e1a_hv1") .eq (R "e1a_hv") (R "c1")
  , .andi1 (R "e1_unfold") (R "e1_tag2") (R "e1a_hv1")
  , .selectI64 (R "eff_t1") (R "e1_unfold") (R "e1a_val") (R "rt1")
  , .cmpi64 (R "eff_lt") .ult (R "eff_t1") (R "c4096")
  , .selectI64 (R "reff1") (R "eff_lt") (R "eff_t1") (R "c4096")
  , .bufLoad (R "eff_e1_tag") (R "e_tag") (R "reff1") 4097 "ex_ee1tg"
  , .bufLoad (R "eff_e1_a") (R "e_a") (R "reff1") 4097 "ex_ee1a"
  , .bufLoad (R "eff_e1_b") (R "e_b") (R "reff1") 4097 "ex_ee1b"
  , .bufLoad (R "eff_e1_tt") (R "e_tt") (R "reff1") 4097 "ex_ee1tt"
  , .bufLoad (R "eff_e1_ta") (R "e_ta") (R "reff1") 4097 "ex_ee1ta"
  , .cmpi64 (R "ee1f_lt") .ult (R "eff_e1_ta") (R "c4096")
  , .selectI64 (R "ree1f") (R "ee1f_lt") (R "eff_e1_ta") (R "c4096")
  , .bufLoad (R "ee1_fdef") (R "c_def") (R "ree1f") 4097 "ex_ee1fd"
  , .cmpi64 (R "ee1_is_fwd") .eq (R "eff_e1_tt") (R "c10")
  , .cmpi64 (R "ee1_fd1") .eq (R "ee1_fdef") (R "c1")
  , .andi1 (R "ee1_fwd_res") (R "ee1_is_fwd") (R "ee1_fd1")
  , .cmpi64 (R "e1_s_0") .eq (R "eff_e1_tt") (R "c0")
  , .ori1 (R "e1_s") (R "e1_s_0") (R "ee1_fwd_res")
  , .ori1 (R "ax_nt_ok") (R "nt_eq2") (R "nt_eq3")
  , .andi1 (R "ax_ok1") (R "ax_nt_ok") (R "t0_lt")
  , .andi1 (R "ax_ok2") (R "t1_lt") (R "c0d_0")
  , .andi1 (R "ax_ok3") (R "e1d_ok") (R "e1_s")
  , .andi1 (R "ax_ok12") (R "ax_ok1") (R "ax_ok2")
  , .andi1 (R "ax_ok13") (R "ax_ok12") (R "ax_ok3")
  , .andi1 (R "ax_ok") (R "ax_ok13") (R "tp_is0")
  , .cmpi64 (R "e1_tag0") .eq (R "eff_e1_tag") (R "c0")
  , .cmpi64 (R "def_s_eq") .eq (R "eff_e1_a") (R "e2_ta")
  , .andi1 (R "def_m0a") (R "e1_tag0") (R "e2_tt0")
  , .andi1 (R "def_m0") (R "def_m0a") (R "def_s_eq")
  , .cmpi64 (R "def_r_eq1") .eq (R "e2_ta") (R "t1")
  , .cmpi64 (R "def_r_eq2") .eq (R "e2_ta") (R "eff_t1")
  , .ori1 (R "def_r_eq") (R "def_r_eq1") (R "def_r_eq2")
  , .andi1 (R "def_m1") (R "e2_tt1") (R "def_r_eq")
  , .cmpi64 (R "e1_tag5") .eq (R "eff_e1_tag") (R "c5")
  , .cmpi64 (R "ee1a_lt") .ult (R "eff_e1_a") (R "c4096")
  , .selectI64 (R "ree1a") (R "ee1a_lt") (R "eff_e1_a") (R "c4096")
  , .bufLoad (R "e1a_tag") (R "e_tag") (R "ree1a") 4097 "ex_e1atg"
  , .bufLoad (R "e1a_a") (R "e_a") (R "ree1a") 4097 "ex_e1aa"
  , .cmpi64 (R "e1b_lt") .ult (R "eff_e1_b") (R "c4096")
  , .selectI64 (R "re1b") (R "e1b_lt") (R "eff_e1_b") (R "c4096")
  , .bufLoad (R "e1b_tag") (R "e_tag") (R "re1b") 4097 "ex_e1btg"
  , .bufLoad (R "e1b_a") (R "e_a") (R "re1b") 4097 "ex_e1ba"
  , .bufLoad (R "e1b_b") (R "e_b") (R "re1b") 4097 "ex_e1bb"
  , .bufLoad (R "e1b_tt") (R "e_tt") (R "re1b") 4097 "ex_e1btt"
  , .cmpi64 (R "e2a_lt") .ult (R "e2_a") (R "c4096")
  , .selectI64 (R "re2a") (R "e2a_lt") (R "e2_a") (R "c4096")
  , .bufLoad (R "e2a_tag") (R "e_tag") (R "re2a") 4097 "ex_e2atg"
  , .bufLoad (R "e2a_a") (R "e_a") (R "re2a") 4097 "ex_e2aa"
  , .cmpi64 (R "dl_d_id") .eq (R "e2_a") (R "eff_e1_a")
  , .cmpi64 (R "dl_d_s1") .eq (R "e1a_tag") (R "c0")
  , .cmpi64 (R "dl_d_s2") .eq (R "e2a_tag") (R "c0")
  , .cmpi64 (R "dl_d_sa") .eq (R "e1a_a") (R "e2a_a")
  , .andi1 (R "dl_d_s12") (R "dl_d_s1") (R "dl_d_s2")
  , .andi1 (R "dl_d_s") (R "dl_d_s12") (R "dl_d_sa")
  , .ori1 (R "dl_dom") (R "dl_d_id") (R "dl_d_s")
  , .cmpi64 (R "e1b_tg0") .eq (R "e1b_tag") (R "c0")
  , .cmpi64 (R "e2tc_0") .eq (R "e2_tc") (R "c0")
  , .cmpi64 (R "dl_cs_eq") .eq (R "e2_ta") (R "e1b_a")
  , .andi1 (R "dl_c0a") (R "e1b_tg0") (R "e2tc_0")
  , .andi1 (R "dl_c0") (R "dl_c0a") (R "dl_cs_eq")
  , .cmpi64 (R "e2tc_1") .eq (R "e2_tc") (R "c1")
  , .cmpi64 (R "dl_cr_eq") .eq (R "e2_ta") (R "eff_e1_b")
  , .andi1 (R "dl_c1") (R "e2tc_1") (R "dl_cr_eq")
  , .ori1 (R "dl_cod") (R "dl_c0") (R "dl_c1")
  , .cmpi64 (R "e2_tt2") .eq (R "e2_tt") (R "c2")
  , .andi1 (R "dl_m2a") (R "e1_tag5") (R "e2_tt2")
  , .andi1 (R "dl_m2b") (R "dl_dom") (R "dl_cod")
  , .andi1 (R "def_m2") (R "dl_m2a") (R "dl_m2b")
  -- def_m3: curried 2-arg LamPi2 (e2_tt == 5) against ForallE _ (ForallE _ _)
  , .cmpi64 (R "ilam_lt") .ult (R "e2_ta") (R "c4096")
  , .selectI64 (R "rilam") (R "ilam_lt") (R "e2_ta") (R "c4096")
  , .bufLoad (R "ilam_a") (R "e_a") (R "rilam") 4097 "ex_ilama"
  , .bufLoad (R "ilam_tc") (R "e_tc") (R "rilam") 4097 "ex_ilamtc"
  , .bufLoad (R "ilam_ta") (R "e_ta") (R "rilam") 4097 "ex_ilamta"
  , .cmpi64 (R "ilam_a_lt") .ult (R "ilam_a") (R "c4096")
  , .selectI64 (R "rilam_a") (R "ilam_a_lt") (R "ilam_a") (R "c4096")
  , .bufLoad (R "ilam_a_tag") (R "e_tag") (R "rilam_a") 4097 "ex_ilamatg"
  , .bufLoad (R "ilam_a_a") (R "e_a") (R "rilam_a") 4097 "ex_ilamaa"
  , .cmpi64 (R "e1ba_lt") .ult (R "e1b_a") (R "c4096")
  , .selectI64 (R "re1ba") (R "e1ba_lt") (R "e1b_a") (R "c4096")
  , .bufLoad (R "e1ba_tag") (R "e_tag") (R "re1ba") 4097 "ex_e1batg"
  , .bufLoad (R "e1ba_a") (R "e_a") (R "re1ba") 4097 "ex_e1baa"
  , .cmpi64 (R "e1bb_lt") .ult (R "e1b_b") (R "c4096")
  , .selectI64 (R "re1bb") (R "e1bb_lt") (R "e1b_b") (R "c4096")
  , .bufLoad (R "e1bb_tag") (R "e_tag") (R "re1bb") 4097 "ex_e1bbtg"
  , .bufLoad (R "e1bb_a") (R "e_a") (R "re1bb") 4097 "ex_e1bba"
  , .cmpi64 (R "dm3_id_eq") .eq (R "e1b_a") (R "ilam_a")
  , .cmpi64 (R "dm3_is1") .eq (R "e1ba_tag") (R "c0")
  , .cmpi64 (R "dm3_is2") .eq (R "ilam_a_tag") (R "c0")
  , .cmpi64 (R "dm3_isa") .eq (R "e1ba_a") (R "ilam_a_a")
  , .andi1 (R "dm3_is12") (R "dm3_is1") (R "dm3_is2")
  , .andi1 (R "dm3_is") (R "dm3_is12") (R "dm3_isa")
  , .ori1 (R "dm3_idom") (R "dm3_id_eq") (R "dm3_is")
  , .cmpi64 (R "e1bb_tg0") .eq (R "e1bb_tag") (R "c0")
  , .cmpi64 (R "itc_0") .eq (R "ilam_tc") (R "c0")
  , .cmpi64 (R "itc_1") .eq (R "ilam_tc") (R "c1")
  , .cmpi64 (R "dm3_cs_eq") .eq (R "ilam_ta") (R "e1bb_a")
  , .andi1 (R "dm3_c0a") (R "e1bb_tg0") (R "itc_0")
  , .andi1 (R "dm3_c0") (R "dm3_c0a") (R "dm3_cs_eq")
  , .cmpi64 (R "dm3_cr_eq") .eq (R "ilam_ta") (R "e1b_b")
  , .andi1 (R "dm3_c1") (R "itc_1") (R "dm3_cr_eq")
  , .ori1 (R "dm3_cod0") (R "dm3_c0") (R "dm3_c1")
  , .andi1 (R "dm3_b0") (R "e2tc_0") (R "dm3_cod0")
  , .cmpi64 (R "dm3_b1_id") .eq (R "e1b_b") (R "e2_a")
  , .cmpi64 (R "dm3_b1_sa") .eq (R "e1bb_a") (R "e2a_a")
  , .andi1 (R "dm3_b1_s12") (R "e1bb_tg0") (R "dl_d_s2")
  , .andi1 (R "dm3_b1_s") (R "dm3_b1_s12") (R "dm3_b1_sa")
  , .ori1 (R "dm3_b1_m") (R "dm3_b1_id") (R "dm3_b1_s")
  , .andi1 (R "dm3_b1") (R "e2tc_1") (R "dm3_b1_m")
  , .ori1 (R "dm3_cod") (R "dm3_b0") (R "dm3_b1")
  , .cmpi64 (R "e1b_tag5") .eq (R "e1b_tag") (R "c5")
  , .cmpi64 (R "e2_tt5") .eq (R "e2_tt") (R "c5")
  , .andi1 (R "dm3_h1") (R "e1_tag5") (R "e1b_tag5")
  , .andi1 (R "dm3_h2") (R "dm3_h1") (R "e2_tt5")
  , .andi1 (R "dm3_h3") (R "dm3_h2") (R "dl_dom")
  , .andi1 (R "dm3_h4") (R "dm3_h3") (R "dm3_idom")
  , .andi1 (R "def_m3") (R "dm3_h4") (R "dm3_cod")
  -- def_m4: polymorphic dependent identity DepIdLam (e2_tt == 8) against (A : Sort u) -> A -> A
  , .cmpi64 (R "e2_tt8") .eq (R "e2_tt") (R "c8")
  , .cmpi64 (R "e1a_tg0") .eq (R "e1a_tag") (R "c0")
  , .cmpi64 (R "dm4_lvl_eq") .eq (R "e1a_a") (R "e2_ta")
  , .cmpi64 (R "e1b_is_odep") .eq (R "e1b_tt") (R "c6")
  , .andi1 (R "dm4_h1") (R "e1_tag5") (R "e2_tt8")
  , .andi1 (R "dm4_h2") (R "e1a_tg0") (R "dm4_lvl_eq")
  , .andi1 (R "dm4_h12") (R "dm4_h1") (R "dm4_h2")
  , .andi1 (R "def_m4") (R "dm4_h12") (R "e1b_is_odep")
  -- def_m5: Nat literal (e2_tt == 9) against #EC nat_nid
  , .cmpi64 (R "ee1_is2") .eq (R "eff_e1_tag") (R "c2")
  , .cmpi64 (R "ee1_is_nat") .eq (R "eff_e1_a") (R "nat_nid")
  , .andi1 (R "def_m5a") (R "e2_tt9") (R "ee1_is2")
  , .andi1 (R "def_m5") (R "def_m5a") (R "ee1_is_nat")
  , .ori1 (R "def_m01") (R "def_m0") (R "def_m1")
  , .ori1 (R "def_m23") (R "def_m2") (R "def_m3")
  , .ori1 (R "def_m45") (R "def_m4") (R "def_m5")
  , .ori1 (R "def_m0123") (R "def_m01") (R "def_m23")
  , .ori1 (R "def_m") (R "def_m0123") (R "def_m45")
  , .ori1 (R "def_nt_ok") (R "nt_eq3") (R "nt_eq4")
  , .andi1 (R "def_ok0") (R "t0_lt") (R "def_nt_ok")
  , .andi1 (R "def_ok1") (R "def_ok0") (R "ax_ok2")
  , .andi1 (R "def_ok2") (R "t2_lt") (R "ax_ok3")
  , .andi1 (R "def_ok3") (R "e2d_ok") (R "def_m")
  , .andi1 (R "def_ok12") (R "def_ok1") (R "def_ok2")
  , .andi1 (R "def_ok13") (R "def_ok12") (R "def_ok3")
  , .andi1 (R "def_ok") (R "def_ok13") (R "tp_is0")
  -- #IND (t0=numParams=0, t1=indNid, t2=tyId, t3=numCtors in {0,1,2}, c0=(t4,t5), c1=(t6,t7))
  , .bufLoad (R "c4_def") (R "c_def") (R "rt4") 4097 "ex_c4d"
  , .bufLoad (R "c6_def") (R "c_def") (R "rt6") 4097 "ex_c6d"
  , .bufLoad (R "e5_def") (R "e_def") (R "rt5") 4097 "ex_e5d"
  , .bufLoad (R "e5_tag") (R "e_tag") (R "rt5") 4097 "ex_e5tg"
  , .bufLoad (R "e5_a") (R "e_a") (R "rt5") 4097 "ex_e5a"
  , .bufLoad (R "e5_b") (R "e_b") (R "rt5") 4097 "ex_e5b"
  , .bufLoad (R "e5_tt") (R "e_tt") (R "rt5") 4097 "ex_e5tt"
  , .bufLoad (R "e7_def") (R "e_def") (R "rt7") 4097 "ex_e7d"
  , .bufLoad (R "e7_tag") (R "e_tag") (R "rt7") 4097 "ex_e7tg"
  , .bufLoad (R "e7_a") (R "e_a") (R "rt7") 4097 "ex_e7a"
  , .bufLoad (R "e7_tt") (R "e_tt") (R "rt7") 4097 "ex_e7tt"
  , .cmpi64 (R "e5a_lt") .ult (R "e5_a") (R "c4096")
  , .selectI64 (R "re5a") (R "e5a_lt") (R "e5_a") (R "c4096")
  , .bufLoad (R "e5a_tag") (R "e_tag") (R "re5a") 4097 "ex_e5atg"
  , .bufLoad (R "e5a_a") (R "e_a") (R "re5a") 4097 "ex_e5aa"
  , .cmpi64 (R "e5aa_lt") .ult (R "e5a_a") (R "c4096")
  , .selectI64 (R "re5aa") (R "e5aa_lt") (R "e5a_a") (R "c4096")
  , .bufLoad (R "e5aa_tag") (R "e_tag") (R "re5aa") 4097 "ex_e5aatg"
  , .bufLoad (R "e5aa_a") (R "e_a") (R "re5aa") 4097 "ex_e5aaa"
  , .cmpi64 (R "e5_is_pi") .eq (R "e5_tag") (R "c5")
  , .cmpi64 (R "e5a_is_pi") .eq (R "e5a_tag") (R "c5")
  , .cmpi64 (R "e5aa_is_ec") .eq (R "e5aa_tag") (R "c2")
  , .cmpi64 (R "e5aa_eq_ind") .eq (R "e5aa_a") (R "t1")
  , .andi1 (R "neg_occ1") (R "e5_is_pi") (R "e5a_is_pi")
  , .andi1 (R "neg_occ2") (R "e5aa_is_ec") (R "e5aa_eq_ind")
  , .andi1 (R "c0_neg_occ") (R "neg_occ1") (R "neg_occ2")
  , .selectI64 (R "c0_pos_64") (R "c0_neg_occ") (R "c0") (R "c1")
  , .cmpi64 (R "c0_pos_ok") .eq (R "c0_pos_64") (R "c1")
  , .cmpi64 (R "e7a_lt") .ult (R "e7_a") (R "c4096")
  , .selectI64 (R "re7a") (R "e7a_lt") (R "e7_a") (R "c4096")
  , .bufLoad (R "e7a_tag") (R "e_tag") (R "re7a") 4097 "ex_e7atg"
  , .bufLoad (R "e7a_a") (R "e_a") (R "re7a") 4097 "ex_e7aa"
  , .cmpi64 (R "e7aa_lt") .ult (R "e7a_a") (R "c4096")
  , .selectI64 (R "re7aa") (R "e7aa_lt") (R "e7a_a") (R "c4096")
  , .bufLoad (R "e7aa_tag") (R "e_tag") (R "re7aa") 4097 "ex_e7aatg"
  , .bufLoad (R "e7aa_a") (R "e_a") (R "re7aa") 4097 "ex_e7aaa"
  , .cmpi64 (R "e7_is_pi") .eq (R "e7_tag") (R "c5")
  , .cmpi64 (R "e7a_is_pi") .eq (R "e7a_tag") (R "c5")
  , .cmpi64 (R "e7aa_is_ec") .eq (R "e7aa_tag") (R "c2")
  , .cmpi64 (R "e7aa_eq_ind") .eq (R "e7aa_a") (R "t1")
  , .andi1 (R "neg7_1") (R "e7_is_pi") (R "e7a_is_pi")
  , .andi1 (R "neg7_2") (R "e7aa_is_ec") (R "e7aa_eq_ind")
  , .andi1 (R "c1_neg_occ") (R "neg7_1") (R "neg7_2")
  , .selectI64 (R "c1_pos_64") (R "c1_neg_occ") (R "c0") (R "c1")
  , .cmpi64 (R "c1_pos_ok") .eq (R "c1_pos_64") (R "c1")
  , .cmpi64 (R "ind_np0") .eq (R "t0") (R "c0")
  -- e2_s (e2_tt == c0) already defined in #EZ section above
  , .cmpi64 (R "c1d_0") .eq (R "c1_def") (R "c0")
  , .andi1 (R "ind_h1") (R "ind_np0") (R "t1_lt")
  , .andi1 (R "ind_h2") (R "c1d_0") (R "t2_lt")
  , .andi1 (R "ind_h3") (R "e2d_ok") (R "e2_s")
  , .andi1 (R "ind_h12") (R "ind_h1") (R "ind_h2")
  , .andi1 (R "ind_h13") (R "ind_h12") (R "ind_h3")
  , .andi1 (R "ind_hdr") (R "ind_h13") (R "tp_is0")
  , .cmpi64 (R "nc_is0") .eq (R "t3") (R "c0")
  , .cmpi64 (R "nc_is1") .eq (R "t3") (R "c1")
  , .cmpi64 (R "nc_is2") .eq (R "t3") (R "c2")
  , .andi1 (R "ind_nc0") (R "nc_is0") (R "nt_eq4")
  , .cmpi64 (R "c4d_0") .eq (R "c4_def") (R "c0")
  , .cmpi64 (R "e5d_ok") .eq (R "e5_def") (R "c1")
  , .bufLoad (R "e5_ta") (R "e_ta") (R "rt5") 4097 "ex_e5ta"
  , .cmpi64 (R "e5f_lt") .ult (R "e5_ta") (R "c4096")
  , .selectI64 (R "re5f") (R "e5f_lt") (R "e5_ta") (R "c4096")
  , .bufLoad (R "e5_fdef") (R "c_def") (R "re5f") 4097 "ex_e5fd"
  , .cmpi64 (R "e5_s0") .eq (R "e5_tt") (R "c0")
  , .cmpi64 (R "e5_is_fwd") .eq (R "e5_tt") (R "c10")
  , .cmpi64 (R "e5_eq_ind") .eq (R "e5_ta") (R "t1")
  , .cmpi64 (R "e5_fd1") .eq (R "e5_fdef") (R "c1")
  , .ori1 (R "e5_fok") (R "e5_eq_ind") (R "e5_fd1")
  , .andi1 (R "e5_fwd_ok") (R "e5_is_fwd") (R "e5_fok")
  , .ori1 (R "e5_s") (R "e5_s0") (R "e5_fwd_ok")
  , .cmpi64 (R "t4_eq_t1") .eq (R "t4") (R "t1")
  , .selectI64 (R "t4_ne_t1_64") (R "t4_eq_t1") (R "c0") (R "c1")
  , .cmpi64 (R "t4_ne_t1") .eq (R "t4_ne_t1_64") (R "c1")
  , .andi1 (R "c0_v1") (R "t4_lt") (R "t5_lt")
  , .andi1 (R "c0_v2") (R "c4d_0") (R "t4_ne_t1")
  , .andi1 (R "c0_v3") (R "e5d_ok") (R "e5_s")
  , .andi1 (R "c0_v12") (R "c0_v1") (R "c0_v2")
  , .andi1 (R "c0_v13") (R "c0_v12") (R "c0_v3")
  , .andi1 (R "c0_ok") (R "c0_v13") (R "c0_pos_ok")
  , .andi1 (R "ind_nc1a") (R "nc_is1") (R "nt_eq6")
  , .andi1 (R "ind_nc1") (R "ind_nc1a") (R "c0_ok")
  , .cmpi64 (R "c6d_0") .eq (R "c6_def") (R "c0")
  , .cmpi64 (R "e7d_ok") .eq (R "e7_def") (R "c1")
  , .bufLoad (R "e7_ta") (R "e_ta") (R "rt7") 4097 "ex_e7ta"
  , .cmpi64 (R "e7f_lt") .ult (R "e7_ta") (R "c4096")
  , .selectI64 (R "re7f") (R "e7f_lt") (R "e7_ta") (R "c4096")
  , .bufLoad (R "e7_fdef") (R "c_def") (R "re7f") 4097 "ex_e7fd"
  , .cmpi64 (R "e7_s0") .eq (R "e7_tt") (R "c0")
  , .cmpi64 (R "e7_is_fwd") .eq (R "e7_tt") (R "c10")
  , .cmpi64 (R "e7_eq_ind") .eq (R "e7_ta") (R "t1")
  , .cmpi64 (R "e7_fd1") .eq (R "e7_fdef") (R "c1")
  , .ori1 (R "e7_fok") (R "e7_eq_ind") (R "e7_fd1")
  , .andi1 (R "e7_fwd_ok") (R "e7_is_fwd") (R "e7_fok")
  , .ori1 (R "e7_s") (R "e7_s0") (R "e7_fwd_ok")
  , .cmpi64 (R "t6_eq_t1") .eq (R "t6") (R "t1")
  , .cmpi64 (R "t6_eq_t4") .eq (R "t6") (R "t4")
  , .ori1 (R "t6_dup") (R "t6_eq_t1") (R "t6_eq_t4")
  , .selectI64 (R "t6_uniq64") (R "t6_dup") (R "c0") (R "c1")
  , .cmpi64 (R "t6_uniq") .eq (R "t6_uniq64") (R "c1")
  , .andi1 (R "c1_v1") (R "t6_lt") (R "t7_lt")
  , .andi1 (R "c1_v2") (R "c6d_0") (R "t6_uniq")
  , .andi1 (R "c1_v3") (R "e7d_ok") (R "e7_s")
  , .andi1 (R "c1_v12") (R "c1_v1") (R "c1_v2")
  , .andi1 (R "c1_v13") (R "c1_v12") (R "c1_v3")
  , .andi1 (R "c1_ok") (R "c1_v13") (R "c1_pos_ok")
  , .andi1 (R "ind_nc2a") (R "nc_is2") (R "nt_eq8")
  , .andi1 (R "ind_nc2b") (R "c0_ok") (R "c1_ok")
  , .andi1 (R "ind_nc2") (R "ind_nc2a") (R "ind_nc2b")
  , .ori1 (R "ind_body12") (R "ind_nc0") (R "ind_nc1")
  , .ori1 (R "ind_body") (R "ind_body12") (R "ind_nc2")
  , .andi1 (R "ind_ok") (R "ind_hdr") (R "ind_body")
  -- Structure extraction for 1-ctor 0-param inductives
  , .cmpi64 (R "e5b_lt") .ult (R "e5_b") (R "c4096")
  , .selectI64 (R "re5b") (R "e5b_lt") (R "e5_b") (R "c4096")
  , .bufLoad (R "e5b_tag") (R "e_tag") (R "re5b") 4097 "ex_e5btg"
  , .bufLoad (R "e5b_a") (R "e_a") (R "re5b") 4097 "ex_e5ba"
  , .cmpi64 (R "e5b_is_pi") .eq (R "e5b_tag") (R "c5")
  , .andi1 (R "ind_s2") (R "e5_is_pi") (R "e5b_is_pi")
  , .selectI64 (R "ind_nf1") (R "e5_is_pi") (R "c1") (R "c0")
  , .selectI64 (R "ind_nf") (R "ind_s2") (R "c2") (R "ind_nf1")
  , .andi1 (R "ind_s_def") (R "ind_nc1") (R "e5_is_pi")
  -- e2_tg0 (e2_tag == c0) already defined in #EZ section above
  , .cmpi64 (R "e2_a0") .eq (R "e2_a") (R "c0")
  , .andi1 (R "ind_is_prop") (R "e2_tg0") (R "e2_a0")
  -- #EJ (t0 #EJ struct_nid field_idx struct_eid)
  , .bufLoad (R "s1_def") (R "s_def") (R "rt1") 4097 "ex_s1d"
  , .bufLoad (R "s1_nf") (R "s_nfields") (R "rt1") 4097 "ex_s1nf"
  , .bufLoad (R "s1_f0") (R "s_f0") (R "rt1") 4097 "ex_s1f0"
  , .bufLoad (R "s1_f1") (R "s_f1") (R "rt1") 4097 "ex_s1f1"
  , .bufLoad (R "s1_prop") (R "s_isprop") (R "rt1") 4097 "ex_s1pr"
  , .cmpi64 (R "s1d_ok") .eq (R "s1_def") (R "c1")
  , .cmpi64 (R "fidx_ok") .ult (R "t2") (R "s1_nf")
  , .cmpi64 (R "e3_tt1") .eq (R "e3_tt") (R "c1")
  , .cmpi64 (R "e3ta_lt") .ult (R "e3_ta") (R "c4096")
  , .selectI64 (R "re3ta") (R "e3ta_lt") (R "e3_ta") (R "c4096")
  , .bufLoad (R "e3ta_tag") (R "e_tag") (R "re3ta") 4097 "ex_e3tatg"
  , .bufLoad (R "e3ta_a") (R "e_a") (R "re3ta") 4097 "ex_e3taa"
  , .cmpi64 (R "e3ta_is2") .eq (R "e3ta_tag") (R "c2")
  , .cmpi64 (R "e3ta_eq_s") .eq (R "e3ta_a") (R "t1")
  , .andi1 (R "ej_ty1") (R "e3_tt1") (R "e3ta_is2")
  , .andi1 (R "ej_ty_ok") (R "ej_ty1") (R "e3ta_eq_s")
  , .cmpi64 (R "fidx_0") .eq (R "t2") (R "c0")
  , .selectI64 (R "ej_fty") (R "fidx_0") (R "s1_f0") (R "s1_f1")
  , .cmpi64 (R "ej_fty_lt") .ult (R "ej_fty") (R "c4096")
  , .selectI64 (R "rej_fty") (R "ej_fty_lt") (R "ej_fty") (R "c4096")
  , .bufLoad (R "ej_ftg") (R "e_tag") (R "rej_fty") 4097 "ex_ejftg"
  , .bufLoad (R "ej_fa") (R "e_a") (R "rej_fty") 4097 "ex_ejfa"
  , .bufLoad (R "ej_fta") (R "e_ta") (R "rej_fty") 4097 "ex_ejfta"
  , .cmpi64 (R "ej_ft_is0") .eq (R "ej_ftg") (R "c0")
  , .selectI64 (R "ej_f_lvl") (R "ej_ft_is0") (R "ej_fa") (R "ej_fta")
  , .cmpi64 (R "ej_f_in_prop") .eq (R "ej_f_lvl") (R "c0")
  , .cmpi64 (R "s1_not_prop") .eq (R "s1_prop") (R "c0")
  , .ori1 (R "ej_prop_ok") (R "s1_not_prop") (R "ej_f_in_prop")
  , .selectI64 (R "ej_tt") (R "ej_ft_is0") (R "c0") (R "c1")
  , .selectI64 (R "ej_ta") (R "ej_ft_is0") (R "ej_fa") (R "ej_fty")
  , .andi1 (R "ej_ok1") (R "nt_eq4") (R "t0_lt")
  , .andi1 (R "ej_ok2") (R "t1_lt") (R "t3_lt")
  , .andi1 (R "ej_ok3") (R "s1d_ok") (R "fidx_ok")
  , .andi1 (R "ej_ok4") (R "e3d_ok") (R "ej_ty_ok")
  , .andi1 (R "ej_ok5") (R "e0d_0") (R "ej_prop_ok")
  , .andi1 (R "ej_ok12") (R "ej_ok1") (R "ej_ok2")
  , .andi1 (R "ej_ok34") (R "ej_ok3") (R "ej_ok4")
  , .andi1 (R "ej_ok14") (R "ej_ok12") (R "ej_ok34")
  , .andi1 (R "ej_ok15") (R "ej_ok14") (R "ej_ok5")
  , .andi1 (R "ej_ok") (R "ej_ok15") (R "tp_is1")
  -- #EN (t0 #EN nat_val): requires nat_nid > 0 and c_def[nat_nid] == 1
  , .cmpi64 (R "nat_pos") .ugt (R "nat_nid") (R "c0")
  , .cmpi64 (R "nat_lt") .ult (R "nat_nid") (R "c4096")
  , .selectI64 (R "rnat") (R "nat_lt") (R "nat_nid") (R "c4096")
  , .bufLoad (R "nat_cdef") (R "c_def") (R "rnat") 4097 "ex_natcd"
  , .cmpi64 (R "nat_cd1") .eq (R "nat_cdef") (R "c1")
  , .andi1 (R "en_ok1") (R "nt_eq2") (R "t0_lt")
  , .andi1 (R "en_ok2") (R "nat_pos") (R "e0d_0")
  , .andi1 (R "en_ok3") (R "nat_cd1") (R "tp_is1")
  , .andi1 (R "en_ok12") (R "en_ok1") (R "en_ok2")
  , .andi1 (R "en_ok") (R "en_ok12") (R "en_ok3")
  -- Combine line validity (strictly require no_bad_ch)
  , .andi1 (R "lv_ns1") (R "is_ns") (R "nt_ge2")
  , .andi1 (R "lv_ns2") (R "lv_ns1") (R "t0_lt")
  , .andi1 (R "lv_ns") (R "lv_ns2") (R "tp_is1")
  , .andi1 (R "lv_ni1") (R "is_ni") (R "nt_eq3")
  , .andi1 (R "lv_ni2") (R "lv_ni1") (R "t0_lt")
  , .andi1 (R "lv_ni") (R "lv_ni2") (R "tp_is1")
  , .ori1 (R "lv_nns") (R "lv_ns") (R "lv_ni")
  , .ori1 (R "lv_ig") (R "ver_ok") (R "lv_nns")
  , .andi1 (R "lv_up") (R "is_up_tag") (R "up_ok")
  , .andi1 (R "lv_us") (R "is_us") (R "us_ok")
  , .andi1 (R "lv_ub") (R "is_u_bin") (R "ub_ok")
  , .andi1 (R "lv_es") (R "is_es") (R "es_ok")
  , .andi1 (R "lv_ec") (R "is_ec") (R "ec_ok")
  , .andi1 (R "lv_ea") (R "is_ea") (R "ea_ok")
  , .andi1 (R "lv_el") (R "is_el") (R "el_ok")
  , .andi1 (R "lv_ep") (R "is_ep") (R "ep_ok")
  , .andi1 (R "lv_ev") (R "is_ev") (R "ev_ok")
  , .andi1 (R "lv_ez") (R "is_ez") (R "ez_ok")
  , .andi1 (R "lv_ej") (R "is_ej") (R "ej_ok")
  , .andi1 (R "lv_en") (R "is_en") (R "en_ok")
  , .andi1 (R "lv_ax") (R "is_ax") (R "ax_ok")
  , .andi1 (R "lv_def") (R "is_def") (R "def_ok")
  , .andi1 (R "lv_ind") (R "is_ind") (R "ind_ok")
  , .cmpi64 (R "nt_eq0") .eq (R "ntok_mid") (R "c0")
  , .cmpi64 (R "qi_is0") .eq (R "quot_init") (R "c0")
  , .andi1 (R "quot_ok1") (R "nt_eq0") (R "tp_is0")
  , .andi1 (R "quot_ok") (R "quot_ok1") (R "qi_is0")
  , .andi1 (R "lv_quot") (R "is_quot") (R "quot_ok")
  , .ori1 (R "lv_ig_up") (R "lv_ig") (R "lv_up")
  , .ori1 (R "lv_a") (R "lv_ig_up") (R "lv_us")
  , .ori1 (R "lv_b") (R "lv_ub") (R "lv_es")
  , .ori1 (R "lv_c") (R "lv_ec") (R "lv_ea")
  , .ori1 (R "lv_d") (R "lv_el") (R "lv_ep")
  , .ori1 (R "lv_e1") (R "lv_ev") (R "lv_ez")
  , .ori1 (R "lv_e2") (R "lv_ej") (R "lv_en")
  , .ori1 (R "lv_e") (R "lv_e1") (R "lv_e2")
  , .ori1 (R "lv_f1") (R "lv_ax") (R "lv_def")
  , .ori1 (R "lv_f") (R "lv_f1") (R "lv_ind")
  , .ori1 (R "lv_fq") (R "lv_f") (R "lv_quot")
  , .ori1 (R "lv_ab") (R "lv_a") (R "lv_b")
  , .ori1 (R "lv_cd") (R "lv_c") (R "lv_d")
  , .ori1 (R "lv_ef") (R "lv_e") (R "lv_fq")
  , .ori1 (R "lv_abcd") (R "lv_ab") (R "lv_cd")
  , .ori1 (R "lv_raw") (R "lv_abcd") (R "lv_ef")
  , .andi1 (R "line_valid") (R "no_bad_ch") (R "lv_raw")
  , .selectI64 (R "line_err64") (R "line_valid") (R "c0") (R "c1")
  , .cmpi64 (R "line_err") .eq (R "line_err64") (R "c1")
  , .andi1 (R "err_step") (R "do_line") (R "line_err")
  , .andi1 (R "ok_line") (R "do_line") (R "line_valid")
  -- Stores to universe, expr, const, struct tables
  , .andi1 (R "do_u") (R "ok_line") (R "is_u_any")
  , .selectI64 (R "wu_idx") (R "do_u") (R "rt0") (R "c4096")
  , .selectI64 (R "wu_val") (R "do_u") (R "ex_u_res") (R "c0")
  , .selectI64 (R "wu_uip") (R "do_u") (R "ex_uip_res") (R "c0")
  , .selectI64 (R "wu_def") (R "do_u") (R "c1") (R "c0")
  , .bufStore (R "wu_val") (R "u_val") (R "wu_idx") 4097 "ex_st_uv"
  , .bufStore (R "wu_uip") (R "u_is_param") (R "wu_idx") 4097 "ex_st_uip"
  , .bufStore (R "wu_def") (R "u_def") (R "wu_idx") 4097 "ex_st_ud"
  , .ori1 (R "is_e1") (R "is_es") (R "is_ec")
  , .ori1 (R "is_e2") (R "is_ea") (R "is_ep")
  , .ori1 (R "is_e3") (R "is_ev") (R "is_el")
  , .ori1 (R "is_e4") (R "is_ej") (R "is_en")
  , .ori1 (R "is_e12") (R "is_e1") (R "is_e2")
  , .ori1 (R "is_e3z") (R "is_e3") (R "is_ez")
  , .ori1 (R "is_e123z") (R "is_e12") (R "is_e3z")
  , .ori1 (R "is_e_any") (R "is_e123z") (R "is_e4")
  , .andi1 (R "do_e") (R "ok_line") (R "is_e_any")
  , .selectI64 (R "we_idx") (R "do_e") (R "rt0") (R "c4096")
  , .selectI64 (R "we_tg_1") (R "is_ec") (R "c2") (R "c0")
  , .selectI64 (R "we_tg_2") (R "is_ea") (R "c3") (R "we_tg_1")
  , .selectI64 (R "we_tg_3") (R "is_ep") (R "c5") (R "we_tg_2")
  , .selectI64 (R "we_tg_4") (R "is_ev") (R "c1") (R "we_tg_3")
  , .selectI64 (R "we_tg_5") (R "is_el") (R "c4") (R "we_tg_4")
  , .selectI64 (R "we_tg_6") (R "is_ez") (R "c6") (R "we_tg_5")
  , .selectI64 (R "we_tg_7") (R "is_ej") (R "c7") (R "we_tg_6")
  , .selectI64 (R "we_tg_r") (R "is_en") (R "c8") (R "we_tg_7")
  , .selectI64 (R "we_tg") (R "do_e") (R "we_tg_r") (R "c0")
  , .selectI64 (R "we_a_1") (R "is_es") (R "u1_val") (R "t1")
  , .selectI64 (R "we_a_2") (R "is_ev") (R "t1") (R "we_a_1")
  , .ori1 (R "is_el_ep") (R "is_el") (R "is_ep")
  , .selectI64 (R "we_a_3") (R "is_el_ep") (R "t3") (R "we_a_2")
  , .selectI64 (R "we_a_4") (R "is_ez") (R "t2") (R "we_a_3")
  , .selectI64 (R "we_a_r") (R "is_en") (R "t1") (R "we_a_4")
  , .selectI64 (R "we_a") (R "do_e") (R "we_a_r") (R "c0")
  , .selectI64 (R "we_b_1") (R "is_ea") (R "t2") (R "c0")
  , .selectI64 (R "we_b_2") (R "is_el_ep") (R "t4") (R "we_b_1")
  , .selectI64 (R "we_b_r") (R "is_ez") (R "t3") (R "we_b_2")
  , .selectI64 (R "we_b") (R "do_e") (R "we_b_r") (R "c0")
  , .selectI64 (R "we_tt_1") (R "is_ec") (R "ec_tt_w") (R "c0")
  , .selectI64 (R "we_tt_2") (R "is_ea") (R "ea_tt") (R "we_tt_1")
  , .selectI64 (R "we_tt_2b") (R "is_ep") (R "ep_tt") (R "we_tt_2")
  , .selectI64 (R "we_tt_3") (R "is_ev") (R "c3") (R "we_tt_2b")
  , .selectI64 (R "we_tt_4") (R "is_el") (R "el_tt_out") (R "we_tt_3")
  , .selectI64 (R "we_tt_5") (R "is_ez") (R "ez_tt") (R "we_tt_4")
  , .selectI64 (R "we_tt_6") (R "is_ej") (R "ej_tt") (R "we_tt_5")
  , .selectI64 (R "we_tt_r") (R "is_en") (R "c9") (R "we_tt_6")
  , .selectI64 (R "we_tt") (R "do_e") (R "we_tt_r") (R "c0")
  , .selectI64 (R "we_tc_1") (R "is_es") (R "u1_uip") (R "c0")
  , .selectI64 (R "we_tc_r") (R "is_el") (R "el_tc_out") (R "we_tc_1")
  , .selectI64 (R "we_tc") (R "do_e") (R "we_tc_r") (R "c0")
  , .selectI64 (R "we_ta_1") (R "is_es") (R "u1_p1") (R "ep_ta")
  , .selectI64 (R "we_ta_2") (R "is_ec") (R "ec_ta_w") (R "we_ta_1")
  , .selectI64 (R "we_ta_3") (R "is_ea") (R "ea_ta") (R "we_ta_2")
  , .selectI64 (R "we_ta_4") (R "is_ev") (R "c0") (R "we_ta_3")
  , .selectI64 (R "we_ta_5") (R "is_el") (R "el_ta_out") (R "we_ta_4")
  , .selectI64 (R "we_ta_6") (R "is_ez") (R "ez_ta") (R "we_ta_5")
  , .selectI64 (R "we_ta_7") (R "is_ej") (R "ej_ta") (R "we_ta_6")
  , .selectI64 (R "we_ta_r") (R "is_en") (R "nat_nid") (R "we_ta_7")
  , .selectI64 (R "we_ta") (R "do_e") (R "we_ta_r") (R "c0")
  , .selectI64 (R "we_def") (R "do_e") (R "c1") (R "c0")
  , .bufStore (R "we_tg") (R "e_tag") (R "we_idx") 4097 "ex_st_etg"
  , .bufStore (R "we_a") (R "e_a") (R "we_idx") 4097 "ex_st_ea"
  , .bufStore (R "we_b") (R "e_b") (R "we_idx") 4097 "ex_st_eb"
  , .bufStore (R "we_tt") (R "e_tt") (R "we_idx") 4097 "ex_st_ett"
  , .bufStore (R "we_tc") (R "e_tc") (R "we_idx") 4097 "ex_st_etc"
  , .bufStore (R "we_ta") (R "e_ta") (R "we_idx") 4097 "ex_st_eta"
  , .bufStore (R "we_def") (R "e_def") (R "we_idx") 4097 "ex_st_ed"
  , .ori1 (R "is_c_any") (R "is_ax") (R "is_def")
  , .andi1 (R "do_c") (R "ok_line") (R "is_c_any")
  , .selectI64 (R "wc_idx") (R "do_c") (R "rt0") (R "c4096")
  , .selectI64 (R "wc_ty") (R "do_c") (R "t1") (R "c0")
  , .selectI64 (R "wc_def") (R "do_c") (R "c1") (R "c0")
  , .andi1 (R "ax_is_poly") (R "is_ax") (R "nt_eq3")
  , .andi1 (R "def_is_poly") (R "is_def") (R "nt_eq4")
  , .ori1 (R "c_is_poly") (R "ax_is_poly") (R "def_is_poly")
  , .selectI64 (R "wc_np_r") (R "c_is_poly") (R "c1") (R "c0")
  , .selectI64 (R "wc_np") (R "do_c") (R "wc_np_r") (R "c0")
  , .selectI64 (R "wc_val_r") (R "is_def") (R "t2") (R "c0")
  , .selectI64 (R "wc_val") (R "do_c") (R "wc_val_r") (R "c0")
  , .selectI64 (R "wc_hv_r") (R "is_def") (R "c1") (R "c0")
  , .selectI64 (R "wc_hv") (R "do_c") (R "wc_hv_r") (R "c0")
  , .bufStore (R "wc_ty") (R "c_ty") (R "wc_idx") 4097 "ex_st_cty"
  , .bufStore (R "wc_def") (R "c_def") (R "wc_idx") 4097 "ex_st_cd"
  , .bufStore (R "wc_np") (R "c_nparams") (R "wc_idx") 4097 "ex_st_cnp"
  , .bufStore (R "wc_val") (R "c_val") (R "wc_idx") 4097 "ex_st_cv"
  , .bufStore (R "wc_hv") (R "c_hasval") (R "wc_idx") 4097 "ex_st_chv"
  -- #IND stores (ind_nid at rt1, ctor0 at rt4, ctor1 at rt6, struct at rt1)
  , .andi1 (R "do_ind") (R "ok_line") (R "is_ind")
  , .selectI64 (R "wi_idx") (R "do_ind") (R "rt1") (R "c4096")
  , .selectI64 (R "wi_ty") (R "do_ind") (R "t2") (R "c0")
  , .selectI64 (R "wi_def") (R "do_ind") (R "c1") (R "c0")
  , .bufStore (R "wi_ty") (R "c_ty") (R "wi_idx") 4097 "ex_st_ity"
  , .bufStore (R "wi_def") (R "c_def") (R "wi_idx") 4097 "ex_st_id"
  , .ori1 (R "ind_has_c0") (R "ind_nc1") (R "ind_nc2")
  , .andi1 (R "do_ic0") (R "do_ind") (R "ind_has_c0")
  , .selectI64 (R "wic0_idx") (R "do_ic0") (R "rt4") (R "c4096")
  , .selectI64 (R "wic0_ty") (R "do_ic0") (R "t5") (R "c0")
  , .selectI64 (R "wic0_def") (R "do_ic0") (R "c1") (R "c0")
  , .bufStore (R "wic0_ty") (R "c_ty") (R "wic0_idx") 4097 "ex_st_ic0ty"
  , .bufStore (R "wic0_def") (R "c_def") (R "wic0_idx") 4097 "ex_st_ic0d"
  , .andi1 (R "do_ic1") (R "do_ind") (R "ind_nc2")
  , .selectI64 (R "wic1_idx") (R "do_ic1") (R "rt6") (R "c4096")
  , .selectI64 (R "wic1_ty") (R "do_ic1") (R "t7") (R "c0")
  , .selectI64 (R "wic1_def") (R "do_ic1") (R "c1") (R "c0")
  , .bufStore (R "wic1_ty") (R "c_ty") (R "wic1_idx") 4097 "ex_st_ic1ty"
  , .bufStore (R "wic1_def") (R "c_def") (R "wic1_idx") 4097 "ex_st_ic1d"
  , .andi1 (R "do_struct") (R "do_ind") (R "ind_s_def")
  , .selectI64 (R "ws_idx") (R "do_struct") (R "rt1") (R "c4096")
  , .selectI64 (R "ws_def") (R "do_struct") (R "c1") (R "c0")
  , .selectI64 (R "ws_nf") (R "do_struct") (R "ind_nf") (R "c0")
  , .selectI64 (R "ws_f0") (R "do_struct") (R "e5_a") (R "c0")
  , .selectI64 (R "ws_f1") (R "do_struct") (R "e5b_a") (R "c0")
  , .selectI64 (R "ws_pr") (R "ind_is_prop") (R "c1") (R "c0")
  , .selectI64 (R "ws_pr_w") (R "do_struct") (R "ws_pr") (R "c0")
  , .bufStore (R "ws_def") (R "s_def") (R "ws_idx") 4097 "ex_st_sd"
  , .bufStore (R "ws_nf") (R "s_nfields") (R "ws_idx") 4097 "ex_st_snf"
  , .bufStore (R "ws_f0") (R "s_f0") (R "ws_idx") 4097 "ex_st_sf0"
  , .bufStore (R "ws_f1") (R "s_f1") (R "ws_idx") 4097 "ex_st_sf1"
  , .bufStore (R "ws_pr_w") (R "s_isprop") (R "ws_idx") 4097 "ex_st_spr"
  , .andi1 (R "do_quot") (R "ok_line") (R "is_quot")
  -- Capture nat_nid on `<id> #NS 0 Nat` (`ns_word == 5136756`)
  , .andi1 (R "do_ns_ok") (R "ok_line") (R "is_ns")
  , .cmpi64 (R "t1_is0_ns") .eq (R "t1") (R "c0")
  , .cmpi64 (R "is_nat_word") .eq (R "ns_word") (R "c5136756")
  , .cmpi64 (R "nat_is0") .eq (R "nat_nid") (R "c0")
  , .andi1 (R "cap_nat1") (R "do_ns_ok") (R "t1_is0_ns")
  , .andi1 (R "cap_nat2") (R "is_nat_word") (R "nat_is0")
  , .andi1 (R "cap_nat") (R "cap_nat1") (R "cap_nat2")
  , .selectI64 (R "nat_nid_next") (R "cap_nat") (R "rt0") (R "nat_nid")
  -- Accumulate ns_word in `in_ns_line && ntok == 2 && !is_sep`
  , .selectI64 (R "not_sep64") (R "is_sep") (R "c0") (R "c1")
  , .cmpi64 (R "not_sep") .eq (R "not_sep64") (R "c1")
  , .andi1 (R "add_ns1") (R "in_ns_line") (R "ntok_is2")
  , .andi1 (R "add_ns") (R "add_ns1") (R "not_sep")
  , .cmpi64 (R "nsw_lt65536") .ult (R "ns_word") (R "c65536")
  , .addi64 (R "nsw2") (R "ns_word") (R "ns_word")
  , .addi64 (R "nsw4") (R "nsw2") (R "nsw2")
  , .addi64 (R "nsw8") (R "nsw4") (R "nsw4")
  , .addi64 (R "nsw16") (R "nsw8") (R "nsw8")
  , .addi64 (R "nsw32") (R "nsw16") (R "nsw16")
  , .addi64 (R "nsw64") (R "nsw32") (R "nsw32")
  , .addi64 (R "nsw128") (R "nsw64") (R "nsw64")
  , .addi64 (R "nsw256") (R "nsw128") (R "nsw128")
  , .addi64 (R "nsw_ch") (R "nsw256") (R "ch")
  , .selectI64 (R "nsw_step") (R "nsw_lt65536") (R "nsw_ch") (R "c16777215")
  , .selectI64 (R "nsw_d") (R "add_ns") (R "nsw_step") (R "ns_word")
  , .selectI64 (R "nsw_s") (R "is_sep") (R "c0") (R "nsw_d")
  , .selectI64 (R "ns_word_next") (R "is_eol") (R "c0") (R "nsw_s")
  -- Next loop state (trigger tag capture strictly on any_allow_hash)
  , .selectI64 (R "in_tag_s") (R "any_allow_hash") (R "c1") (R "in_tag")
  , .selectI64 (R "in_tag_sep") (R "is_sep") (R "c0") (R "in_tag_s")
  , .selectI64 (R "in_tag_next") (R "is_eol") (R "c0") (R "in_tag_sep")
  , .selectI64 (R "tc_h") (R "any_allow_hash") (R "c0") (R "tag_code")
  , .selectI64 (R "tc_u") (R "add_up") (R "tc_up") (R "tc_h")
  , .selectI64 (R "tc_s") (R "is_sep") (R "c0") (R "tc_u")
  , .selectI64 (R "tag_code_next") (R "is_eol") (R "c0") (R "tc_s")
  , .selectI64 (R "line_tag_next") (R "is_eol") (R "c0") (R "lt_mid")
  , .selectI64 (R "cn_d") (R "add_dig") (R "cn_sat") (R "cur_num")
  , .selectI64 (R "cn_s") (R "is_sep") (R "c0") (R "cn_d")
  , .selectI64 (R "cur_num_next") (R "is_eol") (R "c0") (R "cn_s")
  , .selectI64 (R "hn_d") (R "add_dig") (R "c1") (R "has_num")
  , .selectI64 (R "hn_s") (R "is_sep") (R "c0") (R "hn_d")
  , .selectI64 (R "has_num_next") (R "is_eol") (R "c0") (R "hn_s")
  , .selectI64 (R "ntok_next") (R "is_eol") (R "c0") (R "ntok_mid")
  , .selectI64 (R "past_l0_next") (R "is_nl") (R "c1") (R "past_l0")
  , .selectI64 (R "bad_ch_next") (R "is_eol") (R "c0") (R "bad_ch_fin")
  , .selectI64 (R "seen_dot_next") (R "is_eol") (R "c0") (R "seen_dot_mid")
  , .selectI64 (R "tag_pos_next") (R "is_eol") (R "c0") (R "tag_pos_mid")
  , .selectI64 (R "quot_init_next") (R "do_quot") (R "c1") (R "quot_init")
  , .selectI64 (R "err_next") (R "err_step") (R "c1") (R "c0")
  , .ori1 (R "done_b") (R "is_eof") (R "err_step")
  , .selectI64 (R "done_next") (R "done_b") (R "c1") (R "c0")
  ]

/-- Lower `lean4export` ASCII subset checker over a file path (`@fopen`/`@fgetc`/`@fclose`). -/
def lowerExportFileChecker : MLIRFunc :=
  { name := "tlean_check_export_file"
    params := [(R "path", .ptr)]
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
          , .constI64 (R "c10") 10
          , .constI64 (R "c13") 13
          , .constI64 (R "c32") 32
          , .constI64 (R "c35") 35
          , .constI64 (R "c46") 46
          , .constI64 (R "c48") 48
          , .constI64 (R "c56") 56
          , .constI64 (R "c58") 58
          , .constI64 (R "c64") 64
          , .constI64 (R "c65") 65
          , .constI64 (R "c67") 67
          , .constI64 (R "c68") 68
          , .constI64 (R "c73") 73
          , .constI64 (R "c83") 83
          , .constI64 (R "c91") 91
          , .constI64 (R "c161") 161
          , .constI64 (R "c163") 163
          , .constI64 (R "c170") 170
          , .constI64 (R "c172") 172
          , .constI64 (R "c174") 174
          , .constI64 (R "c176") 176
          , .constI64 (R "c179") 179
          , .constI64 (R "c182") 182
          , .constI64 (R "c186") 186
          , .constI64 (R "c457") 457
          , .constI64 (R "c467") 467
          , .constI64 (R "c685") 685
          , .constI64 (R "c688") 688
          , .constI64 (R "c691") 691
          , .constI64 (R "c4096") 4096
          , .constI64 (R "c4262") 4262
          , .constI64 (R "c9668") 9668
          , .constI64 (R "c21805") 21805
          , .constI64 (R "c65536") 65536
          , .constI64 (R "c579060") 579060
          , .constI64 (R "c5136756") 5136756
          , .constI64 (R "c16777215") 16777215
          , .constI32 (R "rc0") 0
          , .addrOf (R "prb") "str_rb"
          , .callExtern (R "fp") "fopen" [R "path", R "prb"] [.ptr, .ptr] .ptr
          , .nullPtr (R "nullp")
          , .ptrNe (R "fp_ok") (R "fp") (R "nullp")
          ]
      , .ifI64 (R "file_rc") (R "fp_ok")
          [ .ops
              [ .bufAlloca (R "tok") 4097
              , .bufAlloca (R "u_val") 4097
              , .bufAlloca (R "u_is_param") 4097
              , .bufAlloca (R "u_def") 4097
              , .bufAlloca (R "e_tag") 4097
              , .bufAlloca (R "e_a") 4097
              , .bufAlloca (R "e_b") 4097
              , .bufAlloca (R "e_tt") 4097
              , .bufAlloca (R "e_tc") 4097
              , .bufAlloca (R "e_ta") 4097
              , .bufAlloca (R "e_def") 4097
              , .bufAlloca (R "c_ty") 4097
              , .bufAlloca (R "c_def") 4097
              , .bufAlloca (R "c_nparams") 4097
              , .bufAlloca (R "c_val") 4097
              , .bufAlloca (R "c_hasval") 4097
              , .bufAlloca (R "s_def") 4097
              , .bufAlloca (R "s_nfields") 4097
              , .bufAlloca (R "s_f0") 4097
              , .bufAlloca (R "s_f1") 4097
              , .bufAlloca (R "s_isprop") 4097
              , .bufStore (R "c0") (R "tok") (R "c4096") 4097 "ex_is_tok"
              , .bufStore (R "c0") (R "u_val") (R "c0") 4097 "ex_is_uv0"
              , .bufStore (R "c0") (R "u_val") (R "c4096") 4097 "ex_is_uv"
              , .bufStore (R "c0") (R "u_is_param") (R "c4096") 4097 "ex_is_uip"
              , .bufStore (R "c0") (R "u_def") (R "c4096") 4097 "ex_is_ud"
              , .bufStore (R "c0") (R "e_tag") (R "c4096") 4097 "ex_is_etg"
              , .bufStore (R "c0") (R "e_a") (R "c4096") 4097 "ex_is_ea"
              , .bufStore (R "c0") (R "e_b") (R "c4096") 4097 "ex_is_eb"
              , .bufStore (R "c0") (R "e_tt") (R "c4096") 4097 "ex_is_ett"
              , .bufStore (R "c0") (R "e_tc") (R "c4096") 4097 "ex_is_etc"
              , .bufStore (R "c0") (R "e_ta") (R "c4096") 4097 "ex_is_eta"
              , .bufStore (R "c0") (R "e_def") (R "c4096") 4097 "ex_is_ed"
              , .bufStore (R "c0") (R "c_ty") (R "c4096") 4097 "ex_is_cty"
              , .bufStore (R "c0") (R "c_def") (R "c4096") 4097 "ex_is_cd"
              , .bufStore (R "c0") (R "c_nparams") (R "c4096") 4097 "ex_is_cnp"
              , .bufStore (R "c0") (R "c_val") (R "c4096") 4097 "ex_is_cv"
              , .bufStore (R "c0") (R "c_hasval") (R "c4096") 4097 "ex_is_chv"
              , .bufStore (R "c0") (R "s_def") (R "c4096") 4097 "ex_is_sd"
              , .bufStore (R "c0") (R "s_nfields") (R "c4096") 4097 "ex_is_snf"
              , .bufStore (R "c0") (R "s_f0") (R "c4096") 4097 "ex_is_sf0"
              , .bufStore (R "c0") (R "s_f1") (R "c4096") 4097 "ex_is_sf1"
              , .bufStore (R "c0") (R "s_isprop") (R "c4096") 4097 "ex_is_spr"
              ]
          , .whileI64 "exinit" [R "c0"]
              [R "zi"]
              [ .cmpi64 (R "zi_lt") .ult (R "zi") (R "c4096") ]
              (R "zi_lt")
              [R "zidx"]
              [ .bufStore (R "c0") (R "tok") (R "zidx") 4097 "zi_tok"
              , .bufStore (R "c0") (R "u_val") (R "zidx") 4097 "zi_uv"
              , .bufStore (R "c0") (R "u_is_param") (R "zidx") 4097 "zi_uip"
              , .bufStore (R "c0") (R "u_def") (R "zidx") 4097 "zi_ud"
              , .bufStore (R "c0") (R "e_tag") (R "zidx") 4097 "zi_etg"
              , .bufStore (R "c0") (R "e_a") (R "zidx") 4097 "zi_ea"
              , .bufStore (R "c0") (R "e_b") (R "zidx") 4097 "zi_eb"
              , .bufStore (R "c0") (R "e_tt") (R "zidx") 4097 "zi_ett"
              , .bufStore (R "c0") (R "e_tc") (R "zidx") 4097 "zi_etc"
              , .bufStore (R "c0") (R "e_ta") (R "zidx") 4097 "zi_eta"
              , .bufStore (R "c0") (R "e_def") (R "zidx") 4097 "zi_ed"
              , .bufStore (R "c0") (R "c_ty") (R "zidx") 4097 "zi_cty"
              , .bufStore (R "c0") (R "c_def") (R "zidx") 4097 "zi_cd"
              , .bufStore (R "c0") (R "c_nparams") (R "zidx") 4097 "zi_cnp"
              , .bufStore (R "c0") (R "c_val") (R "zidx") 4097 "zi_cv"
              , .bufStore (R "c0") (R "c_hasval") (R "zidx") 4097 "zi_chv"
              , .bufStore (R "c0") (R "s_def") (R "zidx") 4097 "zi_sd"
              , .bufStore (R "c0") (R "s_nfields") (R "zidx") 4097 "zi_snf"
              , .bufStore (R "c0") (R "s_f0") (R "zidx") 4097 "zi_sf0"
              , .bufStore (R "c0") (R "s_f1") (R "zidx") 4097 "zi_sf1"
              , .bufStore (R "c0") (R "s_isprop") (R "zidx") 4097 "zi_spr"
              , .addi64 (R "zidx_next") (R "zidx") (R "c1")
              ]
              [R "zidx_next"]
          , .ops
              [ .bufStore (R "c1") (R "u_def") (R "c0") 4097 "ex_is_ud0"
              ]
          , .whileI64 "exvm" [R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0"]
              [R "c_it", R "c_tc", R "c_lt", R "c_cn", R "c_hn", R "c_nt", R "c_pl0", R "c_bch", R "c_sdot", R "c_tp", R "c_qi", R "c_err", R "c_done", R "c_nnid", R "c_nsw"]
              [ .cmpi64 (R "not_done") .eq (R "c_done") (R "c0")
              , .cmpi64 (R "no_err") .eq (R "c_err") (R "c0")
              , .andi1 (R "keep_going") (R "not_done") (R "no_err")
              ]
              (R "keep_going")
              [R "in_tag", R "tag_code", R "line_tag", R "cur_num", R "has_num", R "ntok", R "past_l0", R "bad_ch", R "seen_dot", R "tag_pos", R "quot_init", R "err", R "done", R "nat_nid", R "ns_word"]
              (lowerExportStepOpsWith (fun r => .callExtern r "fgetc" [R "fp"] [.ptr] .i32))
              [R "in_tag_next", R "tag_code_next", R "line_tag_next", R "cur_num_next", R "has_num_next", R "ntok_next", R "past_l0_next", R "bad_ch_next", R "seen_dot_next", R "tag_pos_next", R "quot_init_next", R "err_next", R "done_next", R "nat_nid_next", R "ns_word_next"]
          , .ops
              [ .callExtern (R "ferr") "ferror" [R "fp"] [.ptr] .i32
              , .cmpi32 (R "ferr_is0") .eq (R "ferr") (R "rc0")
              , .callExtern (R "fcl") "fclose" [R "fp"] [.ptr] .i32
              , .cmpi64 (R "err_is_zero") .eq (Reg.proj "exvm" 11) (R "c0")
              , .cmpi64 (R "has_hdr") .eq (Reg.proj "exvm" 6) (R "c1")
              , .andi1 (R "ex_ok") (R "err_is_zero") (R "has_hdr")
              , .selectI64 (R "check_rc") (R "ex_ok") (R "c0") (R "c1")
              , .selectI64 (R "then_rc") (R "ferr_is0") (R "check_rc") (R "c2")
              ]
          ]
          (R "then_rc")
          []
          (R "c2")
      ]
    retVal := R "file_rc"
  }

/-- Lower `lean4export` ASCII subset checker over `stdin` (`@getchar`). -/
def lowerExportStdinChecker : MLIRFunc :=
  { name := "tlean_check_export_stdin"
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
          , .constI64 (R "c10") 10
          , .constI64 (R "c13") 13
          , .constI64 (R "c32") 32
          , .constI64 (R "c35") 35
          , .constI64 (R "c46") 46
          , .constI64 (R "c48") 48
          , .constI64 (R "c56") 56
          , .constI64 (R "c58") 58
          , .constI64 (R "c64") 64
          , .constI64 (R "c65") 65
          , .constI64 (R "c67") 67
          , .constI64 (R "c68") 68
          , .constI64 (R "c73") 73
          , .constI64 (R "c83") 83
          , .constI64 (R "c91") 91
          , .constI64 (R "c161") 161
          , .constI64 (R "c163") 163
          , .constI64 (R "c170") 170
          , .constI64 (R "c172") 172
          , .constI64 (R "c174") 174
          , .constI64 (R "c176") 176
          , .constI64 (R "c179") 179
          , .constI64 (R "c182") 182
          , .constI64 (R "c186") 186
          , .constI64 (R "c457") 457
          , .constI64 (R "c467") 467
          , .constI64 (R "c685") 685
          , .constI64 (R "c688") 688
          , .constI64 (R "c691") 691
          , .constI64 (R "c4096") 4096
          , .constI64 (R "c4262") 4262
          , .constI64 (R "c9668") 9668
          , .constI64 (R "c21805") 21805
          , .constI64 (R "c65536") 65536
          , .constI64 (R "c579060") 579060
          , .constI64 (R "c5136756") 5136756
          , .constI64 (R "c16777215") 16777215
          , .bufAlloca (R "tok") 4097
          , .bufAlloca (R "u_val") 4097
          , .bufAlloca (R "u_is_param") 4097
          , .bufAlloca (R "u_def") 4097
          , .bufAlloca (R "e_tag") 4097
          , .bufAlloca (R "e_a") 4097
          , .bufAlloca (R "e_b") 4097
          , .bufAlloca (R "e_tt") 4097
          , .bufAlloca (R "e_tc") 4097
          , .bufAlloca (R "e_ta") 4097
          , .bufAlloca (R "e_def") 4097
          , .bufAlloca (R "c_ty") 4097
          , .bufAlloca (R "c_def") 4097
          , .bufAlloca (R "c_nparams") 4097
          , .bufAlloca (R "c_val") 4097
          , .bufAlloca (R "c_hasval") 4097
          , .bufAlloca (R "s_def") 4097
          , .bufAlloca (R "s_nfields") 4097
          , .bufAlloca (R "s_f0") 4097
          , .bufAlloca (R "s_f1") 4097
          , .bufAlloca (R "s_isprop") 4097
          , .bufStore (R "c0") (R "tok") (R "c4096") 4097 "ex_is_tok"
          , .bufStore (R "c0") (R "u_val") (R "c0") 4097 "ex_is_uv0"
          , .bufStore (R "c0") (R "u_val") (R "c4096") 4097 "ex_is_uv"
          , .bufStore (R "c0") (R "u_is_param") (R "c4096") 4097 "ex_is_uip"
          , .bufStore (R "c0") (R "u_def") (R "c4096") 4097 "ex_is_ud"
          , .bufStore (R "c0") (R "e_tag") (R "c4096") 4097 "ex_is_etg"
          , .bufStore (R "c0") (R "e_a") (R "c4096") 4097 "ex_is_ea"
          , .bufStore (R "c0") (R "e_b") (R "c4096") 4097 "ex_is_eb"
          , .bufStore (R "c0") (R "e_tt") (R "c4096") 4097 "ex_is_ett"
          , .bufStore (R "c0") (R "e_tc") (R "c4096") 4097 "ex_is_etc"
          , .bufStore (R "c0") (R "e_ta") (R "c4096") 4097 "ex_is_eta"
          , .bufStore (R "c0") (R "e_def") (R "c4096") 4097 "ex_is_ed"
          , .bufStore (R "c0") (R "c_ty") (R "c4096") 4097 "ex_is_cty"
          , .bufStore (R "c0") (R "c_def") (R "c4096") 4097 "ex_is_cd"
          , .bufStore (R "c0") (R "c_nparams") (R "c4096") 4097 "ex_is_cnp"
          , .bufStore (R "c0") (R "c_val") (R "c4096") 4097 "ex_is_cv"
          , .bufStore (R "c0") (R "c_hasval") (R "c4096") 4097 "ex_is_chv"
          , .bufStore (R "c0") (R "s_def") (R "c4096") 4097 "ex_is_sd"
          , .bufStore (R "c0") (R "s_nfields") (R "c4096") 4097 "ex_is_snf"
          , .bufStore (R "c0") (R "s_f0") (R "c4096") 4097 "ex_is_sf0"
          , .bufStore (R "c0") (R "s_f1") (R "c4096") 4097 "ex_is_sf1"
          , .bufStore (R "c0") (R "s_isprop") (R "c4096") 4097 "ex_is_spr"
          ]
      , .whileI64 "exinit" [R "c0"]
          [R "zi"]
          [ .cmpi64 (R "zi_lt") .ult (R "zi") (R "c4096") ]
          (R "zi_lt")
          [R "zidx"]
          [ .bufStore (R "c0") (R "tok") (R "zidx") 4097 "zi_tok"
          , .bufStore (R "c0") (R "u_val") (R "zidx") 4097 "zi_uv"
          , .bufStore (R "c0") (R "u_is_param") (R "zidx") 4097 "zi_uip"
          , .bufStore (R "c0") (R "u_def") (R "zidx") 4097 "zi_ud"
          , .bufStore (R "c0") (R "e_tag") (R "zidx") 4097 "zi_etg"
          , .bufStore (R "c0") (R "e_a") (R "zidx") 4097 "zi_ea"
          , .bufStore (R "c0") (R "e_b") (R "zidx") 4097 "zi_eb"
          , .bufStore (R "c0") (R "e_tt") (R "zidx") 4097 "zi_ett"
          , .bufStore (R "c0") (R "e_tc") (R "zidx") 4097 "zi_etc"
          , .bufStore (R "c0") (R "e_ta") (R "zidx") 4097 "zi_eta"
          , .bufStore (R "c0") (R "e_def") (R "zidx") 4097 "zi_ed"
          , .bufStore (R "c0") (R "c_ty") (R "zidx") 4097 "zi_cty"
          , .bufStore (R "c0") (R "c_def") (R "zidx") 4097 "zi_cd"
          , .bufStore (R "c0") (R "c_nparams") (R "zidx") 4097 "zi_cnp"
          , .bufStore (R "c0") (R "c_val") (R "zidx") 4097 "zi_cv"
          , .bufStore (R "c0") (R "c_hasval") (R "zidx") 4097 "zi_chv"
          , .bufStore (R "c0") (R "s_def") (R "zidx") 4097 "zi_sd"
          , .bufStore (R "c0") (R "s_nfields") (R "zidx") 4097 "zi_snf"
          , .bufStore (R "c0") (R "s_f0") (R "zidx") 4097 "zi_sf0"
          , .bufStore (R "c0") (R "s_f1") (R "zidx") 4097 "zi_sf1"
          , .bufStore (R "c0") (R "s_isprop") (R "zidx") 4097 "zi_spr"
          , .addi64 (R "zidx_next") (R "zidx") (R "c1")
          ]
          [R "zidx_next"]
      , .ops
          [ .bufStore (R "c1") (R "u_def") (R "c0") 4097 "ex_is_ud0"
          ]
      , .whileI64 "exvm" [R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0", R "c0"]
          [R "c_it", R "c_tc", R "c_lt", R "c_cn", R "c_hn", R "c_nt", R "c_pl0", R "c_bch", R "c_sdot", R "c_tp", R "c_qi", R "c_err", R "c_done", R "c_nnid", R "c_nsw"]
          [ .cmpi64 (R "not_done") .eq (R "c_done") (R "c0")
          , .cmpi64 (R "no_err") .eq (R "c_err") (R "c0")
          , .andi1 (R "keep_going") (R "not_done") (R "no_err")
          ]
          (R "keep_going")
          [R "in_tag", R "tag_code", R "line_tag", R "cur_num", R "has_num", R "ntok", R "past_l0", R "bad_ch", R "seen_dot", R "tag_pos", R "quot_init", R "err", R "done", R "nat_nid", R "ns_word"]
          (lowerExportStepOpsWith (fun r => .callExternI32 r "getchar"))
          [R "in_tag_next", R "tag_code_next", R "line_tag_next", R "cur_num_next", R "has_num_next", R "ntok_next", R "past_l0_next", R "bad_ch_next", R "seen_dot_next", R "tag_pos_next", R "quot_init_next", R "err_next", R "done_next", R "nat_nid_next", R "ns_word_next"]
      , .ops
          [ .cmpi64 (R "err_is_zero") .eq (Reg.proj "exvm" 11) (R "c0")
          , .cmpi64 (R "has_hdr") .eq (Reg.proj "exvm" 6) (R "c1")
          , .andi1 (R "ex_ok") (R "err_is_zero") (R "has_hdr")
          , .selectI64 (R "stdin_rc") (R "ex_ok") (R "c0") (R "c1")
          ]
      ]
    retVal := R "stdin_rc"
  }

/-- Parse CLI flags (`-q`, `--quiet`, `--stats`, `-D...`, `--stdin`, `<file.lean>`) and run the native `.lean` surface checker.
    Returns `0` (valid), `1` (kernel/parse rejected), or `2` (usage or I/O error).
    Report the original input argument on file I/O failure as in `cliInputPath`. -/
def lowerCliCheckLeanArgs : MLIRFunc :=
  { name := "tlean_cli_check_lean_args"
    params := [(R "argc", .i64), (R "argv", .ptr)]
    retTy := .i64
    ops := []
    retVal := R "out_rc"
    stmts :=
      [ .ops
          [ .constI64 (R "c0") 0
          , .constI64 (R "c1") 1
          , .constI64 (R "c2") 2
          , .constI64 (R "c45") 45
          , .constI64 (R "c68") 68
          , .constI64 (R "c73") 73
          , .constI32 (R "rc0") 0
          , .addrOf (R "p_sin_flag") "str_flag_stdin"
          , .addrOf (R "p_q_flag") "str_flag_q"
          , .addrOf (R "p_quiet_flag") "str_flag_quiet"
          , .addrOf (R "p_stats_flag") "str_flag_stats"
          ]
      , .whileStmts "cliw" [R "c1", R "c0", R "c0", R "c0", R "c0"]
          [R "i", R "quiet", R "use_sin", R "fidx", R "bad"]
          [ .cmpi64 (R "ilt") .ult (R "i") (R "argc")
          , .cmpi64 (R "bad0") .eq (R "bad") (R "c0")
          , .andi1 (R "go") (R "ilt") (R "bad0")
          ]
          (R "go")
          [R "bi", R "bquiet", R "buse_sin", R "bfidx", R "bbad"]
          [ .ops
              [ .gepPtr (R "ap") (R "argv") (R "bi")
              , .loadPtr (R "arg") (R "ap")
              , .callExtern (R "csin") "strcmp" [R "arg", R "p_sin_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_sin") .eq (R "csin") (R "rc0")
              , .callExtern (R "cq") "strcmp" [R "arg", R "p_q_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_q1") .eq (R "cq") (R "rc0")
              , .callExtern (R "cquiet") "strcmp" [R "arg", R "p_quiet_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_q2") .eq (R "cquiet") (R "rc0")
              , .ori1 (R "is_q") (R "is_q1") (R "is_q2")
              , .callExtern (R "cstats") "strcmp" [R "arg", R "p_stats_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_stats") .eq (R "cstats") (R "rc0")
              , .loadI8Ptr (R "b0_i8") (R "arg")
              , .extui8to64 (R "b0") (R "b0_i8")
              , .cmpi64 (R "is_dash0") .eq (R "b0") (R "c45")
              ]
          , .ifI64 (R "is_D64") (R "is_dash0")
              [ .ops
                  [ .gepI8 (R "a1p") (R "arg") (R "c1")
                  , .loadI8Ptr (R "b1_i8") (R "a1p")
                  , .extui8to64 (R "b1") (R "b1_i8")
                  , .cmpi64 (R "is_D1") .eq (R "b1") (R "c68")
                  , .selectI64 (R "is_D_v") (R "is_D1") (R "c1") (R "c0")
                  ]
              ]
              (R "is_D_v")
              []
              (R "c0")
          , .ifI64 (R "is_I64") (R "is_dash0")
              [ .ops
                  [ .gepI8 (R "a1pi") (R "arg") (R "c1")
                  , .loadI8Ptr (R "b1i_i8") (R "a1pi")
                  , .extui8to64 (R "b1i") (R "b1i_i8")
                  , .gepI8 (R "a2pi") (R "arg") (R "c2")
                  , .loadI8Ptr (R "b2i_i8") (R "a2pi")
                  , .extui8to64 (R "b2i") (R "b2i_i8")
                  , .cmpi64 (R "is_I1") .eq (R "b1i") (R "c73")
                  , .cmpi64 (R "is_I2") .eq (R "b2i") (R "c0")
                  , .andi1 (R "is_If") (R "is_I1") (R "is_I2")
                  , .selectI64 (R "is_I_v") (R "is_If") (R "c1") (R "c0")
                  ]
              ]
              (R "is_I_v")
              []
              (R "c0")
          , .ops
              [ .cmpi64 (R "is_D") .eq (R "is_D64") (R "c1")
              , .cmpi64 (R "is_I") .eq (R "is_I64") (R "c1")
              , .addi64 (R "bi_p1") (R "bi") (R "c1")
              , .cmpi64 (R "has_I_arg") .ult (R "bi_p1") (R "argc")
              , .ori1 (R "is_skip") (R "is_stats") (R "is_D")
              , .cmpi64 (R "sin_set") .eq (R "buse_sin") (R "c1")
              , .cmpi64 (R "f_set") .ugt (R "bfidx") (R "c0")
              , .ori1 (R "has_in") (R "sin_set") (R "f_set")
              , .selectI64 (R "sin_bad") (R "has_in") (R "c1") (R "c0")
              , .selectI64 (R "sin_val") (R "has_in") (R "buse_sin") (R "c1")
              , .selectI64 (R "pos_bad") (R "has_in") (R "c1") (R "c0")
              , .selectI64 (R "pos_fidx") (R "has_in") (R "bfidx") (R "bi")
              , .selectI64 (R "bad_d") (R "is_dash0") (R "c1") (R "pos_bad")
              , .selectI64 (R "fidx_d") (R "is_dash0") (R "bfidx") (R "pos_fidx")
              , .selectI64 (R "bad_sk") (R "is_skip") (R "bbad") (R "bad_d")
              , .selectI64 (R "fidx_sk") (R "is_skip") (R "bfidx") (R "fidx_d")
              , .selectI64 (R "nq") (R "is_q") (R "c1") (R "bquiet")
              , .selectI64 (R "bad_q") (R "is_q") (R "bbad") (R "bad_sk")
              , .selectI64 (R "fidx_q") (R "is_q") (R "bfidx") (R "fidx_sk")
              , .selectI64 (R "nuse_sin") (R "is_sin") (R "sin_val") (R "buse_sin")
              , .selectI64 (R "bad_s") (R "is_sin") (R "sin_bad") (R "bad_q")
              , .selectI64 (R "nfidx") (R "is_sin") (R "bfidx") (R "fidx_q")
              , .selectI64 (R "I_bad") (R "has_I_arg") (R "bbad") (R "c1")
              , .selectI64 (R "nbad") (R "is_I") (R "I_bad") (R "bad_s")
              , .addi64 (R "ni1") (R "bi") (R "c1")
              , .addi64 (R "ni2") (R "bi") (R "c2")
              , .andi1 (R "adv2") (R "is_I") (R "has_I_arg")
              , .selectI64 (R "ni") (R "adv2") (R "ni2") (R "ni1")
              ]
          ]
          [R "ni", R "nq", R "nuse_sin", R "nfidx", R "nbad"]
      , .ops
          [ .cmpi64 (R "end_bad1") .eq (.proj "cliw" 4) (R "c1")
          , .cmpi64 (R "end_sin") .eq (.proj "cliw" 2) (R "c1")
          , .cmpi64 (R "end_f") .ugt (.proj "cliw" 3) (R "c0")
          , .ori1 (R "end_has_in") (R "end_sin") (R "end_f")
          , .selectI64 (R "no_in") (R "end_has_in") (R "c0") (R "c1")
          , .cmpi64 (R "is_no_in") .eq (R "no_in") (R "c1")
          , .ori1 (R "usage_err") (R "end_bad1") (R "is_no_in")
          , .cmpi64 (R "is_quiet") .eq (.proj "cliw" 1) (R "c1")
          ]
      , .ifI64 (R "out_rc") (R "usage_err")
          [ .ops
              [ .addrOf (R "p_uerr") "str_usage_err"
              , .callExtern (R "pu_rc") "puts" [R "p_uerr"] [.ptr] .i32
              ]
          ]
          (R "c2")
          [ .ifI64 (R "lrc") (R "end_sin")
              [ .ops
                  [ .nullPtr (R "np_s")
                  , .callI64 (R "sin_rc") "tlean_check_lean_stream_args" [R "np_s", R "c1", R "np_s", R "argc", R "argv"]
                  ]
              ]
              (R "sin_rc")
              [ .ops
                  [ .gepPtr (R "fpp") (R "argv") (.proj "cliw" 3)
                  , .loadPtr (R "fptr") (R "fpp")
                  , .callI64 (R "file_rc") "tlean_check_lean_file_args" [R "fptr", R "argc", R "argv"]
                  ]
              ]
              (R "file_rc")
          , .ops
              [ .cmpi64 (R "is_ok") .eq (R "lrc") (R "c0")
              , .cmpi64 (R "is_rej") .eq (R "lrc") (R "c1")
              ]
          , .ifI64 (R "diag_rc") (R "is_ok")
              []
              (R "c0")
              [ .ifI64 (R "q_rc") (R "is_quiet")
                  []
                  (R "lrc")
                  [ .ifI64 (R "msg_rc") (R "is_rej")
                      [ .ops
                          [ .addrOf (R "p_err_l") "str_err_lean"
                          , .callExtern (R "pel_rc") "puts" [R "p_err_l"] [.ptr] .i32
                          ]
                      ]
                      (R "c1")
                      [ .ops
                          [ .addrOf (R "p_err_io") "str_err_io"
                          , .callExtern (R "peio_rc") "puts" [R "p_err_io"] [.ptr] .i32
                          ]
                      , .ifI64 (R "io_rc") (R "end_f")
                          [ .ops
                              [ .gepPtr (R "path_slot") (R "argv") (.proj "cliw" 3)
                              , .loadPtr (R "path_arg") (R "path_slot")
                              , .callExtern (R "path_written") "puts" [R "path_arg"] [.ptr] .i32
                              ]
                          ]
                          (R "c2") [] (R "c2")
                      ]
                      (R "io_rc")
                  ]
                  (R "msg_rc")
              ]
              (R "q_rc")
          ]
          (R "diag_rc")
      ]
  }

/-- Lower CLI entrypoint `@main(%argc: i32, %argv: !llvm.ptr) -> i32` supporting
    `--help`/`-h`, `--version`/`-v`, `-V`/`--short-version`, `--features`, `--self-test`,
    `--check-export <file|->`, `--check-tebc <file|->`, `--check-tkbc <file|->`,
    `--internal-diff <mode>`, and drop-in `.lean` / `--stdin` checking with `-q`/`--quiet`/`--stats`/`-D...`.
    All unrecognized flags or argument counts print usage and exit `2`. -/
def lowerMainCLI : MLIRFunc :=
  { name := "main"
    params := [(R "argc", .i32), (R "argv", .ptr)]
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
      , .selectI64 (R "imax0_rc64") (R "ok_imax_z") (R "c0") (R "c1")
      , .selectI64 (R "imax32_rc64") (R "ok_imax_nz") (R "c3") (R "c1")
      , .selectI64 (R "commit_ok_rc64") (R "ok_commit") (R "c0") (R "c1")
      , .selectI64 (R "commit_dup_rc64") (R "ok_dup") (R "c1") (R "c0")
      , .selectI64 (R "sort0_rc64") (R "ok_sort0") (R "c1") (R "c0")
      , .selectI64 (R "forall_prop_rc64") (R "ok_forall_prop") (R "c0") (R "c1")
      , .selectI64 (R "or_type_rc64") (R "ok_or_type") (R "c1") (R "c0")
      , .selectI64 (R "pirrel_rc64") (R "ok_pirrel") (R "c0") (R "c1")
      , .cmpi32 (R "is_a1") .eq (R "argc") (R "a1")
      , .cmpi32 (R "is_a2") .eq (R "argc") (R "a2")
      , .cmpi32 (R "is_a3") .eq (R "argc") (R "a3")
      , .ori1 (R "is_a12") (R "is_a1") (R "is_a2")
      , .ori1 (R "is_known_argc") (R "is_a12") (R "is_a3")
      , .selectI64 (R "other_argc64") (R "is_known_argc") (R "c0") (R "c1")
      , .cmpi64 (R "is_other_argc") .eq (R "other_argc64") (R "c1")
      , .extsi32to64 (R "argc64") (R "argc")
      , .cmpi64 (R "is_gt3") .ugt (R "argc64") (R "c3")
          ]
      , .ifI64 (R "cli_a1_res") (R "is_a1")
          [ .ops
              [ .addrOf (R "p_uerr1") "str_usage_err"
              , .callExtern (R "pu1_rc") "puts" [R "p_uerr1"] [.ptr] .i32
              ]
          ]
          (R "c2")
          []
          (R "c2")
      , .ifI64 (R "cli_other_res") (R "is_other_argc")
          [ .ifI64 (R "gt3_res") (R "is_gt3")
              [ .ops
                  [ .cmpi64 (R "is_a4") .eq (R "argc64") (R "c4")
                  , .gepPtr (R "a4_p1") (R "argv") (R "c1")
                  , .loadPtr (R "a4_arg1") (R "a4_p1")
                  , .gepPtr (R "a4_p2") (R "argv") (R "c2")
                  , .loadPtr (R "a4_arg2") (R "a4_p2")
                  , .gepPtr (R "a4_p3") (R "argv") (R "c3")
                  , .loadPtr (R "a4_arg3") (R "a4_p3")
                  , .addrOf (R "p_sh_flag") "str_flag_self_host"
                  , .callExtern (R "cmp_sh") "strcmp" [R "a4_arg1", R "p_sh_flag"] [.ptr, .ptr] .i32
                  , .cmpi32 (R "is_sh_f") .eq (R "cmp_sh") (R "rc0")
                  , .andi1 (R "is_sh") (R "is_a4") (R "is_sh_f")
                  , .addrOf (R "p_tr_flag") "str_flag_trace_reject"
                  , .addrOf (R "p_ex_flag") "str_flag_check_export"
                  , .callExtern (R "cmp_tr1") "strcmp" [R "a4_arg1", R "p_tr_flag"] [.ptr, .ptr] .i32
                  , .callExtern (R "cmp_ex2") "strcmp" [R "a4_arg2", R "p_ex_flag"] [.ptr, .ptr] .i32
                  , .cmpi32 (R "is_tr1") .eq (R "cmp_tr1") (R "rc0")
                  , .cmpi32 (R "is_ex2") .eq (R "cmp_ex2") (R "rc0")
                  , .andi1 (R "is_trex_a") (R "is_tr1") (R "is_ex2")
                  , .callExtern (R "cmp_ex1") "strcmp" [R "a4_arg1", R "p_ex_flag"] [.ptr, .ptr] .i32
                  , .callExtern (R "cmp_tr3") "strcmp" [R "a4_arg3", R "p_tr_flag"] [.ptr, .ptr] .i32
                  , .cmpi32 (R "is_ex1") .eq (R "cmp_ex1") (R "rc0")
                  , .cmpi32 (R "is_tr3") .eq (R "cmp_tr3") (R "rc0")
                  , .andi1 (R "is_trex_b") (R "is_ex1") (R "is_tr3")
                  , .ori1 (R "is_trex_f") (R "is_trex_a") (R "is_trex_b")
                  , .andi1 (R "is_trex") (R "is_a4") (R "is_trex_f")
                  ]
              , .ifI64 (R "sh_cli_rc") (R "is_sh")
                  [ .ops
                      [ .callI64 (R "sh_rc") "tlean_self_host" [R "a4_arg2", R "a4_arg3"]
                      , .cmpi64 (R "sh_is0") .eq (R "sh_rc") (R "c0")
                      , .cmpi64 (R "sh_is1") .eq (R "sh_rc") (R "c1")
                      ]
                  , .ifI64 (R "sh_diag") (R "sh_is0")
                      [ .ops
                          [ .addrOf (R "p_sh_ok") "str_sh_ok"
                          , .callExtern (R "psho_rc") "puts" [R "p_sh_ok"] [.ptr] .i32
                          ]
                      ]
                      (R "c0")
                      [ .ifI64 (R "sh_err_diag") (R "sh_is1")
                          [ .ops
                              [ .addrOf (R "p_err_sh") "str_err_sh"
                              , .callExtern (R "pesh_rc") "puts" [R "p_err_sh"] [.ptr] .i32
                              ]
                          ]
                          (R "c1")
                          [ .ops
                              [ .addrOf (R "p_err_io_sh") "str_err_io"
                              , .callExtern (R "peiosh_rc") "puts" [R "p_err_io_sh"] [.ptr] .i32
                              ]
                          ]
                          (R "c2")
                      ]
                      (R "sh_err_diag")
                  ]
                  (R "sh_diag")
                  [ .ifI64 (R "trex_rc") (R "is_trex")
                      [ .ifI64 (R "tr_exp_rc") (R "is_trex_a")
                          [ .ops
                              [ .addrOf (R "p_tr_dash_a") "str_dash"
                              , .callExtern (R "cmp_tr_dash_a") "strcmp" [R "a4_arg3", R "p_tr_dash_a"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_tr_dash_a") .eq (R "cmp_tr_dash_a") (R "rc0")
                              ]
                          , .ifI64 (R "tr_a_rc") (R "is_tr_dash_a")
                              [ .ops [ .callI64 (R "tr_sin_a") "tlean_check_export_full_stdin_trace" [R "c1"] ] ]
                              (R "tr_sin_a")
                              [ .ops [ .callI64 (R "tr_f_a") "tlean_check_export_full_file_trace" [R "a4_arg3", R "c1"] ] ]
                              (R "tr_f_a")
                          ]
                          (R "tr_a_rc")
                          [ .ops
                              [ .addrOf (R "p_tr_dash_b") "str_dash"
                              , .callExtern (R "cmp_tr_dash_b") "strcmp" [R "a4_arg2", R "p_tr_dash_b"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_tr_dash_b") .eq (R "cmp_tr_dash_b") (R "rc0")
                              ]
                          , .ifI64 (R "tr_b_rc") (R "is_tr_dash_b")
                              [ .ops [ .callI64 (R "tr_sin_b") "tlean_check_export_full_stdin_trace" [R "c1"] ] ]
                              (R "tr_sin_b")
                              [ .ops [ .callI64 (R "tr_f_b") "tlean_check_export_full_file_trace" [R "a4_arg2", R "c1"] ] ]
                              (R "tr_f_b")
                          ]
                          (R "tr_b_rc")
                      , .ops
                          [ .cmpi64 (R "tr_is0") .eq (R "tr_exp_rc") (R "c0")
                          , .cmpi64 (R "tr_is1") .eq (R "tr_exp_rc") (R "c1")
                          ]
                      , .ifI64 (R "tr_diag") (R "tr_is0")
                          []
                          (R "c0")
                          [ .ifI64 (R "tr_err_diag") (R "tr_is1")
                              [ .ops
                                  [ .addrOf (R "p_tr_err_exp") "str_err_export"
                                  , .callExtern (R "tr_pex_rc") "puts" [R "p_tr_err_exp"] [.ptr] .i32
                                  ]
                              ]
                              (R "c1")
                              [ .ops
                                  [ .addrOf (R "p_tr_err_io") "str_err_io"
                                  , .callExtern (R "tr_peio_rc") "puts" [R "p_tr_err_io"] [.ptr] .i32
                                  ]
                              ]
                              (R "c2")
                          ]
                          (R "tr_err_diag")
                      ]
                      (R "tr_diag")
                      [ .ops [ .callI64 (R "gt3_lrc") "tlean_cli_check_lean_args" [R "argc64", R "argv"] ] ]
                      (R "gt3_lrc")
                  ]
                  (R "trex_rc")
              ]
              (R "sh_cli_rc")
              [ .ops
                  [ .addrOf (R "p_uerro") "str_usage_err"
                  , .callExtern (R "puo_rc") "puts" [R "p_uerro"] [.ptr] .i32
                  ]
              ]
              (R "c2")
          ]
          (R "gt3_res")
          []
          (R "c2")
      , .ifI64 (R "cli_a2_res") (R "is_a2")
          [ .ops
              [ .gepPtr (R "a2_p1") (R "argv") (R "c1")
              , .loadPtr (R "a2_arg1") (R "a2_p1")
              , .addrOf (R "p_ver_flag") "str_flag_version"
              , .callExtern (R "cmp_ver") "strcmp" [R "a2_arg1", R "p_ver_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_ver_long") .eq (R "cmp_ver") (R "rc0")
              , .addrOf (R "p_v_flag") "str_flag_v"
              , .callExtern (R "cmp_v") "strcmp" [R "a2_arg1", R "p_v_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_ver_short") .eq (R "cmp_v") (R "rc0")
              , .ori1 (R "is_ver") (R "is_ver_long") (R "is_ver_short")
              ]
          , .ifI64 (R "ver_out") (R "is_ver")
              [ .ops
                  [ .addrOf (R "p_ver_str") "str_version"
                  , .callExtern (R "puts_rc") "puts" [R "p_ver_str"] [.ptr] .i32
                  ]
              ]
              (R "c0")
              [ .ops
                  [ .addrOf (R "p_help_flag") "str_flag_help"
                  , .callExtern (R "cmp_help") "strcmp" [R "a2_arg1", R "p_help_flag"] [.ptr, .ptr] .i32
                  , .cmpi32 (R "is_help_long") .eq (R "cmp_help") (R "rc0")
                  , .addrOf (R "p_h_flag") "str_flag_h"
                  , .callExtern (R "cmp_h") "strcmp" [R "a2_arg1", R "p_h_flag"] [.ptr, .ptr] .i32
                  , .cmpi32 (R "is_help_short") .eq (R "cmp_h") (R "rc0")
                  , .ori1 (R "is_help") (R "is_help_long") (R "is_help_short")
                  ]
              , .ifI64 (R "help_out") (R "is_help")
                  [ .ops
                      [ .addrOf (R "p_h1") "str_help_1"
                      , .callExtern (R "ph1_rc") "puts" [R "p_h1"] [.ptr] .i32
                      , .addrOf (R "p_h2") "str_help_2"
                      , .callExtern (R "ph2_rc") "puts" [R "p_h2"] [.ptr] .i32
                      , .addrOf (R "p_h3") "str_help_3"
                      , .callExtern (R "ph3_rc") "puts" [R "p_h3"] [.ptr] .i32
                      ]
                  ]
                  (R "c0")
                  [ .ops
                      [ .addrOf (R "p_st_flag") "str_flag_self_test"
                      , .callExtern (R "cmp_st") "strcmp" [R "a2_arg1", R "p_st_flag"] [.ptr, .ptr] .i32
                      , .cmpi32 (R "is_st") .eq (R "cmp_st") (R "rc0")
                      ]
                  , .ifI64 (R "st_out") (R "is_st")
                      [ .ifI64 (R "st_rc") (R "all_ok")
                          [ .ops
                              [ .addrOf (R "p_st_ok") "str_selftest_ok"
                              , .callExtern (R "pst_ok_rc") "puts" [R "p_st_ok"] [.ptr] .i32
                              ]
                          ]
                          (R "c0")
                          [ .ops
                              [ .addrOf (R "p_st_fail") "str_selftest_fail"
                              , .callExtern (R "pst_fail_rc") "puts" [R "p_st_fail"] [.ptr] .i32
                              ]
                          ]
                          (R "c1")
                      ]
                      (R "st_rc")
                      [ .ops
                          [ .addrOf (R "p_V_flag") "str_flag_V"
                          , .callExtern (R "cmp_V") "strcmp" [R "a2_arg1", R "p_V_flag"] [.ptr, .ptr] .i32
                          , .cmpi32 (R "is_V_short") .eq (R "cmp_V") (R "rc0")
                          , .addrOf (R "p_sver_flag") "str_flag_short_version"
                          , .callExtern (R "cmp_sver") "strcmp" [R "a2_arg1", R "p_sver_flag"] [.ptr, .ptr] .i32
                          , .cmpi32 (R "is_V_long") .eq (R "cmp_sver") (R "rc0")
                          , .ori1 (R "is_sver") (R "is_V_short") (R "is_V_long")
                          ]
                      , .ifI64 (R "sver_out") (R "is_sver")
                          [ .ops
                              [ .addrOf (R "p_sver_str") "str_short_version"
                              , .callExtern (R "psv_rc") "puts" [R "p_sver_str"] [.ptr] .i32
                              ]
                          ]
                          (R "c0")
                          [ .ops
                              [ .addrOf (R "p_sc_flag") "str_flag_self_check"
                              , .callExtern (R "cmp_sc") "strcmp" [R "a2_arg1", R "p_sc_flag"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_sc") .eq (R "cmp_sc") (R "rc0")
                              ]
                          , .ifI64 (R "sc_out") (R "is_sc")
                              [ .ops
                                  [ .callI64 (R "v2_sc_rc") "tlean_v2_self_check_verify" []
                                  , .cmpi64 (R "v2_sc_ok") .eq (R "v2_sc_rc") (R "c0")
                                  , .andi1 (R "sc_all_ok") (R "all_ok") (R "v2_sc_ok")
                                  ]
                              , .ifI64 (R "sc_rc") (R "sc_all_ok")
                                  [ .ops
                                      [ .addrOf (R "p_sc_ok") "str_selfcheck_ok"
                                      , .callExtern (R "psc_ok_rc") "puts" [R "p_sc_ok"] [.ptr] .i32
                                      ]
                                  ]
                                  (R "c0")
                                  [ .ops
                                      [ .addrOf (R "p_sc_fail") "str_selfcheck_fail"
                                      , .callExtern (R "psc_fail_rc") "puts" [R "p_sc_fail"] [.ptr] .i32
                                      ]
                                  ]
                                  (R "c1")
                              ]
                              (R "sc_rc")
                              [ .ops
                                  [ .addrOf (R "p_feat_flag") "str_flag_features"
                                  , .callExtern (R "cmp_feat") "strcmp" [R "a2_arg1", R "p_feat_flag"] [.ptr, .ptr] .i32
                                  , .cmpi32 (R "is_feat") .eq (R "cmp_feat") (R "rc0")
                                  ]
                              , .ifI64 (R "feat_out") (R "is_feat")
                                  [ .ops
                                      [ .addrOf (R "p_feat_str") "str_features"
                                      , .callExtern (R "pft_rc") "puts" [R "p_feat_str"] [.ptr] .i32
                                      ]
                                  ]
                                  (R "c0")
                                  [ .ops [ .callI64 (R "a2_lean_rc") "tlean_cli_check_lean_args" [R "c2", R "argv"] ] ]
                                  (R "a2_lean_rc")
                              ]
                              (R "feat_out")
                          ]
                          (R "sc_out")
                      ]
                      (R "sver_out")
                  ]
                  (R "st_out")
              ]
              (R "help_out")
          ]
          (R "ver_out")
          []
          (R "c2")
      , .ifI64 (R "cli_a3_res") (R "is_a3")
          [ .ops
              [ .gepPtr (R "a3_p1") (R "argv") (R "c1")
              , .loadPtr (R "a3_arg1") (R "a3_p1")
              , .gepPtr (R "a3_p2") (R "argv") (R "c2")
              , .loadPtr (R "a3_arg2") (R "a3_p2")
              , .addrOf (R "p_dash") "str_dash"
              , .callExtern (R "cmp_dash") "strcmp" [R "a3_arg2", R "p_dash"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_dash") .eq (R "cmp_dash") (R "rc0")
              , .addrOf (R "p_tebc_flag") "str_flag_check_tebc"
              , .callExtern (R "cmp_tebc") "strcmp" [R "a3_arg1", R "p_tebc_flag"] [.ptr, .ptr] .i32
              , .cmpi32 (R "is_tebc") .eq (R "cmp_tebc") (R "rc0")
              ]
          , .ifI64 (R "a3_tebc_out") (R "is_tebc")
              [ .ifI64 (R "tebc_rc") (R "is_dash")
                  [ .ops [ .callI64 (R "tebc_sin_rc") "tlean_check_expr_arena" [] ] ]
                  (R "tebc_sin_rc")
                  [ .ops [ .callI64 (R "tebc_f_rc") "tlean_check_expr_arena_file" [R "a3_arg2"] ] ]
                  (R "tebc_f_rc")
              , .ops
                  [ .cmpi64 (R "tebc_is0") .eq (R "tebc_rc") (R "c0")
                  , .cmpi64 (R "tebc_is1") .eq (R "tebc_rc") (R "c1")
                  ]
              , .ifI64 (R "tebc_diag") (R "tebc_is0")
                  []
                  (R "c0")
                  [ .ifI64 (R "tebc_err_diag") (R "tebc_is1")
                      [ .ops
                          [ .addrOf (R "p_err_tebc") "str_err_tebc"
                          , .callExtern (R "pet_rc") "puts" [R "p_err_tebc"] [.ptr] .i32
                          ]
                      ]
                      (R "c1")
                      [ .ops
                          [ .addrOf (R "p_err_io1") "str_err_io"
                          , .callExtern (R "peio1_rc") "puts" [R "p_err_io1"] [.ptr] .i32
                          ]
                      ]
                      (R "c2")
                  ]
                  (R "tebc_err_diag")
              ]
              (R "tebc_diag")
              [ .ops
                  [ .addrOf (R "p_tkbc_flag") "str_flag_check_tkbc"
                  , .callExtern (R "cmp_tkbc") "strcmp" [R "a3_arg1", R "p_tkbc_flag"] [.ptr, .ptr] .i32
                  , .cmpi32 (R "is_tkbc") .eq (R "cmp_tkbc") (R "rc0")
                  ]
              , .ifI64 (R "a3_tkbc_out") (R "is_tkbc")
                  [ .ifI64 (R "tkbc_rc") (R "is_dash")
                      [ .ops [ .callI64 (R "tkbc_sin_rc") "tlean_run_bytecode" [] ] ]
                      (R "tkbc_sin_rc")
                      [ .ops [ .callI64 (R "tkbc_f_rc") "tlean_run_bytecode_file" [R "a3_arg2"] ] ]
                      (R "tkbc_f_rc")
                  , .ops
                      [ .cmpi64 (R "tkbc_is0") .eq (R "tkbc_rc") (R "c0")
                      , .cmpi64 (R "tkbc_is1") .eq (R "tkbc_rc") (R "c1")
                      ]
                  , .ifI64 (R "tkbc_diag") (R "tkbc_is0")
                      []
                      (R "c0")
                      [ .ifI64 (R "tkbc_err_diag") (R "tkbc_is1")
                          [ .ops
                              [ .addrOf (R "p_err_tkbc") "str_err_tkbc"
                              , .callExtern (R "pek_rc") "puts" [R "p_err_tkbc"] [.ptr] .i32
                              ]
                          ]
                          (R "c1")
                          [ .ops
                              [ .addrOf (R "p_err_io2") "str_err_io"
                              , .callExtern (R "peio2_rc") "puts" [R "p_err_io2"] [.ptr] .i32
                              ]
                          ]
                          (R "c2")
                      ]
                      (R "tkbc_err_diag")
                  ]
                  (R "tkbc_diag")
                  [ .ops
                      [ .addrOf (R "p_exp_flag") "str_flag_check_export"
                      , .callExtern (R "cmp_exp") "strcmp" [R "a3_arg1", R "p_exp_flag"] [.ptr, .ptr] .i32
                      , .cmpi32 (R "is_exp") .eq (R "cmp_exp") (R "rc0")
                      ]
                  , .ifI64 (R "a3_exp_out") (R "is_exp")
                      [ .ifI64 (R "exp_rc") (R "is_dash")
                          [ .ops [ .callI64 (R "exp_sin_rc") "tlean_check_export_full_stdin" [] ] ]
                          (R "exp_sin_rc")
                          [ .ops [ .callI64 (R "exp_f_rc") "tlean_check_export_full_file" [R "a3_arg2"] ] ]
                          (R "exp_f_rc")
                      , .ops
                          [ .cmpi64 (R "exp_is0") .eq (R "exp_rc") (R "c0")
                          , .cmpi64 (R "exp_is1") .eq (R "exp_rc") (R "c1")
                          ]
                      , .ifI64 (R "exp_diag") (R "exp_is0")
                          []
                          (R "c0")
                          [ .ifI64 (R "exp_err_diag") (R "exp_is1")
                              [ .ops
                                  [ .addrOf (R "p_err_exp") "str_err_export"
                                  , .callExtern (R "pex_rc") "puts" [R "p_err_exp"] [.ptr] .i32
                                  ]
                              ]
                              (R "c1")
                              [ .ops
                                  [ .addrOf (R "p_err_io3") "str_err_io"
                                  , .callExtern (R "peio3_rc") "puts" [R "p_err_io3"] [.ptr] .i32
                                  ]
                              ]
                              (R "c2")
                          ]
                          (R "exp_err_diag")
                      ]
                      (R "exp_diag")
                      [ .ops
                          [ .addrOf (R "p_idiff_flag") "str_flag_internal_diff"
                          , .callExtern (R "cmp_idiff") "strcmp" [R "a3_arg1", R "p_idiff_flag"] [.ptr, .ptr] .i32
                          , .cmpi32 (R "is_idiff") .eq (R "cmp_idiff") (R "rc0")
                          ]
                      , .ifI64 (R "idiff_out") (R "is_idiff")
                          [ .ops
                              [ .addrOf (R "pm_imax0") "str_mode_imax0"
                              , .callExtern (R "cm_imax0") "strcmp" [R "a3_arg2", R "pm_imax0"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_imax0") .eq (R "cm_imax0") (R "rc0")
                              , .addrOf (R "pm_imax32") "str_mode_imax32"
                              , .callExtern (R "cm_imax32") "strcmp" [R "a3_arg2", R "pm_imax32"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_imax32") .eq (R "cm_imax32") (R "rc0")
                              , .addrOf (R "pm_cok") "str_mode_commit_ok"
                              , .callExtern (R "cm_cok") "strcmp" [R "a3_arg2", R "pm_cok"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_cok") .eq (R "cm_cok") (R "rc0")
                              , .addrOf (R "pm_cdup") "str_mode_commit_dup"
                              , .callExtern (R "cm_cdup") "strcmp" [R "a3_arg2", R "pm_cdup"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_cdup") .eq (R "cm_cdup") (R "rc0")
                              , .addrOf (R "pm_sort0") "str_mode_sort0"
                              , .callExtern (R "cm_sort0") "strcmp" [R "a3_arg2", R "pm_sort0"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_sort0") .eq (R "cm_sort0") (R "rc0")
                              , .addrOf (R "pm_fp") "str_mode_forall_prop"
                              , .callExtern (R "cm_fp") "strcmp" [R "a3_arg2", R "pm_fp"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_fp") .eq (R "cm_fp") (R "rc0")
                              , .addrOf (R "pm_ot") "str_mode_or_to_type"
                              , .callExtern (R "cm_ot") "strcmp" [R "a3_arg2", R "pm_ot"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_ot") .eq (R "cm_ot") (R "rc0")
                              , .addrOf (R "pm_pi") "str_mode_proof_irrel"
                              , .callExtern (R "cm_pi") "strcmp" [R "a3_arg2", R "pm_pi"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_m_pi") .eq (R "cm_pi") (R "rc0")
                              , .ori1 (R "mk1") (R "is_m_imax0") (R "is_m_imax32")
                              , .ori1 (R "mk2") (R "is_m_cok") (R "is_m_cdup")
                              , .ori1 (R "mk3") (R "is_m_sort0") (R "is_m_fp")
                              , .ori1 (R "mk4") (R "is_m_ot") (R "is_m_pi")
                              , .ori1 (R "mk12") (R "mk1") (R "mk2")
                              , .ori1 (R "mk34") (R "mk3") (R "mk4")
                              , .ori1 (R "is_valid_mode") (R "mk12") (R "mk34")
                              , .selectI64 (R "m_r1") (R "is_m_pi") (R "pirrel_rc64") (R "c2")
                              , .selectI64 (R "m_r2") (R "is_m_ot") (R "or_type_rc64") (R "m_r1")
                              , .selectI64 (R "m_r3") (R "is_m_fp") (R "forall_prop_rc64") (R "m_r2")
                              , .selectI64 (R "m_r4") (R "is_m_sort0") (R "sort0_rc64") (R "m_r3")
                              , .selectI64 (R "m_r5") (R "is_m_cdup") (R "commit_dup_rc64") (R "m_r4")
                              , .selectI64 (R "m_r6") (R "is_m_cok") (R "commit_ok_rc64") (R "m_r5")
                              , .selectI64 (R "m_r7") (R "is_m_imax32") (R "imax32_rc64") (R "m_r6")
                              , .selectI64 (R "m_res") (R "is_m_imax0") (R "imax0_rc64") (R "m_r7")
                              ]
                          , .ifI64 (R "idiff_diag") (R "is_valid_mode")
                              []
                              (R "m_res")
                              [ .ops
                                  [ .addrOf (R "p_uerr_m") "str_usage_err"
                                  , .callExtern (R "pum_rc") "puts" [R "p_uerr_m"] [.ptr] .i32
                                  ]
                              ]
                              (R "c2")
                          ]
                          (R "idiff_diag")
                          [ .ops
                              [ .addrOf (R "p_sha_flag") "str_flag_sha256"
                              , .callExtern (R "cmp_sha") "strcmp" [R "a3_arg1", R "p_sha_flag"] [.ptr, .ptr] .i32
                              , .cmpi32 (R "is_sha") .eq (R "cmp_sha") (R "rc0")
                              ]
                          , .ifI64 (R "a3_sha_out") (R "is_sha")
                              [ .ifI64 (R "sha_rc") (R "is_dash")
                                  [ .ops [ .callI64 (R "sha_sin_rc") "tlean_sha256_stream" [R "a3_arg2", R "c1"] ] ]
                                  (R "sha_sin_rc")
                                  [ .ops [ .callI64 (R "sha_f_rc") "tlean_sha256_file" [R "a3_arg2"] ] ]
                                  (R "sha_f_rc")
                              , .ops [ .cmpi64 (R "sha_is0") .eq (R "sha_rc") (R "c0") ]
                              , .ifI64 (R "sha_diag") (R "sha_is0")
                                  []
                                  (R "c0")
                                  [ .ops
                                      [ .addrOf (R "p_err_io4") "str_err_io"
                                      , .callExtern (R "peio4_rc") "puts" [R "p_err_io4"] [.ptr] .i32
                                      ]
                                  ]
                                  (R "c2")
                              ]
                              (R "sha_diag")
                              [ .ops
                                  [ .addrOf (R "p_aud_flag") "str_flag_audit_project"
                                  , .callExtern (R "cmp_aud") "strcmp" [R "a3_arg1", R "p_aud_flag"] [.ptr, .ptr] .i32
                                  , .cmpi32 (R "is_aud") .eq (R "cmp_aud") (R "rc0")
                                  ]
                              , .ifI64 (R "a3_aud_out") (R "is_aud")
                                  [ .ops
                                      [ .callI64 (R "aud_rc") "tlean_audit_project" [R "a3_arg2"]
                                      , .cmpi64 (R "aud_is0") .eq (R "aud_rc") (R "c0")
                                      , .cmpi64 (R "aud_is1") .eq (R "aud_rc") (R "c1")
                                      ]
                                  , .ifI64 (R "aud_diag") (R "aud_is0")
                                      [ .ops
                                          [ .addrOf (R "p_aud_ok") "str_audit_ok"
                                          , .callExtern (R "paok_rc") "puts" [R "p_aud_ok"] [.ptr] .i32
                                          ]
                                      ]
                                      (R "c0")
                                      [ .ifI64 (R "aud_err_diag") (R "aud_is1")
                                          [ .ops
                                              [ .addrOf (R "p_err_aud") "str_err_audit"
                                              , .callExtern (R "pae_rc") "puts" [R "p_err_aud"] [.ptr] .i32
                                              ]
                                          ]
                                          (R "c1")
                                          [ .ops
                                              [ .addrOf (R "p_err_io5") "str_err_io"
                                              , .callExtern (R "peio5_rc") "puts" [R "p_err_io5"] [.ptr] .i32
                                              ]
                                          ]
                                          (R "c2")
                                      ]
                                      (R "aud_err_diag")
                                  ]
                                  (R "aud_diag")
                                  [ .ops
                                      [ .addrOf (R "p_run_flag") "str_flag_run"
                                      , .callExtern (R "cmp_run") "strcmp" [R "a3_arg1", R "p_run_flag"] [.ptr, .ptr] .i32
                                      , .cmpi32 (R "is_run") .eq (R "cmp_run") (R "rc0")
                                      ]
                                  , .ifI64 (R "a3_run_out") (R "is_run")
                                      [ .ops [ .callI64 (R "run_rc") "tlean_run_lean_file" [R "a3_arg2"] ] ]
                                      (R "run_rc")
                                      [ .ops
                                          [ .addrOf (R "p_ol_flag") "str_flag_check_olean"
                                          , .callExtern (R "cmp_ol") "strcmp" [R "a3_arg1", R "p_ol_flag"] [.ptr, .ptr] .i32
                                          , .cmpi32 (R "is_ol") .eq (R "cmp_ol") (R "rc0")
                                          ]
                                      , .ifI64 (R "a3_ol_out") (R "is_ol")
                                          [ .ops
                                              [ .callI64 (R "ol_rc") "tlean_check_olean_file" [R "a3_arg2"]
                                              , .cmpi64 (R "ol_is0") .eq (R "ol_rc") (R "c0")
                                              , .cmpi64 (R "ol_is1") .eq (R "ol_rc") (R "c1")
                                              ]
                                          , .ifI64 (R "ol_diag") (R "ol_is0")
                                              [ .ops
                                                  [ .addrOf (R "p_ol_ok") "str_olean_ok"
                                                  , .callExtern (R "pol_rc") "puts" [R "p_ol_ok"] [.ptr] .i32
                                                  ]
                                              ]
                                              (R "c0")
                                              [ .ifI64 (R "ol_err_diag") (R "ol_is1")
                                                  [ .ops
                                                      [ .addrOf (R "p_err_ol") "str_err_olean"
                                                      , .callExtern (R "peol_rc") "puts" [R "p_err_ol"] [.ptr] .i32
                                                      ]
                                                  ]
                                                  (R "c1")
                                                  [ .ops
                                                      [ .addrOf (R "p_err_io6") "str_err_io"
                                                      , .callExtern (R "peio6_rc") "puts" [R "p_err_io6"] [.ptr] .i32
                                                      ]
                                                  ]
                                                  (R "c2")
                                              ]
                                              (R "ol_err_diag")
                                          ]
                                          (R "ol_diag")
                                          [ .ops
                                              [ .addrOf (R "p_io_flag") "str_flag_inspect_olean"
                                              , .callExtern (R "cmp_io") "strcmp" [R "a3_arg1", R "p_io_flag"] [.ptr, .ptr] .i32
                                              , .cmpi32 (R "is_io") .eq (R "cmp_io") (R "rc0")
                                              ]
                                          , .ifI64 (R "a3_io_out") (R "is_io")
                                              [ .ops
                                                  [ .callI64 (R "io_rc") "tlean_inspect_olean_file" [R "a3_arg2"]
                                                  , .cmpi64 (R "io_is0") .eq (R "io_rc") (R "c0")
                                                  , .cmpi64 (R "io_is1") .eq (R "io_rc") (R "c1")
                                                  ]
                                              , .ifI64 (R "io_diag") (R "io_is0")
                                                  []
                                                  (R "c0")
                                                  [ .ifI64 (R "io_err_diag") (R "io_is1")
                                                      [ .ops
                                                          [ .addrOf (R "p_err_io_ol") "str_err_olean"
                                                          , .callExtern (R "peiol_rc") "puts" [R "p_err_io_ol"] [.ptr] .i32
                                                          ]
                                                      ]
                                                      (R "c1")
                                                      [ .ops
                                                          [ .addrOf (R "p_err_io7") "str_err_io"
                                                          , .callExtern (R "peio7_rc") "puts" [R "p_err_io7"] [.ptr] .i32
                                                          ]
                                                      ]
                                                      (R "c2")
                                                  ]
                                                  (R "io_err_diag")
                                              ]
                                              (R "io_diag")
                                              [ .ops
                                                  [ .addrOf (R "p_vk_flag") "str_flag_verify_olean_kernel"
                                                  , .callExtern (R "cmp_vk") "strcmp" [R "a3_arg1", R "p_vk_flag"] [.ptr, .ptr] .i32
                                                  , .cmpi32 (R "is_vk") .eq (R "cmp_vk") (R "rc0")
                                                  ]
                                              , .ifI64 (R "a3_vk_out") (R "is_vk")
                                                  [ .ops
                                                      [ .callI64 (R "vk_rc") "tlean_verify_olean_kernel_file" [R "a3_arg2"]
                                                      , .cmpi64 (R "vk_is0") .eq (R "vk_rc") (R "c0")
                                                      , .cmpi64 (R "vk_is1") .eq (R "vk_rc") (R "c1")
                                                      ]
                                                  , .ifI64 (R "vk_diag") (R "vk_is0")
                                                      []
                                                      (R "c0")
                                                      [ .ifI64 (R "vk_err_diag") (R "vk_is1")
                                                          [ .ops
                                                              [ .addrOf (R "p_err_vk") "str_err_olean_k"
                                                              , .callExtern (R "pevk_rc") "puts" [R "p_err_vk"] [.ptr] .i32
                                                              ]
                                                          ]
                                                          (R "c1")
                                                          [ .ops
                                                              [ .addrOf (R "p_err_io8") "str_err_io"
                                                              , .callExtern (R "peio8_rc") "puts" [R "p_err_io8"] [.ptr] .i32
                                                              ]
                                                          ]
                                                          (R "c2")
                                                      ]
                                                      (R "vk_err_diag")
                                                  ]
                                                  (R "vk_diag")
                                                  [ .ops [ .callI64 (R "a3_lean_rc") "tlean_cli_check_lean_args" [R "c3", R "argv"] ] ]
                                                  (R "a3_lean_rc")
                                              ]
                                              (R "a3_vk_out")
                                          ]
                                          (R "a3_io_out")
                                      ]
                                      (R "a3_ol_out")
                                  ]
                                  (R "a3_run_out")
                              ]
                              (R "a3_aud_out")
                          ]
                          (R "a3_sha_out")
                      ]
                      (R "idiff_out")
                  ]
                  (R "a3_exp_out")
              ]
              (R "a3_tkbc_out")
          ]
          (R "a3_tebc_out")
          []
          (R "c2")
      , .ops
          [ .selectI64 (R "raw_rc64") (R "is_a2") (R "cli_a2_res") (R "cli_a3_res")
          , .selectI64 (R "fin_rc64") (R "is_known_argc") (R "raw_rc64") (R "cli_other_res")
          , .cmpi64 (R "fin_is0") .eq (R "fin_rc64") (R "c0")
          , .cmpi64 (R "fin_is1") .eq (R "fin_rc64") (R "c1")
          , .cmpi64 (R "fin_is3") .eq (R "fin_rc64") (R "c3")
          , .selectI32 (R "fin_32") (R "fin_is3") (R "rc3") (R "rc2")
          , .selectI32 (R "fin_12") (R "fin_is1") (R "rc1") (R "fin_32")
          , .selectI32 (R "exit_code") (R "fin_is0") (R "rc0") (R "fin_12")
          ]
      ]
    retVal := R "exit_code"
  }

/-- Globals used by the native driver. The checker lowering and its
    proofs are independent of the collection of frontend functions. -/
def driverGlobals : List GlobalStr :=
  [ { sym := "str_version", text := "TitaniumLEAN (tlean) version 0.2.3 (Lean 4.37.0-rc2 compatible, stage-2 self-hosted LLVM/MLIR)" }
  , { sym := "str_short_version", text := "0.2.3" }
  , { sym := "str_features", text := "tlean-0.2.3 lean4-compat-4.37.0-rc2 stage2-self-hosted v2-compiled-lower v2-self-check v2-parallel-nbe kernel-whnf-defeq-inductive-quotient export-checker export-ndjson olean-deserializer lean-surface-frontend mathlib-tactics polymorphic-ops mlir-llvm23" }
  , { sym := "str_flag_version", text := "--version" }
  , { sym := "str_flag_v", text := "-v" }
  , { sym := "str_flag_V", text := "-V" }
  , { sym := "str_flag_short_version", text := "--short-version" }
  , { sym := "str_flag_features", text := "--features" }
  , { sym := "str_flag_help", text := "--help" }
  , { sym := "str_flag_h", text := "-h" }
  , { sym := "str_flag_self_test", text := "--self-test" }
  , { sym := "str_flag_self_check", text := "--self-check" }
  , { sym := "str_flag_check_tebc", text := "--check-tebc" }
  , { sym := "str_flag_check_tkbc", text := "--check-tkbc" }
  , { sym := "str_flag_check_export", text := "--check-export" }
  , { sym := "str_flag_trace_reject", text := "--trace-reject" }
  , { sym := "str_tr_kdef", text := "[trace-reject] kDEF nameId=" }
  , { sym := "str_tr_dty", text := " dty=" }
  , { sym := "str_tr_dtg", text := " dtyw_tag=" }
  , { sym := "str_tr_dv", text := " dv=" }
  , { sym := "str_tr_deq", text := " deq=" }
  , { sym := "str_tr_kerr", text := " kerr=" }
  , { sym := "str_tr_decl", text := "[trace-reject] decl=" }
  , { sym := "str_tr_nameid", text := " nameId=" }
  , { sym := "str_tr_mode", text := " mode=" }
  , { sym := "str_tr_ok", text := " commit_ok=" }
  , { sym := "str_tr_prop", text := " checkProp=" }
  , { sym := "str_tr_json", text := " json=" }
  , { sym := "str_dev_stderr", text := "/dev/stderr" }
  , { sym := "str_w", text := "w" }
  , { sym := "str_flag_check_olean", text := "--check-olean" }
  , { sym := "str_flag_inspect_olean", text := "--inspect-olean" }
  , { sym := "str_flag_verify_olean_kernel", text := "--verify-olean-kernel" }
  , { sym := "str_flag_internal_diff", text := "--internal-diff" }
  , { sym := "str_flag_sha256", text := "--sha256" }
  , { sym := "str_flag_audit_project", text := "--audit-project" }
  , { sym := "str_flag_self_host", text := "--self-host" }
  , { sym := "str_flag_run", text := "--run" }
  , { sym := "str_flag_stdin", text := "--stdin" }
  , { sym := "str_flag_q", text := "-q" }
  , { sym := "str_flag_quiet", text := "--quiet" }
  , { sym := "str_flag_stats", text := "--stats" }
  , { sym := "str_dash", text := "-" }
  , { sym := "str_mode_imax0", text := "imax0" }
  , { sym := "str_mode_imax32", text := "imax32" }
  , { sym := "str_mode_commit_ok", text := "commit_ok" }
  , { sym := "str_mode_commit_dup", text := "commit_dup" }
  , { sym := "str_mode_sort0", text := "sort0" }
  , { sym := "str_mode_forall_prop", text := "forall_prop" }
  , { sym := "str_mode_or_to_type", text := "or_to_type" }
  , { sym := "str_mode_proof_irrel", text := "proof_irrel" }
  , { sym := "str_help_1", text := "TitaniumLEAN (tlean) 0.2.3 - Spec-Driven Self-Hosted Lean 4 Compiler & Kernel" }
  , { sym := "str_help_2", text := "Usage: tlean [-q|--quiet] [--stats] [-D<opt>] (<file.lean> | --stdin) | --run <file.lean> | --self-host <root> <out.mlir> | --audit-project <dir> | --sha256 <file|-> | --check-export <file|-> | --check-tebc <file|-> | --check-tkbc <file|-> | --self-test | --self-check | --help | --version | -V | --features" }
  , { sym := "str_help_3", text := "--check-export accepts legacy text or Lean NDJSON. Exit codes: 0 = valid, 1 = rejected or unsupported, 2 = usage or I/O error" }
  , { sym := "str_selftest_ok", text := "[tlean] kernel self-test: OK" }
  , { sym := "str_selftest_fail", text := "[tlean] kernel self-test: FAIL" }
  , { sym := "str_selfcheck_ok", text := "[tlean] v2 self-check: OK" }
  , { sym := "str_selfcheck_fail", text := "[tlean] v2 self-check: FAIL" }
  , { sym := "str_audit_ok", text := "[tlean] project audit: OK" }
  , { sym := "str_err_audit", text := "[tlean] error: project audit rejected" }
  , { sym := "str_sh_ok", text := "[tlean] stage-2 self-host emission: OK" }
  , { sym := "str_err_sh", text := "[tlean] error: self-host emission failed" }
  , { sym := "str_usage_err", text := "Usage: tlean [-q|--quiet] [--stats] [-D<opt>] (<file.lean> | --stdin) | --run <file.lean> | --self-host <root> <out.mlir> | --audit-project <dir> | --sha256 <file|-> | --check-export <file|-> | --check-tebc <file|-> | --check-tkbc <file|-> | --self-test | --self-check | --help | --version | -V | --features" }
  , { sym := "str_err_lean", text := "[tlean] error: lean check rejected" }
  , { sym := "str_err_export", text := "[tlean] error: export kernel check rejected" }
  , { sym := "str_olean_ok", text := "[tlean] olean check: OK" }
  , { sym := "str_err_olean", text := "[tlean] error: olean check rejected" }
  , { sym := "str_err_olean_k", text := "[tlean] error: olean kernel verification rejected" }
  , { sym := "str_err_tebc", text := "[tlean] error: tebc kernel check rejected" }
  , { sym := "str_err_tkbc", text := "[tlean] error: tkbc kernel check rejected" }
  , { sym := "str_err_io", text := "[tlean] error: cannot open file" }
  , { sym := "str_rb", text := "rb" }
  , { sym := "str_lean_path", text := "LEAN_PATH" }
  , { sym := "str_wb", text := "wb" }
  ]

end Titanium.Codegen
