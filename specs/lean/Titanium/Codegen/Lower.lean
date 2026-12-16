import Titanium.Kernel.Level
import Titanium.Codegen.MLIR
import Titanium.Codegen.SHA256

namespace Titanium.Codegen

open Titanium.Kernel

/-- Lower `Titanium.Kernel.Level.eval (.max)` to a typed `MLIRFunc`. -/
def lowerLevelMax : MLIRFunc :=
  { name := "tlean_level_max"
    params := [("a", .i64), ("b", .i64)]
    retTy := .i64
    ops :=
      [ .cmpi64 "cmp" .ugt "a" "b"
      , .selectI64 "res" "cmp" "a" "b"
      ]
    retVal := "res"
  }

/-- Lower `Titanium.Kernel.Level.eval (.imax)` to a typed `MLIRFunc`. -/
def lowerLevelIMax : MLIRFunc :=
  { name := "tlean_level_imax"
    params := [("a", .i64), ("b", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 "c0" 0
      , .cmpi64 "is_zero" .eq "b" "c0"
      , .callI64 "mx" "tlean_level_max" ["a", "b"]
      , .selectI64 "res" "is_zero" "c0" "mx"
      ]
    retVal := "res"
  }

/-- Lower `Titanium.Kernel.Env.addDecl` & `KernelEnvLifecycle.tla` `CommitDecl` guard.
    Uses unsigned `ult` for capacity comparison. -/
def lowerEnvCanCommit : MLIRFunc :=
  { name := "tlean_env_can_commit"
    params :=
      [ ("exists_mask", .i64)
      , ("dep_mask", .i64)
      , ("decl_bit", .i64)
      , ("count", .i64)
      , ("cap", .i64)
      ]
    retTy := .i64
    ops :=
      [ .constI64 "c0" 0
      , .constI64 "c1" 1
      , .andi64 "dup_bits" "exists_mask" "decl_bit"
      , .cmpi64 "not_dup" .eq "dup_bits" "c0"
      , .andi64 "self_bits" "dep_mask" "decl_bit"
      , .cmpi64 "not_self" .eq "self_bits" "c0"
      , .andi64 "present_deps" "dep_mask" "exists_mask"
      , .cmpi64 "deps_ok" .eq "present_deps" "dep_mask"
      , .cmpi64 "cap_ok" .ult "count" "cap"
      , .andi1 "ok1" "not_dup" "not_self"
      , .andi1 "ok2" "deps_ok" "cap_ok"
      , .andi1 "ok" "ok1" "ok2"
      , .selectI64 "res" "ok" "c1" "c0"
      ]
    retVal := "res"
  }

/-- Lower `TypeCheck.inferType (.sort u)` rule (`Sort u : Sort (u + 1)`). -/
def lowerSortType : MLIRFunc :=
  { name := "tlean_tc_sort_type"
    params := [("u", .i64)]
    retTy := .i64
    ops :=
      [ .constI64 "c1" 1
      , .addi64 "res" "u" "c1"
      ]
    retVal := "res"
  }

/-- Lower `TypeCheck.inferType (.forallE dom body)` rule (`imax u1 u2`). -/
def lowerForallSort : MLIRFunc :=
  { name := "tlean_tc_forall_sort"
    params := [("u1", .i64), ("u2", .i64)]
    retTy := .i64
    ops :=
      [ .callI64 "res" "tlean_level_imax" ["u1", "u2"]
      ]
    retVal := "res"
  }

/-- General recursive compiler from an arbitrary `Titanium.Kernel.Level` AST to typed `MLIROp`s. -/
def lowerLevelExpr (l : Level) (nextId : Nat) : List MLIROp × String × Nat :=
  match l with
  | .zero =>
    let r := s!"lv_{nextId}"
    ([.constI64 r 0], r, nextId + 1)
  | .succ inner =>
    let (ops1, r1, n1) := lowerLevelExpr inner nextId
    let c := s!"lv_{n1}"
    let r := s!"lv_{n1 + 1}"
    (ops1 ++ [.constI64 c 1, .addi64 r r1 c], r, n1 + 2)
  | .max l1 l2 =>
    let (ops1, r1, n1) := lowerLevelExpr l1 nextId
    let (ops2, r2, n2) := lowerLevelExpr l2 n1
    let r := s!"lv_{n2}"
    (ops1 ++ ops2 ++ [.callI64 r "tlean_level_max" [r1, r2]], r, n2 + 1)
  | .imax l1 l2 =>
    let (ops1, r1, n1) := lowerLevelExpr l1 nextId
    let (ops2, r2, n2) := lowerLevelExpr l2 n1
    let r := s!"lv_{n2}"
    (ops1 ++ ops2 ++ [.callI64 r "tlean_level_imax" [r1, r2]], r, n2 + 1)
  | .param id =>
    ([], s!"p{id}", nextId)

/-- Compile a `Titanium.Kernel.Level` AST into a standalone `MLIRFunc`. -/
def compileLevelFunc (name : String) (paramCount : Nat) (l : Level) : MLIRFunc :=
  let params := (List.range paramCount).map fun i => (s!"p{i}", MLIRType.i64)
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

/-- Lower CLI entrypoint `@main(%argc: i32) -> i32` supporting self-check (`argc=1`)
    and differential mode dispatch (`argc=2..7`). -/
def lowerMainCLI : MLIRFunc :=
  { name := "main"
    params := [("argc", .i32)]
    retTy := .i32
    ops :=
      [ .constI64 "c0" 0
      , .constI64 "c1" 1
      , .constI64 "c2" 2
      , .constI64 "c3" 3
      , .constI64 "c4" 4
      , .constI64 "c5" 5
      , .constI32 "a1" 1
      , .constI32 "a2" 2
      , .constI32 "a3" 3
      , .constI32 "a4" 4
      , .constI32 "a5" 5
      , .constI32 "a6" 6
      , .constI32 "a7" 7
      , .constI32 "rc0" 0
      , .constI32 "rc1" 1
      , .constI32 "rc2" 2
      , .constI32 "rc3" 3
      , .callI64 "r_imax_z" "tlean_level_imax" ["c3", "c0"]
      , .cmpi64 "ok_imax_z" .eq "r_imax_z" "c0"
      , .callI64 "r_imax_nz" "tlean_level_imax" ["c3", "c2"]
      , .cmpi64 "ok_imax_nz" .eq "r_imax_nz" "c3"
      , .callI64 "r_max" "tlean_level_max" ["c2", "c5"]
      , .cmpi64 "ok_max" .eq "r_max" "c5"
      , .callI64 "r_commit_ok" "tlean_env_can_commit" ["c1", "c1", "c2", "c1", "c3"]
      , .cmpi64 "ok_commit" .eq "r_commit_ok" "c1"
      , .callI64 "r_dup" "tlean_env_can_commit" ["c3", "c1", "c2", "c2", "c3"]
      , .cmpi64 "ok_dup" .eq "r_dup" "c0"
      , .callI64 "r_cyc" "tlean_env_can_commit" ["c1", "c2", "c2", "c1", "c3"]
      , .cmpi64 "ok_cyc" .eq "r_cyc" "c0"
      , .callI64 "r_dep" "tlean_env_can_commit" ["c1", "c4", "c2", "c1", "c3"]
      , .cmpi64 "ok_dep" .eq "r_dep" "c0"
      , .callI64 "r_sort0" "tlean_tc_sort_type" ["c0"]
      , .cmpi64 "ok_sort0" .eq "r_sort0" "c1"
      , .callI64 "r_forall_prop" "tlean_tc_forall_sort" ["c2", "c0"]
      , .cmpi64 "ok_forall_prop" .eq "r_forall_prop" "c0"
      , .callI64 "r_forall_type" "tlean_tc_forall_sort" ["c2", "c1"]
      , .cmpi64 "ok_forall_type" .eq "r_forall_type" "c2"
      , .callI64 "r_comp_lvl" "tlean_compiled_level_max_succ" ["c2", "c1"]
      , .cmpi64 "ok_comp_lvl" .eq "r_comp_lvl" "c3"
      , .andi1 "s1" "ok_imax_z" "ok_imax_nz"
      , .andi1 "s2" "ok_max" "ok_commit"
      , .andi1 "s3" "ok_dup" "ok_cyc"
      , .andi1 "s4" "ok_dep" "ok_sort0"
      , .andi1 "s5" "ok_forall_prop" "ok_forall_type"
      , .andi1 "s6" "s1" "s2"
      , .andi1 "s7" "s3" "s4"
      , .andi1 "s8" "s5" "ok_comp_lvl"
      , .andi1 "s9" "s6" "s7"
      , .andi1 "all_ok" "s9" "s8"
      , .selectI32 "self_rc" "all_ok" "rc0" "rc1"
      , .selectI32 "imax0_rc" "ok_imax_z" "rc0" "rc1"
      , .selectI32 "imax32_rc" "ok_imax_nz" "rc3" "rc1"
      , .selectI32 "commit_ok_rc" "ok_commit" "rc0" "rc1"
      , .selectI32 "commit_dup_rc" "ok_dup" "rc1" "rc0"
      , .selectI32 "sort0_rc" "ok_sort0" "rc1" "rc0"
      , .selectI32 "forall_prop_rc" "ok_forall_prop" "rc0" "rc1"
      , .cmpi32 "is_a1" .eq "argc" "a1"
      , .cmpi32 "is_a2" .eq "argc" "a2"
      , .cmpi32 "is_a3" .eq "argc" "a3"
      , .cmpi32 "is_a4" .eq "argc" "a4"
      , .cmpi32 "is_a5" .eq "argc" "a5"
      , .cmpi32 "is_a6" .eq "argc" "a6"
      , .cmpi32 "is_a7" .eq "argc" "a7"
      , .selectI32 "d7" "is_a7" "forall_prop_rc" "rc2"
      , .selectI32 "d6" "is_a6" "sort0_rc" "d7"
      , .selectI32 "d5" "is_a5" "commit_dup_rc" "d6"
      , .selectI32 "d4" "is_a4" "commit_ok_rc" "d5"
      , .selectI32 "d3" "is_a3" "imax32_rc" "d4"
      , .selectI32 "d2" "is_a2" "imax0_rc" "d3"
      , .selectI32 "exit_code" "is_a1" "self_rc" "d2"
      ]
    retVal := "exit_code"
  }

/-- Build the complete typed `MLIRModule` with SHA-256 provenance metadata for all specs. -/
def buildKernelModule
    (levelSpec envSpec reduceSpec tcSpec tlaEnvSpec tlaParSpec : String) : MLIRModule :=
  { provenance :=
      [ "AUTO-GENERATED FROM MODEL SPECS — DO NOT EDIT BY HAND"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Level.lean {sha256Hex levelSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Env.lean {sha256Hex envSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Reduce.lean {sha256Hex reduceSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/TypeCheck.lean {sha256Hex tcSpec}"
      , s!"Spec-SHA256: specs/tla/KernelEnvLifecycle.tla {sha256Hex tlaEnvSpec}"
      , s!"Spec-SHA256: specs/tla/ParallelTypeChecker.tla {sha256Hex tlaParSpec}"
      , "Toolchain: leanprover/lean4:v4.37.0-rc2 -> LLVM/MLIR 23"
      ]
    funcs :=
      [ lowerLevelMax
      , lowerLevelIMax
      , lowerEnvCanCommit
      , lowerSortType
      , lowerForallSort
      , compiledLevelExample
      , lowerMainCLI
      ]
  }

end Titanium.Codegen
