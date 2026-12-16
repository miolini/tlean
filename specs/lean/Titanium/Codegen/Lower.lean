import Titanium.Codegen.MLIR
import Titanium.Codegen.SHA256

namespace Titanium.Codegen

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

/-- Lower CLI entrypoint `@main(%argc: i32) -> i32` supporting self-check (`argc=1`)
    and differential mode dispatch (`argc=2..5`). -/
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
      , .andi1 "s1" "ok_imax_z" "ok_imax_nz"
      , .andi1 "s2" "ok_max" "ok_commit"
      , .andi1 "s3" "ok_dup" "ok_cyc"
      , .andi1 "s4" "s1" "s2"
      , .andi1 "s5" "s3" "ok_dep"
      , .andi1 "all_ok" "s4" "s5"
      , .selectI32 "self_rc" "all_ok" "rc0" "rc1"
      , .selectI32 "imax0_rc" "ok_imax_z" "rc0" "rc1"
      , .selectI32 "imax32_rc" "ok_imax_nz" "rc3" "rc1"
      , .selectI32 "commit_ok_rc" "ok_commit" "rc0" "rc1"
      , .selectI32 "commit_dup_rc" "ok_dup" "rc1" "rc0"
      , .cmpi32 "is_a1" .eq "argc" "a1"
      , .cmpi32 "is_a2" .eq "argc" "a2"
      , .cmpi32 "is_a3" .eq "argc" "a3"
      , .cmpi32 "is_a4" .eq "argc" "a4"
      , .cmpi32 "is_a5" .eq "argc" "a5"
      , .selectI32 "d5" "is_a5" "commit_dup_rc" "rc2"
      , .selectI32 "d4" "is_a4" "commit_ok_rc" "d5"
      , .selectI32 "d3" "is_a3" "imax32_rc" "d4"
      , .selectI32 "d2" "is_a2" "imax0_rc" "d3"
      , .selectI32 "exit_code" "is_a1" "self_rc" "d2"
      ]
    retVal := "exit_code"
  }

/-- Build the complete typed `MLIRModule` with SHA-256 provenance metadata. -/
def buildKernelModule (levelSpec envSpec tlaSpec : String) : MLIRModule :=
  let hLevel := sha256Hex levelSpec
  let hEnv := sha256Hex envSpec
  let hTla := sha256Hex tlaSpec
  { provenance :=
      [ "AUTO-GENERATED FROM MODEL SPECS — DO NOT EDIT BY HAND"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Level.lean {hLevel}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Env.lean {hEnv}"
      , s!"Spec-SHA256: specs/tla/KernelEnvLifecycle.tla {hTla}"
      , "Toolchain: leanprover/lean4:v4.37.0-rc2 -> LLVM/MLIR 23"
      ]
    funcs :=
      [ lowerLevelMax
      , lowerLevelIMax
      , lowerEnvCanCommit
      , lowerMainCLI
      ]
  }

end Titanium.Codegen
