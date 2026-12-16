import Titanium.Codegen.MLIREmitter
import Titanium.Kernel.Bytecode

private def writeBytecodeFile (path : System.FilePath)
    (prog : List Titanium.Kernel.Bytecode.Instr) (expectedRc : Nat) : IO Unit := do
  let bytes := Titanium.Kernel.Bytecode.encodeProgram prog
  let actualRc := Titanium.Kernel.Bytecode.runBytecodeBytes bytes
  if actualRc != expectedRc then
    throw <| IO.userError s!"[tlean-emit] FATAL: Bytecode self-check failed for {path} (got {actualRc}, expected {expectedRc})"
  IO.FS.writeBinFile path (ByteArray.mk (bytes.map (fun n => n.toUInt8)).toArray)

/-- Stage-0 deterministic MLIR emitter entrypoint (run from repository root). -/
def main (_args : List String) : IO UInt32 := do
  let emptyHash := Titanium.Codegen.sha256Hex ""
  let abcHash := Titanium.Codegen.sha256Hex "abc"
  if emptyHash != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ||
     abcHash != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    IO.eprintln "[tlean-emit] FATAL: SHA-256 self-test failed!"
    return 1
  let levelSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Level.lean"
  let exprSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Expr.lean"
  let envSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Env.lean"
  let reduceSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Reduce.lean"
  let tcSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/TypeCheck.lean"
  let indSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Inductive.lean"
  let bytecodeSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Bytecode.lean"
  let exprArenaSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/ExprArena.lean"
  let tlaEnvSpec ← IO.FS.readFile "specs/tla/KernelEnvLifecycle.tla"
  let tlaParSpec ← IO.FS.readFile "specs/tla/ParallelTypeChecker.tla"
  let tlaIndSpec ← IO.FS.readFile "specs/tla/InductiveKernelSafety.tla"
  let tlaArenaSpec ← IO.FS.readFile "specs/tla/ExprArenaSafety.tla"
  let mlir := Titanium.Codegen.emitKernelMLIR
    levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec exprArenaSpec
    tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec
  IO.FS.createDirAll "generated/tests"
  IO.FS.writeFile "generated/tlean_kernel.mlir" mlir
  writeBytecodeFile "generated/tests/valid_level_imax.tkbc" Titanium.Kernel.Bytecode.progValidLevelIMax 0
  writeBytecodeFile "generated/tests/valid_env_ind.tkbc" Titanium.Kernel.Bytecode.progValidEnvAndInd 0
  writeBytecodeFile "generated/tests/valid_proof_irrel.tkbc" Titanium.Kernel.Bytecode.progValidProofIrrel 0
  writeBytecodeFile "generated/tests/reject_dup_commit.tkbc" Titanium.Kernel.Bytecode.progRejectDupCommit 1
  writeBytecodeFile "generated/tests/reject_unsound_large_elim.tkbc" Titanium.Kernel.Bytecode.progRejectUnsoundLargeElim 1
  writeBytecodeFile "generated/tests/reject_stack_underflow.tkbc" Titanium.Kernel.Bytecode.progRejectStackUnderflow 1
  IO.println s!"[tlean-emit] Wrote generated/tlean_kernel.mlir + 6 .tkbc tests (Level.lean={Titanium.Codegen.sha256Hex levelSpec})"
  pure 0