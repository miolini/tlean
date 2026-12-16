import Titanium.Codegen.MLIREmitter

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
  let tlaEnvSpec ← IO.FS.readFile "specs/tla/KernelEnvLifecycle.tla"
  let tlaParSpec ← IO.FS.readFile "specs/tla/ParallelTypeChecker.tla"
  let tlaIndSpec ← IO.FS.readFile "specs/tla/InductiveKernelSafety.tla"
  let mlir := Titanium.Codegen.emitKernelMLIR
    levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec tlaEnvSpec tlaParSpec tlaIndSpec
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/tlean_kernel.mlir" mlir
  IO.println s!"[tlean-emit] Wrote generated/tlean_kernel.mlir (Level.lean={Titanium.Codegen.sha256Hex levelSpec})"
  pure 0
