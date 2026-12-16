import Titanium.Codegen.MLIREmitter

/-- Stage-0 deterministic MLIR emitter entrypoint (run from repository root). -/
def main (_args : List String) : IO UInt32 := do
  let levelSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Level.lean"
  let envSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Env.lean"
  let tlaSpec ← IO.FS.readFile "specs/tla/KernelEnvLifecycle.tla"
  let mlir := Titanium.Codegen.emitKernelMLIR levelSpec envSpec tlaSpec
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/tlean_kernel.mlir" mlir
  IO.println s!"[tlean-emit] Wrote generated/tlean_kernel.mlir (FNV64={Titanium.Codegen.specDigest levelSpec envSpec tlaSpec})"
  pure 0
