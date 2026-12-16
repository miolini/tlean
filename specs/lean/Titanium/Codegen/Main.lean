import Titanium.Codegen.MLIREmitter

/-- Stage-0 deterministic MLIR emitter entrypoint (run from repository root). -/
def main (_args : List String) : IO UInt32 := do
  -- FIPS 180-4 SHA-256 self-test before emitting
  let emptyHash := Titanium.Codegen.sha256Hex ""
  let abcHash := Titanium.Codegen.sha256Hex "abc"
  if emptyHash != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ||
     abcHash != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    IO.eprintln "[tlean-emit] FATAL: SHA-256 self-test failed!"
    return 1
  let levelSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Level.lean"
  let envSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/Env.lean"
  let tlaSpec ← IO.FS.readFile "specs/tla/KernelEnvLifecycle.tla"
  let mlir := Titanium.Codegen.emitKernelMLIR levelSpec envSpec tlaSpec
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/tlean_kernel.mlir" mlir
  IO.println s!"[tlean-emit] Wrote generated/tlean_kernel.mlir (Level.lean={Titanium.Codegen.sha256Hex levelSpec})"
  pure 0
