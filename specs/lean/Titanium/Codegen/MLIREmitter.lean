import Titanium.Codegen.Lower

namespace Titanium.Codegen

/-- Emit deterministic MLIR lowered from typed AST & verified Lean 4 / TLA+ specs. -/
def emitKernelMLIR (levelSpec envSpec tlaSpec : String) : String :=
  printModule (buildKernelModule levelSpec envSpec tlaSpec)

end Titanium.Codegen
