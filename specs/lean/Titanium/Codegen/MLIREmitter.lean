import Titanium.Codegen.Lower

namespace Titanium.Codegen

/-- Emit deterministic MLIR lowered from typed AST & verified Lean 4 / TLA+ specs. -/
def emitKernelMLIR
    (levelSpec envSpec reduceSpec tcSpec tlaEnvSpec tlaParSpec : String) : String :=
  printModule (buildKernelModule levelSpec envSpec reduceSpec tcSpec tlaEnvSpec tlaParSpec)

end Titanium.Codegen
