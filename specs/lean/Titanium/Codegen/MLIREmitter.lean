import Titanium.Codegen.Lower

namespace Titanium.Codegen

/-- Emit deterministic MLIR lowered from typed AST & verified Lean 4 / TLA+ specs. -/
def emitKernelMLIR
    (levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec
     tlaEnvSpec tlaParSpec tlaIndSpec : String) : String :=
  printModule (buildKernelModule levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec
    tlaEnvSpec tlaParSpec tlaIndSpec)

end Titanium.Codegen
