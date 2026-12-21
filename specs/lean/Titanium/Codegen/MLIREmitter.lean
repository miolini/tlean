import Titanium.Codegen.Lower

namespace Titanium.Codegen

/-- Emit deterministic MLIR lowered from typed AST & verified Lean 4 / TLA+ specs. -/
def emitKernelMLIR
    (levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec exprArenaSpec
     surfaceSpec tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec tlaRetentionSpec tlaStringPoolSpec tlaExtensionRegistrySpec tlaHoleContextSpec tlaExportSpec
     tlaNativeKernelSpec tlaSelfHostSpec tlaOleanSpec tlaElabSpec : String) : String :=
  printModule (buildKernelModule levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec
    exprArenaSpec surfaceSpec tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec tlaRetentionSpec tlaStringPoolSpec tlaExtensionRegistrySpec tlaHoleContextSpec tlaExportSpec
    tlaNativeKernelSpec tlaSelfHostSpec tlaOleanSpec tlaElabSpec)

end Titanium.Codegen
