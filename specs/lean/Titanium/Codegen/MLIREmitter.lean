import Titanium.Codegen.Lower
import Titanium.Codegen.SHA256
import Titanium.Codegen.KernelLower
import Titanium.Codegen.ExportLower
import Titanium.Codegen.NDJsonLower
import Titanium.Codegen.FlatNbELower
import Titanium.Codegen.SurfaceParseLower
import Titanium.Codegen.OleanLower
import Titanium.Codegen.SHA256Lower
import Titanium.Codegen.SelfHostParseLower
import Titanium.Codegen.SelfHostEvalLower
import Titanium.Codegen.V2CompiledLower

namespace Titanium.Codegen

/-- Build the complete typed `MLIRModule` with SHA-256 provenance metadata for all specs. -/
def buildKernelModule
    (levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec exprArenaSpec
     surfaceSpec tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec tlaRetentionSpec tlaStringPoolSpec tlaExtensionRegistrySpec tlaHoleContextSpec tlaExportSpec
     tlaNativeKernelSpec tlaSelfHostSpec tlaOleanSpec tlaElabSpec tlaHeadSpec tlaRewriteSpec tlaAliasSpec tlaLevelCellSpec tlaTypeMemoSpec ndFrontendSpec ndLowerSpec ndStreamSpec conversionSpec headBudgetSpec streamReleaseSpec magnitudeRunsSpec limbScratchSpec bitwiseGateSpec packedMagnitudesSpec spineReplaySpec memoRowsSpec rebuildProbeSpec literalSuffixSpec proofTrialSpec branchTrialSpec literalZeroSpec letTrialSpec nestedProductSpec relationBlockSpec symbolSlotsSpec declarationCopySpec boolClaimSpec ndBufferSpec exportHeapSpec exportLowerSpec nativeLowerSpec typedMLIRSpec selfHostEvalSpec flatNbESpec lazyClosureSpec nbeSpec whnfThunkSpec tlaClosureSpec tlaFlatNbESpec tlaLazyClosureSpec tlaNbEAcceptSpec tlaSegArenaV2Spec tlaWhnfThunkSpec tlaParCheckV2Spec : String) : MLIRModule :=
  { provenance :=
      [ "AUTO-GENERATED FROM MODEL SPECS - DO NOT EDIT BY HAND"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Level.lean {sha256Hex levelSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Expr.lean {sha256Hex exprSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Env.lean {sha256Hex envSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Reduce.lean {sha256Hex reduceSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/TypeCheck.lean {sha256Hex tcSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Inductive.lean {sha256Hex indSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/Bytecode.lean {sha256Hex bytecodeSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/ExprArena.lean {sha256Hex exprArenaSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Frontend/Surface.lean {sha256Hex surfaceSpec}"
      , s!"Spec-SHA256: specs/tla/KernelEnvLifecycle.tla {sha256Hex tlaEnvSpec}"
      , s!"Spec-SHA256: specs/tla/ParallelTypeChecker.tla {sha256Hex tlaParSpec}"
      , s!"Spec-SHA256: specs/tla/InductiveKernelSafety.tla {sha256Hex tlaIndSpec}"
      , s!"Spec-SHA256: specs/tla/ExprArenaSafety.tla {sha256Hex tlaArenaSpec}"
      , s!"Spec-SHA256: specs/tla/DeclRetention.tla {sha256Hex tlaRetentionSpec}"
      , s!"Spec-SHA256: specs/tla/StringPool.tla {sha256Hex tlaStringPoolSpec}"
      , s!"Spec-SHA256: specs/tla/ExtensionRegistry.tla {sha256Hex tlaExtensionRegistrySpec}"
      , s!"Spec-SHA256: specs/tla/HoleContext.tla {sha256Hex tlaHoleContextSpec}"
      , s!"Spec-SHA256: specs/tla/ExportCheckerSafety.tla {sha256Hex tlaExportSpec}"
      , s!"Spec-SHA256: specs/tla/NativeKernelSafety.tla {sha256Hex tlaNativeKernelSpec}"
      , s!"Spec-SHA256: specs/tla/SelfHostSafety.tla {sha256Hex tlaSelfHostSpec}"
      , s!"Spec-SHA256: specs/tla/OleanLoaderSafety.tla {sha256Hex tlaOleanSpec}"
      , s!"Spec-SHA256: specs/tla/ElaboratorSafety.tla {sha256Hex tlaElabSpec}"
      , s!"Spec-SHA256: specs/tla/InstanceHeadSafety.tla {sha256Hex tlaHeadSpec}"
      , s!"Spec-SHA256: specs/tla/RewriteIsolation.tla {sha256Hex tlaRewriteSpec}"
      , s!"Spec-SHA256: specs/tla/BindingAlias.tla {sha256Hex tlaAliasSpec}"
      , s!"Spec-SHA256: specs/tla/LevelListReuse.tla {sha256Hex tlaLevelCellSpec}"
      , s!"Spec-SHA256: specs/tla/TypeMemoLifetime.tla {sha256Hex tlaTypeMemoSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Frontend/NDJson.lean {sha256Hex ndFrontendSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Codegen/NDJsonLower.lean {sha256Hex ndLowerSpec}"
      , s!"Spec-SHA256: specs/tla/NDJsonStream.tla {sha256Hex ndStreamSpec}"
      , s!"Spec-SHA256: specs/tla/ConversionContext.tla {sha256Hex conversionSpec}"
      , s!"Spec-SHA256: specs/tla/HeadBudget.tla {sha256Hex headBudgetSpec}"
      , s!"Spec-SHA256: specs/tla/StreamRelease.tla {sha256Hex streamReleaseSpec}"
      , s!"Spec-SHA256: specs/tla/MagnitudeRuns.tla {sha256Hex magnitudeRunsSpec}"
      , s!"Spec-SHA256: specs/tla/LimbScratch.tla {sha256Hex limbScratchSpec}"
      , s!"Spec-SHA256: specs/tla/BitwiseGate.tla {sha256Hex bitwiseGateSpec}"
      , s!"Spec-SHA256: specs/tla/PackedMagnitudes.tla {sha256Hex packedMagnitudesSpec}"
      , s!"Spec-SHA256: specs/tla/SpineReplay.tla {sha256Hex spineReplaySpec}"
      , s!"Spec-SHA256: specs/tla/MemoRows.tla {sha256Hex memoRowsSpec}"
      , s!"Spec-SHA256: specs/tla/RebuildProbe.tla {sha256Hex rebuildProbeSpec}"
      , s!"Spec-SHA256: specs/tla/LiteralSuffix.tla {sha256Hex literalSuffixSpec}"
      , s!"Spec-SHA256: specs/tla/ProofTrial.tla {sha256Hex proofTrialSpec}"
      , s!"Spec-SHA256: specs/tla/BranchTrial.tla {sha256Hex branchTrialSpec}"
      , s!"Spec-SHA256: specs/tla/LiteralZero.tla {sha256Hex literalZeroSpec}"
      , s!"Spec-SHA256: specs/tla/LetTrial.tla {sha256Hex letTrialSpec}"
      , s!"Spec-SHA256: specs/tla/NestedProduct.tla {sha256Hex nestedProductSpec}"
      , s!"Spec-SHA256: specs/tla/RelationBlock.tla {sha256Hex relationBlockSpec}"
      , s!"Spec-SHA256: specs/tla/SymbolSlots.tla {sha256Hex symbolSlotsSpec}"
      , s!"Spec-SHA256: specs/tla/DeclarationCopy.tla {sha256Hex declarationCopySpec}"
      , s!"Spec-SHA256: specs/tla/BoolClaim.tla {sha256Hex boolClaimSpec}"
      , s!"Spec-SHA256: specs/tla/NDJsonBuffer.tla {sha256Hex ndBufferSpec}"
      , s!"Spec-SHA256: specs/tla/ExportHeap.tla {sha256Hex exportHeapSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Codegen/ExportLower.lean {sha256Hex exportLowerSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Codegen/KernelLower.lean {sha256Hex nativeLowerSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Codegen/MLIR.lean {sha256Hex typedMLIRSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Codegen/SelfHostEvalLower.lean {sha256Hex selfHostEvalSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/FlatNbE.lean {sha256Hex flatNbESpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/LazyClosure.lean {sha256Hex lazyClosureSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/NbE.lean {sha256Hex nbeSpec}"
      , s!"Spec-SHA256: specs/lean/Titanium/Kernel/WhnfThunk.lean {sha256Hex whnfThunkSpec}"
      , s!"Spec-SHA256: specs/tla/ClosureCheckerSafety.tla {sha256Hex tlaClosureSpec}"
      , s!"Spec-SHA256: specs/tla/FlatNbESafety.tla {sha256Hex tlaFlatNbESpec}"
      , s!"Spec-SHA256: specs/tla/LazyClosureSafety.tla {sha256Hex tlaLazyClosureSpec}"
      , s!"Spec-SHA256: specs/tla/NbEAcceptOnlySafety.tla {sha256Hex tlaNbEAcceptSpec}"
      , s!"Spec-SHA256: specs/tla/SegmentedArenaV2.tla {sha256Hex tlaSegArenaV2Spec}"
      , s!"Spec-SHA256: specs/tla/WhnfThunkSafety.tla {sha256Hex tlaWhnfThunkSpec}"
      , s!"Spec-SHA256: specs/tla/ParallelCheckV2.tla {sha256Hex tlaParCheckV2Spec}"
      , "Toolchain: leanprover/lean4:v4.37.0-rc2 -> LLVM/MLIR 23"
      ]
    globals := driverGlobals ++ ndJsonGlobals
    externs :=
      [ { name := "getchar", params := [], retTy := .i32 }
      , { name := "puts", params := [.ptr], retTy := .i32 }
      , { name := "strcmp", params := [.ptr, .ptr], retTy := .i32 }
      , { name := "fopen", params := [.ptr, .ptr], retTy := .ptr }
      , { name := "fgetc", params := [.ptr], retTy := .i32 }
      , { name := "fread", params := [.ptr, .i64, .i64, .ptr], retTy := .i64 }
      , { name := "fputc", params := [.i32, .ptr], retTy := .i32 }
      , { name := "ferror", params := [.ptr], retTy := .i32 }
      , { name := "fclose", params := [.ptr], retTy := .i32 }
      , { name := "uname", params := [.ptr], retTy := .i32 }
      , { name := "mmap", params := [.ptr, .i64, .i32, .i32, .i32, .i64], retTy := .ptr }
      , { name := "munmap", params := [.ptr, .i64], retTy := .i32 }
      , { name := "madvise", params := [.ptr, .i64, .i32], retTy := .i32 }
      , { name := "calloc", params := [.i64, .i64], retTy := .ptr }
      , { name := "malloc", params := [.i64], retTy := .ptr }
      , { name := "fseek", params := [.ptr, .i64, .i32], retTy := .i32 }
      , { name := "ftell", params := [.ptr], retTy := .i64 }
      , { name := "fileno", params := [.ptr], retTy := .i32 }
      , { name := "free", params := [.ptr], retTy := .void }
      , { name := "getenv", params := [.ptr], retTy := .ptr }
      , { name := "sysconf", params := [.i32], retTy := .i64 }
      , { name := "pthread_create", params := [.ptr, .ptr, .ptr, .ptr], retTy := .i32 }
      , { name := "pthread_join", params := [.i64, .ptr], retTy := .i32 }
      , { name := "pthread_attr_init", params := [.ptr], retTy := .i32 }
      , { name := "pthread_attr_setstacksize", params := [.ptr, .i64], retTy := .i32 }
      , { name := "pthread_attr_destroy", params := [.ptr], retTy := .i32 }
      ]
    funcs :=
      [ lowerLevelMax
      , lowerLevelIMax
      , lowerEnvCanCommit
      , lowerSortType
      , lowerForallSort
      , compiledLevelExample
      , lowerAllowLargeElim
      , lowerProofIrrelRule
      , lowerBytecodeVM
      , lowerBytecodeFileVM
      , lowerExprArenaChecker
      , lowerExprArenaFileChecker
      , lowerExportFileChecker
      , lowerExportStdinChecker
      , lowerCliCheckLeanArgs
      , lowerMainCLI
      ] ++ kernelLowerFuncs ++ exportLowerFuncs ++ ndJsonFuncs ++ flatNbELowerFuncs ++ surfaceLowerFuncs ++ sha256LowerFuncs ++ selfHostParseLowerFuncs ++ selfHostEvalLowerFuncs ++ oleanLowerFuncs ++ v2CompiledFuncs
  }

/-- Emit deterministic MLIR lowered from typed AST & verified Lean 4 / TLA+ specs. -/
def emitKernelMLIR
    (levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec exprArenaSpec
     surfaceSpec tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec tlaRetentionSpec tlaStringPoolSpec tlaExtensionRegistrySpec tlaHoleContextSpec tlaExportSpec
     tlaNativeKernelSpec tlaSelfHostSpec tlaOleanSpec tlaElabSpec tlaHeadSpec tlaRewriteSpec tlaAliasSpec tlaLevelCellSpec tlaTypeMemoSpec ndFrontendSpec ndLowerSpec ndStreamSpec conversionSpec headBudgetSpec streamReleaseSpec magnitudeRunsSpec limbScratchSpec bitwiseGateSpec packedMagnitudesSpec spineReplaySpec memoRowsSpec rebuildProbeSpec literalSuffixSpec proofTrialSpec branchTrialSpec literalZeroSpec letTrialSpec nestedProductSpec relationBlockSpec symbolSlotsSpec declarationCopySpec boolClaimSpec ndBufferSpec exportHeapSpec exportLowerSpec nativeLowerSpec typedMLIRSpec selfHostEvalSpec flatNbESpec lazyClosureSpec nbeSpec whnfThunkSpec tlaClosureSpec tlaFlatNbESpec tlaLazyClosureSpec tlaNbEAcceptSpec tlaSegArenaV2Spec tlaWhnfThunkSpec tlaParCheckV2Spec : String) : String :=
  printModule (buildKernelModule levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec
    exprArenaSpec surfaceSpec tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec tlaRetentionSpec tlaStringPoolSpec tlaExtensionRegistrySpec tlaHoleContextSpec tlaExportSpec
    tlaNativeKernelSpec tlaSelfHostSpec tlaOleanSpec tlaElabSpec tlaHeadSpec tlaRewriteSpec tlaAliasSpec tlaLevelCellSpec tlaTypeMemoSpec ndFrontendSpec ndLowerSpec ndStreamSpec conversionSpec headBudgetSpec streamReleaseSpec magnitudeRunsSpec limbScratchSpec bitwiseGateSpec packedMagnitudesSpec spineReplaySpec memoRowsSpec rebuildProbeSpec literalSuffixSpec proofTrialSpec branchTrialSpec literalZeroSpec letTrialSpec nestedProductSpec relationBlockSpec symbolSlotsSpec declarationCopySpec boolClaimSpec ndBufferSpec exportHeapSpec exportLowerSpec nativeLowerSpec typedMLIRSpec selfHostEvalSpec flatNbESpec lazyClosureSpec nbeSpec whnfThunkSpec tlaClosureSpec tlaFlatNbESpec tlaLazyClosureSpec tlaNbEAcceptSpec tlaSegArenaV2Spec tlaWhnfThunkSpec tlaParCheckV2Spec)

end Titanium.Codegen
