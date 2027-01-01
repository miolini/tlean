import Titanium.Codegen.MLIREmitter
import Titanium.Kernel.Bytecode
import Titanium.Kernel.ExprArena
import Titanium.Frontend.Export
import Titanium.Frontend.Surface

private def writeBytecodeFile (path : System.FilePath)
    (prog : List Titanium.Kernel.Bytecode.Instr) (expectedRc : Nat) : IO Unit := do
  let bytes := Titanium.Kernel.Bytecode.encodeProgram prog
  let actualRc := Titanium.Kernel.Bytecode.runBytecodeBytes bytes
  if actualRc != expectedRc then
    throw <| IO.userError s!"[tlean-emit] FATAL: Bytecode self-check failed for {path} (got {actualRc}, expected {expectedRc})"
  IO.FS.writeBinFile path (ByteArray.mk (bytes.map (fun n => n.toUInt8)).toArray)

private def writeArenaFile (path : System.FilePath)
    (prog : List Titanium.Kernel.ExprArena.ArenaInstr) (expectedRc : Nat) : IO Unit := do
  let bytes := Titanium.Kernel.ExprArena.encodeArenaProgram prog
  let actualRc := Titanium.Kernel.ExprArena.runArenaBytes bytes
  if actualRc != expectedRc then
    throw <| IO.userError s!"[tlean-emit] FATAL: ExprArena self-check failed for {path} (got {actualRc}, expected {expectedRc})"
  IO.FS.writeBinFile path (ByteArray.mk (bytes.map (fun n => n.toUInt8)).toArray)

private def verifyExportFixture (path : System.FilePath) (expectedRc : Nat) : IO Unit := do
  let txt ← IO.FS.readFile path
  let actualRc :=
    match Titanium.Frontend.Export.checkExportChars 20 txt.toList with
    | .ok _ => 0
    | .error _ => 1
  if actualRc != expectedRc then
    throw <| IO.userError s!"[tlean-emit] FATAL: Export.checkExportChars mismatch for {path} (got {actualRc}, expected {expectedRc})"

private def verifyLeanFixture (path : System.FilePath) (expectedRc : Nat) : IO Unit := do
  let txt ← IO.FS.readFile path
  let bytes := txt.toUTF8.toList.map UInt8.toNat
  let actualRc := if Titanium.Frontend.checkLeanSource bytes then 0 else 1
  if actualRc != expectedRc then
    throw <| IO.userError s!"[tlean-emit] FATAL: Frontend.checkLeanSource mismatch for {path} (got {actualRc}, expected {expectedRc})"

/-- Stage-0 deterministic MLIR emitter entrypoint (run from repository root). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-export-spec", path] =>
    let txt ← IO.FS.readFile path
    match Titanium.Frontend.Export.checkExportChars 40 txt.toList with
    | .ok _ => return 0
    | .error msg =>
      IO.eprintln s!"[tlean-emit] export-spec rejected: {msg}"
      return 1
  | _ => pure ()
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
  let surfaceSpec ← IO.FS.readFile "specs/lean/Titanium/Frontend/Surface.lean"
  let tlaEnvSpec ← IO.FS.readFile "specs/tla/KernelEnvLifecycle.tla"
  let tlaParSpec ← IO.FS.readFile "specs/tla/ParallelTypeChecker.tla"
  let tlaIndSpec ← IO.FS.readFile "specs/tla/InductiveKernelSafety.tla"
  let tlaArenaSpec ← IO.FS.readFile "specs/tla/ExprArenaSafety.tla"
  let tlaRetentionSpec ← IO.FS.readFile "specs/tla/DeclRetention.tla"
  let tlaStringPoolSpec ← IO.FS.readFile "specs/tla/StringPool.tla"
  let tlaExtensionRegistrySpec ← IO.FS.readFile "specs/tla/ExtensionRegistry.tla"
  let tlaHoleContextSpec ← IO.FS.readFile "specs/tla/HoleContext.tla"
  let tlaExportSpec ← IO.FS.readFile "specs/tla/ExportCheckerSafety.tla"
  let tlaNativeKernelSpec ← IO.FS.readFile "specs/tla/NativeKernelSafety.tla"
  let tlaSelfHostSpec ← IO.FS.readFile "specs/tla/SelfHostSafety.tla"
  let tlaOleanSpec ← IO.FS.readFile "specs/tla/OleanLoaderSafety.tla"
  let tlaElabSpec ← IO.FS.readFile "specs/tla/ElaboratorSafety.tla"
  let tlaHeadSpec ← IO.FS.readFile "specs/tla/InstanceHeadSafety.tla"
  let tlaRewriteSpec ← IO.FS.readFile "specs/tla/RewriteIsolation.tla"
  let tlaAliasSpec ← IO.FS.readFile "specs/tla/BindingAlias.tla"
  let tlaLevelCellSpec ← IO.FS.readFile "specs/tla/LevelListReuse.tla"
  let tlaTypeMemoSpec ← IO.FS.readFile "specs/tla/TypeMemoLifetime.tla"
  let ndFrontendSpec ← IO.FS.readFile "specs/lean/Titanium/Frontend/NDJson.lean"
  let ndLowerSpec ← IO.FS.readFile "specs/lean/Titanium/Codegen/NDJsonLower.lean"
  let ndStreamSpec ← IO.FS.readFile "specs/tla/NDJsonStream.tla"
  let conversionSpec ← IO.FS.readFile "specs/tla/ConversionContext.tla"
  let headBudgetSpec ← IO.FS.readFile "specs/tla/HeadBudget.tla"
  let streamReleaseSpec ← IO.FS.readFile "specs/tla/StreamRelease.tla"
  let magnitudeRunsSpec ← IO.FS.readFile "specs/tla/MagnitudeRuns.tla"
  let limbScratchSpec ← IO.FS.readFile "specs/tla/LimbScratch.tla"
  let bitwiseGateSpec ← IO.FS.readFile "specs/tla/BitwiseGate.tla"
  let packedMagnitudesSpec ← IO.FS.readFile "specs/tla/PackedMagnitudes.tla"
  let spineReplaySpec ← IO.FS.readFile "specs/tla/SpineReplay.tla"
  let memoRowsSpec ← IO.FS.readFile "specs/tla/MemoRows.tla"
  let rebuildProbeSpec ← IO.FS.readFile "specs/tla/RebuildProbe.tla"
  let literalSuffixSpec ← IO.FS.readFile "specs/tla/LiteralSuffix.tla"
  let proofTrialSpec ← IO.FS.readFile "specs/tla/ProofTrial.tla"
  let branchTrialSpec ← IO.FS.readFile "specs/tla/BranchTrial.tla"
  let literalZeroSpec ← IO.FS.readFile "specs/tla/LiteralZero.tla"
  let letTrialSpec ← IO.FS.readFile "specs/tla/LetTrial.tla"
  let nestedProductSpec ← IO.FS.readFile "specs/tla/NestedProduct.tla"
  let relationBlockSpec ← IO.FS.readFile "specs/tla/RelationBlock.tla"
  let symbolSlotsSpec ← IO.FS.readFile "specs/tla/SymbolSlots.tla"
  let declarationCopySpec ← IO.FS.readFile "specs/tla/DeclarationCopy.tla"
  let boolClaimSpec ← IO.FS.readFile "specs/tla/BoolClaim.tla"
  let ndBufferSpec ← IO.FS.readFile "specs/tla/NDJsonBuffer.tla"
  let exportHeapSpec ← IO.FS.readFile "specs/tla/ExportHeap.tla"
  let exportLowerSpec ← IO.FS.readFile "specs/lean/Titanium/Codegen/ExportLower.lean"
  let nativeLowerSpec ← IO.FS.readFile "specs/lean/Titanium/Codegen/KernelLower.lean"
  let typedMLIRSpec ← IO.FS.readFile "specs/lean/Titanium/Codegen/MLIR.lean"
  let selfHostEvalSpec ← IO.FS.readFile "specs/lean/Titanium/Codegen/SelfHostEvalLower.lean"
  let flatNbESpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/FlatNbE.lean"
  let lazyClosureSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/LazyClosure.lean"
  let nbeSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/NbE.lean"
  let whnfThunkSpec ← IO.FS.readFile "specs/lean/Titanium/Kernel/WhnfThunk.lean"
  let tlaClosureSpec ← IO.FS.readFile "specs/tla/ClosureCheckerSafety.tla"
  let tlaFlatNbESpec ← IO.FS.readFile "specs/tla/FlatNbESafety.tla"
  let tlaLazyClosureSpec ← IO.FS.readFile "specs/tla/LazyClosureSafety.tla"
  let tlaNbEAcceptSpec ← IO.FS.readFile "specs/tla/NbEAcceptOnlySafety.tla"
  let tlaSegArenaV2Spec ← IO.FS.readFile "specs/tla/SegmentedArenaV2.tla"
  let tlaWhnfThunkSpec ← IO.FS.readFile "specs/tla/WhnfThunkSafety.tla"
  let tlaParCheckV2Spec ← IO.FS.readFile "specs/tla/ParallelCheckV2.tla"
  let mlir := Titanium.Codegen.emitKernelMLIR
    levelSpec exprSpec envSpec reduceSpec tcSpec indSpec bytecodeSpec exprArenaSpec
    surfaceSpec tlaEnvSpec tlaParSpec tlaIndSpec tlaArenaSpec tlaRetentionSpec tlaStringPoolSpec tlaExtensionRegistrySpec tlaHoleContextSpec tlaExportSpec
    tlaNativeKernelSpec tlaSelfHostSpec tlaOleanSpec tlaElabSpec tlaHeadSpec tlaRewriteSpec tlaAliasSpec tlaLevelCellSpec tlaTypeMemoSpec ndFrontendSpec ndLowerSpec ndStreamSpec conversionSpec headBudgetSpec streamReleaseSpec magnitudeRunsSpec limbScratchSpec bitwiseGateSpec packedMagnitudesSpec spineReplaySpec memoRowsSpec rebuildProbeSpec literalSuffixSpec proofTrialSpec branchTrialSpec literalZeroSpec letTrialSpec nestedProductSpec relationBlockSpec symbolSlotsSpec declarationCopySpec boolClaimSpec ndBufferSpec exportHeapSpec exportLowerSpec nativeLowerSpec typedMLIRSpec selfHostEvalSpec flatNbESpec lazyClosureSpec nbeSpec whnfThunkSpec tlaClosureSpec tlaFlatNbESpec tlaLazyClosureSpec tlaNbEAcceptSpec tlaSegArenaV2Spec tlaWhnfThunkSpec tlaParCheckV2Spec
  IO.FS.createDirAll "generated/tests"
  IO.FS.writeFile "generated/tlean_kernel.mlir" mlir
  writeBytecodeFile "generated/tests/valid_level_imax.tkbc" Titanium.Kernel.Bytecode.progValidLevelIMax 0
  writeBytecodeFile "generated/tests/valid_env_ind.tkbc" Titanium.Kernel.Bytecode.progValidEnvAndInd 0
  writeBytecodeFile "generated/tests/valid_proof_irrel.tkbc" Titanium.Kernel.Bytecode.progValidProofIrrel 0
  writeBytecodeFile "generated/tests/reject_dup_commit.tkbc" Titanium.Kernel.Bytecode.progRejectDupCommit 1
  writeBytecodeFile "generated/tests/reject_unsound_large_elim.tkbc" Titanium.Kernel.Bytecode.progRejectUnsoundLargeElim 1
  writeBytecodeFile "generated/tests/reject_stack_underflow.tkbc" Titanium.Kernel.Bytecode.progRejectStackUnderflow 1
  writeArenaFile "generated/tests/arena_sort0.tebc" Titanium.Kernel.ExprArena.progArenaSort0 0
  writeArenaFile "generated/tests/arena_impred_prop.tebc" Titanium.Kernel.ExprArena.progArenaImpredProp 0
  writeArenaFile "generated/tests/arena_beta_id.tebc" Titanium.Kernel.ExprArena.progArenaBetaId 0
  writeArenaFile "generated/tests/arena_zeta_let.tebc" Titanium.Kernel.ExprArena.progArenaZetaLet 0
  writeArenaFile "generated/tests/arena_reject_non_fn_app.tebc" Titanium.Kernel.ExprArena.progArenaRejectNonFnApp 1
  writeArenaFile "generated/tests/arena_reject_dom_mismatch.tebc" Titanium.Kernel.ExprArena.progArenaRejectDomMismatch 1
  writeArenaFile "generated/tests/arena_reject_unbound_bvar.tebc" Titanium.Kernel.ExprArena.progArenaRejectUnboundBVar 1
  writeArenaFile "generated/tests/arena_whnf_dom_beta.tebc" Titanium.Kernel.ExprArena.progArenaWhnfDomBeta 0
  writeArenaFile "generated/tests/arena_const_app.tebc" Titanium.Kernel.ExprArena.progArenaConstApp 0
  writeArenaFile "generated/tests/arena_reject_binder_forge.tebc" Titanium.Kernel.ExprArena.progArenaRejectBinderForge 1
  writeArenaFile "generated/tests/arena_reject_escaped_bvar.tebc" Titanium.Kernel.ExprArena.progArenaRejectEscapedBVar 1
  writeArenaFile "generated/tests/arena_curried_const.tebc" Titanium.Kernel.ExprArena.progArenaCurriedConst 0
  writeArenaFile "generated/tests/arena_reject_curried_forge.tebc" Titanium.Kernel.ExprArena.progArenaRejectCurriedForge 1
  writeArenaFile "generated/tests/arena_higher_order.tebc" Titanium.Kernel.ExprArena.progArenaHigherOrder 0
  writeArenaFile "generated/tests/arena_reject_higher_order_mismatch.tebc" Titanium.Kernel.ExprArena.progArenaRejectHigherOrderMismatch 1
  writeArenaFile "generated/tests/arena_dep_app.tebc" Titanium.Kernel.ExprArena.progArenaDepApp 0
  writeArenaFile "generated/tests/arena_check_has_type.tebc" Titanium.Kernel.ExprArena.progArenaCheckHasType 0
  writeArenaFile "generated/tests/arena_reject_check_has_type.tebc" Titanium.Kernel.ExprArena.progArenaRejectCheckHasType 1
  match Titanium.Frontend.Export.compileExportCharsToTeBc Titanium.Frontend.Export.exportValidPropId.toList with
  | none =>
    throw <| IO.userError "[tlean-emit] FATAL: failed to compile exportValidPropId to TEBC"
  | some expProg =>
    writeArenaFile "generated/tests/export_prop_id.tebc" expProg 0
  match Titanium.Frontend.Export.compileExportCharsToTeBc Titanium.Frontend.Export.exportValidConstApp.toList with
  | none =>
    throw <| IO.userError "[tlean-emit] FATAL: failed to compile exportValidConstApp to TEBC"
  | some expProg =>
    writeArenaFile "generated/tests/export_const_app.tebc" expProg 0
  match Titanium.Frontend.Export.compileExportCharsToTeBc Titanium.Frontend.Export.exportRejectIllTypedDef.toList with
  | none =>
    throw <| IO.userError "[tlean-emit] FATAL: failed to compile exportRejectIllTypedDef to TEBC"
  | some expProg =>
    writeArenaFile "generated/tests/export_reject_ill_typed_def.tebc" expProg 1
  verifyExportFixture "tests/export/valid_univ_def.export" 0
  verifyExportFixture "tests/export/valid_const_app.export" 0
  verifyExportFixture "tests/export/valid_prop_id.export" 0
  verifyExportFixture "tests/export/valid_zeta_let.export" 0
  verifyExportFixture "tests/export/valid_lean4_bi_ni.export" 0
  verifyExportFixture "tests/export/valid_dep_pi_app.export" 0
  verifyExportFixture "tests/export/reject_ill_typed_def.export" 1
  verifyExportFixture "tests/export/reject_unbound_const.export" 1
  verifyExportFixture "tests/export/reject_overwrite_expr.export" 1
  verifyExportFixture "tests/export/reject_dot_bypass.export" 1
  verifyExportFixture "tests/export/reject_garbage_char.export" 1
  verifyExportFixture "tests/export/reject_ill_typed_lam.export" 1
  verifyExportFixture "tests/export/reject_dangling_bvar.export" 1
  verifyExportFixture "tests/export/reject_ec_univ_args.export" 1
  verifyExportFixture "tests/export/reject_bad_tag_pos.export" 1
  verifyExportFixture "tests/export/reject_ver_extra_tok.export" 1
  verifyExportFixture "tests/export/valid_quot.export" 0
  verifyExportFixture "tests/export/reject_dup_quot.export" 1
  verifyExportFixture "tests/export/valid_k_and_poly_id.export" 0
  verifyExportFixture "tests/export/valid_crlf.export" 0
  verifyExportFixture "tests/export/valid_no_trailing_nl.export" 0
  verifyExportFixture "tests/export/reject_k_wrong_type.export" 1
  verifyExportFixture "tests/export/reject_poly_id_wrong_ret.export" 1
  verifyExportFixture "tests/export/reject_open_lam_bv1_def.export" 1
  verifyExportFixture "tests/export/reject_open_dep_pi_ax.export" 1
  verifyExportFixture "tests/export/reject_empty.export" 1
  verifyExportFixture "tests/export/valid_univ_poly.export" 0
  verifyExportFixture "tests/export/valid_delta_alias.export" 0
  verifyExportFixture "tests/export/valid_ind_bool_nat_lit.export" 0
  verifyExportFixture "tests/export/valid_struct_proj.export" 0
  verifyExportFixture "tests/export/reject_univ_arity_missing.export" 1
  verifyExportFixture "tests/export/reject_non_positive_ind.export" 1
  verifyExportFixture "tests/export/reject_proj_oob.export" 1
  verifyExportFixture "tests/export/reject_proj_prop_to_type.export" 1
  verifyExportFixture "tests/export/reject_nat_lit_undeclared.export" 1
  verifyExportFixture "tests/export/valid_multi_binder_beta.export" 0
  verifyExportFixture "tests/export/valid_poly_option_ind.export" 0
  verifyExportFixture "tests/export/valid_proof_irrel_def.export" 0
  verifyExportFixture "tests/export/valid_multi_univ_uv.export" 0
  verifyExportFixture "tests/export/reject_nested_neg_ind.export" 1
  verifyExportFixture "tests/export/reject_bad_beta_def.export" 1
  verifyExportFixture "tests/export/valid_rec_iota.export" 0
  verifyExportFixture "tests/export/valid_recursive_nat.export" 0
  verifyExportFixture "tests/export/reject_wrong_ind_result.export" 1
  verifyExportFixture "tests/export/reject_rec_bad_ctor.export" 1
  verifyLeanFixture "tests/positive/kernel_typecheck.lean" 0
  verifyLeanFixture "tests/positive/inductive_and_prop_irrel.lean" 0
  verifyLeanFixture "tests/positive/level_and_env.lean" 0
  verifyLeanFixture "tests/positive/surface_parity.lean" 0
  verifyLeanFixture "tests/negative/ill_typed_app.lean" 1
  verifyLeanFixture "tests/negative/bad_prop_large_elim.lean" 1
  verifyLeanFixture "tests/negative/bad_positivity_and_elim.lean" 1
  verifyLeanFixture "tests/negative/bad_universe_and_dup.lean" 1
  verifyLeanFixture "tests/negative/bad_tactic_and_if.lean" 1
  IO.println s!"[tlean-emit] Wrote generated/tlean_kernel.mlir + 6 .tkbc + 21 .tebc tests + verified 45 .export + 9 .lean parity checks (Level.lean={Titanium.Codegen.sha256Hex levelSpec})"
  pure 0
