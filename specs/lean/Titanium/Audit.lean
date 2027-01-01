import Lean
import Titanium.Kernel.Level
import Titanium.Kernel.Expr
import Titanium.Kernel.Env
import Titanium.Kernel.Reduce
import Titanium.Kernel.TypeCheck
import Titanium.Kernel.Inductive
import Titanium.Kernel.Bytecode
import Titanium.Kernel.ExprArena
import Titanium.Kernel.NbE
import Titanium.Metatheory.LevelSoundness
import Titanium.Metatheory.ReduceSoundness
import Titanium.Metatheory.InductiveSoundness
import Titanium.Metatheory.BytecodeSoundness
import Titanium.Metatheory.ExprArenaSoundness
import Titanium.Metatheory.NbESoundness
import Titanium.Metatheory.CodegenSoundness
import Titanium.Metatheory.CodegenArenaSoundness
import Titanium.Metatheory.CodegenExportSoundness
import Titanium.Metatheory.CodegenKernelSoundness
import Titanium.Frontend.Export
import Titanium.Frontend.Surface
import Titanium.Metatheory.ExportSoundness
import Titanium.Metatheory.NDJsonSoundness
import Titanium.Metatheory.SurfaceSoundness
import Titanium.Codegen.SelfHost
import Titanium.Metatheory.SelfHostSoundness
import Titanium.Codegen.MLIREmitter
import Titanium.Codegen.Main
import Titanium.Compiler.QTT
import Titanium.Compiler.Staging
import Titanium.Compiler.LinearIR
import Titanium.Compiler.LowerMLIR
import Titanium.Metatheory.CompilerSoundness
import Titanium.Kernel.V2.Arena
import Titanium.Kernel.V2.FlatSpineNbE
import Titanium.Kernel.V2.ParallelPlan
import Titanium.Metatheory.KernelV2Soundness
import Titanium.Metatheory.ParallelV2Soundness
import Titanium.Frontend.StreamingV2
import Titanium.Metatheory.FrontendV2Soundness

namespace Titanium.Audit

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

private def codegenStdlibBoundary : List String :=
  [ "Titanium.Codegen.sha256Bytes"
  , "Titanium.Codegen.sha256Hex"
  , "Titanium.Codegen.printModule"
  , "Titanium.Codegen.emitKernelMLIR"
  , "Titanium.Codegen.buildKernelModule"
  , "Titanium.Codegen.lookupFunc"
  , "Titanium.Codegen.evalOpsWith"
  , "Titanium.Codegen.evalOps"
  , "Titanium.Codegen.evalFuncFuel"
  , "Titanium.Codegen.evalFunc"
  , "Titanium.Codegen.regGetInt"
  , "Titanium.Codegen.regSetInt"
  , "Titanium.Codegen.listGetInt"
  , "Titanium.Codegen.listUpdateAt"
  , "Titanium.Codegen.memGet"
  , "Titanium.Codegen.memSet"
  , "Titanium.Codegen.evalPredInt"
  , "Titanium.Codegen.intToU64Nat"
  , "Titanium.Codegen.evalOpsStateful"
  , "Titanium.Codegen.evalOpsStatefulWith"
  , "Titanium.Codegen.evalWhileLoopWith"
  , "Titanium.Codegen.evalStmtStatefulWith"
  , "Titanium.Codegen.evalStmtsStatefulWith"
  , "Titanium.Codegen.evalStmtMemWith"
  , "Titanium.Codegen.evalStmtsMemWith"
  , "Titanium.Codegen.evalWhileStmtsWith"
  , "Titanium.Codegen.evalFuncStatefulMem"
  , "Titanium.Codegen.evalFuncStatefulFuel"
  , "Titanium.Codegen.evalFuncStateful"
  , "main"
  ]

private def hasSuffixAny (s : String) (suffixes : List String) : Bool :=
  suffixes.any fun suf => s.endsWith suf

/-- Generated instance roots are registered in Lean's environment.
Their generated equality and representation methods are direct children.
An ordinary declaration beginning with the same letters is still audited. -/
private def isInstanceAux (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  ((s.splitOn ".inst").length > 1) &&
    (Lean.Meta.isInstanceCore env nm ||
      (hasSuffixAny s [".beq", ".repr", ".decEq"] && Lean.Meta.isInstanceCore env nm.getPrefix))

private def isGeneratedNumberedAux (s : String) (marker : String) : Bool :=
  match s.splitOn marker with
  | [_, tail] => !tail.isEmpty && tail.toList.all Char.isDigit
  | _ => false

private def isCompilerAux (env : Environment) (nm : Name) : Bool :=
  let s := nm.toString
  nm.isInternal ||
  s.startsWith "Titanium.Audit." ||
  (s.splitOn "._").length > 1 ||
  isInstanceAux env nm ||
  isGeneratedNumberedAux s ".eq_" ||
  isGeneratedNumberedAux s ".match_" ||
  hasSuffixAny s
    [ ".rec", ".recOn", ".casesOn", ".noConfusion", ".noConfusionType"
    , ".below", ".brecOn", ".ctorIdx", ".sizeOf_spec", ".inj", ".injEq"
    , ".elim", ".mk", ".reprPrec", ".eq_def"
    ]

#eval show CoreM Unit from do
  let env ← getEnv
  if isCompilerAux env `Titanium.Kernel.instantiateProbe then
    throwError "Audit failure: ordinary declarations with an inst prefix must be checked"
  let mut kernelCount : Nat := 0
  let mut frontendCount : Nat := 0
  let mut compilerCount : Nat := 0
  let mut metaCount : Nat := 0
  let mut codegenPureCount : Nat := 0
  let mut codegenBoundaryCount : Nat := 0
  for (nm, cinfo) in env.constants.toList do
    let s := nm.toString
    if s.startsWith "Titanium." || s == "main" then
      if cinfo.isUnsafe && !s.endsWith ".ctorIdx._impl" then
        throwError "Audit failure: unsafe declaration {nm} is forbidden"
      if !isCompilerAux env nm then
        let axioms ← collectAxioms nm
        for ax in axioms do
          if !allowedAxioms.contains ax then
            throwError "Audit failure: {nm} uses disallowed axiom {ax}"
        if s.startsWith "Titanium.Kernel." then
          if !axioms.isEmpty then
            throwError "Audit failure: constructive kernel target {nm} depends on axioms {axioms.toList}"
          kernelCount := kernelCount + 1
        else if s.startsWith "Titanium.Frontend." then
          if !axioms.isEmpty then
            throwError "Audit failure: constructive frontend target {nm} depends on axioms {axioms.toList}"
          frontendCount := frontendCount + 1
        else if s.startsWith "Titanium.Compiler." then
          if !axioms.isEmpty then
            throwError "Audit failure: constructive compiler target {nm} depends on axioms {axioms.toList}"
          compilerCount := compilerCount + 1
        else if s.startsWith "Titanium.Metatheory." then
          metaCount := metaCount + 1
        else if s.startsWith "Titanium.Codegen." || s == "main" then
          if codegenStdlibBoundary.any (fun b => s == b || s.startsWith (b ++ ".")) then
            codegenBoundaryCount := codegenBoundaryCount + 1
          else
            if !axioms.isEmpty then
              throwError "Audit failure: pure codegen lowering target {nm} depends on axioms {axioms.toList}"
            codegenPureCount := codegenPureCount + 1
        else
          throwError "Audit failure: uncategorized namespace for {nm}"
  if kernelCount == 0 || frontendCount == 0 || compilerCount == 0 || metaCount == 0 || codegenPureCount == 0 || codegenBoundaryCount == 0 then
    throwError "Audit failure: unexpected empty namespace count (kernel={kernelCount}, frontend={frontendCount}, compiler={compilerCount}, meta={metaCount}, codegenPure={codegenPureCount}, codegenBoundary={codegenBoundaryCount})"
  IO.println s!"[Audit.lean] Namespace-wide audit passed: {kernelCount} Kernel (0 axioms), {frontendCount} Frontend (0 axioms), {compilerCount} Compiler (0 axioms), {metaCount} Metatheory, {codegenPureCount} Codegen lowering (0 axioms), {codegenBoundaryCount} Codegen stdlib-boundary (allowlist only, 0 unsafe)."

end Titanium.Audit
