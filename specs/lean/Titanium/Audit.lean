import Lean
import Titanium.Kernel.Level
import Titanium.Kernel.Expr
import Titanium.Kernel.Env
import Titanium.Metatheory.LevelSoundness
import Titanium.Codegen.MLIREmitter

namespace Titanium.Audit

open Lean

private def constructiveTargets : List Name :=
  [ ``Titanium.Kernel.Level.eval
  , ``Titanium.Kernel.Level.mkMax
  , ``Titanium.Kernel.Level.normalize
  , ``Titanium.Kernel.Expr.lift
  , ``Titanium.Kernel.Expr.instantiate
  , ``Titanium.Kernel.Expr.hasLooseBVar
  , ``Titanium.Kernel.Env.contains
  , ``Titanium.Kernel.Env.addDecl
  ]

private def theoremTargets : List Name :=
  [ ``Titanium.Metatheory.eval_imax_zero
  , ``Titanium.Metatheory.eval_max_comm
  , ``Titanium.Metatheory.eval_max_idem
  , ``Titanium.Metatheory.eval_mkMax
  , ``Titanium.Metatheory.eval_normalize
  , ``Titanium.Metatheory.addDecl_rejects_dup
  , ``Titanium.Metatheory.addDecl_rejects_self_cycle
  , ``Titanium.Codegen.fnv1a64Bytes
  , ``Titanium.Codegen.emitKernelMLIR
  ]

private def allowedTheoremAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

#eval show CoreM Unit from do
  for nm in constructiveTargets do
    let axioms ← collectAxioms nm
    if !axioms.isEmpty then
      throwError "Audit failure: constructive target {nm} depends on axioms {axioms.toList}"
  for nm in theoremTargets do
    let axioms ← collectAxioms nm
    for ax in axioms do
      if !allowedTheoremAxioms.contains ax then
        throwError "Audit failure: theorem {nm} uses disallowed axiom {ax}"
  IO.println s!"[Audit.lean] Verified {constructiveTargets.length} constructive targets (0 axioms) and {theoremTargets.length} theorems (allowlist only)."

end Titanium.Audit
