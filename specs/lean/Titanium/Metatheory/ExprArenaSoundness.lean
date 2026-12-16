import Titanium.Kernel.ExprArena

namespace Titanium.Metatheory

open Titanium.Kernel
open Titanium.Kernel.ExprArena

theorem runArena_progArenaSort0 :
    runArenaBytes (encodeArenaProgram progArenaSort0) = 0 :=
  rfl

theorem runArena_progArenaImpredProp :
    runArenaBytes (encodeArenaProgram progArenaImpredProp) = 0 :=
  rfl

theorem runArena_progArenaBetaId :
    runArenaBytes (encodeArenaProgram progArenaBetaId) = 0 :=
  rfl

theorem runArena_progArenaZetaLet :
    runArenaBytes (encodeArenaProgram progArenaZetaLet) = 0 :=
  rfl

theorem runArena_progArenaRejectNonFnApp :
    runArenaBytes (encodeArenaProgram progArenaRejectNonFnApp) = 1 :=
  rfl

theorem runArena_progArenaRejectDomMismatch :
    runArenaBytes (encodeArenaProgram progArenaRejectDomMismatch) = 1 :=
  rfl

theorem runArena_progArenaRejectUnboundBVar :
    runArenaBytes (encodeArenaProgram progArenaRejectUnboundBVar) = 1 :=
  rfl

/-- Correspondence: `progArenaBetaId` root decodes to `(λ (x : Type 0) => x) Prop`,
    whose `whnf` is `.sort .zero` and `inferType` is `.ok (.sort (.succ .zero))`. -/
theorem exprArena_betaId_corresponds_to_kernel (env : Env) :
    let st := runArenaFrom {} (encodeArenaProgram progArenaBetaId)
    ∃ e, arenaDecode 8 st.nodes 4 = some e ∧
      whnf 10 env e = .sort .zero ∧
      inferType 10 env [] e = .ok (.sort (.succ .zero)) :=
  ⟨.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero), rfl, rfl, rfl⟩

/-- Correspondence: `progArenaZetaLet` root decodes to `let x : Type 0 := Prop in x`,
    whose `whnf` is `.sort .zero` and `inferType` is `.ok (.sort (.succ .zero))`. -/
theorem exprArena_zetaLet_corresponds_to_kernel (env : Env) :
    let st := runArenaFrom {} (encodeArenaProgram progArenaZetaLet)
    ∃ e, arenaDecode 8 st.nodes 3 = some e ∧
      whnf 10 env e = .sort .zero ∧
      inferType 10 env [] e = .ok (.sort (.succ .zero)) :=
  ⟨.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0), rfl, rfl, rfl⟩

end Titanium.Metatheory