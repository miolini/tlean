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

theorem runArena_progArenaWhnfDomBeta :
    runArenaBytes (encodeArenaProgram progArenaWhnfDomBeta) = 0 :=
  rfl

theorem runArena_progArenaConstApp :
    runArenaBytes (encodeArenaProgram progArenaConstApp) = 0 :=
  rfl

theorem runArena_progArenaRejectBinderForge :
    runArenaBytes (encodeArenaProgram progArenaRejectBinderForge) = 1 :=
  rfl

theorem runArena_progArenaRejectEscapedBVar :
    runArenaBytes (encodeArenaProgram progArenaRejectEscapedBVar) = 1 :=
  rfl

theorem runArena_progArenaCurriedConst :
    runArenaBytes (encodeArenaProgram progArenaCurriedConst) = 0 :=
  rfl

theorem runArena_progArenaRejectCurriedForge :
    runArenaBytes (encodeArenaProgram progArenaRejectCurriedForge) = 1 :=
  rfl

theorem runArena_progArenaHigherOrder :
    runArenaBytes (encodeArenaProgram progArenaHigherOrder) = 0 :=
  rfl

theorem runArena_progArenaRejectHigherOrderMismatch :
    runArenaBytes (encodeArenaProgram progArenaRejectHigherOrderMismatch) = 1 :=
  rfl

theorem runArena_progArenaDepApp :
    runArenaBytes (encodeArenaProgram progArenaDepApp) = 0 :=
  rfl

theorem runArena_progArenaCheckHasType :
    runArenaBytes (encodeArenaProgram progArenaCheckHasType) = 0 :=
  rfl

theorem runArena_progArenaRejectCheckHasType :
    runArenaBytes (encodeArenaProgram progArenaRejectCheckHasType) = 1 :=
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

/-- Correspondence: `progArenaConstApp` root decodes to `Const 0 (Const 1)`,
    whose `inferType` in a matching `Env` is `.ok (.sort .zero)`. -/
theorem exprArena_constApp_corresponds_to_kernel :
    let st := runArenaFrom {} (encodeArenaProgram progArenaConstApp)
    let env : Env :=
      { decls :=
          [ { name := 0, levelParams := [], type := .forallE (.sort .zero) (.sort .zero), deps := [] }
          , { name := 1, levelParams := [], type := .sort .zero, deps := [] }
          ]
        capacity := 10 }
    ∃ e, arenaDecode 8 st.nodes 5 = some e ∧
      inferType 10 env [] e = .ok (.sort .zero) :=
  ⟨.app (.const 0 []) (.const 1 []), rfl, rfl⟩

/-- Correspondence: `progArenaCurriedConst` root decodes to `Const 0 (Const 1) (Const 1)`,
    whose `inferType` in a matching `Env` is `.ok (.sort (.succ .zero))`. -/
theorem exprArena_curriedConst_corresponds_to_kernel :
    let st := runArenaFrom {} (encodeArenaProgram progArenaCurriedConst)
    let env : Env :=
      { decls :=
          [ { name := 0
              levelParams := []
              type := .forallE (.sort .zero) (.forallE (.sort .zero) (.sort (.succ .zero)))
              deps := [] }
          , { name := 1, levelParams := [], type := .sort .zero, deps := [] }
          ]
        capacity := 10 }
    ∃ e, arenaDecode 8 st.nodes 7 = some e ∧
      inferType 10 env [] e = .ok (.sort (.succ .zero)) :=
  ⟨.app (.app (.const 0 []) (.const 1 [])) (.const 1 []), rfl, rfl⟩

/-- Correspondence: `progArenaDepApp` root decodes to `Const 0 Prop`,
    whose `inferType` in a matching `Env` is `.ok (.sort .zero)`. -/
theorem exprArena_depApp_corresponds_to_kernel :
    let st := runArenaFrom {} (encodeArenaProgram progArenaDepApp)
    let env : Env :=
      { decls :=
          [ { name := 0
              levelParams := []
              type := .forallE (.sort (.succ .zero)) (.bvar 0)
              deps := [] }
          ]
        capacity := 10 }
    ∃ e, arenaDecode 8 st.nodes 5 = some e ∧
      inferType 10 env [] e = .ok (.sort .zero) :=
  ⟨.app (.const 0 []) (.sort .zero), rfl, rfl⟩

end Titanium.Metatheory