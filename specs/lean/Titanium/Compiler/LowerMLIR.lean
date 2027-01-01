import Titanium.Compiler.LinearIR
import Titanium.Codegen.MLIR

namespace Titanium.Compiler

open Titanium.Codegen

/-- Map a `TypedSSA` type to a typed `MLIRType`. -/
def lowerSSAType : SSAType → MLIRType
  | .i64 => .i64
  | .i1 => .i1
  | .ptr => .ptr

/-- Map an intrinsically typed `SSAVal` to a static, collision-free MLIR `Reg`.
    Parameters occupy `Reg.param 0 .. Reg.param (numParams - 1)` and
    let-bound SSA values occupy `Reg.tmp 0, Reg.tmp 1, ...`. -/
def ssaValToReg (numParams ctxLen : Nat) {ctx : SSACtx} {t : SSAType} (v : SSAVal ctx t) : Reg :=
  let slot := ctxLen - 1 - v.toIndex
  if slot < numParams then Reg.param slot else Reg.tmp (slot - numParams)

/-- Lower a single intrinsically typed `SSAInstr` to a typed `MLIROp`. -/
def lowerSSAInstr (numParams ctxLen : Nat) (dst : Reg) {ctx : SSACtx} {t : SSAType}
    (instr : SSAInstr ctx t) : MLIROp :=
  match instr with
  | .constI64 v => .constI64 dst v
  | .addI64 l r => .addi64 dst (ssaValToReg numParams ctxLen l) (ssaValToReg numParams ctxLen r)
  | .subI64 l r => .subi64 dst (ssaValToReg numParams ctxLen l) (ssaValToReg numParams ctxLen r)
  | .mulI64 l r => .mulI64 dst (ssaValToReg numParams ctxLen l) (ssaValToReg numParams ctxLen r)
  | .cmpEqI64 l r => .cmpi64 dst .eq (ssaValToReg numParams ctxLen l) (ssaValToReg numParams ctxLen r)
  | .cmpLtI64 l r => .cmpi64 dst .ult (ssaValToReg numParams ctxLen l) (ssaValToReg numParams ctxLen r)
  | .selectI64 c tVal fVal =>
    .selectI64 dst (ssaValToReg numParams ctxLen c)
      (ssaValToReg numParams ctxLen tVal) (ssaValToReg numParams ctxLen fVal)
  | .gepI64 base idx =>
    .gepI64 dst (ssaValToReg numParams ctxLen base) (ssaValToReg numParams ctxLen idx)
  | .loadI64 addr =>
    .loadI64Ptr dst (ssaValToReg numParams ctxLen addr)

/-- Lower an intrinsically typed `SSABlock` to a sequence of typed `MLIROp`s and return `Reg`. -/
def lowerSSABlock (numParams : Nat) : Nat → {ctx : SSACtx} → {r : SSAType} →
    SSABlock ctx r → List MLIROp × Reg
  | ctxLen, _, _, .ret v => ([], ssaValToReg numParams ctxLen v)
  | ctxLen, _, _, .letInstr instr next =>
    let dst := Reg.tmp (ctxLen - numParams)
    let op := lowerSSAInstr numParams ctxLen dst instr
    let res := lowerSSABlock numParams (ctxLen + 1) next
    (op :: res.1, res.2)
  | ctxLen, _, _, .storeAndCont val addr next =>
    let op := MLIROp.storeI64Ptr (ssaValToReg numParams ctxLen val) (ssaValToReg numParams ctxLen addr)
    let res := lowerSSABlock numParams ctxLen next
    (op :: res.1, res.2)

/-- Build the MLIR parameter list aligned with `ssaValToReg` (`slot = numParams - 1 - idx`). -/
def lowerSSAParamsGo (numParams idx : Nat) : SSACtx → List (Reg × MLIRType)
  | [] => []
  | ty :: rest =>
    (Reg.param (numParams - 1 - idx), lowerSSAType ty) :: lowerSSAParamsGo numParams (idx + 1) rest

/-- Lower an intrinsically typed `SSAFunc` to a typed `MLIRFunc`. -/
def lowerSSAFunc (f : SSAFunc) : MLIRFunc :=
  let numParams := f.params.length
  let lowered := lowerSSABlock numParams numParams f.body
  { name := f.name
  , params := lowerSSAParamsGo numParams 0 f.params
  , retTy := lowerSSAType f.retTy
  , ops := lowered.1
  , retVal := lowered.2
  }

/-- End-to-end verified lowering from `LinearProg` to typed `MLIRFunc`. -/
def lowerLinearToMLIR (p : LinearProg) : MLIRFunc :=
  lowerSSAFunc (lowerLinearToSSA p)

end Titanium.Compiler
