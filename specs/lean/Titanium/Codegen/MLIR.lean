namespace Titanium.Codegen

/-- Typed MLIR scalar types used by TitaniumLEAN codegen. -/
inductive MLIRType where
  | i1 : MLIRType
  | i32 : MLIRType
  | i64 : MLIRType
  deriving BEq, Repr

/-- Typed MLIR integer comparison predicates. -/
inductive CmpPred where
  | eq : CmpPred
  | ugt : CmpPred
  | ult : CmpPred
  deriving BEq, Repr

/-- Typed MLIR SSA operations (subset of `arith` + `func` dialects). -/
inductive MLIROp where
  | constI64 (dst : String) (val : Nat)
  | constI32 (dst : String) (val : Nat)
  | addi64 (dst lhs rhs : String)
  | andi64 (dst lhs rhs : String)
  | andi1 (dst lhs rhs : String)
  | cmpi64 (dst : String) (pred : CmpPred) (lhs rhs : String)
  | cmpi32 (dst : String) (pred : CmpPred) (lhs rhs : String)
  | selectI64 (dst cond tVal fVal : String)
  | selectI32 (dst cond tVal fVal : String)
  | callI64 (dst callee : String) (args : List String)
  deriving Repr

/-- Typed MLIR function definition. -/
structure MLIRFunc where
  name : String
  params : List (String × MLIRType)
  retTy : MLIRType
  ops : List MLIROp
  retVal : String
  deriving Repr

/-- Typed MLIR module with provenance comments and lowered functions. -/
structure MLIRModule where
  provenance : List String
  funcs : List MLIRFunc
  deriving Repr

/-- Lookup a register value in the SSA environment. -/
def regGet (env : List (String × Nat)) (name : String) : Nat :=
  match env with
  | [] => 0
  | (k, v) :: rest => if k == name then v else regGet rest name

/-- Bind a register value in the SSA environment. -/
def regSet (env : List (String × Nat)) (name : String) (val : Nat) : List (String × Nat) :=
  (name, val) :: env

/-- Evaluate a comparison predicate on `Nat` values. -/
def evalPred (pred : CmpPred) (a b : Nat) : Nat :=
  match pred with
  | .eq => if a == b then 1 else 0
  | .ugt => if a > b then 1 else 0
  | .ult => if a < b then 1 else 0

mutual
  /-- Evaluate a sequence of MLIR operations over a register map. -/
  def evalOps (fuel : Nat) (fnEnv : List (String × MLIRFunc))
      (ops : List MLIROp) (regs : List (String × Nat)) : List (String × Nat) :=
    match fuel with
    | 0 => regs
    | fuel' + 1 =>
      match ops with
      | [] => regs
      | op :: rest =>
        let regs' := match op with
          | .constI64 dst val => regSet regs dst val
          | .constI32 dst val => regSet regs dst val
          | .addi64 dst lhs rhs => regSet regs dst (regGet regs lhs + regGet regs rhs)
          | .andi64 dst lhs rhs => regSet regs dst ((regGet regs lhs &&& regGet regs rhs))
          | .andi1 dst lhs rhs =>
            let v := if regGet regs lhs != 0 && regGet regs rhs != 0 then 1 else 0
            regSet regs dst v
          | .cmpi64 dst pred lhs rhs =>
            regSet regs dst (evalPred pred (regGet regs lhs) (regGet regs rhs))
          | .cmpi32 dst pred lhs rhs =>
            regSet regs dst (evalPred pred (regGet regs lhs) (regGet regs rhs))
          | .selectI64 dst cond tVal fVal =>
            let v := if regGet regs cond != 0 then regGet regs tVal else regGet regs fVal
            regSet regs dst v
          | .selectI32 dst cond tVal fVal =>
            let v := if regGet regs cond != 0 then regGet regs tVal else regGet regs fVal
            regSet regs dst v
          | .callI64 dst callee args =>
            let argVals := args.map (regGet regs)
            let res := match lookupFunc fnEnv callee with
              | none => 0
              | some f => evalFuncFuel fuel' fnEnv f argVals
            regSet regs dst res
        evalOps fuel' fnEnv rest regs'

  /-- Lookup a function in the module environment. -/
  def lookupFunc (fnEnv : List (String × MLIRFunc)) (name : String) : Option MLIRFunc :=
    match fnEnv with
    | [] => none
    | (k, f) :: rest => if k == name then some f else lookupFunc rest name

  /-- Bounded-fuel operational semantics for `MLIRFunc`. -/
  def evalFuncFuel (fuel : Nat) (fnEnv : List (String × MLIRFunc))
      (f : MLIRFunc) (argVals : List Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      let paramNames := f.params.map Prod.fst
      let initRegs := (paramNames.zip argVals).reverse
      let finalRegs := evalOps fuel' fnEnv f.ops initRegs
      regGet finalRegs f.retVal
end

/-- Standard operational evaluation for `MLIRFunc`. -/
def evalFunc (fnEnv : List (String × MLIRFunc)) (f : MLIRFunc) (argVals : List Nat) : Nat :=
  evalFuncFuel 100 fnEnv f argVals

private def printType : MLIRType → String
  | .i1 => "i1"
  | .i32 => "i32"
  | .i64 => "i64"

private def printPred : CmpPred → String
  | .eq => "eq"
  | .ugt => "ugt"
  | .ult => "ult"

private def printOp (fnEnv : List (String × MLIRFunc)) : MLIROp → String
  | .constI64 dst val => s!"    %{dst} = arith.constant {val} : i64"
  | .constI32 dst val => s!"    %{dst} = arith.constant {val} : i32"
  | .addi64 dst lhs rhs => s!"    %{dst} = arith.addi %{lhs}, %{rhs} : i64"
  | .andi64 dst lhs rhs => s!"    %{dst} = arith.andi %{lhs}, %{rhs} : i64"
  | .andi1 dst lhs rhs => s!"    %{dst} = arith.andi %{lhs}, %{rhs} : i1"
  | .cmpi64 dst pred lhs rhs => s!"    %{dst} = arith.cmpi {printPred pred}, %{lhs}, %{rhs} : i64"
  | .cmpi32 dst pred lhs rhs => s!"    %{dst} = arith.cmpi {printPred pred}, %{lhs}, %{rhs} : i32"
  | .selectI64 dst cond tVal fVal => s!"    %{dst} = arith.select %{cond}, %{tVal}, %{fVal} : i64"
  | .selectI32 dst cond tVal fVal => s!"    %{dst} = arith.select %{cond}, %{tVal}, %{fVal} : i32"
  | .callI64 dst callee args =>
    let argStr := String.intercalate ", " (args.map (fun a => s!"%{a}"))
    let sig := match lookupFunc fnEnv callee with
      | some f =>
        let pTys := String.intercalate ", " (f.params.map (fun (p : String × MLIRType) => printType p.2))
        s!"({pTys}) -> {printType f.retTy}"
      | none => "() -> i64"
    s!"    %{dst} = func.call @{callee}({argStr}) : {sig}"

private def printFunc (fnEnv : List (String × MLIRFunc)) (f : MLIRFunc) : String :=
  let paramStr := String.intercalate ", " (f.params.map (fun p => s!"%{p.1}: {printType p.2}"))
  let header := s!"  func.func @{f.name}({paramStr}) -> {printType f.retTy} \{"
  let body := f.ops.map (printOp fnEnv)
  let ret := s!"    return %{f.retVal} : {printType f.retTy}"
  String.intercalate "\n" ([header] ++ body ++ [ret, "  }"])

/-- Thin pretty-printer from typed `MLIRModule` AST to MLIR text. -/
def printModule (m : MLIRModule) : String :=
  let fnEnv := m.funcs.map (fun f => (f.name, f))
  let prov := m.provenance.map (fun l => s!"// {l}")
  let funcs := m.funcs.map (printFunc fnEnv)
  String.intercalate "\n" (prov ++ ["", "module {"] ++ funcs ++ ["}", ""])

end Titanium.Codegen
