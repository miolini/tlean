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

/-- Typed SSA register identifiers with disjoint namespaces for params and temporaries. -/
inductive Reg where
  | named : String → Reg
  | param : Nat → Reg
  | tmp : Nat → Reg
  deriving BEq, DecidableEq, Repr

/-- Typed MLIR SSA operations (subset of `arith` + `func` dialects). -/
inductive MLIROp where
  | constI64 (dst : Reg) (val : Nat)
  | constI32 (dst : Reg) (val : Nat)
  | addi64 (dst lhs rhs : Reg)
  | andi64 (dst lhs rhs : Reg)
  | andi1 (dst lhs rhs : Reg)
  | ori1 (dst lhs rhs : Reg)
  | cmpi64 (dst : Reg) (pred : CmpPred) (lhs rhs : Reg)
  | cmpi32 (dst : Reg) (pred : CmpPred) (lhs rhs : Reg)
  | selectI64 (dst cond tVal fVal : Reg)
  | selectI32 (dst cond tVal fVal : Reg)
  | callI64 (dst : Reg) (callee : String) (args : List Reg)
  deriving Repr

/-- Typed MLIR function definition. -/
structure MLIRFunc where
  name : String
  params : List (Reg × MLIRType)
  retTy : MLIRType
  ops : List MLIROp
  retVal : Reg
  deriving Repr

/-- Typed MLIR module with provenance comments and lowered functions. -/
structure MLIRModule where
  provenance : List String
  funcs : List MLIRFunc
  deriving Repr

/-- Lookup a register value in the SSA environment. -/
def regGet (env : List (Reg × Nat)) (r : Reg) : Nat :=
  match env with
  | [] => 0
  | (k, v) :: rest => if k = r then v else regGet rest r

/-- Bind a register value in the SSA environment. -/
def regSet (env : List (Reg × Nat)) (r : Reg) (val : Nat) : List (Reg × Nat) :=
  (r, val) :: env

/-- Evaluate a comparison predicate on `Nat` values. -/
def evalPred (pred : CmpPred) (a b : Nat) : Nat :=
  match pred with
  | .eq => if a == b then 1 else 0
  | .ugt => if a > b then 1 else 0
  | .ult => if a < b then 1 else 0

/-- Lookup a function in the module environment. -/
def lookupFunc (fnEnv : List (String × MLIRFunc)) (name : String) : Option MLIRFunc :=
  match fnEnv with
  | [] => none
  | (k, f) :: rest => if k == name then some f else lookupFunc rest name

/-- Evaluate a sequence of MLIR operations structurally over `ops`, using `evalCall` for `callI64`. -/
def evalOpsWith (evalCall : String → List Nat → Nat)
    (ops : List MLIROp) (regs : List (Reg × Nat)) : List (Reg × Nat) :=
  match ops with
  | [] => regs
  | op :: rest =>
    let regs' := match op with
      | .constI64 dst val => regSet regs dst val
      | .constI32 dst val => regSet regs dst val
      | .addi64 dst lhs rhs => regSet regs dst (regGet regs lhs + regGet regs rhs)
      | .andi64 dst lhs rhs => regSet regs dst (regGet regs lhs &&& regGet regs rhs)
      | .andi1 dst lhs rhs =>
        let v := if regGet regs lhs != 0 && regGet regs rhs != 0 then 1 else 0
        regSet regs dst v
      | .ori1 dst lhs rhs =>
        let v := if regGet regs lhs != 0 || regGet regs rhs != 0 then 1 else 0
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
        regSet regs dst (evalCall callee argVals)
    evalOpsWith evalCall rest regs'

/-- Bounded-call-depth operational semantics for `MLIRFunc`. -/
def evalFuncFuel (callFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (f : MLIRFunc) (argVals : List Nat) : Nat :=
  let evalCall (callee : String) (args : List Nat) : Nat :=
    match callFuel with
    | 0 => 0
    | cf' + 1 =>
      match lookupFunc fnEnv callee with
      | none => 0
      | some g => evalFuncFuel cf' fnEnv g args
  let paramNames := f.params.map Prod.fst
  let initRegs := (paramNames.zip argVals).reverse
  let finalRegs := evalOpsWith evalCall f.ops initRegs
  regGet finalRegs f.retVal

/-- Evaluate a sequence of MLIR operations with `callFuel` bounding call depth. -/
def evalOps (callFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (ops : List MLIROp) (regs : List (Reg × Nat)) : List (Reg × Nat) :=
  evalOpsWith (fun callee args =>
    match callFuel with
    | 0 => 0
    | cf' + 1 =>
      match lookupFunc fnEnv callee with
      | none => 0
      | some g => evalFuncFuel cf' fnEnv g args) ops regs

/-- Standard operational evaluation for `MLIRFunc`. -/
def evalFunc (fnEnv : List (String × MLIRFunc)) (f : MLIRFunc) (argVals : List Nat) : Nat :=
  evalFuncFuel 16 fnEnv f argVals

private def printType : MLIRType → String
  | .i1 => "i1"
  | .i32 => "i32"
  | .i64 => "i64"

private def printPred : CmpPred → String
  | .eq => "eq"
  | .ugt => "ugt"
  | .ult => "ult"

private def printReg : Reg → String
  | .named s => s
  | .param i => s!"p{i}"
  | .tmp i => s!"lv_{i}"

private def printOp (fnEnv : List (String × MLIRFunc)) : MLIROp → String
  | .constI64 dst val => s!"    %{printReg dst} = arith.constant {val} : i64"
  | .constI32 dst val => s!"    %{printReg dst} = arith.constant {val} : i32"
  | .addi64 dst lhs rhs => s!"    %{printReg dst} = arith.addi %{printReg lhs}, %{printReg rhs} : i64"
  | .andi64 dst lhs rhs => s!"    %{printReg dst} = arith.andi %{printReg lhs}, %{printReg rhs} : i64"
  | .andi1 dst lhs rhs => s!"    %{printReg dst} = arith.andi %{printReg lhs}, %{printReg rhs} : i1"
  | .ori1 dst lhs rhs => s!"    %{printReg dst} = arith.ori %{printReg lhs}, %{printReg rhs} : i1"
  | .cmpi64 dst pred lhs rhs => s!"    %{printReg dst} = arith.cmpi {printPred pred}, %{printReg lhs}, %{printReg rhs} : i64"
  | .cmpi32 dst pred lhs rhs => s!"    %{printReg dst} = arith.cmpi {printPred pred}, %{printReg lhs}, %{printReg rhs} : i32"
  | .selectI64 dst cond tVal fVal => s!"    %{printReg dst} = arith.select %{printReg cond}, %{printReg tVal}, %{printReg fVal} : i64"
  | .selectI32 dst cond tVal fVal => s!"    %{printReg dst} = arith.select %{printReg cond}, %{printReg tVal}, %{printReg fVal} : i32"
  | .callI64 dst callee args =>
    let argStr := String.intercalate ", " (args.map (fun a => s!"%{printReg a}"))
    let sig := match lookupFunc fnEnv callee with
      | some f =>
        let pTys := String.intercalate ", " (f.params.map (fun (p : Reg × MLIRType) => printType p.2))
        s!"({pTys}) -> {printType f.retTy}"
      | none => "() -> i64"
    s!"    %{printReg dst} = func.call @{callee}({argStr}) : {sig}"

private def printFunc (fnEnv : List (String × MLIRFunc)) (f : MLIRFunc) : String :=
  let paramStr := String.intercalate ", " (f.params.map (fun (p : Reg × MLIRType) => s!"%{printReg p.1}: {printType p.2}"))
  let header := s!"  func.func @{f.name}({paramStr}) -> {printType f.retTy} \{"
  let body := f.ops.map (printOp fnEnv)
  let ret := s!"    return %{printReg f.retVal} : {printType f.retTy}"
  String.intercalate "\n" ([header] ++ body ++ [ret, "  }"])

/-- Thin pretty-printer from typed `MLIRModule` AST to MLIR text. -/
def printModule (m : MLIRModule) : String :=
  let fnEnv := m.funcs.map (fun f => (f.name, f))
  let prov := m.provenance.map (fun l => s!"// {l}")
  let funcs := m.funcs.map (printFunc fnEnv)
  String.intercalate "\n" (prov ++ ["", "module {"] ++ funcs ++ ["}", ""])

end Titanium.Codegen
