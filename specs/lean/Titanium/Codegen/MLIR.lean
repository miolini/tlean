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
  | slt : CmpPred
  deriving BEq, Repr

/-- Typed SSA register identifiers with disjoint namespaces for params, temporaries, and loop results. -/
inductive Reg where
  | named : String → Reg
  | param : Nat → Reg
  | tmp : Nat → Reg
  | proj : String → Nat → Reg
  deriving BEq, DecidableEq, Repr

/-- External C/runtime function declaration in MLIR. -/
structure ExternDecl where
  name : String
  params : List MLIRType
  retTy : MLIRType
  deriving Repr

/-- Typed MLIR SSA operations (subset of `arith`, `func`, and `memref` dialects). -/
inductive MLIROp where
  | constI64 (dst : Reg) (val : Nat)
  | constI32 (dst : Reg) (val : Nat)
  | addi64 (dst lhs rhs : Reg)
  | subi64 (dst lhs rhs : Reg)
  | andi64 (dst lhs rhs : Reg)
  | andi1 (dst lhs rhs : Reg)
  | ori1 (dst lhs rhs : Reg)
  | cmpi64 (dst : Reg) (pred : CmpPred) (lhs rhs : Reg)
  | cmpi32 (dst : Reg) (pred : CmpPred) (lhs rhs : Reg)
  | selectI64 (dst cond tVal fVal : Reg)
  | selectI32 (dst cond tVal fVal : Reg)
  | callI64 (dst : Reg) (callee : String) (args : List Reg)
  | callExternI32 (dst : Reg) (callee : String)
  | extsi32to64 (dst src : Reg)
  | bufAlloca (dst : Reg) (size : Nat)
  | bufLoad (dst buf idx : Reg) (size : Nat) (tag : String)
  | bufStore (val buf idx : Reg) (size : Nat) (tag : String)
  deriving Repr

/-- Structured control-flow statements (`arith`/`func`/`memref` blocks and `scf.while`). -/
inductive MLIRStmt where
  | ops (body : List MLIROp)
  | whileI64
      (resBase : String)
      (stateInit : List Reg)
      (condParams : List Reg)
      (condOps : List MLIROp)
      (condReg : Reg)
      (bodyParams : List Reg)
      (bodyOps : List MLIROp)
      (yieldRegs : List Reg)
  deriving Repr

/-- Typed MLIR function definition. -/
structure MLIRFunc where
  name : String
  params : List (Reg × MLIRType)
  retTy : MLIRType
  ops : List MLIROp
  retVal : Reg
  stmts : List MLIRStmt := []
  deriving Repr

/-- Typed MLIR module with provenance comments, externs, and lowered functions. -/
structure MLIRModule where
  provenance : List String
  funcs : List MLIRFunc
  externs : List ExternDecl := []
  deriving Repr

/-- Lookup a register value in the `Nat` SSA environment. -/
def regGet (env : List (Reg × Nat)) (r : Reg) : Nat :=
  match env with
  | [] => 0
  | (k, v) :: rest => if k = r then v else regGet rest r

/-- Bind a register value in the `Nat` SSA environment. -/
def regSet (env : List (Reg × Nat)) (r : Reg) (val : Nat) : List (Reg × Nat) :=
  (r, val) :: env

/-- Evaluate a comparison predicate on `Nat` values. -/
def evalPred (pred : CmpPred) (a b : Nat) : Nat :=
  match pred with
  | .eq => if a == b then 1 else 0
  | .ugt => if a > b then 1 else 0
  | .ult => if a < b then 1 else 0
  | .slt => if a < b then 1 else 0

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
      | .subi64 dst lhs rhs => regSet regs dst (regGet regs lhs - regGet regs rhs)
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
      | .callExternI32 dst _ => regSet regs dst 0
      | .extsi32to64 dst src => regSet regs dst (regGet regs src)
      | .bufAlloca _ _ => regs
      | .bufLoad dst _ _ _ _ => regSet regs dst 0
      | .bufStore _ _ _ _ _ => regs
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

/-- Stateful execution state for `scf.while`, `memref`, and `getchar` stdin. -/
structure VMExecState where
  regs : List (Reg × Int) := []
  mem : List (Reg × List (Nat × Int)) := []
  stdin : List Int := []
  deriving Repr

def regGetInt (regs : List (Reg × Int)) (r : Reg) : Int :=
  match regs with
  | [] => 0
  | (k, v) :: rest => if k == r then v else regGetInt rest r

def regSetInt (regs : List (Reg × Int)) (r : Reg) (val : Int) : List (Reg × Int) :=
  (r, val) :: regs

def listGetInt (xs : List (Nat × Int)) (idx : Nat) : Int :=
  match xs with
  | [] => 0
  | (k, v) :: rest => if k == idx then v else listGetInt rest idx

def listUpdateAt (xs : List (Nat × Int)) (idx : Nat) (val : Int) : List (Nat × Int) :=
  match xs with
  | [] => [(idx, val)]
  | (k, v) :: rest => if k == idx then (idx, val) :: rest else (k, v) :: listUpdateAt rest idx val

def memGet (mem : List (Reg × List (Nat × Int))) (buf : Reg) : List (Nat × Int) :=
  match mem with
  | [] => []
  | (k, v) :: rest => if k == buf then v else memGet rest buf

def memSet (mem : List (Reg × List (Nat × Int))) (buf : Reg) (vals : List (Nat × Int)) :
    List (Reg × List (Nat × Int)) :=
  (buf, vals) :: mem

def evalPredInt (pred : CmpPred) (a b : Int) : Int :=
  match pred with
  | .eq => if a == b then 1 else 0
  | .ugt => if a.toNat > b.toNat then 1 else 0
  | .ult => if a.toNat < b.toNat then 1 else 0
  | .slt => if a < b then 1 else 0

/-- Evaluate flat `MLIROp`s against `VMExecState` (supporting `memref` and `getchar`). -/
def evalOpsStateful (fnEnv : List (String × MLIRFunc))
    (ops : List MLIROp) (st : VMExecState) : VMExecState :=
  match ops with
  | [] => st
  | op :: rest =>
    let st' := match op with
      | .constI64 dst val => { st with regs := regSetInt st.regs dst (Int.ofNat val) }
      | .constI32 dst val => { st with regs := regSetInt st.regs dst (Int.ofNat val) }
      | .addi64 dst lhs rhs =>
        { st with regs := regSetInt st.regs dst (regGetInt st.regs lhs + regGetInt st.regs rhs) }
      | .subi64 dst lhs rhs =>
        { st with regs := regSetInt st.regs dst (regGetInt st.regs lhs - regGetInt st.regs rhs) }
      | .andi64 dst lhs rhs =>
        let v := (regGetInt st.regs lhs).toNat &&& (regGetInt st.regs rhs).toNat
        { st with regs := regSetInt st.regs dst (Int.ofNat v) }
      | .andi1 dst lhs rhs =>
        let v : Int := if regGetInt st.regs lhs != 0 && regGetInt st.regs rhs != 0 then 1 else 0
        { st with regs := regSetInt st.regs dst v }
      | .ori1 dst lhs rhs =>
        let v : Int := if regGetInt st.regs lhs != 0 || regGetInt st.regs rhs != 0 then 1 else 0
        { st with regs := regSetInt st.regs dst v }
      | .cmpi64 dst pred lhs rhs =>
        { st with regs := regSetInt st.regs dst (evalPredInt pred (regGetInt st.regs lhs) (regGetInt st.regs rhs)) }
      | .cmpi32 dst pred lhs rhs =>
        { st with regs := regSetInt st.regs dst (evalPredInt pred (regGetInt st.regs lhs) (regGetInt st.regs rhs)) }
      | .selectI64 dst cond tVal fVal =>
        let v := if regGetInt st.regs cond != 0 then regGetInt st.regs tVal else regGetInt st.regs fVal
        { st with regs := regSetInt st.regs dst v }
      | .selectI32 dst cond tVal fVal =>
        let v := if regGetInt st.regs cond != 0 then regGetInt st.regs tVal else regGetInt st.regs fVal
        { st with regs := regSetInt st.regs dst v }
      | .callI64 dst callee args =>
        let natArgs := args.map (fun r => (regGetInt st.regs r).toNat)
        let res := match lookupFunc fnEnv callee with
          | none => 0
          | some g => evalFuncFuel 2 fnEnv g natArgs
        { st with regs := regSetInt st.regs dst (Int.ofNat res) }
      | .callExternI32 dst _ =>
        match st.stdin with
        | [] => { st with regs := regSetInt st.regs dst (-1) }
        | ch :: tail => { st with regs := regSetInt st.regs dst ch, stdin := tail }
      | .extsi32to64 dst src =>
        { st with regs := regSetInt st.regs dst (regGetInt st.regs src) }
      | .bufAlloca dst _ =>
        { st with mem := memSet st.mem dst [] }
      | .bufLoad dst buf idx _ _ =>
        let i := (regGetInt st.regs idx).toNat
        let v := listGetInt (memGet st.mem buf) i
        { st with regs := regSetInt st.regs dst v }
      | .bufStore val buf idx _ _ =>
        let i := (regGetInt st.regs idx).toNat
        let v := regGetInt st.regs val
        { st with mem := memSet st.mem buf (listUpdateAt (memGet st.mem buf) i v) }
    evalOpsStateful fnEnv rest st'

private def bindRegList (regs : List (Reg × Int)) (names : List Reg) (vals : List Int) :
    List (Reg × Int) :=
  match names, vals with
  | [], _ => regs
  | _, [] => regs
  | n :: ns, v :: vs => bindRegList (regSetInt regs n v) ns vs

private def bindProjResults (regs : List (Reg × Int)) (base : String) (idx : Nat) (vals : List Int) :
    List (Reg × Int) :=
  match vals with
  | [] => regs
  | v :: vs => bindProjResults (regSetInt regs (Reg.proj base idx) v) base (idx + 1) vs

def evalWhileLoop (loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (outerRegs : List (Reg × Int))
    (condParams : List Reg) (condOps : List MLIROp) (condReg : Reg)
    (bodyParams : List Reg) (bodyOps : List MLIROp) (yieldRegs : List Reg)
    (curVals : List Int) (mem : List (Reg × List (Nat × Int))) (stdin : List Int) :
    List Int × List (Reg × List (Nat × Int)) × List Int :=
  match loopFuel with
  | 0 => (curVals, mem, stdin)
  | fuel' + 1 =>
    let stCond := evalOpsStateful fnEnv condOps
      { regs := bindRegList outerRegs condParams curVals, mem := mem, stdin := stdin }
    if regGetInt stCond.regs condReg == 0 then
      (curVals, stCond.mem, stCond.stdin)
    else
      let stBody := evalOpsStateful fnEnv bodyOps
        { regs := bindRegList outerRegs bodyParams curVals, mem := stCond.mem, stdin := stCond.stdin }
      let nextVals := yieldRegs.map (regGetInt stBody.regs)
      evalWhileLoop fuel' fnEnv outerRegs condParams condOps condReg bodyParams bodyOps yieldRegs
        nextVals stBody.mem stBody.stdin

/-- Evaluate a single `MLIRStmt` with bounded `loopFuel`. -/
def evalStmtStateful (loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (stmt : MLIRStmt) (st : VMExecState) : VMExecState :=
  match stmt with
  | .ops body => evalOpsStateful fnEnv body st
  | .whileI64 resBase stateInit condParams condOps condReg bodyParams bodyOps yieldRegs =>
    let initVals := stateInit.map (regGetInt st.regs)
    let (finalVals, mem', stdin') :=
      evalWhileLoop loopFuel fnEnv st.regs condParams condOps condReg bodyParams bodyOps yieldRegs
        initVals st.mem st.stdin
    { regs := bindProjResults st.regs resBase 0 finalVals, mem := mem', stdin := stdin' }

def evalStmtsStateful (loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (stmts : List MLIRStmt) (st : VMExecState) : VMExecState :=
  match stmts with
  | [] => st
  | s :: rest => evalStmtsStateful loopFuel fnEnv rest (evalStmtStateful loopFuel fnEnv s st)

/-- Evaluate a stateful `MLIRFunc` (with `stmts`, `memref`, and `stdin`). -/
def evalFuncStateful (loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (f : MLIRFunc) (argVals : List Int) (stdin : List Int) : Int :=
  let initRegs := bindRegList [] (f.params.map Prod.fst) argVals
  let st0 : VMExecState := { regs := initRegs, mem := [], stdin := stdin }
  let st1 := if f.stmts.isEmpty then evalOpsStateful fnEnv f.ops st0 else evalStmtsStateful loopFuel fnEnv f.stmts st0
  regGetInt st1.regs f.retVal

private def printType : MLIRType → String
  | .i1 => "i1"
  | .i32 => "i32"
  | .i64 => "i64"

private def printPred : CmpPred → String
  | .eq => "eq"
  | .ugt => "ugt"
  | .ult => "ult"
  | .slt => "slt"

private def printReg : Reg → String
  | .named s => s
  | .param i => s!"p{i}"
  | .tmp i => s!"lv_{i}"
  | .proj base i => s!"{base}#{i}"

private def printOp (indent : String) (fnEnv : List (String × MLIRFunc)) : MLIROp → String
  | .constI64 dst val => s!"{indent}%{printReg dst} = arith.constant {val} : i64"
  | .constI32 dst val => s!"{indent}%{printReg dst} = arith.constant {val} : i32"
  | .addi64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.addi %{printReg lhs}, %{printReg rhs} : i64"
  | .subi64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.subi %{printReg lhs}, %{printReg rhs} : i64"
  | .andi64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.andi %{printReg lhs}, %{printReg rhs} : i64"
  | .andi1 dst lhs rhs => s!"{indent}%{printReg dst} = arith.andi %{printReg lhs}, %{printReg rhs} : i1"
  | .ori1 dst lhs rhs => s!"{indent}%{printReg dst} = arith.ori %{printReg lhs}, %{printReg rhs} : i1"
  | .cmpi64 dst pred lhs rhs => s!"{indent}%{printReg dst} = arith.cmpi {printPred pred}, %{printReg lhs}, %{printReg rhs} : i64"
  | .cmpi32 dst pred lhs rhs => s!"{indent}%{printReg dst} = arith.cmpi {printPred pred}, %{printReg lhs}, %{printReg rhs} : i32"
  | .selectI64 dst cond tVal fVal => s!"{indent}%{printReg dst} = arith.select %{printReg cond}, %{printReg tVal}, %{printReg fVal} : i64"
  | .selectI32 dst cond tVal fVal => s!"{indent}%{printReg dst} = arith.select %{printReg cond}, %{printReg tVal}, %{printReg fVal} : i32"
  | .callI64 dst callee args =>
    let argStr := String.intercalate ", " (args.map (fun a => s!"%{printReg a}"))
    let sig := match lookupFunc fnEnv callee with
      | some f =>
        let pTys := String.intercalate ", " (f.params.map (fun (p : Reg × MLIRType) => printType p.2))
        s!"({pTys}) -> {printType f.retTy}"
      | none => "() -> i64"
    s!"{indent}%{printReg dst} = func.call @{callee}({argStr}) : {sig}"
  | .callExternI32 dst callee =>
    s!"{indent}%{printReg dst} = func.call @{callee}() : () -> i32"
  | .extsi32to64 dst src =>
    s!"{indent}%{printReg dst} = arith.extsi %{printReg src} : i32 to i64"
  | .bufAlloca dst size =>
    s!"{indent}%{printReg dst} = memref.alloca() : memref<{size}xi64>"
  | .bufLoad dst buf idx size tag =>
    s!"{indent}%ic_{tag} = arith.index_cast %{printReg idx} : i64 to index\n{indent}%{printReg dst} = memref.load %{printReg buf}[%ic_{tag}] : memref<{size}xi64>"
  | .bufStore val buf idx size tag =>
    s!"{indent}%ic_{tag} = arith.index_cast %{printReg idx} : i64 to index\n{indent}memref.store %{printReg val}, %{printReg buf}[%ic_{tag}] : memref<{size}xi64>"

private def printStmt (fnEnv : List (String × MLIRFunc)) : MLIRStmt → String
  | .ops body =>
    String.intercalate "\n" (body.map (printOp "    " fnEnv))
  | .whileI64 resBase stateInit condParams condOps condReg bodyParams bodyOps yieldRegs =>
    let n := stateInit.length
    let tys := String.intercalate ", " (List.replicate n "i64")
    let initPairs := (condParams.zip stateInit).map (fun (p, v) => s!"%{printReg p} = %{printReg v}")
    let header := s!"    %{resBase}:{n} = scf.while ({String.intercalate ", " initPairs}) : ({tys}) -> ({tys}) \{"
    let cBody := condOps.map (printOp "      " fnEnv)
    let cArgs := String.intercalate ", " (condParams.map (fun p => s!"%{printReg p}"))
    let condLine := s!"      scf.condition(%{printReg condReg}) {cArgs} : {tys}"
    let mid := "    } do {"
    let bbArgs := String.intercalate ", " (bodyParams.map (fun p => s!"%{printReg p}: i64"))
    let bbLine := s!"    ^bb0({bbArgs}):"
    let bBody := bodyOps.map (printOp "      " fnEnv)
    let yArgs := String.intercalate ", " (yieldRegs.map (fun r => s!"%{printReg r}"))
    let yieldLine := s!"      scf.yield {yArgs} : {tys}"
    let close := "    }"
    String.intercalate "\n" ([header] ++ cBody ++ [condLine, mid, bbLine] ++ bBody ++ [yieldLine, close])

private def printExtern (e : ExternDecl) : String :=
  let pTys := String.intercalate ", " (e.params.map printType)
  s!"  func.func private @{e.name}({pTys}) -> {printType e.retTy}"

private def printFunc (fnEnv : List (String × MLIRFunc)) (f : MLIRFunc) : String :=
  let paramStr := String.intercalate ", " (f.params.map (fun (p : Reg × MLIRType) => s!"%{printReg p.1}: {printType p.2}"))
  let header := s!"  func.func @{f.name}({paramStr}) -> {printType f.retTy} \{"
  let body := if f.stmts.isEmpty then f.ops.map (printOp "    " fnEnv) else f.stmts.map (printStmt fnEnv)
  let ret := s!"    return %{printReg f.retVal} : {printType f.retTy}"
  String.intercalate "\n" ([header] ++ body ++ [ret, "  }"])

/-- Thin pretty-printer from typed `MLIRModule` AST to MLIR text. -/
def printModule (m : MLIRModule) : String :=
  let fnEnv := m.funcs.map (fun f => (f.name, f))
  let prov := m.provenance.map (fun l => s!"// {l}")
  let exts := m.externs.map printExtern
  let funcs := m.funcs.map (printFunc fnEnv)
  String.intercalate "\n" (prov ++ ["", "module {"] ++ exts ++ funcs ++ ["}", ""])

end Titanium.Codegen