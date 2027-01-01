namespace Titanium.Codegen

/-- Typed MLIR scalar types used by TitaniumLEAN codegen. -/
inductive MLIRType where
  | i1 : MLIRType
  | i8 : MLIRType
  | i32 : MLIRType
  | i64 : MLIRType
  | ptr : MLIRType
  | void : MLIRType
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

/-- Internal constant NUL-terminated global string in MLIR. -/
structure GlobalStr where
  sym : String
  text : String
  deriving Repr

/-- Typed MLIR SSA operations (`arith`, `func`, `memref`, and `llvm` pointer subset). -/
inductive MLIROp where
  | constI64 (dst : Reg) (val : Nat)
  | constI32 (dst : Reg) (val : Nat)
  | addi64 (dst lhs rhs : Reg)
  | subi64 (dst lhs rhs : Reg)
  | mulI64 (dst lhs rhs : Reg)
  | andi64 (dst lhs rhs : Reg)
  | ori64 (dst lhs rhs : Reg)
  | xori64 (dst lhs rhs : Reg)
  | shli64 (dst lhs rhs : Reg)
  | shrui64 (dst lhs rhs : Reg)
  | divui64 (dst lhs rhs : Reg)
  | remui64 (dst lhs rhs : Reg)
  | andi1 (dst lhs rhs : Reg)
  | ori1 (dst lhs rhs : Reg)
  | cmpi64 (dst : Reg) (pred : CmpPred) (lhs rhs : Reg)
  | cmpi32 (dst : Reg) (pred : CmpPred) (lhs rhs : Reg)
  | selectI64 (dst cond tVal fVal : Reg)
  | selectI32 (dst cond tVal fVal : Reg)
  | callI64 (dst : Reg) (callee : String) (args : List Reg)
  | callExternI32 (dst : Reg) (callee : String)
  | callExtern (dst : Reg) (callee : String) (args : List Reg) (argTys : List MLIRType) (retTy : MLIRType)
  | callVoidExtern (callee : String) (args : List Reg) (argTys : List MLIRType)
  | extsi32to64 (dst src : Reg)
  | extui8to64 (dst src : Reg)
  | trunci64to8 (dst src : Reg)
  | trunci64to32 (dst src : Reg)
  | addrOf (dst : Reg) (sym : String)
  | funcPtr (dst : Reg) (sym : String)
  | nullPtr (dst : Reg)
  | ptrToI64 (dst ptr : Reg)
  | ptrEq (dst lhs rhs : Reg)
  | ptrNe (dst lhs rhs : Reg)
  | gepPtr (dst base idx : Reg)
  | loadPtr (dst ptr : Reg)
  | storePtr (val ptr : Reg)
  | gepI64 (dst base idx : Reg)
  | loadI64Ptr (dst ptr : Reg)
  | loadI64Unaligned (dst ptr : Reg)
  | storeI64Ptr (val ptr : Reg)
  | gepI32 (dst base idx : Reg)
  | loadI32Ptr (dst ptr : Reg)
  | storeI32Ptr (val ptr : Reg)
  | cttzI64 (dst src : Reg)
  | ctpopI64 (dst src : Reg)
  | gepI8 (dst base idx : Reg)
  | loadI8Ptr (dst ptr : Reg)
  | storeI8Ptr (val ptr : Reg)
  | bufAlloca (dst : Reg) (size : Nat)
  | bufLoad (dst buf idx : Reg) (size : Nat) (tag : String)
  | bufStore (val buf idx : Reg) (size : Nat) (tag : String)
  deriving Repr

/-- Structured control-flow statements (`arith`/`func`/`memref` blocks, `scf.while`, and `scf.if`). -/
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
  | whileStmts
      (resBase : String)
      (stateInit : List Reg)
      (condParams : List Reg)
      (condOps : List MLIROp)
      (condReg : Reg)
      (bodyParams : List Reg)
      (bodyStmts : List MLIRStmt)
      (yieldRegs : List Reg)
  | ifI64
      (res : Reg)
      (cond : Reg)
      (thenStmts : List MLIRStmt)
      (thenYield : Reg)
      (elseStmts : List MLIRStmt)
      (elseYield : Reg)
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
  globals : List GlobalStr := []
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

private def cttzU64Go (fuel : Nat) (x : Nat) (acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 => if x % 2 == 1 then acc else cttzU64Go f (x / 2) (acc + 1)

/-- Count trailing zero bits of a 64-bit unsigned integer (`cttz 0 = 64`). -/
def cttzU64 (x : Nat) : Nat :=
  cttzU64Go 64 x 0

def ctpopU64Go (fuel : Nat) (x : Nat) (acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 => ctpopU64Go f (x / 2) (acc + x % 2)

/-- Count set bits (population count) of a 64-bit unsigned integer. -/
def ctpopU64 (x : Nat) : Nat :=
  ctpopU64Go 64 x 0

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
      | .mulI64 dst lhs rhs => regSet regs dst (regGet regs lhs * regGet regs rhs)
      | .andi64 dst lhs rhs => regSet regs dst (regGet regs lhs &&& regGet regs rhs)
      | .ori64 dst lhs rhs => regSet regs dst (regGet regs lhs ||| regGet regs rhs)
      | .xori64 dst lhs rhs => regSet regs dst (regGet regs lhs ^^^ regGet regs rhs)
      | .shli64 dst lhs rhs => regSet regs dst (regGet regs lhs <<< regGet regs rhs)
      | .shrui64 dst lhs rhs => regSet regs dst (regGet regs lhs >>> regGet regs rhs)
      | .divui64 dst lhs rhs => regSet regs dst (regGet regs lhs / regGet regs rhs)
      | .remui64 dst lhs rhs => regSet regs dst (regGet regs lhs % regGet regs rhs)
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
      | .callExtern dst _ _ _ _ => regSet regs dst 0
      | .callVoidExtern _ _ _ => regs
      | .extsi32to64 dst src => regSet regs dst (regGet regs src)
      | .extui8to64 dst src => regSet regs dst (regGet regs src)
      | .trunci64to8 dst src => regSet regs dst (regGet regs src % 256)
      | .trunci64to32 dst src => regSet regs dst (regGet regs src % 4294967296)
      | .addrOf dst _ => regSet regs dst 0
      | .funcPtr dst _ => regSet regs dst 0
      | .nullPtr dst => regSet regs dst 0
      | .ptrToI64 dst ptr => regSet regs dst (regGet regs ptr)
      | .ptrEq dst _ _ => regSet regs dst 0
      | .ptrNe dst _ _ => regSet regs dst 0
      | .gepPtr dst _ _ => regSet regs dst 0
      | .loadPtr dst _ => regSet regs dst 0
      | .storePtr _ _ => regs
      | .gepI64 dst base idx => regSet regs dst (regGet regs base + regGet regs idx)
      | .loadI64Ptr dst _ => regSet regs dst 0
      | .loadI64Unaligned dst _ => regSet regs dst 0
      | .storeI64Ptr _ _ => regs
      | .gepI32 dst base idx => regSet regs dst (regGet regs base + regGet regs idx)
      | .loadI32Ptr dst _ => regSet regs dst 0
      | .storeI32Ptr _ _ => regs
      | .cttzI64 dst src => regSet regs dst (cttzU64 (regGet regs src % 18446744073709551616))
      | .ctpopI64 dst src => regSet regs dst (ctpopU64 (regGet regs src % 18446744073709551616))
      | .gepI8 dst base idx => regSet regs dst (regGet regs base + regGet regs idx)
      | .loadI8Ptr dst _ => regSet regs dst 0
      | .storeI8Ptr _ _ => regs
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
  match mem with
  | [] => [(buf, vals)]
  | (k, v) :: rest => if k == buf then (buf, vals) :: rest else (k, v) :: memSet rest buf vals

/-- Convert `Int` to 64-bit unsigned `Nat` via two's complement mod `2^64`. -/
def intToU64Nat (x : Int) : Nat :=
  match x with
  | .ofNat n => if n < 18446744073709551616 then n else n % 18446744073709551616
  | .negSucc n => 18446744073709551615 - (if n < 18446744073709551616 then n else n % 18446744073709551616)

def evalPredInt (pred : CmpPred) (a b : Int) : Int :=
  match pred with
  | .eq => if a == b then 1 else 0
  | .ugt => if intToU64Nat a > intToU64Nat b then 1 else 0
  | .ult => if intToU64Nat a < intToU64Nat b then 1 else 0
  | .slt => if a < b then 1 else 0

private def bindRegList (regs : List (Reg × Int)) (names : List Reg) (vals : List Int) :
    List (Reg × Int) :=
  match names, vals with
  | [], _ => regs
  | _, [] => regs
  | n :: ns, v :: vs =>
    match v with
    | .ofNat k => bindRegList ((n, .ofNat k) :: regs) ns vs
    | .negSucc k => bindRegList ((n, .negSucc k) :: regs) ns vs

private def bindProjResults (regs : List (Reg × Int)) (base : String) (idx : Nat) (vals : List Int) :
    List (Reg × Int) :=
  match vals with
  | [] => regs
  | v :: vs => bindProjResults (regSetInt regs (Reg.proj base idx) v) base (idx + 1) vs

/-- Evaluate flat `MLIROp`s against `VMExecState` using `evalCall` for `callI64`. -/
private def strictStore (r : Reg) (v : Int) (k : List (Reg × Int) → VMExecState)
    (regs : List (Reg × Int)) : VMExecState :=
  match v with
  | .ofNat n => k ((r, .ofNat n) :: regs)
  | .negSucc n => k ((r, .negSucc n) :: regs)

private def strHash64 (s : String) : Nat :=
  let b := s.toUTF8
  let n := b.size
  if n == 0 then 0
  else
    let c0 := (b.get! 0).toNat
    let c1 := (b.get! (n - 1)).toNat
    let c2 := (b.get! (n / 2)).toNat
    (c0 * 31 + c1 * 17 + c2 * 7 + n * 13) % 64

private def regHash64 : Reg → Nat
  | .named s => strHash64 s
  | .param i => (i * 17 + 1) % 64
  | .tmp i => (i * 31 + 2) % 64
  | .proj s i => (strHash64 s + i * 13 + 3) % 64

private inductive RegTrie where
  | leaf (xs : List (Reg × Int))
  | node (l r : RegTrie)

private def emptyTrie : Nat → RegTrie
  | 0 => .leaf []
  | d + 1 =>
    let sub := emptyTrie d
    .node sub sub

private def empty64 : RegTrie := emptyTrie 6

private def trieGetGo (d h : Nat) (t : RegTrie) (r : Reg) : Int :=
  match d, t with
  | 0, .leaf xs => regGetInt xs r
  | d' + 1, .node l r' =>
    if h % 2 == 0 then trieGetGo d' (h / 2) l r
    else trieGetGo d' (h / 2) r' r
  | _, _ => 0

private def RegTrie.get (t : RegTrie) (r : Reg) : Int :=
  trieGetGo 6 (regHash64 r) t r

private def bucketSet (xs : List (Reg × Int)) (r : Reg) (val : Int) : List (Reg × Int) :=
  match xs with
  | [] => [(r, val)]
  | (k, v) :: rest => if k == r then (r, val) :: rest else (k, v) :: bucketSet rest r val

private def trieSetGo (d h : Nat) (t : RegTrie) (r : Reg) (v : Int) : RegTrie :=
  match d, t with
  | 0, .leaf xs => .leaf (bucketSet xs r v)
  | d' + 1, .node l r' =>
    if h % 2 == 0 then .node (trieSetGo d' (h / 2) l r v) r'
    else .node l (trieSetGo d' (h / 2) r' r v)
  | _, _ => t

private def RegTrie.set (t : RegTrie) (r : Reg) (v : Int) : RegTrie :=
  trieSetGo 6 (regHash64 r) t r v

private def RegTrie.ofListGo : List (Reg × Int) → RegTrie
  | [] => empty64
  | (r, v) :: rest => (RegTrie.ofListGo rest).set r v

private def RegTrie.ofList (xs : List (Reg × Int)) : RegTrie :=
  RegTrie.ofListGo xs

private def RegTrie.toListGo : RegTrie → List (Reg × Int) → List (Reg × Int)
  | .leaf xs, acc => xs ++ acc
  | .node l r, acc => RegTrie.toListGo l (RegTrie.toListGo r acc)

private def RegTrie.toList (t : RegTrie) : List (Reg × Int) :=
  RegTrie.toListGo t []

private def bindRegTrie (t : RegTrie) (names : List Reg) (vals : List Int) : RegTrie :=
  match names, vals with
  | [], _ => t
  | _, [] => t
  | n :: ns, v :: vs =>
    match v with
    | .ofNat k => bindRegTrie (t.set n (.ofNat k)) ns vs
    | .negSucc k => bindRegTrie (t.set n (.negSucc k)) ns vs

private def strictStoreTrie (r : Reg) (v : Int) (k : RegTrie → RegTrie × List (Reg × List (Nat × Int)) × List Int)
    (t : RegTrie) : RegTrie × List (Reg × List (Nat × Int)) × List Int :=
  match v with
  | .ofNat n => k (t.set r (.ofNat n))
  | .negSucc n => k (t.set r (.negSucc n))

private def heapBufReg : Reg := .named "__heap"

private def evalOpsTrieWith (fnEnv : List (String × MLIRFunc))
    (evalCall : String → List Int → List (Reg × List (Nat × Int)) → List Int →
      Int × List (Reg × List (Nat × Int)) × List Int)
    (ops : List MLIROp) (t : RegTrie) (mem : List (Reg × List (Nat × Int))) (stdin : List Int) :
    RegTrie × List (Reg × List (Nat × Int)) × List Int :=
  match ops with
  | [] => (t, mem, stdin)
  | op :: rest =>
    match op with
    | .constI64 dst val =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst (.ofNat val)) mem stdin
    | .constI32 dst val =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst (.ofNat val)) mem stdin
    | .addi64 dst lhs rhs =>
      strictStoreTrie dst (t.get lhs + t.get rhs)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .subi64 dst lhs rhs =>
      strictStoreTrie dst (t.get lhs - t.get rhs)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .mulI64 dst lhs rhs =>
      strictStoreTrie dst (t.get lhs * t.get rhs)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .andi64 dst lhs rhs =>
      let v := Int.ofNat (intToU64Nat (t.get lhs) &&& intToU64Nat (t.get rhs))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .ori64 dst lhs rhs =>
      let v := Int.ofNat (intToU64Nat (t.get lhs) ||| intToU64Nat (t.get rhs))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .xori64 dst lhs rhs =>
      let v := Int.ofNat (intToU64Nat (t.get lhs) ^^^ intToU64Nat (t.get rhs))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .shli64 dst lhs rhs =>
      let v := Int.ofNat ((intToU64Nat (t.get lhs) <<< (intToU64Nat (t.get rhs) % 64)) % 18446744073709551616)
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .shrui64 dst lhs rhs =>
      let v := Int.ofNat (intToU64Nat (t.get lhs) >>> (intToU64Nat (t.get rhs) % 64))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .divui64 dst lhs rhs =>
      let v := Int.ofNat (intToU64Nat (t.get lhs) / intToU64Nat (t.get rhs))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .remui64 dst lhs rhs =>
      let v := Int.ofNat (intToU64Nat (t.get lhs) % intToU64Nat (t.get rhs))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .andi1 dst lhs rhs =>
      let v : Int := if t.get lhs != 0 && t.get rhs != 0 then 1 else 0
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .ori1 dst lhs rhs =>
      let v : Int := if t.get lhs != 0 || t.get rhs != 0 then 1 else 0
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .cmpi64 dst pred lhs rhs =>
      strictStoreTrie dst (evalPredInt pred (t.get lhs) (t.get rhs))
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .cmpi32 dst pred lhs rhs =>
      strictStoreTrie dst (evalPredInt pred (t.get lhs) (t.get rhs))
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .selectI64 dst cond tVal fVal =>
      let v := if t.get cond != 0 then t.get tVal else t.get fVal
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .selectI32 dst cond tVal fVal =>
      let v := if t.get cond != 0 then t.get tVal else t.get fVal
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .callI64 dst callee args =>
      match lookupFunc fnEnv callee with
      | none =>
        evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
      | some g =>
        if g.stmts.isEmpty then
          let natArgs := args.map (fun r => (t.get r).toNat)
          let res := Int.ofNat (evalFuncFuel 2 fnEnv g natArgs)
          strictStoreTrie dst res (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
        else
          let intArgs := args.map t.get
          match evalCall callee intArgs mem stdin with
          | (res, mem', stdin') =>
            strictStoreTrie dst res (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem' stdin') t
    | .callExternI32 dst _ =>
      match stdin with
      | [] =>
        evalOpsTrieWith fnEnv evalCall rest (t.set dst (-1)) mem []
      | ch :: tail =>
        strictStoreTrie dst ch (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem tail) t
    | .callExtern dst callee _ _ _ =>
      if callee == "fgetc" then
        match stdin with
        | [] =>
          evalOpsTrieWith fnEnv evalCall rest (t.set dst (-1)) mem []
        | ch :: tail =>
          strictStoreTrie dst ch (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem tail) t
      else
        evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
    | .callVoidExtern _ _ _ =>
      evalOpsTrieWith fnEnv evalCall rest t mem stdin
    | .extsi32to64 dst src =>
      strictStoreTrie dst (t.get src)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .extui8to64 dst src =>
      strictStoreTrie dst (t.get src)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .trunci64to8 dst src =>
      strictStoreTrie dst (t.get src % 256)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .trunci64to32 dst src =>
      strictStoreTrie dst (t.get src % 4294967296)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .addrOf dst _ =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
    | .funcPtr dst _ =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
    | .nullPtr dst =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
    | .ptrToI64 dst ptr =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst (t.get ptr)) mem stdin
    | .ptrEq dst lhs rhs =>
      let v : Int := if t.get lhs == t.get rhs then 1 else 0
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .ptrNe dst lhs rhs =>
      let v : Int := if t.get lhs != t.get rhs then 1 else 0
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .gepPtr dst _ _ =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
    | .loadPtr dst _ =>
      evalOpsTrieWith fnEnv evalCall rest (t.set dst 0) mem stdin
    | .storePtr _ _ =>
      evalOpsTrieWith fnEnv evalCall rest t mem stdin
    | .gepI64 dst base idx =>
      strictStoreTrie dst (t.get base + t.get idx)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .loadI64Ptr dst ptr =>
      let i := (t.get ptr).toNat
      let v := listGetInt (memGet mem heapBufReg) i
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .loadI64Unaligned dst ptr =>
      let i := (t.get ptr).toNat
      let v := listGetInt (memGet mem heapBufReg) i
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .storeI64Ptr val ptr =>
      let i := (t.get ptr).toNat
      let v := t.get val
      match v with
      | .ofNat n =>
        evalOpsTrieWith fnEnv evalCall rest t (memSet mem heapBufReg (listUpdateAt (memGet mem heapBufReg) i (.ofNat n))) stdin
      | .negSucc n =>
        evalOpsTrieWith fnEnv evalCall rest t (memSet mem heapBufReg (listUpdateAt (memGet mem heapBufReg) i (.negSucc n))) stdin
    | .gepI32 dst base idx =>
      strictStoreTrie dst (t.get base + t.get idx)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .loadI32Ptr dst ptr =>
      let i := (t.get ptr).toNat
      let v := Int.ofNat (intToU64Nat (listGetInt (memGet mem heapBufReg) i) % 4294967296)
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .storeI32Ptr val ptr =>
      let i := (t.get ptr).toNat
      let v := Int.ofNat (intToU64Nat (t.get val) % 4294967296)
      evalOpsTrieWith fnEnv evalCall rest t (memSet mem heapBufReg (listUpdateAt (memGet mem heapBufReg) i v)) stdin
    | .cttzI64 dst src =>
      let v := Int.ofNat (cttzU64 (intToU64Nat (t.get src)))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .ctpopI64 dst src =>
      let v := Int.ofNat (ctpopU64 (intToU64Nat (t.get src)))
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .gepI8 dst base idx =>
      strictStoreTrie dst (t.get base + t.get idx)
        (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .loadI8Ptr dst ptr =>
      let i := (t.get ptr).toNat
      let v := listGetInt (memGet mem heapBufReg) i % 256
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .storeI8Ptr val ptr =>
      let i := (t.get ptr).toNat
      let v := t.get val % 256
      match v with
      | .ofNat n =>
        evalOpsTrieWith fnEnv evalCall rest t (memSet mem heapBufReg (listUpdateAt (memGet mem heapBufReg) i (.ofNat n))) stdin
      | .negSucc n =>
        evalOpsTrieWith fnEnv evalCall rest t (memSet mem heapBufReg (listUpdateAt (memGet mem heapBufReg) i (.negSucc n))) stdin
    | .bufAlloca dst _ =>
      evalOpsTrieWith fnEnv evalCall rest t (memSet mem dst []) stdin
    | .bufLoad dst buf idx _ _ =>
      let i := (t.get idx).toNat
      let v := listGetInt (memGet mem buf) i
      strictStoreTrie dst v (fun t' => evalOpsTrieWith fnEnv evalCall rest t' mem stdin) t
    | .bufStore val buf idx _ _ =>
      let i := (t.get idx).toNat
      let v := t.get val
      match v with
      | .ofNat n =>
        evalOpsTrieWith fnEnv evalCall rest t (memSet mem buf (listUpdateAt (memGet mem buf) i (.ofNat n))) stdin
      | .negSucc n =>
        evalOpsTrieWith fnEnv evalCall rest t (memSet mem buf (listUpdateAt (memGet mem buf) i (.negSucc n))) stdin

private def evalWhileLoopTrieWith (fnEnv : List (String × MLIRFunc))
    (evalCall : String → List Int → List (Reg × List (Nat × Int)) → List Int →
      Int × List (Reg × List (Nat × Int)) × List Int)
    (loopFuel : Nat) (outerTrie : RegTrie)
    (condParams : List Reg) (condOps : List MLIROp) (condReg : Reg)
    (bodyParams : List Reg) (bodyOps : List MLIROp) (yieldRegs : List Reg)
    (curVals : List Int) (mem : List (Reg × List (Nat × Int))) (stdin : List Int) :
    List Int × List (Reg × List (Nat × Int)) × List Int :=
  match loopFuel with
  | 0 => (curVals, mem, stdin)
  | fuel' + 1 =>
    let (tCond, memCond, stdinCond) := evalOpsTrieWith fnEnv evalCall condOps
      (bindRegTrie outerTrie condParams curVals) mem stdin
    if tCond.get condReg == 0 then
      (curVals, memCond, stdinCond)
    else
      let (tBody, memBody, stdinBody) := evalOpsTrieWith fnEnv evalCall bodyOps
        (bindRegTrie outerTrie bodyParams curVals) memCond stdinCond
      let nextVals := yieldRegs.map tBody.get
      evalWhileLoopTrieWith fnEnv evalCall fuel' outerTrie condParams condOps condReg bodyParams bodyOps yieldRegs
        nextVals memBody stdinBody

def evalOpsStatefulWith (fnEnv : List (String × MLIRFunc))
    (evalCall : String → List Int → List Int → Int × List Int)
    (ops : List MLIROp) (st : VMExecState) : VMExecState :=
  match st with
  | ⟨regs, mem, stdin⟩ =>
    let evalCallMem (callee : String) (args : List Int) (m : List (Reg × List (Nat × Int))) (s : List Int) :=
      let (r, s') := evalCall callee args s
      (r, m, s')
    let (t', mem', stdin') := evalOpsTrieWith fnEnv evalCallMem ops (RegTrie.ofList regs) mem stdin
    ⟨t'.toList, mem', stdin'⟩

def evalWhileLoopWith (fnEnv : List (String × MLIRFunc))
    (evalCall : String → List Int → List Int → Int × List Int)
    (loopFuel : Nat) (outerRegs : List (Reg × Int))
    (condParams : List Reg) (condOps : List MLIROp) (condReg : Reg)
    (bodyParams : List Reg) (bodyOps : List MLIROp) (yieldRegs : List Reg)
    (curVals : List Int) (mem : List (Reg × List (Nat × Int))) (stdin : List Int) :
    List Int × List (Reg × List (Nat × Int)) × List Int :=
  let evalCallMem (callee : String) (args : List Int) (m : List (Reg × List (Nat × Int))) (s : List Int) :=
    let (r, s') := evalCall callee args s
    (r, m, s')
  evalWhileLoopTrieWith fnEnv evalCallMem loopFuel (RegTrie.ofList outerRegs)
    condParams condOps condReg bodyParams bodyOps yieldRegs curVals mem stdin

abbrev EvalCallMem :=
  String → List Int → List (Reg × List (Nat × Int)) → List Int →
    Int × List (Reg × List (Nat × Int)) × List Int

def evalWhileStmtsWith (fnEnv : List (String × MLIRFunc)) (evalCall : EvalCallMem)
    (evalBody : List MLIRStmt → VMExecState → VMExecState)
    (iterFuel : Nat) (outerRegs : List (Reg × Int))
    (condParams : List Reg) (condOps : List MLIROp) (condReg : Reg)
    (bodyParams : List Reg) (bodyStmts : List MLIRStmt) (yieldRegs : List Reg)
    (curVals : List Int) (mem : List (Reg × List (Nat × Int))) (stdin : List Int) :
    List Int × List (Reg × List (Nat × Int)) × List Int :=
  match iterFuel with
  | 0 => (curVals, mem, stdin)
  | fuel' + 1 =>
    let outerTrie := RegTrie.ofList outerRegs
    let (tCond, memCond, stdinCond) := evalOpsTrieWith fnEnv evalCall condOps
      (bindRegTrie outerTrie condParams curVals) mem stdin
    if tCond.get condReg == 0 then
      (curVals, memCond, stdinCond)
    else
      let bodyInitRegs := bindRegList outerRegs bodyParams curVals
      let stBody := evalBody bodyStmts { regs := bodyInitRegs, mem := memCond, stdin := stdinCond }
      let nextVals := yieldRegs.map (regGetInt stBody.regs)
      evalWhileStmtsWith fnEnv evalCall evalBody fuel' outerRegs
        condParams condOps condReg bodyParams bodyStmts yieldRegs
        nextVals stBody.mem stBody.stdin

def evalStmtMemWith (fnEnv : List (String × MLIRFunc)) (evalCall : EvalCallMem)
    (stmtFuel loopFuel : Nat) (stmt : MLIRStmt) (st : VMExecState) : VMExecState :=
  match stmtFuel with
  | 0 => st
  | sf' + 1 =>
    let evalBody (bs : List MLIRStmt) (s0 : VMExecState) : VMExecState :=
      bs.foldl (fun acc b => evalStmtMemWith fnEnv evalCall sf' loopFuel b acc) s0
    match stmt with
    | .ops body =>
      let (t', mem', stdin') := evalOpsTrieWith fnEnv evalCall body (RegTrie.ofList st.regs) st.mem st.stdin
      ⟨t'.toList, mem', stdin'⟩
    | .whileI64 resBase stateInit condParams condOps condReg bodyParams bodyOps yieldRegs =>
      let initVals := stateInit.map (regGetInt st.regs)
      let (finalVals, mem', stdin') :=
        evalWhileLoopTrieWith fnEnv evalCall loopFuel (RegTrie.ofList st.regs)
          condParams condOps condReg bodyParams bodyOps yieldRegs initVals st.mem st.stdin
      { regs := bindProjResults st.regs resBase 0 finalVals, mem := mem', stdin := stdin' }
    | .whileStmts resBase stateInit condParams condOps condReg bodyParams bodyStmts yieldRegs =>
      let initVals := stateInit.map (regGetInt st.regs)
      let (finalVals, mem', stdin') :=
        evalWhileStmtsWith fnEnv evalCall evalBody loopFuel st.regs
          condParams condOps condReg bodyParams bodyStmts yieldRegs initVals st.mem st.stdin
      { regs := bindProjResults st.regs resBase 0 finalVals, mem := mem', stdin := stdin' }
    | .ifI64 res cond thenStmts thenYield elseStmts elseYield =>
      if regGetInt st.regs cond != 0 then
        let stThen := evalBody thenStmts st
        let v := regGetInt stThen.regs thenYield
        strictStore res v (fun r' => { regs := r', mem := stThen.mem, stdin := stThen.stdin }) st.regs
      else
        let stElse := evalBody elseStmts st
        let v := regGetInt stElse.regs elseYield
        strictStore res v (fun r' => { regs := r', mem := stElse.mem, stdin := stElse.stdin }) st.regs

def evalStmtsMemWith (fnEnv : List (String × MLIRFunc)) (evalCall : EvalCallMem)
    (stmtFuel loopFuel : Nat) (stmts : List MLIRStmt) (st : VMExecState) : VMExecState :=
  stmts.foldl (fun acc s => evalStmtMemWith fnEnv evalCall stmtFuel loopFuel s acc) st

mutual
/-- Evaluate a single `MLIRStmt` with bounded `loopFuel` and `evalCall`. -/
def evalStmtStatefulWith (fnEnv : List (String × MLIRFunc))
    (evalCall : String → List Int → List Int → Int × List Int)
    (loopFuel : Nat) (stmt : MLIRStmt) (st : VMExecState) : VMExecState :=
  let evalCallMem (callee : String) (args : List Int) (m : List (Reg × List (Nat × Int))) (s : List Int) :=
    let (r, s') := evalCall callee args s
    (r, m, s')
  evalStmtMemWith fnEnv evalCallMem 16 loopFuel stmt st

/-- Evaluate a list of `MLIRStmt` sequentially. -/
def evalStmtsStatefulWith (fnEnv : List (String × MLIRFunc))
    (evalCall : String → List Int → List Int → Int × List Int)
    (loopFuel : Nat) (stmts : List MLIRStmt) (st : VMExecState) : VMExecState :=
  let evalCallMem (callee : String) (args : List Int) (m : List (Reg × List (Nat × Int))) (s : List Int) :=
    let (r, s') := evalCall callee args s
    (r, m, s')
  evalStmtsMemWith fnEnv evalCallMem 16 loopFuel stmts st
end

def evalFuncStatefulMem (callFuel loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (f : MLIRFunc) (argVals : List Int)
    (mem : List (Reg × List (Nat × Int))) (stdin : List Int) :
    Int × List (Reg × List (Nat × Int)) × List Int :=
  let evalCall : EvalCallMem := fun callee args memIn stdinIn =>
    match callFuel with
    | 0 => (0, memIn, stdinIn)
    | cf' + 1 =>
      match lookupFunc fnEnv callee with
      | none => (0, memIn, stdinIn)
      | some g => evalFuncStatefulMem cf' loopFuel fnEnv g args memIn stdinIn
  let initRegs := bindRegList [] (f.params.map Prod.fst) argVals
  let st0 : VMExecState := { regs := initRegs, mem := mem, stdin := stdin }
  let st1 :=
    if f.stmts.isEmpty then
      let (t', mem', stdin') := evalOpsTrieWith fnEnv evalCall f.ops (RegTrie.ofList st0.regs) st0.mem st0.stdin
      { regs := t'.toList, mem := mem', stdin := stdin' }
    else evalStmtsMemWith fnEnv evalCall 16 loopFuel f.stmts st0
  (regGetInt st1.regs f.retVal, st1.mem, st1.stdin)

/-- Evaluate a stateful `MLIRFunc` with explicit `callFuel` and `loopFuel`. -/
def evalFuncStatefulFuel (callFuel loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (f : MLIRFunc) (argVals : List Int) (stdin : List Int) : Int × List Int :=
  let (res, _, stdin') := evalFuncStatefulMem callFuel loopFuel fnEnv f argVals [] stdin
  (res, stdin')

/-- Evaluate flat `MLIROp`s against `VMExecState` with bounded `callFuel` and `loopFuel`. -/
def evalOpsStateful (callFuel loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (ops : List MLIROp) (st : VMExecState) : VMExecState :=
  evalOpsStatefulWith fnEnv (fun callee args stdinIn =>
    match callFuel with
    | 0 => (0, stdinIn)
    | cf' + 1 =>
      match lookupFunc fnEnv callee with
      | none => (0, stdinIn)
      | some g => evalFuncStatefulFuel cf' loopFuel fnEnv g args stdinIn) ops st

/-- Evaluate a stateful `MLIRFunc` (with `stmts`, `memref`, and `stdin`). -/
def evalFuncStateful (loopFuel : Nat) (fnEnv : List (String × MLIRFunc))
    (f : MLIRFunc) (argVals : List Int) (stdin : List Int) : Int :=
  (evalFuncStatefulFuel 4 loopFuel fnEnv f argVals stdin).1

private def printType : MLIRType → String
  | .i1 => "i1"
  | .i8 => "i8"
  | .i32 => "i32"
  | .i64 => "i64"
  | .ptr => "!llvm.ptr"
  | .void => "()"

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

private def printRegId : Reg → String
  | .named s => s
  | .param i => s!"p{i}"
  | .tmp i => s!"lv_{i}"
  | .proj base i => s!"{base}_{i}"

private def printOp (indent : String) (fnEnv : List (String × MLIRFunc)) : MLIROp → String
  | .constI64 dst val => s!"{indent}%{printReg dst} = arith.constant {val} : i64"
  | .constI32 dst val => s!"{indent}%{printReg dst} = arith.constant {val} : i32"
  | .addi64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.addi %{printReg lhs}, %{printReg rhs} : i64"
  | .subi64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.subi %{printReg lhs}, %{printReg rhs} : i64"
  | .mulI64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.muli %{printReg lhs}, %{printReg rhs} : i64"
  | .andi64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.andi %{printReg lhs}, %{printReg rhs} : i64"
  | .ori64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.ori %{printReg lhs}, %{printReg rhs} : i64"
  | .xori64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.xori %{printReg lhs}, %{printReg rhs} : i64"
  | .shli64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.shli %{printReg lhs}, %{printReg rhs} : i64"
  | .shrui64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.shrui %{printReg lhs}, %{printReg rhs} : i64"
  | .divui64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.divui %{printReg lhs}, %{printReg rhs} : i64"
  | .remui64 dst lhs rhs => s!"{indent}%{printReg dst} = arith.remui %{printReg lhs}, %{printReg rhs} : i64"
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
  | .callExtern dst callee args argTys retTy =>
    let argStr := String.intercalate ", " (args.map (fun a => s!"%{printReg a}"))
    let pTys := String.intercalate ", " (argTys.map printType)
    s!"{indent}%{printReg dst} = func.call @{callee}({argStr}) : ({pTys}) -> {printType retTy}"
  | .callVoidExtern callee args argTys =>
    let argStr := String.intercalate ", " (args.map (fun a => s!"%{printReg a}"))
    let pTys := String.intercalate ", " (argTys.map printType)
    s!"{indent}func.call @{callee}({argStr}) : ({pTys}) -> ()"
  | .extsi32to64 dst src =>
    s!"{indent}%{printReg dst} = arith.extsi %{printReg src} : i32 to i64"
  | .extui8to64 dst src =>
    s!"{indent}%{printReg dst} = arith.extui %{printReg src} : i8 to i64"
  | .trunci64to8 dst src =>
    s!"{indent}%{printReg dst} = arith.trunci %{printReg src} : i64 to i8"
  | .trunci64to32 dst src =>
    s!"{indent}%{printReg dst} = arith.trunci %{printReg src} : i64 to i32"
  | .addrOf dst sym =>
    s!"{indent}%{printReg dst} = llvm.mlir.addressof @{sym} : !llvm.ptr"
  | .funcPtr dst sym =>
    s!"{indent}%{printReg dst}_fn = func.constant @{sym} : (!llvm.ptr) -> !llvm.ptr\n{indent}%{printReg dst} = builtin.unrealized_conversion_cast %{printReg dst}_fn : (!llvm.ptr) -> !llvm.ptr to !llvm.ptr"
  | .nullPtr dst =>
    s!"{indent}%{printReg dst} = llvm.mlir.zero : !llvm.ptr"
  | .ptrToI64 dst ptr =>
    s!"{indent}%{printReg dst} = llvm.ptrtoint %{printReg ptr} : !llvm.ptr to i64"
  | .ptrEq dst lhs rhs =>
    s!"{indent}%{printReg dst} = llvm.icmp \"eq\" %{printReg lhs}, %{printReg rhs} : !llvm.ptr"
  | .ptrNe dst lhs rhs =>
    s!"{indent}%{printReg dst} = llvm.icmp \"ne\" %{printReg lhs}, %{printReg rhs} : !llvm.ptr"
  | .gepPtr dst base idx =>
    s!"{indent}%{printReg dst} = llvm.getelementptr inbounds %{printReg base}[%{printReg idx}] : (!llvm.ptr, i64) -> !llvm.ptr, !llvm.ptr"
  | .loadPtr dst ptr =>
    s!"{indent}%{printReg dst} = llvm.load %{printReg ptr} \{alignment = 8 : i64} : !llvm.ptr -> !llvm.ptr"
  | .storePtr val ptr =>
    s!"{indent}llvm.store %{printReg val}, %{printReg ptr} \{alignment = 8 : i64} : !llvm.ptr, !llvm.ptr"
  | .gepI64 dst base idx =>
    s!"{indent}%{printReg dst} = llvm.getelementptr inbounds %{printReg base}[%{printReg idx}] : (!llvm.ptr, i64) -> !llvm.ptr, i64"
  | .loadI64Ptr dst ptr =>
    s!"{indent}%{printReg dst} = llvm.load %{printReg ptr} \{alignment = 8 : i64} : !llvm.ptr -> i64"
  | .loadI64Unaligned dst ptr =>
    s!"{indent}%{printReg dst} = llvm.load %{printReg ptr} \{alignment = 1 : i64} : !llvm.ptr -> i64"
  | .storeI64Ptr val ptr =>
    s!"{indent}llvm.store %{printReg val}, %{printReg ptr} \{alignment = 8 : i64} : i64, !llvm.ptr"
  | .gepI32 dst base idx =>
    s!"{indent}%{printReg dst} = llvm.getelementptr inbounds %{printReg base}[%{printReg idx}] : (!llvm.ptr, i64) -> !llvm.ptr, i32"
  | .loadI32Ptr dst ptr =>
    s!"{indent}%l32_{printRegId dst} = llvm.load %{printReg ptr} \{alignment = 4 : i64} : !llvm.ptr -> i32\n{indent}%{printReg dst} = arith.extui %l32_{printRegId dst} : i32 to i64"
  | .storeI32Ptr val ptr =>
    s!"{indent}%s32_{printRegId val}_{printRegId ptr} = arith.trunci %{printReg val} : i64 to i32\n{indent}llvm.store %s32_{printRegId val}_{printRegId ptr}, %{printReg ptr} \{alignment = 4 : i64} : i32, !llvm.ptr"
  | .cttzI64 dst src =>
    s!"{indent}%{printReg dst} = \"llvm.intr.cttz\"(%{printReg src}) <\{is_zero_poison = false}> : (i64) -> i64"
  | .ctpopI64 dst src =>
    s!"{indent}%{printReg dst} = \"llvm.intr.ctpop\"(%{printReg src}) : (i64) -> i64"
  | .gepI8 dst base idx =>
    s!"{indent}%{printReg dst} = llvm.getelementptr inbounds %{printReg base}[%{printReg idx}] : (!llvm.ptr, i64) -> !llvm.ptr, i8"
  | .loadI8Ptr dst ptr =>
    s!"{indent}%{printReg dst} = llvm.load %{printReg ptr} : !llvm.ptr -> i8"
  | .storeI8Ptr val ptr =>
    s!"{indent}llvm.store %{printReg val}, %{printReg ptr} : i8, !llvm.ptr"
  | .bufAlloca dst size =>
    s!"{indent}%{printReg dst} = memref.alloca() : memref<{size}xi64>"
  | .bufLoad dst buf idx size tag =>
    s!"{indent}%ic_{tag} = arith.index_cast %{printReg idx} : i64 to index\n{indent}%{printReg dst} = memref.load %{printReg buf}[%ic_{tag}] : memref<{size}xi64>"
  | .bufStore val buf idx size tag =>
    s!"{indent}%ic_{tag} = arith.index_cast %{printReg idx} : i64 to index\n{indent}memref.store %{printReg val}, %{printReg buf}[%ic_{tag}] : memref<{size}xi64>"

mutual
private def printStmtsIndent (fnEnv : List (String × MLIRFunc)) (indent : String) : List MLIRStmt → List String
  | [] => []
  | s :: rest => printStmtIndent fnEnv indent s :: printStmtsIndent fnEnv indent rest

private def printStmtIndent (fnEnv : List (String × MLIRFunc)) (indent : String) : MLIRStmt → String
  | .ops body =>
    String.intercalate "\n" (body.map (printOp indent fnEnv))
  | .whileI64 resBase stateInit condParams condOps condReg bodyParams bodyOps yieldRegs =>
    let inner := indent ++ "  "
    let n := stateInit.length
    let tys := String.intercalate ", " (List.replicate n "i64")
    let initPairs := (condParams.zip stateInit).map (fun (p, v) => s!"%{printReg p} = %{printReg v}")
    let header := s!"{indent}%{resBase}:{n} = scf.while ({String.intercalate ", " initPairs}) : ({tys}) -> ({tys}) \{"
    let cBody := condOps.map (printOp inner fnEnv)
    let cArgs := String.intercalate ", " (condParams.map (fun p => s!"%{printReg p}"))
    let condLine := s!"{inner}scf.condition(%{printReg condReg}) {cArgs} : {tys}"
    let mid := s!"{indent}} do \{"
    let bbArgs := String.intercalate ", " (bodyParams.map (fun p => s!"%{printReg p}: i64"))
    let bbLine := s!"{indent}^bb0({bbArgs}):"
    let bBody := bodyOps.map (printOp inner fnEnv)
    let yArgs := String.intercalate ", " (yieldRegs.map (fun r => s!"%{printReg r}"))
    let yieldLine := s!"{inner}scf.yield {yArgs} : {tys}"
    let close := s!"{indent}}"
    String.intercalate "\n" ([header] ++ cBody ++ [condLine, mid, bbLine] ++ bBody ++ [yieldLine, close])
  | .whileStmts resBase stateInit condParams condOps condReg bodyParams bodyStmts yieldRegs =>
    let inner := indent ++ "  "
    let n := stateInit.length
    let tys := String.intercalate ", " (List.replicate n "i64")
    let initPairs := (condParams.zip stateInit).map (fun (p, v) => s!"%{printReg p} = %{printReg v}")
    let header := s!"{indent}%{resBase}:{n} = scf.while ({String.intercalate ", " initPairs}) : ({tys}) -> ({tys}) \{"
    let cBody := condOps.map (printOp inner fnEnv)
    let cArgs := String.intercalate ", " (condParams.map (fun p => s!"%{printReg p}"))
    let condLine := s!"{inner}scf.condition(%{printReg condReg}) {cArgs} : {tys}"
    let mid := s!"{indent}} do \{"
    let bbArgs := String.intercalate ", " (bodyParams.map (fun p => s!"%{printReg p}: i64"))
    let bbLine := s!"{indent}^bb0({bbArgs}):"
    let bBody := printStmtsIndent fnEnv inner bodyStmts
    let yArgs := String.intercalate ", " (yieldRegs.map (fun r => s!"%{printReg r}"))
    let yieldLine := s!"{inner}scf.yield {yArgs} : {tys}"
    let close := s!"{indent}}"
    String.intercalate "\n" ([header] ++ cBody ++ [condLine, mid, bbLine] ++ bBody ++ [yieldLine, close])
  | .ifI64 res cond thenStmts thenYield elseStmts elseYield =>
    let inner := indent ++ "  "
    let header := s!"{indent}%{printReg res} = scf.if %{printReg cond} -> (i64) \{"
    let tBody := printStmtsIndent fnEnv inner thenStmts
    let tYield := s!"{inner}scf.yield %{printReg thenYield} : i64"
    let mid := s!"{indent}} else \{"
    let eBody := printStmtsIndent fnEnv inner elseStmts
    let eYield := s!"{inner}scf.yield %{printReg elseYield} : i64"
    let close := s!"{indent}}"
    String.intercalate "\n" ([header] ++ tBody ++ [tYield, mid] ++ eBody ++ [eYield, close])
end

private def printGlobal (g : GlobalStr) : String :=
  s!"  llvm.mlir.global internal constant @{g.sym}(\"{g.text}\\00\")"

private def printExtern (e : ExternDecl) : String :=
  let pTys := String.intercalate ", " (e.params.map printType)
  s!"  func.func private @{e.name}({pTys}) -> {printType e.retTy}"

private def isPtrType : MLIRType → Bool
  | .ptr => true
  | _ => false

private def countPtrParams (ps : List (Reg × MLIRType)) : Nat :=
  match ps with
  | [] => 0
  | p :: rest =>
    if isPtrType p.2 then countPtrParams rest + 1 else countPtrParams rest

private def isStReg : Reg → Bool
  | .named s => s == "st"
  | _ => false

private def printParam (singlePtr : Bool) (p : Reg × MLIRType) : String :=
  let base := s!"%{printReg p.1}: {printType p.2}"
  if isPtrType p.2 then
    if isStReg p.1 then
      if singlePtr then
        s!"{base} \{llvm.noalias, llvm.nonnull, llvm.align = 8 : i64}"
      else
        s!"{base} \{llvm.nonnull, llvm.align = 8 : i64}"
    else
      base
  else
    base

private def printFunc (fnEnv : List (String × MLIRFunc)) (f : MLIRFunc) : String :=
  let singlePtr := countPtrParams f.params == 1
  let paramStr := String.intercalate ", " (f.params.map (printParam singlePtr))
  let header :=
    if f.name == "main" then
      s!"  func.func @{f.name}({paramStr}) -> {printType f.retTy} \{"
    else
      s!"  func.func private @{f.name}({paramStr}) -> {printType f.retTy} attributes \{llvm.linkage = #llvm.linkage<internal>} \{"
  let body := if f.stmts.isEmpty then f.ops.map (printOp "    " fnEnv) else printStmtsIndent fnEnv "    " f.stmts
  let ret := s!"    return %{printReg f.retVal} : {printType f.retTy}"
  String.intercalate "\n" ([header] ++ body ++ [ret, "  }"])

/-- Thin pretty-printer from typed `MLIRModule` AST to MLIR text. -/
def printModule (m : MLIRModule) : String :=
  let fnEnv := m.funcs.map (fun f => (f.name, f))
  let prov := m.provenance.map (fun l => s!"// {l}")
  let globs := m.globals.map printGlobal
  let exts := m.externs.map printExtern
  let funcs := m.funcs.map (printFunc fnEnv)
  String.intercalate "\n" (prov ++ ["", "module {"] ++ globs ++ exts ++ funcs ++ ["}", ""])

end Titanium.Codegen
