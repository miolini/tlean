import Titanium.Compiler.Staging

namespace Titanium.Compiler

/-- 1-graded linear IR operations over uniquely owned typed arena buffers. -/
inductive LinearOp where
  | constVal (dst : Nat) (v : Nat) : LinearOp
  | binOp (dst : Nat) (op : CoreBinOp) (lhs rhs : Nat) : LinearOp
  | bufRead (dst : Nat) (buf : Nat) (idxReg : Nat) : LinearOp
  | bufWrite (buf : Nat) (idxReg : Nat) (valReg : Nat) : LinearOp
  | selectVal (dst : Nat) (condReg tReg fReg : Nat) : LinearOp
  deriving BEq, DecidableEq, Repr

/-- A 1-graded linear program with owned buffer set, fixed buffer stride, and return register. -/
structure LinearProg where
  name : String
  numParams : Nat
  ownedBufs : List Nat
  bufStride : Nat
  ops : List LinearOp
  retReg : Nat
  deriving Repr

/-- Check membership in a `List Nat`. -/
def natListContains (xs : List Nat) (x : Nat) : Bool :=
  match xs with
  | [] => false
  | y :: rest => if y == x then true else natListContains rest x

/-- Check that a `List Nat` has no duplicate elements (unique linear ownership / non-aliasing). -/
def natListNoDup (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | y :: rest => !natListContains rest y && natListNoDup rest

/-- Check that all buffer accesses in `ops` target uniquely owned buffers. -/
def linearOpsOwned (owned : List Nat) (ops : List LinearOp) : Bool :=
  match ops with
  | [] => true
  | op :: rest =>
    let ok := match op with
      | .constVal _ _ => true
      | .binOp _ _ _ _ => true
      | .bufRead _ buf _ => natListContains owned buf
      | .bufWrite buf _ _ => natListContains owned buf
      | .selectVal _ _ _ _ => true
    ok && linearOpsOwned owned rest

/-- Full linear ownership and non-aliasing check for a `LinearProg`. -/
def linearProgWellOwned (p : LinearProg) : Bool :=
  natListNoDup p.ownedBufs && linearOpsOwned p.ownedBufs p.ops && (0 < p.bufStride)

/-- Functional register map lookup. -/
def linRegGet (regs : List (Nat × Nat)) (r : Nat) : Nat :=
  match regs with
  | [] => 0
  | (k, v) :: rest => if k == r then v else linRegGet rest r

/-- Functional register map update. -/
def linRegSet (regs : List (Nat × Nat)) (r v : Nat) : List (Nat × Nat) :=
  (r, v) :: regs

/-- Functional buffer slot lookup. -/
def slotGet (slots : List (Nat × Nat)) (idx : Nat) : Nat :=
  match slots with
  | [] => 0
  | (k, v) :: rest => if k == idx then v else slotGet rest idx

/-- Functional buffer slot update. -/
def slotSet (slots : List (Nat × Nat)) (idx v : Nat) : List (Nat × Nat) :=
  (idx, v) :: slots

/-- Functional arena lookup: returns the slot list for buffer `buf`. -/
def funcBufGet (arena : List (Nat × List (Nat × Nat))) (buf : Nat) : List (Nat × Nat) :=
  match arena with
  | [] => []
  | (k, s) :: rest => if k == buf then s else funcBufGet rest buf

/-- Functional arena update: returns a new arena with buffer `buf` updated. -/
def funcBufSet (arena : List (Nat × List (Nat × Nat))) (buf : Nat) (slots : List (Nat × Nat)) :
    List (Nat × List (Nat × Nat)) :=
  (buf, slots) :: arena

/-- Functional state-transition semantics for `LinearOp`s (copies buffer state on write). -/
def evalLinearFunctional (ops : List LinearOp)
    (regs : List (Nat × Nat)) (arena : List (Nat × List (Nat × Nat))) :
    List (Nat × Nat) × List (Nat × List (Nat × Nat)) :=
  match ops with
  | [] => (regs, arena)
  | op :: rest =>
    match op with
    | .constVal dst v =>
      evalLinearFunctional rest (linRegSet regs dst v) arena
    | .binOp dst bop l r =>
      let v := evalCoreBinOp bop (linRegGet regs l) (linRegGet regs r)
      evalLinearFunctional rest (linRegSet regs dst v) arena
    | .bufRead dst buf idxReg =>
      let idx := linRegGet regs idxReg
      let v := slotGet (funcBufGet arena buf) idx
      evalLinearFunctional rest (linRegSet regs dst v) arena
    | .bufWrite buf idxReg valReg =>
      let idx := linRegGet regs idxReg
      let v := linRegGet regs valReg
      let slots' := slotSet (funcBufGet arena buf) idx v
      evalLinearFunctional rest regs (funcBufSet arena buf slots')
    | .selectVal dst condReg tReg fReg =>
      let v := if linRegGet regs condReg != 0 then linRegGet regs tReg else linRegGet regs fReg
      evalLinearFunctional rest (linRegSet regs dst v) arena

/-- Flat in-place mutable-heap address calculation for buffer `buf` and element `idx`. -/
def flatAddr (stride buf idx : Nat) : Nat :=
  buf * stride + idx

/-- In-place flat-heap semantics for `LinearOp`s (mutates flat address `buf * stride + idx`). -/
def evalLinearInPlace (stride : Nat) (ops : List LinearOp)
    (regs : List (Nat × Nat)) (heap : List (Nat × Nat)) :
    List (Nat × Nat) × List (Nat × Nat) :=
  match ops with
  | [] => (regs, heap)
  | op :: rest =>
    match op with
    | .constVal dst v =>
      evalLinearInPlace stride rest (linRegSet regs dst v) heap
    | .binOp dst bop l r =>
      let v := evalCoreBinOp bop (linRegGet regs l) (linRegGet regs r)
      evalLinearInPlace stride rest (linRegSet regs dst v) heap
    | .bufRead dst buf idxReg =>
      let idx := linRegGet regs idxReg
      let v := slotGet heap (flatAddr stride buf idx)
      evalLinearInPlace stride rest (linRegSet regs dst v) heap
    | .bufWrite buf idxReg valReg =>
      let idx := linRegGet regs idxReg
      let v := linRegGet regs valReg
      evalLinearInPlace stride rest regs (slotSet heap (flatAddr stride buf idx) v)
    | .selectVal dst condReg tReg fReg =>
      let v := if linRegGet regs condReg != 0 then linRegGet regs tReg else linRegGet regs fReg
      evalLinearInPlace stride rest (linRegSet regs dst v) heap

/-- Scalar and pointer types in `TypedSSA`. -/
inductive SSAType where
  | i64 : SSAType
  | i1 : SSAType
  | ptr : SSAType
  deriving BEq, DecidableEq, Repr

/-- Typing context for intrinsically typed SSA values (head is most recent binding). -/
abbrev SSACtx := List SSAType

/-- Intrinsically typed De Bruijn SSA value reference. -/
inductive SSAVal : SSACtx → SSAType → Type where
  | zero {ctx : SSACtx} {t : SSAType} : SSAVal (t :: ctx) t
  | succ {ctx : SSACtx} {t u : SSAType} : SSAVal ctx t → SSAVal (u :: ctx) t
  deriving Repr

/-- Extract the De Bruijn index of an `SSAVal`. -/
def SSAVal.toIndex {ctx : SSACtx} {t : SSAType} : SSAVal ctx t → Nat
  | .zero => 0
  | .succ v => v.toIndex + 1

/-- Intrinsically typed SSA value-producing instruction. -/
inductive SSAInstr : SSACtx → SSAType → Type where
  | constI64 {ctx : SSACtx} (v : Nat) : SSAInstr ctx .i64
  | addI64 {ctx : SSACtx} (lhs rhs : SSAVal ctx .i64) : SSAInstr ctx .i64
  | subI64 {ctx : SSACtx} (lhs rhs : SSAVal ctx .i64) : SSAInstr ctx .i64
  | mulI64 {ctx : SSACtx} (lhs rhs : SSAVal ctx .i64) : SSAInstr ctx .i64
  | cmpEqI64 {ctx : SSACtx} (lhs rhs : SSAVal ctx .i64) : SSAInstr ctx .i1
  | cmpLtI64 {ctx : SSACtx} (lhs rhs : SSAVal ctx .i64) : SSAInstr ctx .i1
  | selectI64 {ctx : SSACtx} (cond : SSAVal ctx .i1) (tVal fVal : SSAVal ctx .i64) : SSAInstr ctx .i64
  | gepI64 {ctx : SSACtx} (base : SSAVal ctx .ptr) (idx : SSAVal ctx .i64) : SSAInstr ctx .ptr
  | loadI64 {ctx : SSACtx} (addr : SSAVal ctx .ptr) : SSAInstr ctx .i64
  deriving Repr

/-- Intrinsically typed SSA basic block with linear in-place stores and typed return. -/
inductive SSABlock : SSACtx → SSAType → Type where
  | ret {ctx : SSACtx} {t : SSAType} (v : SSAVal ctx t) : SSABlock ctx t
  | letInstr {ctx : SSACtx} {t r : SSAType}
      (instr : SSAInstr ctx t) (next : SSABlock (t :: ctx) r) : SSABlock ctx r
  | storeAndCont {ctx : SSACtx} {r : SSAType}
      (val : SSAVal ctx .i64) (addr : SSAVal ctx .ptr) (next : SSABlock ctx r) : SSABlock ctx r
  deriving Repr

/-- Intrinsically typed SSA function definition. -/
structure SSAFunc where
  name : String
  params : SSACtx
  retTy : SSAType
  body : SSABlock params retTy
  deriving Repr

/-- Runtime lookup of an `SSAVal` in a `Nat` value environment aligned with `ctx`. -/
def evalSSAVal {ctx : SSACtx} {t : SSAType} (env : List Nat) (v : SSAVal ctx t) : Nat :=
  natEnvGet env v.toIndex

/-- Operational semantics of a single `SSAInstr` against register environment and flat heap. -/
def evalSSAInstr {ctx : SSACtx} {t : SSAType}
    (env : List Nat) (heap : List (Nat × Nat)) (instr : SSAInstr ctx t) : Nat :=
  match instr with
  | .constI64 v => v
  | .addI64 l r => evalSSAVal env l + evalSSAVal env r
  | .subI64 l r => evalSSAVal env l - evalSSAVal env r
  | .mulI64 l r => evalSSAVal env l * evalSSAVal env r
  | .cmpEqI64 l r => if evalSSAVal env l == evalSSAVal env r then 1 else 0
  | .cmpLtI64 l r => if evalSSAVal env l < evalSSAVal env r then 1 else 0
  | .selectI64 c tVal fVal =>
    if evalSSAVal env c != 0 then evalSSAVal env tVal else evalSSAVal env fVal
  | .gepI64 base idx => evalSSAVal env base + evalSSAVal env idx
  | .loadI64 addr => slotGet heap (evalSSAVal env addr)

/-- Operational semantics of an `SSABlock`, returning `(result, finalHeap)`. -/
def evalSSABlock : {ctx : SSACtx} → {r : SSAType} →
    List Nat → List (Nat × Nat) → SSABlock ctx r → Nat × List (Nat × Nat)
  | _, _, env, heap, .ret v => (evalSSAVal env v, heap)
  | _, _, env, heap, .letInstr instr next =>
    let v := evalSSAInstr env heap instr
    evalSSABlock (v :: env) heap next
  | _, _, env, heap, .storeAndCont val addr next =>
    let a := evalSSAVal env addr
    let v := evalSSAVal env val
    evalSSABlock env (slotSet heap a v) next

/-- Operational semantics of an `SSAFunc`. -/
def evalSSAFunc (f : SSAFunc) (args : List Nat) (heap : List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  evalSSABlock args heap f.body

/-- Weaken a register-to-`SSAVal` map when pushing a new binding of type `u`. -/
def weakenRegMap {ctx : SSACtx} {u : SSAType}
    (m : List (Nat × SSAVal ctx .i64)) : List (Nat × SSAVal (u :: ctx) .i64) :=
  m.map (fun (p : Nat × SSAVal ctx .i64) => (p.1, SSAVal.succ p.2))

/-- Lookup a `LinearIR` register in the `SSAVal` map, falling back to `zeroVal`. -/
def lookupRegVal {ctx : SSACtx} (zeroVal : SSAVal ctx .i64)
    (m : List (Nat × SSAVal ctx .i64)) (r : Nat) : SSAVal ctx .i64 :=
  match m with
  | [] => zeroVal
  | (k, v) :: rest => if k == r then v else lookupRegVal zeroVal rest r

/-- Lower a list of `LinearOp`s into an intrinsically typed `SSABlock` with in-place heap updates. -/
def lowerLinearOps (stride : Nat) : {ctx : SSACtx} →
    SSAVal ctx .ptr →
    SSAVal ctx .i64 →
    List (Nat × SSAVal ctx .i64) →
    List LinearOp →
    Nat → SSABlock ctx .i64
  | _, _, zeroVal, regMap, [], retReg => .ret (lookupRegVal zeroVal regMap retReg)
  | _, basePtr, zeroVal, regMap, op :: rest, retReg =>
    match op with
    | .constVal dst v =>
      let regMap' := (dst, SSAVal.zero) :: weakenRegMap regMap
      .letInstr (.constI64 v)
        (lowerLinearOps stride (.succ basePtr) (.succ zeroVal) regMap' rest retReg)
    | .binOp dst bop l r =>
      let lv := lookupRegVal zeroVal regMap l
      let rv := lookupRegVal zeroVal regMap r
      match bop with
      | .add =>
        let regMap' := (dst, SSAVal.zero) :: weakenRegMap regMap
        .letInstr (.addI64 lv rv)
          (lowerLinearOps stride (.succ basePtr) (.succ zeroVal) regMap' rest retReg)
      | .sub =>
        let regMap' := (dst, SSAVal.zero) :: weakenRegMap regMap
        .letInstr (.subI64 lv rv)
          (lowerLinearOps stride (.succ basePtr) (.succ zeroVal) regMap' rest retReg)
      | .mul =>
        let regMap' := (dst, SSAVal.zero) :: weakenRegMap regMap
        .letInstr (.mulI64 lv rv)
          (lowerLinearOps stride (.succ basePtr) (.succ zeroVal) regMap' rest retReg)
      | .eq =>
        .letInstr (.cmpEqI64 lv rv)
          (.letInstr (.constI64 1)
            (.letInstr (.selectI64 (.succ .zero) .zero (.succ (.succ zeroVal)))
              (let regMap' := (dst, SSAVal.zero) :: weakenRegMap (weakenRegMap (weakenRegMap regMap))
               lowerLinearOps stride (.succ (.succ (.succ basePtr))) (.succ (.succ (.succ zeroVal))) regMap' rest retReg)))
      | .lt =>
        .letInstr (.cmpLtI64 lv rv)
          (.letInstr (.constI64 1)
            (.letInstr (.selectI64 (.succ .zero) .zero (.succ (.succ zeroVal)))
              (let regMap' := (dst, SSAVal.zero) :: weakenRegMap (weakenRegMap (weakenRegMap regMap))
               lowerLinearOps stride (.succ (.succ (.succ basePtr))) (.succ (.succ (.succ zeroVal))) regMap' rest retReg)))
    | .bufRead dst buf idxReg =>
      let iv := lookupRegVal zeroVal regMap idxReg
      .letInstr (.constI64 (buf * stride))
        (.letInstr (.addI64 .zero (.succ iv))
          (.letInstr (.gepI64 (.succ (.succ basePtr)) .zero)
            (.letInstr (.loadI64 .zero)
              (let regMap' := (dst, SSAVal.zero) :: weakenRegMap (weakenRegMap (weakenRegMap (weakenRegMap regMap)))
               lowerLinearOps stride (.succ (.succ (.succ (.succ basePtr)))) (.succ (.succ (.succ (.succ zeroVal)))) regMap' rest retReg))))
    | .bufWrite buf idxReg valReg =>
      let iv := lookupRegVal zeroVal regMap idxReg
      let vv := lookupRegVal zeroVal regMap valReg
      .letInstr (.constI64 (buf * stride))
        (.letInstr (.addI64 .zero (.succ iv))
          (.letInstr (.gepI64 (.succ (.succ basePtr)) .zero)
            (.storeAndCont (.succ (.succ (.succ vv))) .zero
              (lowerLinearOps stride (.succ (.succ (.succ basePtr))) (.succ (.succ (.succ zeroVal)))
                (weakenRegMap (weakenRegMap (weakenRegMap regMap))) rest retReg))))
    | .selectVal dst condReg tReg fReg =>
      let cv := lookupRegVal zeroVal regMap condReg
      let tv := lookupRegVal zeroVal regMap tReg
      let fv := lookupRegVal zeroVal regMap fReg
      .letInstr (.cmpEqI64 cv zeroVal)
        (.letInstr (.selectI64 .zero (.succ fv) (.succ tv))
          (let regMap' := (dst, SSAVal.zero) :: weakenRegMap (weakenRegMap regMap)
           lowerLinearOps stride (.succ (.succ basePtr)) (.succ (.succ zeroVal)) regMap' rest retReg))

/-- Lower a `LinearProg` to an intrinsically typed `SSAFunc` taking `(basePtr : ptr)`. -/
def lowerLinearToSSA (p : LinearProg) : SSAFunc :=
  { name := p.name
  , params := [.ptr]
  , retTy := .i64
  , body :=
      .letInstr (.constI64 0)
        (lowerLinearOps p.bufStride (.succ .zero) .zero [] p.ops p.retReg)
  }

end Titanium.Compiler
