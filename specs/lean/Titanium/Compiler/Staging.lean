import Titanium.Compiler.QTT

namespace Titanium.Compiler

/-- Two-Level Type Theory (2LTT) stage annotation: compile-time `metaStage` vs runtime `objStage`. -/
inductive Stage where
  | metaStage : Stage
  | objStage : Stage
  deriving BEq, DecidableEq, Repr

/-- Two-level staged expression supporting compile-time specialization and unrolling. -/
inductive StagedExpr where
  | var (idx : Nat) : StagedExpr
  | lit (st : Stage) (v : Nat) : StagedExpr
  | binOp (st : Stage) (op : CoreBinOp) (lhs rhs : StagedExpr) : StagedExpr
  | metaLet (val body : StagedExpr) : StagedExpr
  | metaIfZero (cond tBranch fBranch : StagedExpr) : StagedExpr
  | objLet (val body : StagedExpr) : StagedExpr
  | objIfZero (cond tBranch fBranch : StagedExpr) : StagedExpr
  | lift (e : StagedExpr) : StagedExpr
  deriving BEq, DecidableEq, Repr

/-- Monomorphized, closure-free first-order expression (output of 2LTT staging). -/
inductive FOExpr where
  | var (idx : Nat) : FOExpr
  | lit (v : Nat) : FOExpr
  | binOp (op : CoreBinOp) (lhs rhs : FOExpr) : FOExpr
  | letE (val body : FOExpr) : FOExpr
  | ifZero (cond tBranch fBranch : FOExpr) : FOExpr
  deriving BEq, DecidableEq, Repr

/-- Monomorphized first-order function in `FirstOrderLinearIR`. -/
structure FOFunc where
  name : String
  arity : Nat
  body : FOExpr
  deriving Repr

/-- Monomorphized, closure-free first-order program. -/
structure FirstOrderLinearIR where
  funcs : List FOFunc
  entry : FOExpr
  deriving Repr

/-- Lookup a `Nat` value in a list environment (0 default). -/
def natEnvGet (env : List Nat) (idx : Nat) : Nat :=
  match env with
  | [] => 0
  | v :: rest =>
    match idx with
    | 0 => v
    | k + 1 => natEnvGet rest k

/-- Lookup a compile-time `Meta` binding in `metaEnv` (`some v` for Meta, `none` for Obj). -/
def metaEnvGet (metaEnv : List (Option Nat)) (idx : Nat) : Option Nat :=
  match metaEnv with
  | [] => none
  | m :: rest =>
    match idx with
    | 0 => m
    | k + 1 => metaEnvGet rest k

/-- Map a unified De Bruijn index to its residual runtime `Obj` index by skipping `Meta` bindings. -/
def objIndex (metaEnv : List (Option Nat)) (idx : Nat) : Nat :=
  match metaEnv with
  | [] => idx
  | m :: rest =>
    match idx with
    | 0 => 0
    | k + 1 =>
      match m with
      | some _ => objIndex rest k
      | none => objIndex rest k + 1

/-- Check whether an expression is statically well-staged at the expected `Stage`. -/
def stageCheck (metaEnv : List (Option Nat)) (expected : Stage) (e : StagedExpr) : Bool :=
  match e with
  | .var idx =>
    match expected with
    | .metaStage =>
      match metaEnvGet metaEnv idx with
      | some _ => true
      | none => false
    | .objStage =>
      match metaEnvGet metaEnv idx with
      | none => true
      | some _ => false
  | .lit st _ =>
    match expected with
    | .metaStage =>
      match st with
      | .metaStage => true
      | .objStage => false
    | .objStage =>
      match st with
      | .metaStage => false
      | .objStage => true
  | .binOp st _ l r =>
    match expected with
    | .metaStage =>
      match st with
      | .metaStage => stageCheck metaEnv .metaStage l && stageCheck metaEnv .metaStage r
      | .objStage => false
    | .objStage =>
      match st with
      | .metaStage => false
      | .objStage => stageCheck metaEnv .objStage l && stageCheck metaEnv .objStage r
  | .metaLet val body =>
    stageCheck metaEnv .metaStage val && stageCheck (some 0 :: metaEnv) expected body
  | .metaIfZero c t f =>
    stageCheck metaEnv .metaStage c && stageCheck metaEnv expected t && stageCheck metaEnv expected f
  | .objLet val body =>
    match expected with
    | .metaStage => false
    | .objStage => stageCheck metaEnv .objStage val && stageCheck (none :: metaEnv) .objStage body
  | .objIfZero c t f =>
    match expected with
    | .metaStage => false
    | .objStage =>
      stageCheck metaEnv .objStage c && stageCheck metaEnv .objStage t && stageCheck metaEnv .objStage f
  | .lift inner =>
    match expected with
    | .metaStage => false
    | .objStage => stageCheck metaEnv .metaStage inner

/-- Compile-time `Stage.Meta` evaluator used during 2LTT specialization. -/
def evalMeta (metaEnv : List (Option Nat)) (e : StagedExpr) : Nat :=
  match e with
  | .var idx =>
    match metaEnvGet metaEnv idx with
    | some v => v
    | none => 0
  | .lit _ v => v
  | .binOp _ op l r => evalCoreBinOp op (evalMeta metaEnv l) (evalMeta metaEnv r)
  | .metaLet val body =>
    let v := evalMeta metaEnv val
    evalMeta (some v :: metaEnv) body
  | .metaIfZero c t f =>
    if evalMeta metaEnv c == 0 then evalMeta metaEnv t else evalMeta metaEnv f
  | .objLet _ _ => 0
  | .objIfZero _ _ _ => 0
  | .lift inner => evalMeta metaEnv inner

/-- 2LTT specialization and unrolling pass: evaluates `Stage.Meta` and emits residual `FOExpr`. -/
def specializeExpr (metaEnv : List (Option Nat)) (e : StagedExpr) : FOExpr :=
  match e with
  | .var idx =>
    match metaEnvGet metaEnv idx with
    | some v => .lit v
    | none => .var (objIndex metaEnv idx)
  | .lit _ v => .lit v
  | .binOp st op l r =>
    match st with
    | .metaStage => .lit (evalCoreBinOp op (evalMeta metaEnv l) (evalMeta metaEnv r))
    | .objStage => .binOp op (specializeExpr metaEnv l) (specializeExpr metaEnv r)
  | .metaLet val body =>
    let v := evalMeta metaEnv val
    specializeExpr (some v :: metaEnv) body
  | .metaIfZero c t f =>
    if evalMeta metaEnv c == 0 then
      specializeExpr metaEnv t
    else
      specializeExpr metaEnv f
  | .objLet val body =>
    .letE (specializeExpr metaEnv val) (specializeExpr (none :: metaEnv) body)
  | .objIfZero c t f =>
    .ifZero (specializeExpr metaEnv c) (specializeExpr metaEnv t) (specializeExpr metaEnv f)
  | .lift inner =>
    .lit (evalMeta metaEnv inner)

/-- Stage an `ErasedExpr` into a `StagedExpr` (first-order fragment, constant-folding literals). -/
def stageFromErased (e : ErasedExpr) : StagedExpr :=
  match e with
  | .var idx => .var idx
  | .lit v => .lit .objStage v
  | .binOp op l r => .binOp .objStage op (stageFromErased l) (stageFromErased r)
  | .letE val body => .objLet (stageFromErased val) (stageFromErased body)
  | .ifZero c t f => .objIfZero (stageFromErased c) (stageFromErased t) (stageFromErased f)
  | .lam _ => .lit .objStage 0
  | .app _ _ => .lit .objStage 0
  | .unit => .lit .objStage 0

/-- Compile-time 2LTT specialization from `ErasedExpr` to `FirstOrderLinearIR`. -/
def stageSpecialize (name : String) (arity : Nat) (e : ErasedExpr) : FirstOrderLinearIR :=
  let initMeta := List.replicate arity none
  let body := specializeExpr initMeta (stageFromErased e)
  { funcs := [{ name := name, arity := arity, body := body }]
  , entry := body
  }

/-- Specialize a `StagedExpr` directly into `FirstOrderLinearIR`. -/
def stageSpecializeStaged (name : String) (arity : Nat) (e : StagedExpr) : FirstOrderLinearIR :=
  let initMeta := List.replicate arity none
  let body := specializeExpr initMeta e
  { funcs := [{ name := name, arity := arity, body := body }]
  , entry := body
  }

/-- Big-step operational semantics for `StagedExpr` (evaluating both stages in one environment). -/
def evalStaged (env : List Nat) (e : StagedExpr) : Nat :=
  match e with
  | .var idx => natEnvGet env idx
  | .lit _ v => v
  | .binOp _ op l r => evalCoreBinOp op (evalStaged env l) (evalStaged env r)
  | .metaLet val body =>
    let v := evalStaged env val
    evalStaged (v :: env) body
  | .metaIfZero c t f =>
    if evalStaged env c == 0 then evalStaged env t else evalStaged env f
  | .objLet val body =>
    let v := evalStaged env val
    evalStaged (v :: env) body
  | .objIfZero c t f =>
    if evalStaged env c == 0 then evalStaged env t else evalStaged env f
  | .lift inner => evalStaged env inner

/-- Big-step operational semantics for monomorphized `FOExpr`. -/
def evalFO (env : List Nat) (e : FOExpr) : Nat :=
  match e with
  | .var idx => natEnvGet env idx
  | .lit v => v
  | .binOp op l r => evalCoreBinOp op (evalFO env l) (evalFO env r)
  | .letE val body =>
    let v := evalFO env val
    evalFO (v :: env) body
  | .ifZero c t f =>
    if evalFO env c == 0 then evalFO env t else evalFO env f

end Titanium.Compiler
