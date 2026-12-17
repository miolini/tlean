namespace Titanium.Codegen.SelfHost

/-- Binary operators supported by the self-hosting spec evaluator. -/
inductive SBinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | eq
  | ne
  | lt
  | le
  | andB
  | orB
  | append
  deriving Repr, DecidableEq

/-- Runtime values for the self-hosting Lean evaluator (0 axioms). -/
inductive SVal where
  | vNat (n : Nat)
  | vBool (b : Bool)
  | vStr (bs : List Nat)
  | vList (xs : List SVal)
  | vPair (a b : SVal)
  | vCtor (tag : Nat) (args : List SVal)
  | vRec (fields : List (Nat × SVal))
  | vUnit
  deriving Repr

/-- Core executable AST for compiling and evaluating Lean spec modules. -/
inductive SExpr where
  | eNat (n : Nat)
  | eBool (b : Bool)
  | eStr (bs : List Nat)
  | eVar (id : Nat)
  | eCtor (tag : Nat) (args : List SExpr)
  | eList (xs : List SExpr)
  | ePair (a b : SExpr)
  | eRec (fields : List (Nat × SExpr))
  | eProj (e : SExpr) (field : Nat)
  | eBin (op : SBinOp) (a b : SExpr)
  | eIf (c t f : SExpr)
  | eLet (x : Nat) (v b : SExpr)
  | eApp (fn arg : SExpr)
  | eMatch (scrut : SExpr) (arms : List (Nat × List Nat × SExpr))
  deriving Repr

private def asVNat? : SVal → Option Nat
  | .vNat n => some n
  | .vBool _ => none
  | .vStr _ => none
  | .vList _ => none
  | .vPair _ _ => none
  | .vCtor _ _ => none
  | .vRec _ => none
  | .vUnit => none

private def asVBool? : SVal → Option Bool
  | .vNat _ => none
  | .vBool b => some b
  | .vStr _ => none
  | .vList _ => none
  | .vPair _ _ => none
  | .vCtor _ _ => none
  | .vRec _ => none
  | .vUnit => none

private def asVStr? : SVal → Option (List Nat)
  | .vNat _ => none
  | .vBool _ => none
  | .vStr bs => some bs
  | .vList _ => none
  | .vPair _ _ => none
  | .vCtor _ _ => none
  | .vRec _ => none
  | .vUnit => none

private def asVList? : SVal → Option (List SVal)
  | .vNat _ => none
  | .vBool _ => none
  | .vStr _ => none
  | .vList xs => some xs
  | .vPair _ _ => none
  | .vCtor _ _ => none
  | .vRec _ => none
  | .vUnit => none

def asVCtor? : SVal → Option (Nat × List SVal)
  | .vNat _ => none
  | .vBool _ => none
  | .vStr _ => none
  | .vList _ => none
  | .vPair _ _ => none
  | .vCtor tag args => some (tag, args)
  | .vRec _ => none
  | .vUnit => none

def asVRec? : SVal → Option (List (Nat × SVal))
  | .vNat _ => none
  | .vBool _ => none
  | .vStr _ => none
  | .vList _ => none
  | .vPair _ _ => none
  | .vCtor _ _ => none
  | .vRec fs => some fs
  | .vUnit => none

private def asEVar? : SExpr → Option Nat
  | .eNat _ => none
  | .eBool _ => none
  | .eStr _ => none
  | .eVar id => some id
  | .eCtor _ _ => none
  | .eList _ => none
  | .ePair _ _ => none
  | .eRec _ => none
  | .eProj _ _ => none
  | .eBin _ _ _ => none
  | .eIf _ _ _ => none
  | .eLet _ _ _ => none
  | .eApp _ _ => none
  | .eMatch _ _ => none

private def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && listNatEq xs ys

mutual
private def sValEq : SVal → SVal → Bool
  | .vNat a, v =>
    match asVNat? v with
    | some b => a == b
    | none => false
  | .vBool a, v =>
    match asVBool? v with
    | some b => a == b
    | none => false
  | .vStr a, v =>
    match asVStr? v with
    | some b => listNatEq a b
    | none => false
  | .vList xs, v =>
    match asVList? v with
    | some ys => sValListEq xs ys
    | none => false
  | .vPair a1 b1, v =>
    match v with
    | .vPair a2 b2 => sValEq a1 a2 && sValEq b1 b2
    | .vNat _ => false
    | .vBool _ => false
    | .vStr _ => false
    | .vList _ => false
    | .vCtor _ _ => false
    | .vRec _ => false
    | .vUnit => false
  | .vCtor t1 a1, v =>
    match asVCtor? v with
    | some (t2, a2) => t1 == t2 && sValListEq a1 a2
    | none => false
  | .vRec f1, v =>
    match asVRec? v with
    | some f2 => sValRecEq f1 f2
    | none => false
  | .vUnit, v =>
    match v with
    | .vUnit => true
    | .vNat _ => false
    | .vBool _ => false
    | .vStr _ => false
    | .vList _ => false
    | .vPair _ _ => false
    | .vCtor _ _ => false
    | .vRec _ => false

private def sValListEq : List SVal → List SVal → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => sValEq x y && sValListEq xs ys

private def sValRecEq : List (Nat × SVal) → List (Nat × SVal) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (k1, v1) :: r1, (k2, v2) :: r2 => k1 == k2 && sValEq v1 v2 && sValRecEq r1 r2
end

private def evalNatBin (f : Nat → Nat → SVal) (a b : SVal) : Option SVal :=
  match asVNat? a with
  | none => none
  | some x =>
    match asVNat? b with
    | none => none
    | some y => some (f x y)

private def evalBoolBin (f : Bool → Bool → Bool) (a b : SVal) : Option SVal :=
  match asVBool? a with
  | none => none
  | some x =>
    match asVBool? b with
    | none => none
    | some y => some (.vBool (f x y))

private def evalAppendBin (a b : SVal) : Option SVal :=
  match asVStr? a with
  | some x =>
    match asVStr? b with
    | some y => some (.vStr (x ++ y))
    | none => none
  | none =>
    match asVList? a with
    | some x =>
      match asVList? b with
      | some y => some (.vList (x ++ y))
      | none => none
    | none => none

/-- Evaluate a binary operator over `SVal` constructively. -/
def evalBinOp (op : SBinOp) (a b : SVal) : Option SVal :=
  match op with
  | .add => evalNatBin (fun x y => .vNat (x + y)) a b
  | .sub => evalNatBin (fun x y => .vNat (x - y)) a b
  | .mul => evalNatBin (fun x y => .vNat (x * y)) a b
  | .div => evalNatBin (fun x y => .vNat (x / y)) a b
  | .mod => evalNatBin (fun x y => .vNat (x % y)) a b
  | .eq => some (.vBool (sValEq a b))
  | .ne => some (.vBool (!(sValEq a b)))
  | .lt => evalNatBin (fun x y => .vBool (x < y)) a b
  | .le => evalNatBin (fun x y => .vBool (x <= y)) a b
  | .andB => evalBoolBin (fun x y => x && y) a b
  | .orB => evalBoolBin (fun x y => x || y) a b
  | .append => evalAppendBin a b

def lookupEnv (id : Nat) : List (Nat × SVal) → Option SVal
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupEnv id rest

def lookupDef (id : Nat) : List (Nat × Nat × SExpr) → Option (Nat × SExpr)
  | [] => none
  | (k, p, body) :: rest => if k == id then some (p, body) else lookupDef id rest

def bindVars : List Nat → List SVal → List (Nat × SVal) → List (Nat × SVal)
  | [], _, env => env
  | _ :: _, [], env => env
  | p :: ps, v :: vs, env => (p, v) :: bindVars ps vs env

def lookupMatchArm (tag : Nat) : List (Nat × List Nat × SExpr) → Option (List Nat × SExpr)
  | [] => none
  | (t, ps, body) :: rest => if t == tag then some (ps, body) else lookupMatchArm tag rest

def mapEvalList (evalOne : SExpr → Option SVal) : List SExpr → Option (List SVal)
  | [] => some []
  | x :: xs =>
    match evalOne x with
    | none => none
    | some v =>
      match mapEvalList evalOne xs with
      | none => none
      | some vs => some (v :: vs)

def mapEvalFields (evalOne : SExpr → Option SVal) : List (Nat × SExpr) → Option (List (Nat × SVal))
  | [] => some []
  | (k, x) :: xs =>
    match evalOne x with
    | none => none
    | some v =>
      match mapEvalFields evalOne xs with
      | none => none
      | some vs => some ((k, v) :: vs)

/-- Fuel-bounded deterministic evaluator for `SExpr` (structural on `fuel`, 0 axioms). -/
def evalSExpr (fuel : Nat) (defs : List (Nat × Nat × SExpr)) (env : List (Nat × SVal)) (e : SExpr) : Option SVal :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match e with
    | .eNat n => some (.vNat n)
    | .eBool b => some (.vBool b)
    | .eStr bs => some (.vStr bs)
    | .eVar id => lookupEnv id env
    | .eCtor tag args =>
      match mapEvalList (evalSExpr f defs env) args with
      | some vs => some (.vCtor tag vs)
      | none => none
    | .eList xs =>
      match mapEvalList (evalSExpr f defs env) xs with
      | some vs => some (.vList vs)
      | none => none
    | .ePair a b =>
      match evalSExpr f defs env a with
      | none => none
      | some va =>
        match evalSExpr f defs env b with
        | none => none
        | some vb => some (.vPair va vb)
    | .eRec fields =>
      match mapEvalFields (evalSExpr f defs env) fields with
      | some fs => some (.vRec fs)
      | none => none
    | .eProj inner fld =>
      match evalSExpr f defs env inner with
      | none => none
      | some iv =>
        match asVRec? iv with
        | some fs => lookupEnv fld fs
        | none => none
    | .eBin op a b =>
      match evalSExpr f defs env a with
      | none => none
      | some va =>
        match evalSExpr f defs env b with
        | none => none
        | some vb => evalBinOp op va vb
    | .eIf c t el =>
      match evalSExpr f defs env c with
      | none => none
      | some cv =>
        match asVBool? cv with
        | some b => if b then evalSExpr f defs env t else evalSExpr f defs env el
        | none => none
    | .eLet x v b =>
      match evalSExpr f defs env v with
      | some vv => evalSExpr f defs ((x, vv) :: env) b
      | none => none
    | .eApp fn arg =>
      match asEVar? fn with
      | none => none
      | some fnId =>
        match lookupDef fnId defs with
        | none => none
        | some (p, body) =>
          match evalSExpr f defs env arg with
          | none => none
          | some va => evalSExpr f defs ((p, va) :: env) body
    | .eMatch scrut arms =>
      match evalSExpr f defs env scrut with
      | none => none
      | some sv =>
        match asVCtor? sv with
        | none => none
        | some (tag, args) =>
          match lookupMatchArm tag arms with
          | some (ps, body) => evalSExpr f defs (bindVars ps args env) body
          | none => none

private def natIn (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else natIn x ys

private def lookupGraph (modId : Nat) : List (Nat × List Nat) → List Nat
  | [] => []
  | (m, deps) :: rest => if m == modId then deps else lookupGraph modId rest

private def anyImportCycle (checkOne : Nat → Bool) : List Nat → Bool
  | [] => false
  | d :: ds => checkOne d || anyImportCycle checkOne ds

/-- Detect import cycles in a module dependency graph (structural on `fuel`, 0 axioms). -/
def hasImportCycle (fuel : Nat) (graph : List (Nat × List Nat)) (visiting : List Nat) (modId : Nat) : Bool :=
  if natIn modId visiting then true
  else
    match fuel with
    | 0 => true
    | f + 1 => anyImportCycle (hasImportCycle f graph (modId :: visiting)) (lookupGraph modId graph)

private def allDepsLoaded (loaded : List Nat) : List Nat → Bool
  | [] => true
  | d :: ds => natIn d loaded && allDepsLoaded loaded ds

private def topoOrderLoop (graph : List (Nat × List Nat)) (loaded : List Nat) : List Nat → Bool
  | [] => true
  | m :: ms =>
    if allDepsLoaded loaded (lookupGraph m graph) then
      topoOrderLoop graph (m :: loaded) ms
    else false

/-- Check whether `order` is a valid topological compilation order for `graph`. -/
def topoOrderValid (graph : List (Nat × List Nat)) (order : List Nat) : Bool :=
  topoOrderLoop graph [] order

private def startsWithBytes : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => p == b && startsWithBytes ps bs

private def containsBytes (pat : List Nat) : List Nat → Bool
  | [] => false
  | b :: bs => startsWithBytes pat (b :: bs) || containsBytes pat bs

private def isIdentChar (b : Nat) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 95 || b == 46

private def dropN (n : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs =>
    match n with
    | 0 => b :: bs
    | k + 1 => dropN k bs

private def scanKeywordLoop (pat : List Nat) (inComment inString escaped prevIdent prevDash : Bool) : List Nat → Bool
  | [] => false
  | b :: bs =>
    if inComment then
      scanKeywordLoop pat (b != 10) false false false false bs
    else if inString then
      if escaped then scanKeywordLoop pat false true false false false bs
      else if b == 92 then scanKeywordLoop pat false true true false false bs
      else if b == 34 then scanKeywordLoop pat false false false false false bs
      else scanKeywordLoop pat false true false false false bs
    else if b == 45 && prevDash then
      scanKeywordLoop pat true false false false false bs
    else if b == 45 then
      scanKeywordLoop pat false false false (isIdentChar b) true bs
    else if b == 34 then
      scanKeywordLoop pat false true false false false bs
    else if !prevIdent && startsWithBytes pat (b :: bs) then
      let after := dropN pat.length (b :: bs)
      match after with
      | [] => true
      | nxt :: _ =>
        if !(isIdentChar nxt) then true
        else scanKeywordLoop pat false false false (isIdentChar b) false bs
    else
      scanKeywordLoop pat false false false (isIdentChar b) false bs

private def containsKeywordOutsideComments (pat : List Nat) (prevIdent : Bool) (bs : List Nat) : Bool :=
  scanKeywordLoop pat false false false prevIdent false bs

private def scanAttrLoop (pat : List Nat) (inComment inString escaped prevDash : Bool) : List Nat → Bool
  | [] => false
  | b :: bs =>
    if inComment then
      scanAttrLoop pat (b != 10) false false false bs
    else if inString then
      if escaped then scanAttrLoop pat false true false false bs
      else if b == 92 then scanAttrLoop pat false true true false bs
      else if b == 34 then scanAttrLoop pat false false false false bs
      else scanAttrLoop pat false true false false bs
    else if b == 45 && prevDash then
      scanAttrLoop pat true false false false bs
    else if b == 45 then
      scanAttrLoop pat false false false true bs
    else if b == 34 then
      scanAttrLoop pat false true false false bs
    else if startsWithBytes pat (b :: bs) then true
    else scanAttrLoop pat false false false false bs

private def containsAttrPrefix (pat : List Nat) (bs : List Nat) : Bool :=
  scanAttrLoop pat false false false false bs

/-- Constructive source-level project auditor (0 axioms):
    rejects forbidden constructs (`sorry`, `admit`, `sorryAx`, `native_decide`,
    `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by`,
    `@[extern`, `dbg_trace`, plus `noncomputable`/`partial` in strict namespaces),
    Unicode em/en dashes, and `/Users/` or `/home/` host paths. -/
def auditSourceBytes (strictNamespace : Bool) (bs : List Nat) : Bool :=
  let kwSorry := [115, 111, 114, 114, 121]
  let kwAdmit := [97, 100, 109, 105, 116]
  let kwSorryAx := [115, 111, 114, 114, 121, 65, 120]
  let kwNativeDecide := [110, 97, 116, 105, 118, 101, 95, 100, 101, 99, 105, 100, 101]
  let kwReduceBool := [76, 101, 97, 110, 46, 111, 102, 82, 101, 100, 117, 99, 101, 66, 111, 111, 108]
  let kwTrustCompiler := [76, 101, 97, 110, 46, 116, 114, 117, 115, 116, 67, 111, 109, 112, 105, 108, 101, 114]
  let kwUnsafe := [117, 110, 115, 97, 102, 101]
  let kwDbgTrace := [100, 98, 103, 95, 116, 114, 97, 99, 101]
  let kwNoncomp := [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101]
  let kwPartial := [112, 97, 114, 116, 105, 97, 108]
  let attrImplBy := [64, 91, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 95, 98, 121]
  let attrExtern := [64, 91, 101, 120, 116, 101, 114, 110]
  let emDash := [0xE2, 0x80, 0x94]
  let enDash := [0xE2, 0x80, 0x93]
  let usersPath := [47, 85, 115, 101, 114, 115, 47]
  let homePath := [47, 104, 111, 109, 101, 47]
  let badCommon :=
    containsKeywordOutsideComments kwSorry false bs ||
    containsKeywordOutsideComments kwAdmit false bs ||
    containsKeywordOutsideComments kwSorryAx false bs ||
    containsKeywordOutsideComments kwNativeDecide false bs ||
    containsKeywordOutsideComments kwReduceBool false bs ||
    containsKeywordOutsideComments kwTrustCompiler false bs ||
    containsKeywordOutsideComments kwUnsafe false bs ||
    containsKeywordOutsideComments kwDbgTrace false bs ||
    containsAttrPrefix attrImplBy bs ||
    containsAttrPrefix attrExtern bs ||
    containsBytes emDash bs ||
    containsBytes enDash bs ||
    containsBytes usersPath bs ||
    containsBytes homePath bs
  let badStrict :=
    if strictNamespace then
      containsKeywordOutsideComments kwNoncomp false bs ||
      containsKeywordOutsideComments kwPartial false bs
    else false
  !(badCommon || badStrict)

end Titanium.Codegen.SelfHost
