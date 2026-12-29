import Titanium.Kernel.TypeCheck
import Titanium.Kernel.ExprArena

namespace Titanium.Frontend.Export

open Titanium.Kernel

/-- Top-level exported environment item (declaration or inductive block). -/
inductive ExportItem where
  | decl : Decl → ExportItem
  | ind : Nat → Decl → List (Nat × Expr) → ExportItem
  | recursor : Decl → RecInfo → ExportItem
  deriving Repr

/-- Parsed state of a `lean4export` file (levels, expressions, declarations, and items). -/
structure ExportState where
  levels : List (Nat × Level) := [(0, .zero)]
  exprs : List (Nat × Expr) := []
  decls : List Decl := []
  items : List ExportItem := []
  natName : Option Nat := none
  strName : Option Nat := none
  quotInit : Bool := false
  deriving Repr

private def charsEq (xs ys : List Char) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | c1 :: r1 =>
    match ys with
    | [] => false
    | c2 :: r2 => c1.toNat == c2.toNat && charsEq r1 r2

private def tokEq (a b : List Char) : Bool :=
  charsEq a b

private def splitLinesCharsGo (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
  | [] =>
    match cur with
    | [] => acc.reverse
    | _ :: _ => (cur.reverse :: acc).reverse
  | c :: rest =>
    if c.toNat == 10 then
      splitLinesCharsGo [] (cur.reverse :: acc) rest
    else if c.toNat == 13 then
      splitLinesCharsGo cur acc rest
    else
      splitLinesCharsGo (c :: cur) acc rest

private def splitSpacesCharsGo (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
  | [] =>
    match cur with
    | [] => acc.reverse
    | _ :: _ => (cur.reverse :: acc).reverse
  | c :: rest =>
    if c.toNat == 32 || c.toNat == 9 then
      match cur with
      | [] => splitSpacesCharsGo [] acc rest
      | _ :: _ => splitSpacesCharsGo [] (cur.reverse :: acc) rest
    else
      splitSpacesCharsGo (c :: cur) acc rest

/-- A natural literal and the numeric component of a name are data.
    Only their payloads can use the whole word. -/
def legacyPayload (tag pos : Nat) : Bool :=
  (tag == 174 && pos == 1) || (tag == 457 && pos == 2)

/-- A reference must fit within the expression table.
    Reject overflow instead of substituting a different index. -/
def legacyDigit (literal : Bool) (acc digit : Nat) : Option Nat :=
  let value := acc * 10 + digit
  if Nat.blt digit 10 && Nat.blt value (if literal then 2^64 else 2^27) then
    some value
  else none

private def parseCharsNatGo (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
    let d := c.toNat
    if d >= 48 && d <= 57 then
      parseCharsNatGo (acc * 10 + (d - 48)) rest
    else
      none

private def parseCharsNat : List Char → Option Nat
  | [] => none
  | c :: rest => parseCharsNatGo 0 (c :: rest)

private def isVersionTokenGo (hasDig hasDotF : Bool) : List Char → Bool
  | [] => hasDig && hasDotF
  | c :: rest =>
    let d := c.toNat
    if d >= 48 && d <= 57 then
      isVersionTokenGo true hasDotF rest
    else if d == 46 then
      isVersionTokenGo hasDig true rest
    else
      false

private def isVersionToken (cs : List Char) : Bool :=
  isVersionTokenGo false false cs

private def hasDeclName (ds : List Decl) (nid : Nat) : Bool :=
  match ds with
  | [] => false
  | d :: rest => if d.name == nid then true else hasDeclName rest nid

private def isValidBinderInfo (tok : List Char) : Bool :=
  if tokEq tok ['#', 'B', 'D'] || tokEq tok ['#', 'B', 'I'] ||
     tokEq tok ['#', 'B', 'S'] || tokEq tok ['#', 'B', 'C'] then
    true
  else
    match parseCharsNat tok with
    | none => false
    | some n => n <= 3

private def natLookup {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else natLookup rest key

private def exprCollectDeps : Expr → List Nat
  | .sort _ => []
  | .bvar _ => []
  | .const n _ => [n]
  | .app f a => exprCollectDeps f ++ exprCollectDeps a
  | .lam d b => exprCollectDeps d ++ exprCollectDeps b
  | .forallE d b => exprCollectDeps d ++ exprCollectDeps b
  | .letE t v b => exprCollectDeps t ++ exprCollectDeps v ++ exprCollectDeps b
  | .lit _ => []
  | .proj s _ e => s :: exprCollectDeps e

private def pushUniqueNat (xs : List Nat) (x : Nat) : List Nat :=
  if xs.any (fun y => y == x) then xs else xs ++ [x]

private def dedupNatsGo (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | x :: rest => dedupNatsGo (pushUniqueNat acc x) rest

private def parseTwoNats (a b : List Char) : Option (Nat × Nat) :=
  match parseCharsNat a with
  | none => none
  | some x =>
    match parseCharsNat b with
    | none => none
    | some y => some (x, y)

private def parseThreeNats (a b c : List Char) : Option (Nat × Nat × Nat) :=
  match parseTwoNats a b with
  | none => none
  | some (x, y) =>
    match parseCharsNat c with
    | none => none
    | some z => some (x, y, z)

private def lookupTwo {α : Type} (xs : List (Nat × α)) (k1 k2 : Nat) : Option (α × α) :=
  match natLookup xs k1 with
  | none => none
  | some v1 =>
    match natLookup xs k2 with
    | none => none
    | some v2 => some (v1, v2)

private def lookupThree {α : Type} (xs : List (Nat × α)) (k1 k2 k3 : Nat) : Option (α × α × α) :=
  match lookupTwo xs k1 k2 with
  | none => none
  | some (v1, v2) =>
    match natLookup xs k3 with
    | none => none
    | some v3 => some (v1, v2, v3)

private def parseNatList : List (List Char) → Option (List Nat)
  | [] => some []
  | t :: rest =>
    match parseCharsNat t with
    | none => none
    | some n =>
      match parseNatList rest with
      | none => none
      | some ns => some (n :: ns)

private def lookupLevelList (levels : List (Nat × Level)) : List Nat → Option (List Level)
  | [] => some []
  | u :: rest =>
    match natLookup levels u with
    | none => none
    | some l =>
      match lookupLevelList levels rest with
      | none => none
      | some ls => some (l :: ls)

private def findDeclByName : List Decl → Nat → Option Decl
  | [], _ => none
  | d :: rest, nid => if d.name == nid then some d else findDeclByName rest nid

private def parseIndCtors (exprs : List (Nat × Expr)) (decls : List Decl)
    (count : Nat) (toks : List (List Char)) (acc : List (Nat × Expr)) :
    Except String (List (Nat × Expr) × List (List Char)) :=
  match count with
  | 0 => .ok (acc.reverse, toks)
  | n + 1 =>
    match toks with
    | [] => .error "export: malformed #IND ctor list"
    | tNid :: rest1 =>
      match rest1 with
      | [] => .error "export: malformed #IND ctor list"
      | tTy :: rest =>
        match parseTwoNats tNid tTy with
        | none => .error "export: invalid integer in #IND ctor"
        | some (cNid, cTyId) =>
          if hasDeclName decls cNid || acc.any (fun p => p.1 == cNid) then
            .error "export: duplicate ctor id in #IND"
          else
            match natLookup exprs cTyId with
            | none => .error "export: unknown ctor type expr id in #IND"
            | some cTy => parseIndCtors exprs decls n rest ((cNid, cTy) :: acc)

private def parseRecRulesGo (exprs : List (Nat × Expr)) (rem : Nat) (toks : List (List Char))
    (acc : List RecRule) : Except String (List RecRule × List (List Char)) :=
  match rem with
  | 0 => .ok (acc.reverse, toks)
  | rem' + 1 =>
    match toks with
    | [] => .error "export: malformed #REC rule"
    | tCtor :: r1 =>
      match r1 with
      | [] => .error "export: malformed #REC rule"
      | tNf :: r2 =>
        match r2 with
        | [] => .error "export: malformed #REC rule"
        | tRhs :: rest =>
          match parseThreeNats tCtor tNf tRhs with
          | none => .error "export: invalid integer in #REC rule"
          | some (ctorNid, nfields, rhsId) =>
            match natLookup exprs rhsId with
            | none => .error "export: unknown rhs expr id in #REC"
            | some rhsE =>
              parseRecRulesGo exprs rem' rest ({ ctorName := ctorNid, numFields := nfields, rhs := rhsE } :: acc)

private def recRulesCtorsOk (decls : List Decl) : List RecRule → Bool
  | [] => true
  | r :: rs => if hasDeclName decls r.ctorName then recRulesCtorsOk decls rs else false

private def parseTokens (isFirstLine : Bool) (st : ExportState) (toks : List (List Char)) :
    Except String ExportState :=
  match toks with
  | [] => .ok st
  | t0 :: r1 =>
    if tokEq t0 ['#', 'A', 'X'] then
      match r1 with
      | [] => .error "export: malformed #AX line"
      | tNid :: r2 =>
        match r2 with
        | [] => .error "export: malformed #AX line"
        | tTy :: r3 =>
          match parseTwoNats tNid tTy with
          | none => .error "export: invalid integer in #AX"
          | some (nid, tyId) =>
            match parseNatList r3 with
            | none => .error "export: invalid integer in #AX"
            | some uParams =>
              if hasDeclName st.decls nid then
                .error "export: duplicate declaration id in #AX"
              else
                match natLookup st.exprs tyId with
                | none => .error "export: unknown type expr id in #AX"
                | some tyE =>
                  let deps := dedupNatsGo [] (exprCollectDeps tyE)
                  let d : Decl := { name := nid, levelParams := uParams, type := tyE, deps := deps, value := none }
                  .ok { st with decls := st.decls ++ [d], items := st.items ++ [.decl d] }
    else if tokEq t0 ['#', 'D', 'E', 'F'] then
      match r1 with
      | [] => .error "export: malformed #DEF line"
      | tNid :: r2 =>
        match r2 with
        | [] => .error "export: malformed #DEF line"
        | tTy :: r3 =>
          match r3 with
          | [] => .error "export: malformed #DEF line"
          | tVal :: r4 =>
            match parseThreeNats tNid tTy tVal with
            | none => .error "export: invalid integer in #DEF"
            | some (nid, tyId, valId) =>
              match parseNatList r4 with
              | none => .error "export: invalid integer in #DEF"
              | some uParams =>
                if hasDeclName st.decls nid then
                  .error "export: duplicate declaration id in #DEF"
                else
                  match lookupTwo st.exprs tyId valId with
                  | some (tyE, valE) =>
                    let deps := dedupNatsGo [] (exprCollectDeps tyE ++ exprCollectDeps valE)
                    let d : Decl := { name := nid, levelParams := uParams, type := tyE, deps := deps, value := some valE }
                    .ok { st with decls := st.decls ++ [d], items := st.items ++ [.decl d] }
                  | none => .error "export: unknown expr id in #DEF"
    else if tokEq t0 ['#', 'I', 'N', 'D'] then
      match r1 with
      | [] => .error "export: malformed #IND line"
      | tNp :: r2 =>
        match r2 with
        | [] => .error "export: malformed #IND line"
        | tInd :: r3 =>
          match r3 with
          | [] => .error "export: malformed #IND line"
          | tTy :: r4 =>
            match r4 with
            | [] => .error "export: malformed #IND line"
            | tNc :: rRest =>
              match parseThreeNats tNp tInd tTy with
              | none => .error "export: invalid integer in #IND"
              | some (numParams, indNid, tyId) =>
                match parseCharsNat tNc with
                | none => .error "export: invalid integer in #IND"
                | some numCtors =>
                  if hasDeclName st.decls indNid then
                    .error "export: duplicate declaration id in #IND"
                  else
                    match natLookup st.exprs tyId with
                    | none => .error "export: unknown type expr id in #IND"
                    | some tyE =>
                      match parseIndCtors st.exprs st.decls numCtors rRest [] with
                      | .error msg => .error msg
                      | .ok (ctors, remToks) =>
                        match parseNatList remToks with
                        | none => .error "export: invalid universe param in #IND"
                        | some uParams =>
                          let indDecl : Decl :=
                            { name := indNid, levelParams := uParams, type := tyE
                            , deps := dedupNatsGo [] (exprCollectDeps tyE), value := none }
                          let ctorDecls := ctors.map (fun p =>
                            { name := p.1, levelParams := uParams, type := p.2
                            , deps := dedupNatsGo [] (exprCollectDeps p.2), value := none })
                          .ok { st with
                            decls := st.decls ++ (indDecl :: ctorDecls)
                            items := st.items ++ [.ind numParams indDecl ctors] }
    else if tokEq t0 ['#', 'R', 'E', 'C'] then
      match r1 with
      | [] => .error "export: malformed #REC line"
      | tRec :: r2 =>
        match r2 with
        | [] => .error "export: malformed #REC line"
        | tTy :: r3 =>
          match r3 with
          | [] => .error "export: malformed #REC line"
          | tNp :: r4 =>
            match r4 with
            | [] => .error "export: malformed #REC line"
            | tNidx :: r5 =>
              match r5 with
              | [] => .error "export: malformed #REC line"
              | tNmot :: r6 =>
                match r6 with
                | [] => .error "export: malformed #REC line"
                | tNmin :: r7 =>
                  match r7 with
                  | [] => .error "export: malformed #REC line"
                  | tNrules :: rRest =>
                    match parseThreeNats tRec tTy tNp with
                    | none => .error "export: invalid header in #REC"
                    | some (recNid, tyId, np) =>
                      match parseThreeNats tNidx tNmot tNmin with
                      | none => .error "export: invalid counts in #REC"
                      | some (nidx, nmot, nmin) =>
                        match parseCharsNat tNrules with
                        | none => .error "export: invalid numRules in #REC"
                        | some nrules =>
                          if hasDeclName st.decls recNid then
                            .error "export: duplicate declaration id in #REC"
                          else
                            match natLookup st.exprs tyId with
                            | none => .error "export: unknown type expr id in #REC"
                            | some tyE =>
                              match parseRecRulesGo st.exprs nrules rRest [] with
                              | .error msg => .error msg
                              | .ok (rules, remToks) =>
                                match parseNatList remToks with
                                | none => .error "export: invalid universe param in #REC"
                                | some uParams =>
                                  let deps := dedupNatsGo [] (exprCollectDeps tyE)
                                  let recDecl : Decl :=
                                    { name := recNid, levelParams := uParams, type := tyE, deps := deps, value := none }
                                  let recInfo : RecInfo :=
                                    { name := recNid, levelParams := uParams, indName := 0
                                    , numParams := np, numMotives := nmot, numMinors := nmin, numIndices := nidx
                                    , rules := rules, isPropInd := false, canLargeElim := true }
                                  .ok { st with
                                    decls := st.decls ++ [recDecl]
                                    items := st.items ++ [.recursor recDecl recInfo] }
    else if tokEq t0 ['#', 'Q', 'U', 'O', 'T'] then
      match r1 with
      | [] =>
        if st.quotInit then
          .error "export: duplicate #QUOT"
        else
          .ok { st with quotInit := true }
      | _ :: _ => .error "export: malformed #QUOT line"
    else
      match parseCharsNat t0 with
      | none =>
        match r1 with
        | [] =>
          if isFirstLine && isVersionToken t0 then
            .ok st
          else
            .error "export: expected numeric id or #AX/#DEF"
        | _ :: _ => .error "export: expected numeric id or #AX/#DEF"
      | some objId =>
        match r1 with
        | [] => .error "export: bare integer line"
        | tag :: args =>
          if tokEq tag ['#', 'N', 'S'] then
            match args with
            | [] => .ok st
            | tPar :: r2 =>
              match r2 with
              | [] => .ok st
              | tStr :: r3 =>
                match r3 with
                | _ :: _ => .ok st
                | [] =>
                  match parseCharsNat tPar with
                  | some n =>
                    if n == 0 then
                      if tokEq tStr ['N', 'a', 't'] then
                        .ok { st with natName := some objId }
                      else if tokEq tStr ['S', 't', 'r', 'i', 'n', 'g'] then
                        .ok { st with strName := some objId }
                      else
                        .ok st
                    else
                      .ok st
                  | none => .ok st
          else if tokEq tag ['#', 'N', 'I'] then
            match args with
            | tPar :: r2 =>
              match r2 with
              | tIdx :: r3 =>
                match r3 with
                | [] =>
                  match parseTwoNats tPar tIdx with
                  | some _ => .ok st
                  | none => .error "export: invalid integer in #NI"
                | _ :: _ => .error "export: malformed #NI line"
              | [] => .error "export: malformed #NI line"
            | [] => .error "export: malformed #NI line"
          else if tokEq tag ['#', 'U', 'P'] then
            if objId == 0 then
              .error "export: cannot overwrite level 0"
            else
              match natLookup st.levels objId with
              | some _ => .error "export: duplicate level id in #UP"
              | none =>
                match args with
                | [] => .error "export: malformed #UP line"
                | tNid :: r2 =>
                  match r2 with
                  | _ :: _ => .error "export: malformed #UP line"
                  | [] =>
                    match parseCharsNat tNid with
                    | some nid => .ok { st with levels := (objId, .param nid) :: st.levels }
                    | none => .error "export: invalid name id in #UP"
          else if tokEq tag ['#', 'U', 'S'] then
            if objId == 0 then
              .error "export: cannot overwrite level 0"
            else
              match natLookup st.levels objId with
              | some _ => .error "export: duplicate level id in #US"
              | none =>
                match args with
                | tU :: r2 =>
                  match r2 with
                  | [] =>
                    match parseCharsNat tU with
                    | some u =>
                      match natLookup st.levels u with
                      | some l => .ok { st with levels := (objId, .succ l) :: st.levels }
                      | none => .error "export: unknown level id in #US"
                    | none => .error "export: invalid level id in #US"
                  | _ :: _ => .error "export: malformed #US line"
                | [] => .error "export: malformed #US line"
          else if tokEq tag ['#', 'U', 'M'] then
            if objId == 0 then
              .error "export: cannot overwrite level 0"
            else
              match natLookup st.levels objId with
              | some _ => .error "export: duplicate level id in #UM"
              | none =>
                match args with
                | t1 :: r2 =>
                  match r2 with
                  | t2 :: r3 =>
                    match r3 with
                    | [] =>
                      match parseTwoNats t1 t2 with
                      | some (u1, u2) =>
                        match lookupTwo st.levels u1 u2 with
                        | some (l1, l2) => .ok { st with levels := (objId, .max l1 l2) :: st.levels }
                        | none => .error "export: unknown level id in #UM"
                      | none => .error "export: invalid level id in #UM"
                    | _ :: _ => .error "export: malformed #UM line"
                  | [] => .error "export: malformed #UM line"
                | [] => .error "export: malformed #UM line"
          else if tokEq tag ['#', 'U', 'I', 'M'] then
            if objId == 0 then
              .error "export: cannot overwrite level 0"
            else
              match natLookup st.levels objId with
              | some _ => .error "export: duplicate level id in #UIM"
              | none =>
                match args with
                | t1 :: r2 =>
                  match r2 with
                  | t2 :: r3 =>
                    match r3 with
                    | [] =>
                      match parseTwoNats t1 t2 with
                      | some (u1, u2) =>
                        match lookupTwo st.levels u1 u2 with
                        | some (l1, l2) => .ok { st with levels := (objId, .imax l1 l2) :: st.levels }
                        | none => .error "export: unknown level id in #UIM"
                      | none => .error "export: invalid level id in #UIM"
                    | _ :: _ => .error "export: malformed #UIM line"
                  | [] => .error "export: malformed #UIM line"
                | [] => .error "export: malformed #UIM line"
          else
            match natLookup st.exprs objId with
            | some _ => .error "export: duplicate expr id"
            | none =>
              if tokEq tag ['#', 'E', 'S'] then
                match args with
                | tU :: r2 =>
                  match r2 with
                  | [] =>
                    match parseCharsNat tU with
                    | some u =>
                      match natLookup st.levels u with
                      | some l => .ok { st with exprs := (objId, .sort l) :: st.exprs }
                      | none => .error "export: unknown level id in #ES"
                    | none => .error "export: invalid level id in #ES"
                  | _ :: _ => .error "export: malformed #ES line"
                | [] => .error "export: malformed #ES line"
              else if tokEq tag ['#', 'E', 'V'] then
                match args with
                | tIdx :: r2 =>
                  match r2 with
                  | [] =>
                    match parseCharsNat tIdx with
                    | some idx => .ok { st with exprs := (objId, .bvar idx) :: st.exprs }
                    | none => .error "export: invalid bvar index in #EV"
                  | _ :: _ => .error "export: malformed #EV line"
                | [] => .error "export: malformed #EV line"
              else if tokEq tag ['#', 'E', 'C'] then
                match args with
                | [] => .error "export: malformed #EC line"
                | tNid :: r2 =>
                  match parseCharsNat tNid with
                  | none => .error "export: invalid integer in #EC"
                  | some nid =>
                    match parseNatList r2 with
                    | none => .error "export: invalid integer in #EC"
                    | some uIds =>
                      match lookupLevelList st.levels uIds with
                      | some ls =>
                        match findDeclByName st.decls nid with
                        | some d =>
                          if ls.length == d.levelParams.length then
                            .ok { st with exprs := (objId, .const nid ls) :: st.exprs }
                          else
                            .error "export: universe level arity mismatch in #EC"
                        | none => .ok { st with exprs := (objId, .const nid ls) :: st.exprs }
                      | none => .error "export: unknown level id in #EC"
              else if tokEq tag ['#', 'E', 'J'] then
                match args with
                | [] => .error "export: malformed #EJ line"
                | tStruct :: r2 =>
                  match r2 with
                  | [] => .error "export: malformed #EJ line"
                  | tIdx :: r3 =>
                    match r3 with
                    | [] => .error "export: malformed #EJ line"
                    | tExpr :: r4 =>
                      match r4 with
                      | _ :: _ => .error "export: malformed #EJ line"
                      | [] =>
                        match parseThreeNats tStruct tIdx tExpr with
                        | some (sNid, fIdx, eId) =>
                          match natLookup st.exprs eId with
                          | some e => .ok { st with exprs := (objId, .proj sNid fIdx e) :: st.exprs }
                          | none => .error "export: unknown expr id in #EJ"
                        | none => .error "export: invalid integer in #EJ"
              else if tokEq tag ['#', 'E', 'N'] then
                match args with
                | [] => .error "export: malformed #EN line"
                | tVal :: r2 =>
                  match r2 with
                  | _ :: _ => .error "export: malformed #EN line"
                  | [] =>
                    match parseCharsNat tVal with
                    | some n => .ok { st with exprs := (objId, .lit (.natVal n)) :: st.exprs }
                    | none => .error "export: invalid nat literal in #EN"
              else if tokEq tag ['#', 'E', 'A'] then
                match args with
                | tFn :: r2 =>
                  match r2 with
                  | tArg :: r3 =>
                    match r3 with
                    | [] =>
                      match parseTwoNats tFn tArg with
                      | some (fnId, argId) =>
                        match lookupTwo st.exprs fnId argId with
                        | some (fnE, argE) => .ok { st with exprs := (objId, .app fnE argE) :: st.exprs }
                        | none => .error "export: unknown expr id in #EA"
                      | none => .error "export: invalid expr id in #EA"
                    | _ :: _ => .error "export: malformed #EA line"
                  | [] => .error "export: malformed #EA line"
                | [] => .error "export: malformed #EA line"
              else if tokEq tag ['#', 'E', 'L'] then
                match args with
                | bi :: r2 =>
                  if !isValidBinderInfo bi then
                    .error "export: invalid binder info in #EL"
                  else
                    match r2 with
                    | _nid :: r3 =>
                      match r3 with
                      | tDom :: r4 =>
                        match r4 with
                        | tBody :: r5 =>
                          match r5 with
                          | [] =>
                            match parseTwoNats tDom tBody with
                            | some (domId, bodyId) =>
                              match lookupTwo st.exprs domId bodyId with
                              | some (domE, bodyE) => .ok { st with exprs := (objId, .lam domE bodyE) :: st.exprs }
                              | none => .error "export: unknown expr id in #EL"
                            | none => .error "export: invalid expr id in #EL"
                          | _ :: _ => .error "export: malformed #EL line"
                        | [] => .error "export: malformed #EL line"
                      | [] => .error "export: malformed #EL line"
                    | [] => .error "export: malformed #EL line"
                | [] => .error "export: malformed #EL line"
              else if tokEq tag ['#', 'E', 'P'] then
                match args with
                | bi :: r2 =>
                  if !isValidBinderInfo bi then
                    .error "export: invalid binder info in #EP"
                  else
                    match r2 with
                  | _nid :: r3 =>
                    match r3 with
                    | tDom :: r4 =>
                      match r4 with
                      | tBody :: r5 =>
                        match r5 with
                        | [] =>
                          match parseTwoNats tDom tBody with
                          | some (domId, bodyId) =>
                            match lookupTwo st.exprs domId bodyId with
                            | some (domE, bodyE) => .ok { st with exprs := (objId, .forallE domE bodyE) :: st.exprs }
                            | none => .error "export: unknown expr id in #EP"
                          | none => .error "export: invalid expr id in #EP"
                        | _ :: _ => .error "export: malformed #EP line"
                      | [] => .error "export: malformed #EP line"
                    | [] => .error "export: malformed #EP line"
                  | [] => .error "export: malformed #EP line"
                | [] => .error "export: malformed #EP line"
              else if tokEq tag ['#', 'E', 'Z'] then
                match args with
                | _nid :: r2 =>
                  match r2 with
                  | tTy :: r3 =>
                    match r3 with
                    | tVal :: r4 =>
                      match r4 with
                      | tBody :: r5 =>
                        match r5 with
                        | [] =>
                          match parseThreeNats tTy tVal tBody with
                          | some (tyId, valId, bodyId) =>
                            match lookupThree st.exprs tyId valId bodyId with
                            | some (tyE, valE, bodyE) =>
                              .ok { st with exprs := (objId, .letE tyE valE bodyE) :: st.exprs }
                            | none => .error "export: unknown expr id in #EZ"
                          | none => .error "export: invalid expr id in #EZ"
                        | _ :: _ => .error "export: malformed #EZ line"
                      | [] => .error "export: malformed #EZ line"
                    | [] => .error "export: malformed #EZ line"
                  | [] => .error "export: malformed #EZ line"
                | [] => .error "export: malformed #EZ line"
              else
                .error "export: unsupported tag"

private def parseLinesGo (isFirstLine : Bool) (st : ExportState) : List (List Char) → Except String ExportState
  | [] => if isFirstLine then .error "export: empty input" else .ok st
  | line :: rest =>
    let toks := splitSpacesCharsGo [] [] line
    match toks with
    | [] => parseLinesGo isFirstLine st rest
    | _ :: _ =>
      match parseTokens isFirstLine st toks with
      | .error msg => .error msg
      | .ok st' => parseLinesGo false st' rest

/-- Parse a `lean4export` ASCII character list into `ExportState` (0 axioms). -/
def parseExportChars (cs : List Char) : Except String ExportState :=
  let lines := splitLinesCharsGo [] [] cs
  parseLinesGo true {} lines

private def peelResultSort : Expr → Option Level
  | .sort u => some u
  | .forallE _ body => peelResultSort body
  | .bvar _ => none
  | .const _ _ => none
  | .app _ _ => none
  | .lam _ _ => none
  | .letE _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

private def collectCtorFields : Expr → List Expr
  | .forallE dom body => dom :: collectCtorFields body
  | .bvar _ => []
  | .sort _ => []
  | .const _ _ => []
  | .app _ _ => []
  | .lam _ _ => []
  | .letE _ _ _ => []
  | .lit _ => []
  | .proj _ _ _ => []

private def peelStructFields (numParams : Nat) (e : Expr) : List Expr :=
  match numParams with
  | 0 => collectCtorFields e
  | n + 1 =>
    match e with
    | .forallE _ body => peelStructFields n body
    | .bvar _ => []
    | .sort _ => []
    | .const _ _ => []
    | .app _ _ => []
    | .lam _ _ => []
    | .letE _ _ _ => []
    | .lit _ => []
    | .proj _ _ _ => []

private def checkIndCtorsSeq (fuel : Nat) (env : Env) (indName : Nat) (uParams : List Nat) :
    List (Nat × Expr) → Except String Env
  | [] => .ok env
  | (cNid, cTy) :: rest =>
    if !isStrictlyPositive indName cTy then
      .error "export: non-strictly-positive constructor in #IND"
    else
      let d : Decl :=
        { name := cNid, levelParams := uParams, type := cTy
        , deps := dedupNatsGo [] (exprCollectDeps cTy), value := none }
      match checkDecl fuel env d with
      | .error msg => .error msg
      | .ok env' => checkIndCtorsSeq fuel env' indName uParams rest

private def checkItemsSeq (fuel : Nat) (env : Env) : List ExportItem → Except String Env
  | [] => .ok env
  | item :: rest =>
    match item with
    | .decl d =>
      match checkDecl fuel env d with
      | .error msg => .error msg
      | .ok env' => checkItemsSeq fuel env' rest
    | .ind numParams indDecl ctors =>
      match checkDecl fuel env indDecl with
      | .error msg => .error msg
      | .ok env1 =>
        match checkIndCtorsSeq fuel env1 indDecl.name indDecl.levelParams ctors with
        | .error msg => .error msg
        | .ok env2 =>
          match ctors with
          | [] => checkItemsSeq fuel env2 rest
          | p :: restCtors =>
            match restCtors with
            | _ :: _ => checkItemsSeq fuel env2 rest
            | [] =>
              let cNid := p.1
              let cTy := p.2
              let isPropInd :=
                match peelResultSort indDecl.type with
                | some u => Level.isZero (Level.normalize u)
                | none => false
              let flds := peelStructFields numParams cTy
              let si : StructInfo :=
                { structName := indDecl.name, ctorName := cNid
                , levelParams := indDecl.levelParams, numParams := numParams
                , fieldTypes := flds, isPropStruct := isPropInd }
              match env2.addStructChecked si with
              | .error msg => .error msg
              | .ok env3 => checkItemsSeq fuel env3 rest
    | .recursor recDecl recInfo =>
      match checkDecl fuel env recDecl with
      | .error msg => .error msg
      | .ok env1 =>
        if !recRulesCtorsOk env1.decls recInfo.rules then
          .error "export: unknown constructor in #REC rule"
        else
          checkItemsSeq fuel { env1 with recs := recInfo :: env1.recs } rest

/-- Parse `lean4export` chars and verify every declaration and inductive block using the trusted kernel (0 axioms). -/
def checkExportChars (fuel : Nat) (cs : List Char) : Except String Env :=
  match parseExportChars cs with
  | .error msg => .error msg
  | .ok st =>
    let env0 : Env :=
      { decls := []
      , capacity := st.items.length * 4 + 16
      , natTypeName := st.natName
      , stringTypeName := st.strName }
    checkItemsSeq fuel env0 st.items

private def levelToNat : Level → Option Nat
  | .zero => some 0
  | .succ l =>
    match levelToNat l with
    | some n => some (n + 1)
    | none => none
  | .max l1 l2 =>
    match levelToNat l1 with
    | none => none
    | some n1 =>
      match levelToNat l2 with
      | none => none
      | some n2 => some (Nat.max n1 n2)
  | .imax l1 l2 =>
    match levelToNat l1 with
    | none => none
    | some n1 =>
      match levelToNat l2 with
      | none => none
      | some n2 => some (if n2 == 0 then 0 else Nat.max n1 n2)
  | .param _ => none

/-- Compile a closed/scoped `Expr` into `TEBC` `ArenaInstr`s, remapping const names via `constMap`. -/
def compileExprToArena (constMap : List (Nat × Nat)) (nextId : Nat) :
    Expr → Option (Nat × List ExprArena.ArenaInstr × Nat)
  | .sort l =>
    match levelToNat l with
    | some u => some (nextId + 1, [.allocNode 0 u 0], nextId)
    | none => none
  | .bvar idx => some (nextId + 1, [.allocNode 1 idx 0], nextId)
  | .const cid _ =>
    match natLookup constMap cid with
    | none => none
    | some idx => some (nextId + 1, [.allocNode 2 idx 0], nextId)
  | .app fn arg =>
    match compileExprToArena constMap nextId fn with
    | none => none
    | some (id1, ins1, fnId) =>
      match compileExprToArena constMap id1 arg with
      | none => none
      | some (id2, ins2, argId) =>
        some (id2 + 1, ins1 ++ ins2 ++ [.allocNode 3 fnId argId], id2)
  | .lam dom body =>
    match compileExprToArena constMap nextId dom with
    | none => none
    | some (id1, ins1, domId) =>
      match compileExprToArena constMap id1 body with
      | none => none
      | some (id2, ins2, bodyId) =>
        some (id2 + 1, ins1 ++ [.pushCtx domId] ++ ins2 ++ [.popCtx, .allocNode 4 domId bodyId], id2)
  | .forallE dom body =>
    match compileExprToArena constMap nextId dom with
    | none => none
    | some (id1, ins1, domId) =>
      match compileExprToArena constMap id1 body with
      | none => none
      | some (id2, ins2, bodyId) =>
        some (id2 + 1, ins1 ++ [.pushCtx domId] ++ ins2 ++ [.popCtx, .allocNode 5 domId bodyId], id2)
  | .letE ty val body =>
    match compileExprToArena constMap nextId ty with
    | none => none
    | some (id1, ins1, tyId) =>
      match compileExprToArena constMap id1 val with
      | none => none
      | some (id2, ins2, valId) =>
        match compileExprToArena constMap id2 body with
        | none => none
        | some (id3, ins3, bodyId) =>
          some (id3 + 1, ins1 ++ ins2 ++ [.pushCtx tyId] ++ ins3 ++ [.popCtx, .allocLet tyId valId bodyId], id3)
  | .lit _ => none
  | .proj _ _ _ => none

private def compileDeclsToTeBc (constMap : List (Nat × Nat)) (nextConst nextId : Nat)
    (acc : List ExprArena.ArenaInstr) : List Decl → Option (List ExprArena.ArenaInstr)
  | [] => some (acc ++ [.halt])
  | d :: rest =>
    match compileExprToArena constMap nextId d.type with
    | none => none
    | some (id1, tyIns, tyId) =>
      match d.value with
      | none =>
        compileDeclsToTeBc ((d.name, nextConst) :: constMap) (nextConst + 1) id1
          (acc ++ tyIns ++ [.commitConst tyId]) rest
      | some val =>
        match compileExprToArena constMap id1 val with
        | none => none
        | some (id2, valIns, valId) =>
          compileDeclsToTeBc ((d.name, nextConst) :: constMap) (nextConst + 1) id2
            (acc ++ tyIns ++ valIns ++ [.checkHasType tyId valId, .commitConst tyId]) rest

/-- Translate a `lean4export` character list into a `TEBC` `ArenaInstr` program (0 axioms). -/
def compileExportCharsToTeBc (cs : List Char) : Option (List ExprArena.ArenaInstr) :=
  match parseExportChars cs with
  | .error _ => none
  | .ok st => compileDeclsToTeBc [] 0 0 [] st.decls

/-- Positive fixture: `idProp : Prop -> Prop := fun (p : Prop) => p`. -/
def exportValidPropId : String :=
  "0.1.0\n1 #NS 0 1\n1 #ES 0\n2 #EP 0 1 1 1\n3 #EV 0\n4 #EL 0 1 1 3\n#DEF 1 2 4\n"

/-- Positive fixture: sparse 1-based `#AX`/`#DEF` application (`1`, `2`, `3`). -/
def exportValidConstApp : String :=
  "0.1.0\n1 #ES 0\n2 #EP 0 1 1 1\n#AX 1 2\n#AX 2 1\n3 #EC 1\n4 #EC 2\n5 #EA 3 4\n#DEF 3 1 5\n"

/-- Negative fixture: ill-typed `#DEF` claiming `Type 0 : Prop`. -/
def exportRejectIllTypedDef : String :=
  "0.1.0\n1 #US 0\n1 #ES 0\n2 #ES 1\n#DEF 1 1 2\n"

end Titanium.Frontend.Export
