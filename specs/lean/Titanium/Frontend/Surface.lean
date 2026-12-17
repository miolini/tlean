import Titanium.Kernel.TypeCheck
import Titanium.Kernel.Inductive

namespace Titanium.Frontend

open Titanium.Kernel

/-- Constructive equality on byte lists (0 axioms). -/
def bytesEq (xs ys : List Nat) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => x == y && bytesEq xr yr

/-- Constructive prefix check on byte lists (0 axioms). -/
def bytesPrefix (pfx xs : List Nat) : Option (List Nat) :=
  match pfx with
  | [] => some xs
  | p :: pr =>
    match xs with
    | [] => none
    | x :: xr => if p == x then bytesPrefix pr xr else none

/-- Lexer tokens for `.lean` surface syntax (identifiers stored as UTF-8 byte lists). -/
inductive Tok where
  | ident : List Nat → Tok
  | natLit : Nat → Tok
  | strLit : List Nat → Tok
  | kwUniverse | kwAxiom | kwDef | kwTheorem | kwInductive | kwStructure | kwWhere
  | kwFun | kwLet | kwForall | kwProp | kwType | kwSort | kwMax | kwImax | kwCheck
  | kwNamespace | kwEnd | kwSection | kwOpen | kwPrivate | kwProtected | kwBy | kwIf | kwThen | kwElse
  | kwImport
  | kwExists | notOp | neOp | iffOp | langle | rangle | minus | star | slash
  | ltOp | gtOp | leOp | geOp | timesOp | atOp | kwIn | kwSetOption
  | lparen | rparen | lbrace | rbrace | lbrack | rbrack | dotBrace
  | colon | colonEq | arrow | fatArrow | eq | plus | orOp | andOp | semi | comma | pipe | dot | cdot

def tokTag : Tok → Nat
  | .ident _ => 1 | .natLit _ => 2 | .strLit _ => 3
  | .kwUniverse => 10 | .kwAxiom => 11 | .kwDef => 12 | .kwTheorem => 13
  | .kwInductive => 14 | .kwStructure => 15 | .kwWhere => 16
  | .kwFun => 17 | .kwLet => 18 | .kwForall => 19 | .kwProp => 20
  | .kwType => 21 | .kwSort => 22 | .kwMax => 23 | .kwImax => 24 | .kwCheck => 25
  | .kwNamespace => 50 | .kwEnd => 51 | .kwSection => 52 | .kwOpen => 53
  | .kwPrivate => 54 | .kwProtected => 55 | .kwBy => 56
  | .kwIf => 57 | .kwThen => 58 | .kwElse => 59 | .kwImport => 60
  | .kwExists => 61 | .notOp => 62 | .neOp => 63 | .iffOp => 64
  | .langle => 65 | .rangle => 66 | .minus => 67 | .star => 68 | .slash => 69
  | .ltOp => 70 | .gtOp => 71 | .leOp => 72 | .geOp => 73
  | .timesOp => 74 | .atOp => 75 | .kwIn => 76 | .kwSetOption => 77
  | .lparen => 30 | .rparen => 31 | .lbrace => 32 | .rbrace => 33
  | .lbrack => 34 | .rbrack => 35 | .dotBrace => 36
  | .colon => 37 | .colonEq => 38 | .arrow => 39 | .fatArrow => 40
  | .eq => 41 | .plus => 42 | .orOp => 43 | .andOp => 44
  | .semi => 45 | .comma => 46 | .pipe => 47 | .dot => 48 | .cdot => 49

def tokIdent? : Tok → Option (List Nat)
  | .ident nm => some nm
  | .natLit _ | .strLit _
  | .kwUniverse | .kwAxiom | .kwDef | .kwTheorem | .kwInductive | .kwStructure | .kwWhere
  | .kwFun | .kwLet | .kwForall | .kwProp | .kwType | .kwSort | .kwMax | .kwImax | .kwCheck
  | .kwNamespace | .kwEnd | .kwSection | .kwOpen | .kwPrivate | .kwProtected | .kwBy
  | .kwIf | .kwThen | .kwElse | .kwImport
  | .kwExists | .notOp | .neOp | .iffOp | .langle | .rangle | .minus | .star | .slash
  | .ltOp | .gtOp | .leOp | .geOp | .timesOp | .atOp | .kwIn | .kwSetOption
  | .lparen | .rparen | .lbrace | .rbrace | .lbrack | .rbrack | .dotBrace
  | .colon | .colonEq | .arrow | .fatArrow | .eq | .plus | .orOp | .andOp | .semi | .comma | .pipe | .dot | .cdot => none

def tokNat? : Tok → Option Nat
  | .natLit n => some n
  | .ident _ | .strLit _
  | .kwUniverse | .kwAxiom | .kwDef | .kwTheorem | .kwInductive | .kwStructure | .kwWhere
  | .kwFun | .kwLet | .kwForall | .kwProp | .kwType | .kwSort | .kwMax | .kwImax | .kwCheck
  | .kwNamespace | .kwEnd | .kwSection | .kwOpen | .kwPrivate | .kwProtected | .kwBy
  | .kwIf | .kwThen | .kwElse | .kwImport
  | .kwExists | .notOp | .neOp | .iffOp | .langle | .rangle | .minus | .star | .slash
  | .ltOp | .gtOp | .leOp | .geOp | .timesOp | .atOp | .kwIn | .kwSetOption
  | .lparen | .rparen | .lbrace | .rbrace | .lbrack | .rbrack | .dotBrace
  | .colon | .colonEq | .arrow | .fatArrow | .eq | .plus | .orOp | .andOp | .semi | .comma | .pipe | .dot | .cdot => none

def tokStr? : Tok → Option (List Nat)
  | .strLit s => some s
  | .ident _ | .natLit _
  | .kwUniverse | .kwAxiom | .kwDef | .kwTheorem | .kwInductive | .kwStructure | .kwWhere
  | .kwFun | .kwLet | .kwForall | .kwProp | .kwType | .kwSort | .kwMax | .kwImax | .kwCheck
  | .kwNamespace | .kwEnd | .kwSection | .kwOpen | .kwPrivate | .kwProtected | .kwBy
  | .kwIf | .kwThen | .kwElse | .kwImport
  | .kwExists | .notOp | .neOp | .iffOp | .langle | .rangle | .minus | .star | .slash
  | .ltOp | .gtOp | .leOp | .geOp | .timesOp | .atOp | .kwIn | .kwSetOption
  | .lparen | .rparen | .lbrace | .rbrace | .lbrack | .rbrack | .dotBrace
  | .colon | .colonEq | .arrow | .fatArrow | .eq | .plus | .orOp | .andOp | .semi | .comma | .pipe | .dot | .cdot => none

def isSpace (b : Nat) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

def isDigit (b : Nat) : Bool :=
  b >= 48 && b <= 57

def isIdentStart (b : Nat) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95 || b >= 128

def isIdentCont (b : Nat) : Bool :=
  isIdentStart b || isDigit b || b == 39

def skipLineComment : List Nat → List Nat
  | [] => []
  | b :: rest => if b == 10 then rest else skipLineComment rest

def skipBlockComment (fuel depth : Nat) (bs : List Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if depth == 0 then bs
    else
      match bs with
      | [] => []
      | b :: rest =>
        if b == 47 then
          match rest with
          | [] => []
          | b2 :: r2 =>
            if b2 == 45 then skipBlockComment fuel' (depth + 1) r2
            else skipBlockComment fuel' depth rest
        else if b == 45 then
          match rest with
          | [] => []
          | b2 :: r2 =>
            if b2 == 47 then skipBlockComment fuel' (depth - 1) r2
            else skipBlockComment fuel' depth rest
        else skipBlockComment fuel' depth rest

def takeNatAux (acc : Nat) : List Nat → Nat × List Nat
  | [] => (acc, [])
  | b :: rest =>
    if isDigit b then takeNatAux (acc * 10 + (b - 48)) rest
    else (acc, b :: rest)

def isSpecialUtf8Prefix (bs : List Nat) : Bool :=
  (bytesPrefix [226, 136, 128] bs).isSome || -- ∀
  (bytesPrefix [226, 136, 131] bs).isSome || -- ∃
  (bytesPrefix [226, 134, 146] bs).isSome || -- →
  (bytesPrefix [226, 134, 166] bs).isSome || -- ↦
  (bytesPrefix [226, 134, 148] bs).isSome || -- ↔
  (bytesPrefix [226, 136, 168] bs).isSome || -- ∨
  (bytesPrefix [226, 136, 167] bs).isSome || -- ∧
  (bytesPrefix [226, 137, 160] bs).isSome || -- ≠
  (bytesPrefix [226, 137, 164] bs).isSome || -- ≤
  (bytesPrefix [226, 137, 165] bs).isSome || -- ≥
  (bytesPrefix [226, 159, 168] bs).isSome || -- ⟨
  (bytesPrefix [226, 159, 169] bs).isSome || -- ⟩
  (bytesPrefix [194, 172] bs).isSome ||      -- ¬
  (bytesPrefix [194, 183] bs).isSome ||      -- ·
  (bytesPrefix [195, 151] bs).isSome ||      -- ×
  (bytesPrefix [206, 187] bs).isSome         -- λ

def takeIdentAux (fuel : Nat) (acc : List Nat) (bs : List Nat) : List Nat × List Nat :=
  match fuel with
  | 0 => (acc.reverse, bs)
  | fuel' + 1 =>
    if isSpecialUtf8Prefix bs then (acc.reverse, bs)
    else
      match bs with
      | [] => (acc.reverse, [])
      | b :: rest =>
        if isIdentCont b then takeIdentAux fuel' (b :: acc) rest
        else (acc.reverse, b :: rest)

def takeStrAux (fuel : Nat) (acc : List Nat) (bs : List Nat) : Option (List Nat × List Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match bs with
    | [] => none
    | b :: rest =>
      if b == 34 then some (acc.reverse, rest)
      else if b == 92 then
        match rest with
        | [] => none
        | b2 :: r2 => takeStrAux fuel' (b2 :: acc) r2
      else takeStrAux fuel' (b :: acc) rest

def classifyIdent (bs : List Nat) : Tok :=
  if bytesEq bs [117, 110, 105, 118, 101, 114, 115, 101] then .kwUniverse
  else if bytesEq bs [97, 120, 105, 111, 109] then .kwAxiom
  else if bytesEq bs [100, 101, 102] then .kwDef
  else if bytesEq bs [116, 104, 101, 111, 114, 101, 109] then .kwTheorem
  else if bytesEq bs [105, 110, 100, 117, 99, 116, 105, 118, 101] then .kwInductive
  else if bytesEq bs [115, 116, 114, 117, 99, 116, 117, 114, 101] then .kwStructure
  else if bytesEq bs [119, 104, 101, 114, 101] then .kwWhere
  else if bytesEq bs [102, 117, 110] then .kwFun
  else if bytesEq bs [108, 101, 116] then .kwLet
  else if bytesEq bs [102, 111, 114, 97, 108, 108] then .kwForall
  else if bytesEq bs [80, 114, 111, 112] then .kwProp
  else if bytesEq bs [84, 121, 112, 101] then .kwType
  else if bytesEq bs [83, 111, 114, 116] then .kwSort
  else if bytesEq bs [109, 97, 120] then .kwMax
  else if bytesEq bs [105, 109, 97, 120] then .kwImax
  else if bytesEq bs [110, 97, 109, 101, 115, 112, 97, 99, 101] then .kwNamespace
  else if bytesEq bs [101, 110, 100] then .kwEnd
  else if bytesEq bs [115, 101, 99, 116, 105, 111, 110] then .kwSection
  else if bytesEq bs [111, 112, 101, 110] then .kwOpen
  else if bytesEq bs [112, 114, 105, 118, 97, 116, 101] then .kwPrivate
  else if bytesEq bs [112, 114, 111, 116, 101, 99, 116, 101, 100] then .kwProtected
  else if bytesEq bs [98, 121] then .kwBy
  else if bytesEq bs [105, 102] then .kwIf
  else if bytesEq bs [116, 104, 101, 110] then .kwThen
  else if bytesEq bs [101, 108, 115, 101] then .kwElse
  else if bytesEq bs [105, 109, 112, 111, 114, 116] then .kwImport
  else if bytesEq bs [101, 120, 105, 115, 116, 115] then .kwExists
  else if bytesEq bs [108, 101, 109, 109, 97] then .kwTheorem
  else if bytesEq bs [97, 98, 98, 114, 101, 118] then .kwDef
  else if bytesEq bs [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101] then .kwPrivate
  else if bytesEq bs [115, 99, 111, 112, 101, 100] then .kwPrivate
  else if bytesEq bs [108, 111, 99, 97, 108] then .kwPrivate
  else if bytesEq bs [105, 110] then .kwIn
  else if bytesEq bs [115, 101, 116, 95, 111, 112, 116, 105, 111, 110] then .kwSetOption
  else .ident bs

def tokLoop (fuel : Nat) (acc : List Tok) (bs : List Nat) : Option (List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match bs with
    | [] => some acc.reverse
    | b :: rest =>
      if isSpace b then tokLoop fuel' acc rest
      else if b == 45 then
        match rest with
        | [] => tokLoop fuel' (.minus :: acc) []
        | b2 :: r2 =>
          if b2 == 45 then tokLoop fuel' acc (skipLineComment r2)
          else if b2 == 62 then tokLoop fuel' (.arrow :: acc) r2
          else tokLoop fuel' (.minus :: acc) rest
      else if b == 47 then
        match rest with
        | [] => tokLoop fuel' (.slash :: acc) []
        | b2 :: r2 =>
          if b2 == 45 then tokLoop fuel' acc (skipBlockComment (r2.length + 1) 1 r2)
          else if b2 == 92 then tokLoop fuel' (.andOp :: acc) r2
          else tokLoop fuel' (.slash :: acc) rest
      else if b == 92 then
        match rest with
        | [] => none
        | b2 :: r2 => if b2 == 47 then tokLoop fuel' (.orOp :: acc) r2 else none
      else if b == 58 then
        match rest with
        | [] => tokLoop fuel' (.colon :: acc) []
        | b2 :: r2 =>
          if b2 == 61 then tokLoop fuel' (.colonEq :: acc) r2
          else tokLoop fuel' (.colon :: acc) rest
      else if b == 61 then
        match rest with
        | [] => tokLoop fuel' (.eq :: acc) []
        | b2 :: r2 =>
          if b2 == 62 then tokLoop fuel' (.fatArrow :: acc) r2
          else tokLoop fuel' (.eq :: acc) rest
      else if b == 46 then
        match rest with
        | [] => tokLoop fuel' (.dot :: acc) []
        | b2 :: r2 =>
          if b2 == 123 then tokLoop fuel' (.dotBrace :: acc) r2
          else tokLoop fuel' (.dot :: acc) rest
      else if b == 35 then
        match bytesPrefix [99, 104, 101, 99, 107] rest with
        | some r2 => tokLoop fuel' (.kwCheck :: acc) r2
        | none => none
      else if b == 40 then tokLoop fuel' (.lparen :: acc) rest
      else if b == 41 then tokLoop fuel' (.rparen :: acc) rest
      else if b == 123 then tokLoop fuel' (.lbrace :: acc) rest
      else if b == 125 then tokLoop fuel' (.rbrace :: acc) rest
      else if b == 91 then tokLoop fuel' (.lbrack :: acc) rest
      else if b == 93 then tokLoop fuel' (.rbrack :: acc) rest
      else if b == 43 then tokLoop fuel' (.plus :: acc) rest
      else if b == 42 then tokLoop fuel' (.star :: acc) rest
      else if b == 126 then tokLoop fuel' (.notOp :: acc) rest
      else if b == 64 then tokLoop fuel' (.atOp :: acc) rest
      else if b == 33 then
        match rest with
        | [] => none
        | b2 :: r2 => if b2 == 61 then tokLoop fuel' (.neOp :: acc) r2 else none
      else if b == 60 then
        match rest with
        | [] => tokLoop fuel' (.ltOp :: acc) []
        | b2 :: r2 =>
          if b2 == 61 then tokLoop fuel' (.leOp :: acc) r2
          else if b2 == 45 then
            match r2 with
            | [] => tokLoop fuel' (.ltOp :: acc) rest
            | b3 :: r3 =>
              if b3 == 62 then tokLoop fuel' (.iffOp :: acc) r3
              else tokLoop fuel' (.ltOp :: acc) rest
          else tokLoop fuel' (.ltOp :: acc) rest
      else if b == 62 then
        match rest with
        | [] => tokLoop fuel' (.gtOp :: acc) []
        | b2 :: r2 =>
          if b2 == 61 then tokLoop fuel' (.geOp :: acc) r2
          else tokLoop fuel' (.gtOp :: acc) rest
      else if b == 59 then tokLoop fuel' (.semi :: acc) rest
      else if b == 44 then tokLoop fuel' (.comma :: acc) rest
      else if b == 124 then tokLoop fuel' (.pipe :: acc) rest
      else if b == 34 then
        match takeStrAux (rest.length + 1) [] rest with
        | none => none
        | some (s, rem) => tokLoop fuel' (.strLit s :: acc) rem
      else
        match bytesPrefix [226, 136, 128] bs with
        | some r2 => tokLoop fuel' (.kwForall :: acc) r2
        | none =>
        match bytesPrefix [226, 136, 131] bs with
        | some r2 => tokLoop fuel' (.kwExists :: acc) r2
        | none =>
        match bytesPrefix [226, 134, 146] bs with
        | some r2 => tokLoop fuel' (.arrow :: acc) r2
        | none =>
        match bytesPrefix [226, 134, 166] bs with
        | some r2 => tokLoop fuel' (.fatArrow :: acc) r2
        | none =>
        match bytesPrefix [226, 134, 148] bs with
        | some r2 => tokLoop fuel' (.iffOp :: acc) r2
        | none =>
        match bytesPrefix [226, 136, 168] bs with
        | some r2 => tokLoop fuel' (.orOp :: acc) r2
        | none =>
        match bytesPrefix [226, 136, 167] bs with
        | some r2 => tokLoop fuel' (.andOp :: acc) r2
        | none =>
        match bytesPrefix [226, 137, 160] bs with
        | some r2 => tokLoop fuel' (.neOp :: acc) r2
        | none =>
        match bytesPrefix [226, 137, 164] bs with
        | some r2 => tokLoop fuel' (.leOp :: acc) r2
        | none =>
        match bytesPrefix [226, 137, 165] bs with
        | some r2 => tokLoop fuel' (.geOp :: acc) r2
        | none =>
        match bytesPrefix [226, 159, 168] bs with
        | some r2 => tokLoop fuel' (.langle :: acc) r2
        | none =>
        match bytesPrefix [226, 159, 169] bs with
        | some r2 => tokLoop fuel' (.rangle :: acc) r2
        | none =>
        match bytesPrefix [194, 172] bs with
        | some r2 => tokLoop fuel' (.notOp :: acc) r2
        | none =>
        match bytesPrefix [194, 183] bs with
        | some r2 => tokLoop fuel' (.cdot :: acc) r2
        | none =>
        match bytesPrefix [195, 151] bs with
        | some r2 => tokLoop fuel' (.timesOp :: acc) r2
        | none =>
        match bytesPrefix [206, 187] bs with
        | some r2 => tokLoop fuel' (.kwFun :: acc) r2
        | none =>
          if isDigit b then
            let (n, rem) := takeNatAux (b - 48) rest
            tokLoop fuel' (.natLit n :: acc) rem
          else if isIdentStart b then
            let (idBytes, rem) := takeIdentAux (rest.length + 1) [b] rest
            tokLoop fuel' (classifyIdent idBytes :: acc) rem
          else none

/-- Tokenize UTF-8 `.lean` source bytes (0 axioms). -/
def tokenizeBytes (bs : List Nat) : Option (List Tok) :=
  tokLoop (bs.length + 1) [] bs

/-- Surface universe level AST. -/
inductive SLevel where
  | zero : SLevel
  | succ : SLevel → SLevel
  | add : SLevel → Nat → SLevel
  | max : SLevel → SLevel → SLevel
  | imax : SLevel → SLevel → SLevel
  | param : List Nat → SLevel
  | num : Nat → SLevel

/-- Surface expression AST. -/
inductive SExpr where
  | ident : List Nat → List SLevel → SExpr
  | natLit : Nat → SExpr
  | strLit : List Nat → SExpr
  | prop : SExpr
  | type : Option SLevel → SExpr
  | sort : SLevel → SExpr
  | app : SExpr → SExpr → SExpr
  | lam : List (List Nat × Option SExpr) → SExpr → SExpr
  | pi : List (List Nat) → SExpr → SExpr → SExpr
  | arrow : SExpr → SExpr → SExpr
  | letE : List Nat → Option SExpr → SExpr → SExpr → SExpr
  | eq : SExpr → SExpr → SExpr
  | orE : SExpr → SExpr → SExpr
  | andE : SExpr → SExpr → SExpr
  | addE : SExpr → SExpr → SExpr
  | secAdd : Nat → SExpr
  | ifE : SExpr → SExpr → SExpr → SExpr
  | notE : SExpr → SExpr
  | neE : SExpr → SExpr → SExpr
  | iffE : SExpr → SExpr → SExpr
  | existsE : List Nat → SExpr → SExpr → SExpr
  | anonCtor : SExpr → SExpr → SExpr
  | projE : SExpr → Nat → SExpr
  | subE : SExpr → SExpr → SExpr
  | mulE : SExpr → SExpr → SExpr
  | divE : SExpr → SExpr → SExpr
  | ltE : SExpr → SExpr → SExpr
  | leE : SExpr → SExpr → SExpr
  | prodE : SExpr → SExpr → SExpr
  | tacRfl : SExpr
  | tacExact : SExpr → SExpr
  | tacAssumption : SExpr
  | tacIntro : List Nat → SExpr → SExpr
  | tacApply : SExpr → Option SExpr → SExpr

/-- Surface constructor AST. -/
structure SCtor where
  name : List Nat
  binders : List (List (List Nat) × SExpr)
  retTy : Option SExpr

/-- Surface declaration AST. -/
inductive SDecl where
  | universe : List (List Nat) → SDecl
  | axiomDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr) → SExpr → SDecl
  | defDecl : Bool → List Nat → List (List Nat) → List (List (List Nat) × SExpr) → Option SExpr → SExpr → SDecl
  | indDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr) → Option SExpr → List SCtor → SDecl
  | structDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr) → Option SExpr → List (List Nat × SExpr) → SDecl
  | checkDecl : SExpr → SDecl
  | importDecl : List Nat → SDecl
  | noopDecl : SDecl

def parseLevelAtom (fuel : Nat) (ts : List Tok) : Option (SLevel × List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ts with
    | [] => none
    | t :: rest =>
      match tokNat? t with
      | some n => some (.num n, rest)
      | none =>
        match tokIdent? t with
        | some nm => some (.param nm, rest)
        | none =>
          if tokTag t == 30 then
            match rest with
            | [] => none
            | t1 :: r1 =>
              if tokTag t1 == 23 then
                match parseLevelAtom fuel' r1 with
                | none => none
                | some (a, r2) =>
                  match parseLevelAtom fuel' r2 with
                  | none => none
                  | some (b, r3) =>
                    match r3 with
                    | [] => none
                    | tc :: r4 => if tokTag tc == 31 then some (.max a b, r4) else none
              else if tokTag t1 == 24 then
                match parseLevelAtom fuel' r1 with
                | none => none
                | some (a, r2) =>
                  match parseLevelAtom fuel' r2 with
                  | none => none
                  | some (b, r3) =>
                    match r3 with
                    | [] => none
                    | tc :: r4 => if tokTag tc == 31 then some (.imax a b, r4) else none
              else
                match parseLevelAtom fuel' rest with
                | none => none
                | some (a, r2) =>
                  match r2 with
                  | [] => none
                  | tc :: r3 =>
                    if tokTag tc == 42 then
                      match r3 with
                      | [] => none
                      | tn :: r4 =>
                        match tokNat? tn with
                        | none => none
                        | some n =>
                          match r4 with
                          | [] => none
                          | tr :: r5 => if tokTag tr == 31 then some (.add a n, r5) else none
                    else if tokTag tc == 31 then some (a, r3)
                    else none
          else none

def parseLevelExpr (fuel : Nat) (ts : List Tok) : Option (SLevel × List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ts with
    | [] => none
    | t :: r1 =>
      if tokTag t == 23 then
        match parseLevelAtom fuel' r1 with
        | none => none
        | some (a, r2) =>
          match parseLevelAtom fuel' r2 with
          | none => none
          | some (b, r3) => some (.max a b, r3)
      else if tokTag t == 24 then
        match parseLevelAtom fuel' r1 with
        | none => none
        | some (a, r2) =>
          match parseLevelAtom fuel' r2 with
          | none => none
          | some (b, r3) => some (.imax a b, r3)
      else
        match parseLevelAtom fuel' ts with
        | none => none
        | some (a, rem) =>
          match rem with
          | [] => some (a, [])
          | tp :: r2 =>
            if tokTag tp == 42 then
              match r2 with
              | [] => some (a, rem)
              | tn :: r3 =>
                match tokNat? tn with
                | some n => some (.add a n, r3)
                | none => some (a, rem)
            else some (a, rem)

def parseLevelList (fuel : Nat) (acc : List SLevel) (ts : List Tok) : Option (List SLevel × List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match parseLevelExpr fuel' ts with
    | none => none
    | some (lv, rem) =>
      match rem with
      | [] => none
      | t :: rest =>
        if tokTag t == 46 then parseLevelList fuel' (lv :: acc) rest
        else if tokTag t == 33 then some ((lv :: acc).reverse, rest)
        else none

def joinIdent (a b : List Nat) : List Nat :=
  a ++ [46] ++ b

def parseQualIdent (fuel : Nat) (acc : List Nat) (ts : List Tok) : List Nat × List Tok :=
  match fuel with
  | 0 => (acc, ts)
  | fuel' + 1 =>
    match ts with
    | [] => (acc, ts)
    | t1 :: r1 =>
      if tokTag t1 == 48 then
        match r1 with
        | [] => (acc, ts)
        | t2 :: rest =>
          match tokIdent? t2 with
          | some b => parseQualIdent fuel' (joinIdent acc b) rest
          | none => (acc, ts)
      else (acc, ts)

def isBinderStart (ts : List Tok) : Bool :=
  match ts with
  | [] => false
  | t1 :: r1 =>
    if tokTag t1 == 30 || tokTag t1 == 32 then
      match r1 with
      | [] => false
      | t2 :: r2 =>
        match tokIdent? t2 with
        | none => false
        | some _ =>
          match r2 with
          | [] => false
          | t3 :: _ => tokTag t3 == 37 || (tokIdent? t3).isSome
    else false

def collectIdentNames (fuel : Nat) (acc : List (List Nat)) (ts : List Tok) : Option (List (List Nat) × List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ts with
    | [] => none
    | t :: rest =>
      match tokIdent? t with
      | some nm => collectIdentNames fuel' (nm :: acc) rest
      | none =>
        if tokTag t == 37 then
          if acc.isEmpty then none else some (acc.reverse, rest)
        else none

def canStartAtom (ts : List Tok) : Bool :=
  match ts with
  | [] => false
  | t :: _ =>
    let k := tokTag t
    k == 1 || k == 2 || k == 3 || k == 20 || k == 21 || k == 22 || k == 30 || k == 56 || k == 57 || k == 62 || k == 65 || k == 75

def parseAtomSuffix (e : SExpr) (ts : List Tok) : SExpr × List Tok :=
  match ts with
  | [] => (e, [])
  | tdot :: rem0 =>
    if tokTag tdot == 48 then
      match rem0 with
      | [] => (e, ts)
      | tnum :: rem =>
        match tokNat? tnum with
        | some k => if k >= 1 then (.projE e k, rem) else (e, ts)
        | none => (e, ts)
    else (e, ts)

mutual
  def parseExpr (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 => parseArrowOrPi fuel' ts

  def parseArrowOrPi (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t :: rest =>
        let k := tokTag t
        if k == 19 then parseForallBody fuel' rest
        else if k == 61 then parseExistsBody fuel' rest
        else if k == 17 then parseFunBody fuel' [] rest
        else if k == 18 then
          match rest with
          | [] => none
          | tn :: rem =>
            match tokIdent? tn with
            | some nm => parseLetBody fuel' nm rem
            | none => none
        else if isBinderStart ts then
          match parsePiBinderGroup fuel' ts with
          | none => parseEqOrLogic fuel' ts
          | some (bs, rem0) =>
            match rem0 with
            | [] => parseEqOrLogic fuel' ts
            | ta :: rem =>
              if tokTag ta == 39 then
                match parseArrowOrPi fuel' rem with
                | some (body, rem2) =>
                  some (bs.foldr (fun (nms, ty) acc => .pi nms ty acc) body, rem2)
                | none => none
              else parseEqOrLogic fuel' ts
        else
          match parseEqOrLogic fuel' ts with
          | none => none
          | some (lhs, rem0) =>
            match rem0 with
            | [] => some (lhs, [])
            | ta :: rem =>
              if tokTag ta == 39 then
                match parseArrowOrPi fuel' rem with
                | some (rhs, rem2) => some (.arrow lhs rhs, rem2)
                | none => none
              else some (lhs, rem0)

  def parseExistsBody (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t0 :: r0 =>
        if tokTag t0 == 30 then
          match r0 with
          | [] => none
          | tn :: r1 =>
            match r1 with
            | [] => none
            | tc :: r2 =>
              match tokIdent? tn with
              | none => none
              | some nm =>
                if tokTag tc == 37 then
                  match parseExpr fuel' r2 with
                  | none => none
                  | some (ty, rem3) =>
                    match rem3 with
                    | [] => none
                    | trp :: r3 =>
                      if tokTag trp == 31 then
                        match r3 with
                        | [] => none
                        | tcm :: r4 =>
                          if tokTag tcm == 46 then
                            match parseExpr fuel' r4 with
                            | some (body, r5) => some (.existsE nm ty body, r5)
                            | none => none
                          else none
                      else none
                else none
        else
          match tokIdent? t0 with
          | none => none
          | some nm =>
            match r0 with
            | [] => none
            | tc :: r1 =>
              if tokTag tc == 37 then
                match parseExpr fuel' r1 with
                | none => none
                | some (ty, rem2) =>
                  match rem2 with
                  | [] => none
                  | tcm :: r2 =>
                    if tokTag tcm == 46 then
                      match parseExpr fuel' r2 with
                      | some (body, r3) => some (.existsE nm ty body, r3)
                      | none => none
                    else none
              else none

  def parseForallBody (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if isBinderStart ts then
        match parsePiBinderGroup fuel' ts with
        | none => none
        | some (bs, rem0) =>
          match rem0 with
          | [] => none
          | tc :: rem =>
            if tokTag tc == 46 then
              match parseArrowOrPi fuel' rem with
              | some (body, rem2) =>
                some (bs.foldr (fun (nms, ty) acc => .pi nms ty acc) body, rem2)
              | none => none
            else
              match parseForallBody fuel' rem0 with
              | some (body, rem2) =>
                some (bs.foldr (fun (nms, ty) acc => .pi nms ty acc) body, rem2)
              | none => none
      else
        match ts with
        | [] => none
        | tn :: rest =>
          match tokIdent? tn with
          | none => none
          | some nm =>
            match rest with
            | [] => none
            | tc :: rem =>
              if tokTag tc == 46 then
                match parseArrowOrPi fuel' rem with
                | some (body, rem2) => some (.pi [nm] (.type none) body, rem2)
                | none => none
              else
                match parseForallBody fuel' rest with
                | some (body, rem2) => some (.pi [nm] (.type none) body, rem2)
                | none => none

  def parsePiBinderGroup (fuel : Nat) (ts : List Tok) : Option (List (List (List Nat) × SExpr) × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t :: rest =>
        let closeTag := if tokTag t == 30 then 31 else if tokTag t == 32 then 33 else 0
        if closeTag == 0 then none
        else
          match collectIdentNames fuel' [] rest with
          | none => none
          | some (nms, rem) =>
            match parseExpr fuel' rem with
            | none => none
            | some (ty, rem2) =>
              match rem2 with
              | [] => none
              | tc :: rem3 =>
                if tokTag tc == closeTag then
                  if isBinderStart rem3 then
                    match parsePiBinderGroup fuel' rem3 with
                    | some (more, rem4) => some ((nms, ty) :: more, rem4)
                    | none => some ([(nms, ty)], rem3)
                  else some ([(nms, ty)], rem3)
                else none

  def parseFunBody (fuel : Nat) (acc : List (List Nat × Option SExpr)) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t :: rest =>
        if tokTag t == 40 then
          if acc.isEmpty then none
          else
            match parseExpr fuel' rest with
            | some (body, rem) => some (.lam acc.reverse body, rem)
            | none => none
        else if tokTag t == 30 then
          match rest with
          | [] => none
          | tn :: r1 =>
            match tokIdent? tn with
            | none => none
            | some nm =>
              match r1 with
              | [] => none
              | tc :: r2 =>
                if tokTag tc == 37 then
                  match parseExpr fuel' r2 with
                  | none => none
                  | some (ty, r3) =>
                    match r3 with
                    | [] => none
                    | tp :: rem =>
                      if tokTag tp == 31 then parseFunBody fuel' ((nm, some ty) :: acc) rem
                      else none
                else none
        else
          match tokIdent? t with
          | none => none
          | some nm =>
            match rest with
            | [] => none
            | t2 :: r2 =>
              if tokTag t2 == 37 then
                match parseExpr fuel' r2 with
                | some (ty, rem) => parseFunBody fuel' ((nm, some ty) :: acc) rem
                | none => none
              else parseFunBody fuel' ((nm, none) :: acc) rest

  def parseLetBody (fuel : Nat) (nm : List Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t :: r1 =>
        if tokTag t == 37 then
          match parseExpr fuel' r1 with
          | none => none
          | some (ty, r2) =>
            match r2 with
            | [] => none
            | tce :: r3 =>
              if tokTag tce == 38 then
                match parseExpr fuel' r3 with
                | none => none
                | some (val, r4) =>
                  match r4 with
                  | [] => none
                  | ts2 :: r5 =>
                    if tokTag ts2 == 45 then
                      match parseExpr fuel' r5 with
                      | some (body, r6) => some (.letE nm (some ty) val body, r6)
                      | none => none
                    else none
              else none
        else if tokTag t == 38 then
          match parseExpr fuel' r1 with
          | none => none
          | some (val, r2) =>
            match r2 with
            | [] => none
            | ts2 :: r3 =>
              if tokTag ts2 == 45 then
                match parseExpr fuel' r3 with
                | some (body, r4) => some (.letE nm none val body, r4)
                | none => none
              else none
        else none

  def parseEqOrLogic (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match parseAdd fuel' ts with
      | none => none
      | some (lhs0, rem0) =>
        let cmpOpt : Option (SExpr × List Tok) :=
          match rem0 with
          | [] => some (lhs0, [])
          | t :: r1 =>
            let k := tokTag t
            if k == 41 then
              match parseAdd fuel' r1 with
              | some (rhs, r2) => some (.eq lhs0 rhs, r2)
              | none => none
            else if k == 63 then
              match parseAdd fuel' r1 with
              | some (rhs, r2) => some (.neE lhs0 rhs, r2)
              | none => none
            else if k == 70 then
              match parseAdd fuel' r1 with
              | some (rhs, r2) => some (.ltE lhs0 rhs, r2)
              | none => none
            else if k == 71 then
              match parseAdd fuel' r1 with
              | some (rhs, r2) => some (.ltE rhs lhs0, r2)
              | none => none
            else if k == 72 then
              match parseAdd fuel' r1 with
              | some (rhs, r2) => some (.leE lhs0 rhs, r2)
              | none => none
            else if k == 73 then
              match parseAdd fuel' r1 with
              | some (rhs, r2) => some (.leE rhs lhs0, r2)
              | none => none
            else some (lhs0, rem0)
        match cmpOpt with
        | none => none
        | some (lhs, rem1) =>
          match rem1 with
          | [] => some (lhs, [])
          | t1 :: r2 =>
            let k1 := tokTag t1
            if k1 == 64 then
              match parseEqOrLogic fuel' r2 with
              | some (rhs, r3) => some (.iffE lhs rhs, r3)
              | none => none
            else if k1 == 43 then
              match parseEqOrLogic fuel' r2 with
              | some (rhs, r3) => some (.orE lhs rhs, r3)
              | none => none
            else if k1 == 44 then
              match parseEqOrLogic fuel' r2 with
              | some (rhs, r3) => some (.andE lhs rhs, r3)
              | none => none
            else some (lhs, rem1)

  def parseAdd (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match parseApp fuel' ts with
      | none => none
      | some (lhs, rem0) =>
        match rem0 with
        | [] => some (lhs, [])
        | t :: r1 =>
          let k := tokTag t
          if k == 42 then
            match parseAdd fuel' r1 with
            | some (rhs, r2) => some (.addE lhs rhs, r2)
            | none => none
          else if k == 67 then
            match parseAdd fuel' r1 with
            | some (rhs, r2) => some (.subE lhs rhs, r2)
            | none => none
          else if k == 68 then
            match parseAdd fuel' r1 with
            | some (rhs, r2) => some (.mulE lhs rhs, r2)
            | none => none
          else if k == 69 then
            match parseAdd fuel' r1 with
            | some (rhs, r2) => some (.divE lhs rhs, r2)
            | none => none
          else if k == 74 then
            match parseAdd fuel' r1 with
            | some (rhs, r2) => some (.prodE lhs rhs, r2)
            | none => none
          else some (lhs, rem0)

  def parseApp (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match parseAtom fuel' ts with
      | none => none
      | some (fn, rest) => parseAppArgs fuel' fn rest

  def parseAppArgs (fuel : Nat) (fn : SExpr) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => some (fn, ts)
    | fuel' + 1 =>
      if canStartAtom ts then
        match parseAtom fuel' ts with
        | some (arg, rest) => parseAppArgs fuel' (.app fn arg) rest
        | none => some (fn, ts)
      else some (fn, ts)

  def parseAtom (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let baseOpt : Option (SExpr × List Tok) :=
      match ts with
      | [] => none
      | t :: rest =>
        match tokNat? t with
        | some n => some (.natLit n, rest)
        | none =>
          match tokStr? t with
          | some s => some (.strLit s, rest)
          | none =>
            match tokIdent? t with
            | some nm =>
              let (qnm, rem) := parseQualIdent fuel' nm rest
              match rem with
              | [] => some (.ident qnm [], [])
              | td :: r1 =>
                if tokTag td == 36 then
                  match parseLevelList fuel' [] r1 with
                  | some (lvs, r2) => some (.ident qnm lvs, r2)
                  | none => none
                else some (.ident qnm [], rem)
            | none =>
              let k := tokTag t
              if k == 20 then some (.prop, rest)
              else if k == 22 then
                match parseLevelAtom fuel' rest with
                | some (lv, rem) => some (.sort lv, rem)
                | none => none
              else if k == 21 then
                match rest with
                | [] => some (.type none, [])
                | t1 :: rem1 =>
                  match tokNat? t1 with
                  | some n => some (.type (some (.num n)), rem1)
                  | none =>
                    match tokIdent? t1 with
                    | some nm => some (.type (some (.param nm)), rem1)
                    | none =>
                      if tokTag t1 == 30 then
                        match parseLevelAtom fuel' rest with
                        | some (lv, rem2) => some (.type (some lv), rem2)
                        | none => some (.type none, rest)
                      else some (.type none, rest)
              else if k == 30 then
                match rest with
                | [] => none
                | t1 :: r1 =>
                  if tokTag t1 == 49 then
                    match r1 with
                    | [] => none
                    | t2 :: r2 =>
                      if tokTag t2 == 42 then
                        match r2 with
                        | [] => none
                        | t3 :: r3 =>
                          match tokNat? t3 with
                          | none => none
                          | some n =>
                            match r3 with
                            | [] => none
                            | t4 :: r4 => if tokTag t4 == 31 then some (.secAdd n, r4) else none
                      else none
                  else
                    match parseExpr fuel' rest with
                    | none => none
                    | some (e, rem) =>
                      match rem with
                      | [] => none
                      | tr :: rem2 => if tokTag tr == 31 then some (e, rem2) else none
              else if k == 57 then
                match parseExpr fuel' rest with
                | none => none
                | some (cond, r1) =>
                  match r1 with
                  | [] => none
                  | tt :: r2 =>
                    if tokTag tt == 58 then
                      match parseExpr fuel' r2 with
                      | none => none
                      | some (tb, r3) =>
                        match r3 with
                        | [] => none
                        | te :: r4 =>
                          if tokTag te == 59 then
                            match parseExpr fuel' r4 with
                            | some (eb, r5) => some (.ifE cond tb eb, r5)
                            | none => none
                          else none
                    else none
              else if k == 56 then
                parseTacticSeq fuel' rest
              else if k == 62 then
                match parseAtom fuel' rest with
                | some (e, r1) => some (.notE e, r1)
                | none => none
              else if k == 75 then
                parseAtom fuel' rest
              else if k == 65 then
                match parseExpr fuel' rest with
                | none => none
                | some (ea, r1) =>
                  match r1 with
                  | tcm :: r2 =>
                    if tokTag tcm == 46 then
                      match parseExpr fuel' r2 with
                      | none => none
                      | some (eb, rem3) =>
                        match rem3 with
                        | [] => none
                        | tr :: r3 =>
                          if tokTag tr == 66 then some (.anonCtor ea eb, r3) else none
                    else none
                  | [] => none
              else none
      match baseOpt with
      | none => none
      | some (e, rem) => some (parseAtomSuffix e rem)

  def parseTacticSeq (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t0 :: r0 =>
        match tokIdent? t0 with
        | none => none
        | some nm =>
          if bytesEq nm [114, 102, 108] then some (.tacRfl, r0)
          else if bytesEq nm [97, 115, 115, 117, 109, 112, 116, 105, 111, 110] then some (.tacAssumption, r0)
          else if bytesEq nm [101, 120, 97, 99, 116] then
            match parseExpr fuel' r0 with
            | some (e, r1) => some (.tacExact e, r1)
            | none => none
          else if bytesEq nm [105, 110, 116, 114, 111] then
            match r0 with
            | [] => none
            | t1 :: r1 =>
              match tokIdent? t1 with
              | none => none
              | some xnm =>
                let r2 := match r1 with
                  | tsmi :: rr => if tokTag tsmi == 45 then rr else r1
                  | [] => []
                match parseTacticSeq fuel' r2 with
                | some (body, r3) => some (.tacIntro xnm body, r3)
                | none => none
          else if bytesEq nm [97, 112, 112, 108, 121] then
            match parseAtom fuel' r0 with
            | none => none
            | some (fe, r1) =>
              match r1 with
              | tsmi :: r2 =>
                if tokTag tsmi == 45 then
                  match parseTacticSeq fuel' r2 with
                  | some (sub, r3) => some (.tacApply fe (some sub), r3)
                  | none => none
                else
                  match tokIdent? tsmi with
                  | some nextNm =>
                    if bytesEq nextNm [114, 102, 108] ||
                       bytesEq nextNm [97, 115, 115, 117, 109, 112, 116, 105, 111, 110] ||
                       bytesEq nextNm [101, 120, 97, 99, 116] ||
                       bytesEq nextNm [105, 110, 116, 114, 111] ||
                       bytesEq nextNm [97, 112, 112, 108, 121] then
                      match parseTacticSeq fuel' r1 with
                      | some (sub, r3) => some (.tacApply fe (some sub), r3)
                      | none => none
                    else some (.tacApply fe none, r1)
                  | none => some (.tacApply fe none, r1)
              | [] => some (.tacApply fe none, [])
          else none
end

def parseIdentList (fuel : Nat) (acc : List (List Nat)) (ts : List Tok) : List (List Nat) × List Tok :=
  match fuel with
  | 0 => (acc.reverse, ts)
  | fuel' + 1 =>
    match ts with
    | [] => (acc.reverse, [])
    | t :: rest =>
      match tokIdent? t with
      | some nm => parseIdentList fuel' (nm :: acc) rest
      | none => (acc.reverse, ts)

def parseHeaderUnivsLoop (f : Nat) (acc : List (List Nat)) (r : List Tok) : Option (List (List Nat) × List Tok) :=
  match f with
  | 0 => none
  | f' + 1 =>
    match r with
    | [] => none
    | t1 :: r1 =>
      match tokIdent? t1 with
      | none => none
      | some u =>
        match r1 with
        | [] => none
        | t2 :: r2 =>
          if tokTag t2 == 46 then parseHeaderUnivsLoop f' (u :: acc) r2
          else if tokTag t2 == 33 then some ((u :: acc).reverse, r2)
          else none

def parseHeaderUnivs (fuel : Nat) (ts : List Tok) : Option (List (List Nat) × List Tok) :=
  match ts with
  | [] => some ([], [])
  | t :: rest =>
    if tokTag t == 36 then parseHeaderUnivsLoop fuel [] rest
    else some ([], ts)

def parseCtors (fuel : Nat) (acc : List SCtor) (ts : List Tok) : List SCtor × List Tok :=
  match fuel with
  | 0 => (acc.reverse, ts)
  | fuel' + 1 =>
    match ts with
    | [] => (acc.reverse, [])
    | t1 :: r1 =>
      if tokTag t1 == 47 then
        match r1 with
        | [] => (acc.reverse, ts)
        | t2 :: rest =>
          match tokIdent? t2 with
          | none => (acc.reverse, ts)
          | some cnm =>
            let (bs, rem1) :=
              if isBinderStart rest then
                match parsePiBinderGroup fuel' rest with
                | some (b, r) => (b, r)
                | none => ([], rest)
              else ([], rest)
            match rem1 with
            | [] => (acc.reverse, ts)
            | tc :: r2 =>
              if tokTag tc == 37 then
                match parseExpr fuel' r2 with
                | some (ret, r3) => parseCtors fuel' ({ name := cnm, binders := bs, retTy := some ret } :: acc) r3
                | none => (acc.reverse, ts)
              else parseCtors fuel' ({ name := cnm, binders := bs, retTy := none } :: acc) rem1
      else (acc.reverse, ts)

def parseStructFields (fuel : Nat) (acc : List (List Nat × SExpr)) (ts : List Tok) : List (List Nat × SExpr) × List Tok :=
  match fuel with
  | 0 => (acc.reverse, ts)
  | fuel' + 1 =>
    match ts with
    | [] => (acc.reverse, [])
    | t1 :: r1 =>
      match tokIdent? t1 with
      | none => (acc.reverse, ts)
      | some fnm =>
        match r1 with
        | [] => (acc.reverse, ts)
        | t2 :: rest =>
          if tokTag t2 == 37 then
            match parseExpr fuel' rest with
            | some (fty, rem) => parseStructFields fuel' ((fnm, fty) :: acc) rem
            | none => (acc.reverse, ts)
          else (acc.reverse, ts)

def parseOneDecl (fuel : Nat) (ts : List Tok) : Option (SDecl × List Tok) :=
  match ts with
  | [] => none
  | t0 :: rest =>
    let k := tokTag t0
    if k == 54 || k == 55 then
      match fuel with
      | 0 => none
      | fuel' + 1 => parseOneDecl fuel' rest
    else if k == 50 || k == 53 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | some _ =>
          match r0 with
          | tin :: r1 =>
            if tokTag tin == 76 then some (.noopDecl, r1) else some (.noopDecl, r0)
          | [] => some (.noopDecl, [])
        | none => none
    else if k == 77 then
      match rest with
      | [] => none
      | _ :: r0 =>
        match r0 with
        | [] => none
        | _ :: r1 => some (.noopDecl, r1)
    else if k == 51 || k == 52 then
      match rest with
      | [] => some (.noopDecl, [])
      | t1 :: r0 =>
        match tokIdent? t1 with
        | some _ => some (.noopDecl, r0)
        | none => some (.noopDecl, rest)
    else if k == 60 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | some modName => some (.importDecl modName, r0)
        | none => none
    else if k == 10 then
      let (us, rem) := parseIdentList fuel [] rest
      if us.isEmpty then none else some (.universe us, rem)
    else if k == 11 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | none => none
        | some nm =>
          match parseHeaderUnivs fuel r0 with
          | none => none
          | some (us, r1) =>
            let (bs, r2) :=
              if isBinderStart r1 then
                match parsePiBinderGroup fuel r1 with
                | some (b, rem) => (b, rem)
                | none => ([], r1)
              else ([], r1)
            match r2 with
            | [] => none
            | tc :: r3 =>
              if tokTag tc == 37 then
                match parseExpr fuel r3 with
                | some (ty, r4) => some (.axiomDecl nm us bs ty, r4)
                | none => none
              else none
    else if k == 12 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | none => none
        | some nm =>
          match parseHeaderUnivs fuel r0 with
          | none => none
          | some (us, r1) =>
            let (bs, r2) :=
              if isBinderStart r1 then
                match parsePiBinderGroup fuel r1 with
                | some (b, rem) => (b, rem)
                | none => ([], r1)
              else ([], r1)
            match r2 with
            | [] => none
            | tc :: r3 =>
              if tokTag tc == 37 then
                match parseExpr fuel r3 with
                | none => none
                | some (ty, r4) =>
                  match r4 with
                  | [] => none
                  | tce :: r5 =>
                    if tokTag tce == 38 then
                      match parseExpr fuel r5 with
                      | some (val, r6) => some (.defDecl false nm us bs (some ty) val, r6)
                      | none => none
                    else none
              else if tokTag tc == 38 then
                match parseExpr fuel r3 with
                | some (val, r4) => some (.defDecl false nm us bs none val, r4)
                | none => none
              else none
    else if k == 13 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | none => none
        | some nm =>
          match parseHeaderUnivs fuel r0 with
          | none => none
          | some (us, r1) =>
            let (bs, r2) :=
              if isBinderStart r1 then
                match parsePiBinderGroup fuel r1 with
                | some (b, rem) => (b, rem)
                | none => ([], r1)
              else ([], r1)
            match r2 with
            | [] => none
            | tc :: r3 =>
              if tokTag tc == 37 then
                match parseExpr fuel r3 with
                | none => none
                | some (ty, r4) =>
                  match r4 with
                  | [] => none
                  | tce :: r5 =>
                    if tokTag tce == 38 then
                      match parseExpr fuel r5 with
                      | some (val, r6) => some (.defDecl true nm us bs (some ty) val, r6)
                      | none => none
                    else none
              else none
    else if k == 14 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | none => none
        | some nm =>
          match parseHeaderUnivs fuel r0 with
          | none => none
          | some (us, r1) =>
            let (bs, r2) :=
              if isBinderStart r1 then
                match parsePiBinderGroup fuel r1 with
                | some (b, rem) => (b, rem)
                | none => ([], r1)
              else ([], r1)
            let (tyOpt, r3) :=
              match r2 with
              | [] => (none, [])
              | tc :: r =>
                if tokTag tc == 37 then
                  match parseExpr fuel r with
                  | some (ty, rem) => (some ty, rem)
                  | none => (none, r2)
                else (none, r2)
            let r4 :=
              match r3 with
              | [] => []
              | tw :: rem => if tokTag tw == 16 then rem else r3
            let (ctors, r5) := parseCtors fuel [] r4
            some (.indDecl nm us bs tyOpt ctors, r5)
    else if k == 15 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | none => none
        | some nm =>
          match parseHeaderUnivs fuel r0 with
          | none => none
          | some (us, r1) =>
            let (bs, r2) :=
              if isBinderStart r1 then
                match parsePiBinderGroup fuel r1 with
                | some (b, rem) => (b, rem)
                | none => ([], r1)
              else ([], r1)
            let (tyOpt, r3) :=
              match r2 with
              | [] => (none, [])
              | tc :: r =>
                if tokTag tc == 37 then
                  match parseExpr fuel r with
                  | some (ty, rem) => (some ty, rem)
                  | none => (none, r2)
                else (none, r2)
            match r3 with
            | [] => none
            | tw :: r4 =>
              if tokTag tw == 16 then
                let (fields, r5) := parseStructFields fuel [] r4
                some (.structDecl nm us bs tyOpt fields, r5)
              else none
    else if k == 25 then
      match parseExpr fuel rest with
      | some (e, rem) => some (.checkDecl e, rem)
      | none => none
    else none

def parseDeclList (fuel : Nat) (acc : List SDecl) (ts : List Tok) : Option (List SDecl) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ts with
    | [] => some acc.reverse
    | _ :: _ =>
      match parseOneDecl (ts.length + 64) ts with
      | none => none
      | some (d, rem) => parseDeclList fuel' (d :: acc) rem

/-- Parse tokenized `.lean` source into declarations (0 axioms). -/
def parseTokens (ts : List Tok) : Option (List SDecl) :=
  parseDeclList (ts.length + 1) [] ts

-- Prelude symbol table and Kernel.Env construction.
structure SymEntry where
  name : List Nat
  cid : Nat
  numUnivs : Nat

def bNat : List Nat := [78, 97, 116]
def bNatZero : List Nat := [78, 97, 116, 46, 122, 101, 114, 111]
def bNatSucc : List Nat := [78, 97, 116, 46, 115, 117, 99, 99]
def bNatAdd : List Nat := [78, 97, 116, 46, 97, 100, 100]
def bString : List Nat := [83, 116, 114, 105, 110, 103]
def bPUnit : List Nat := [80, 85, 110, 105, 116]
def bPUnitUnit : List Nat := [80, 85, 110, 105, 116, 46, 117, 110, 105, 116]
def bTrue : List Nat := [84, 114, 117, 101]
def bTrueIntro : List Nat := [84, 114, 117, 101, 46, 105, 110, 116, 114, 111]
def bFalse : List Nat := [70, 97, 108, 115, 101]
def bFalseElim : List Nat := [70, 97, 108, 115, 101, 46, 101, 108, 105, 109]
def bOr : List Nat := [79, 114]
def bOrInl : List Nat := [79, 114, 46, 105, 110, 108]
def bOrInr : List Nat := [79, 114, 46, 105, 110, 114]
def bOrElim : List Nat := [79, 114, 46, 101, 108, 105, 109]
def bAnd : List Nat := [65, 110, 100]
def bAndIntro : List Nat := [65, 110, 100, 46, 105, 110, 116, 114, 111]
def bProd : List Nat := [80, 114, 111, 100]
def bProdMk : List Nat := [80, 114, 111, 100, 46, 109, 107]
def bEq : List Nat := [69, 113]
def bEqRefl : List Nat := [69, 113, 46, 114, 101, 102, 108]
def bRfl : List Nat := [114, 102, 108]
def bCongrArg : List Nat := [99, 111, 110, 103, 114, 65, 114, 103]
def bQuot : List Nat := [81, 117, 111, 116]
def bQuotMk : List Nat := [81, 117, 111, 116, 46, 109, 107]
def bQuotLift : List Nat := [81, 117, 111, 116, 46, 108, 105, 102, 116]
def bQuotInd : List Nat := [81, 117, 111, 116, 46, 105, 110, 100]
def bBool : List Nat := [66, 111, 111, 108]
def bBoolFalse : List Nat := [66, 111, 111, 108, 46, 102, 97, 108, 115, 101]
def bFalseShort : List Nat := [102, 97, 108, 115, 101]
def bBoolTrue : List Nat := [66, 111, 111, 108, 46, 116, 114, 117, 101]
def bTrueShort : List Nat := [116, 114, 117, 101]
def bBoolRec : List Nat := [66, 111, 111, 108, 46, 114, 101, 99]
def bNot : List Nat := [78, 111, 116]
def bIff : List Nat := [73, 102, 102]
def bExists : List Nat := [69, 120, 105, 115, 116, 115]
def bExistsIntro : List Nat := [69, 120, 105, 115, 116, 115, 46, 105, 110, 116, 114, 111]
def bNatUnicode : List Nat := [226, 132, 149]
def bNatSub : List Nat := [78, 97, 116, 46, 115, 117, 98]
def bNatMul : List Nat := [78, 97, 116, 46, 109, 117, 108]
def bNatDiv : List Nat := [78, 97, 116, 46, 100, 105, 118]
def bNatLt : List Nat := [78, 97, 116, 46, 108, 116]
def bNatLe : List Nat := [78, 97, 116, 46, 108, 101]

def cidNat : Nat := 1
def cidNatZero : Nat := 2
def cidNatSucc : Nat := 3
def cidNatAdd : Nat := 4
def cidString : Nat := 5
def cidPUnit : Nat := 6
def cidPUnitUnit : Nat := 7
def cidTrue : Nat := 8
def cidTrueIntro : Nat := 9
def cidFalse : Nat := 10
def cidFalseElim : Nat := 11
def cidOr : Nat := 12
def cidOrInl : Nat := 13
def cidOrInr : Nat := 14
def cidOrElim : Nat := 15
def cidAnd : Nat := 16
def cidAndIntro : Nat := 17
def cidProd : Nat := 18
def cidProdMk : Nat := 19
def cidEq : Nat := 20
def cidEqRefl : Nat := 21
def cidRfl : Nat := 22
def cidCongrArg : Nat := 23
def cidQuot : Nat := 24
def cidQuotMk : Nat := 25
def cidQuotLift : Nat := 26
def cidQuotInd : Nat := 27
def cidBool : Nat := 28
def cidBoolFalse : Nat := 29
def cidBoolTrue : Nat := 30
def cidBoolRec : Nat := 31
def cidNot : Nat := 32
def cidIff : Nat := 33
def cidExists : Nat := 34
def cidExistsIntro : Nat := 35
def cidNatSub : Nat := 36
def cidNatMul : Nat := 37
def cidNatDiv : Nat := 38
def cidNatLt : Nat := 39
def cidNatLe : Nat := 40

def kProp : Expr := .sort .zero
def kType0 : Expr := .sort (.succ .zero)
def kNat : Expr := .const cidNat []
def kFalse : Expr := .const cidFalse []
def kTrue : Expr := .const cidTrue []
def kOr (a b : Expr) : Expr := .app (.app (.const cidOr []) a) b
def kAnd (a b : Expr) : Expr := .app (.app (.const cidAnd []) a) b
def kProd (u v : Level) (a b : Expr) : Expr := .app (.app (.const cidProd [u, v]) a) b
def kEq (u : Level) (ty a b : Expr) : Expr := .app (.app (.app (.const cidEq [u]) ty) a) b
def kEqRefl (u : Level) (ty a : Expr) : Expr := .app (.app (.const cidEqRefl [u]) ty) a

/-- Constructive initial kernel environment for `.lean` surface checking (0 axioms). -/
def preludeEnv : Env :=
  let u0 : Level := .param 100
  let v0 : Level := .param 101
  let sU : Expr := .sort u0
  let sV : Expr := .sort v0
  let tU : Expr := .sort (.succ u0)
  let tV : Expr := .sort (.succ v0)
  let decls : List Decl :=
    [ { name := cidNat, type := kType0, deps := [] }
    , { name := cidNatZero, type := kNat, deps := [cidNat] }
    , { name := cidNatSucc, type := .forallE kNat kNat, deps := [cidNat] }
    , { name := cidNatAdd, type := .forallE kNat (.forallE kNat kNat), deps := [cidNat] }
    , { name := cidString, type := kType0, deps := [] }
    , { name := cidPUnit, levelParams := [100], type := sU, deps := [] }
    , { name := cidPUnitUnit, levelParams := [100], type := .const cidPUnit [u0], deps := [cidPUnit] }
    , { name := cidTrue, type := kProp, deps := [] }
    , { name := cidTrueIntro, type := kTrue, deps := [cidTrue] }
    , { name := cidFalse, type := kProp, deps := [] }
    , { name := cidFalseElim, levelParams := [100],
        type := .forallE sU (.forallE kFalse (.bvar 1)), deps := [cidFalse] }
    , { name := cidOr, type := .forallE kProp (.forallE kProp kProp), deps := [] }
    , { name := cidOrInl,
        type := .forallE kProp (.forallE kProp (.forallE (.bvar 1) (kOr (.bvar 2) (.bvar 1)))),
        deps := [cidOr] }
    , { name := cidOrInr,
        type := .forallE kProp (.forallE kProp (.forallE (.bvar 0) (kOr (.bvar 2) (.bvar 1)))),
        deps := [cidOr] }
    , { name := cidOrElim,
        type := .forallE kProp (.forallE kProp (.forallE kProp
          (.forallE (kOr (.bvar 2) (.bvar 1))
            (.forallE (.forallE (.bvar 3) (.bvar 2))
              (.forallE (.forallE (.bvar 3) (.bvar 3)) (.bvar 3)))))),
        deps := [cidOr] }
    , { name := cidAnd, type := .forallE kProp (.forallE kProp kProp), deps := [] }
    , { name := cidAndIntro,
        type := .forallE kProp (.forallE kProp (.forallE (.bvar 1) (.forallE (.bvar 1) (kAnd (.bvar 3) (.bvar 2))))),
        deps := [cidAnd] }
    , { name := cidProd, levelParams := [100, 101],
        type := .forallE tU (.forallE tV (.sort (.succ (.max u0 v0)))), deps := [] }
    , { name := cidProdMk, levelParams := [100, 101],
        type := .forallE tU (.forallE tV (.forallE (.bvar 1) (.forallE (.bvar 1) (kProd u0 v0 (.bvar 3) (.bvar 2))))),
        deps := [cidProd] }
    , { name := cidEq, levelParams := [100],
        type := .forallE sU (.forallE (.bvar 0) (.forallE (.bvar 1) kProp)), deps := [] }
    , { name := cidEqRefl, levelParams := [100],
        type := .forallE sU (.forallE (.bvar 0) (kEq u0 (.bvar 1) (.bvar 0) (.bvar 0))), deps := [cidEq] }
    , { name := cidRfl, levelParams := [100],
        type := .forallE sU (.forallE (.bvar 0) (kEq u0 (.bvar 1) (.bvar 0) (.bvar 0))),
        deps := [cidEq, cidEqRefl],
        value := some (.lam sU (.lam (.bvar 0) (kEqRefl u0 (.bvar 1) (.bvar 0)))) }
    , { name := cidCongrArg, levelParams := [100, 101],
        type := .forallE sU (.forallE sV (.forallE (.bvar 1) (.forallE (.bvar 2)
          (.forallE (.forallE (.bvar 3) (.bvar 3))
            (.forallE (kEq u0 (.bvar 4) (.bvar 2) (.bvar 1))
              (kEq v0 (.bvar 4) (.app (.bvar 1) (.bvar 3)) (.app (.bvar 1) (.bvar 2)))))))),
        deps := [cidEq, cidEqRefl],
        value := some (.lam sU (.lam sV (.lam (.bvar 1) (.lam (.bvar 2)
          (.lam (.forallE (.bvar 3) (.bvar 3))
            (.lam (kEq u0 (.bvar 4) (.bvar 2) (.bvar 1))
              (kEqRefl v0 (.bvar 4) (.app (.bvar 1) (.bvar 3))))))))) }
    , { name := cidQuot, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) kProp)) sU), deps := [] }
    , { name := cidQuotMk, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) kProp))
          (.forallE (.bvar 1) (.app (.app (.const cidQuot [u0]) (.bvar 2)) (.bvar 1)))),
        deps := [cidQuot] }
    , { name := cidQuotLift, levelParams := [100, 101],
        type := .forallE sU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) kProp))
          (.forallE sV (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE (.forallE (.bvar 3) (.forallE (.bvar 4) (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
              (kEq v0 (.bvar 4) (.app (.bvar 3) (.bvar 2)) (.app (.bvar 3) (.bvar 1))))))
              (.forallE (.app (.app (.const cidQuot [u0]) (.bvar 4)) (.bvar 3)) (.bvar 3)))))),
        deps := [cidQuot, cidEq] }
    , { name := cidQuotInd, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) kProp))
          (.forallE (.forallE (.app (.app (.const cidQuot [u0]) (.bvar 1)) (.bvar 0)) kProp)
            (.forallE (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const cidQuotMk [u0]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
              (.forallE (.app (.app (.const cidQuot [u0]) (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))),
        deps := [cidQuot, cidQuotMk] }
    , { name := cidBool, type := kType0, deps := [] }
    , { name := cidBoolFalse, type := .const cidBool [], deps := [cidBool] }
    , { name := cidBoolTrue, type := .const cidBool [], deps := [cidBool] }
    , { name := cidBoolRec, levelParams := [100],
        type := .forallE (.forallE (.const cidBool []) sU)
          (.forallE (.app (.bvar 0) (.const cidBoolFalse []))
            (.forallE (.app (.bvar 1) (.const cidBoolTrue []))
              (.forallE (.const cidBool []) (.app (.bvar 3) (.bvar 0))))),
        deps := [cidBool, cidBoolFalse, cidBoolTrue] }
    , { name := cidNot, type := .forallE kProp kProp, deps := [] }
    , { name := cidIff, type := .forallE kProp (.forallE kProp kProp), deps := [] }
    , { name := cidExists, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) kProp) kProp),
        deps := [] }
    , { name := cidExistsIntro, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) kProp)
          (.forallE (.bvar 1) (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.app (.const cidExists [u0]) (.bvar 3)) (.bvar 2))))),
        deps := [cidExists] }
    , { name := cidNatSub, type := .forallE kNat (.forallE kNat kNat), deps := [cidNat] }
    , { name := cidNatMul, type := .forallE kNat (.forallE kNat kNat), deps := [cidNat] }
    , { name := cidNatDiv, type := .forallE kNat (.forallE kNat kNat), deps := [cidNat] }
    , { name := cidNatLt, type := .forallE kNat (.forallE kNat kProp), deps := [cidNat] }
    , { name := cidNatLe, type := .forallE kNat (.forallE kNat kProp), deps := [cidNat] }
    ]
  let recs : List RecInfo :=
    [ { name := 9001, indName := cidFalse, numParams := 0, numMotives := 1, numMinors := 0, numIndices := 0,
        rules := [], isPropInd := true, canLargeElim := true }
    , { name := 9002, indName := cidTrue, numParams := 0, numMotives := 1, numMinors := 1, numIndices := 0,
        rules := [], isPropInd := true, canLargeElim := true }
    , { name := 9003, indName := cidOr, numParams := 2, numMotives := 1, numMinors := 2, numIndices := 0,
        rules := [], isPropInd := true, canLargeElim := false }
    , { name := 9004, levelParams := [100], indName := cidExists, numParams := 2, numMotives := 1, numMinors := 1, numIndices := 0,
        rules := [], isPropInd := true, canLargeElim := false }
    , { name := cidBoolRec, levelParams := [100], indName := cidBool,
        numParams := 0, numMotives := 1, numMinors := 2, numIndices := 0,
        rules :=
          [ { ctorName := cidBoolFalse, numFields := 0,
              rhs := .lam kProp (.lam kProp (.lam kProp (.bvar 1))) }
          , { ctorName := cidBoolTrue, numFields := 0,
              rhs := .lam kProp (.lam kProp (.lam kProp (.bvar 0))) }
          ],
        isPropInd := false, canLargeElim := true }
    ]
  let structs : List StructInfo :=
    [ { structName := cidAnd, ctorName := cidAndIntro, levelParams := [], numParams := 2,
        fieldTypes := [.bvar 1, .bvar 1], isPropStruct := true }
    , { structName := cidProd, ctorName := cidProdMk, levelParams := [100, 101], numParams := 2,
        fieldTypes := [.bvar 1, .bvar 1], isPropStruct := false }
    ]
  { decls := decls, capacity := 1024, recs := recs, structs := structs,
    quotLiftName := some cidQuotLift, quotMkName := some cidQuotMk,
    natTypeName := some cidNat, stringTypeName := some cidString,
    natZeroName := some cidNatZero, natSuccName := some cidNatSucc }

def preludeSyms : List SymEntry :=
  [ ⟨bNat, cidNat, 0⟩, ⟨bNatUnicode, cidNat, 0⟩, ⟨bNatZero, cidNatZero, 0⟩, ⟨bNatSucc, cidNatSucc, 0⟩, ⟨bNatAdd, cidNatAdd, 0⟩
  , ⟨bNatSub, cidNatSub, 0⟩, ⟨bNatMul, cidNatMul, 0⟩, ⟨bNatDiv, cidNatDiv, 0⟩, ⟨bNatLt, cidNatLt, 0⟩, ⟨bNatLe, cidNatLe, 0⟩
  , ⟨bString, cidString, 0⟩, ⟨bPUnit, cidPUnit, 1⟩, ⟨bPUnitUnit, cidPUnitUnit, 1⟩
  , ⟨bTrue, cidTrue, 0⟩, ⟨bTrueIntro, cidTrueIntro, 0⟩, ⟨bFalse, cidFalse, 0⟩, ⟨bFalseElim, cidFalseElim, 1⟩
  , ⟨bOr, cidOr, 0⟩, ⟨bOrInl, cidOrInl, 0⟩, ⟨bOrInr, cidOrInr, 0⟩, ⟨bOrElim, cidOrElim, 0⟩
  , ⟨bAnd, cidAnd, 0⟩, ⟨bAndIntro, cidAndIntro, 0⟩, ⟨bProd, cidProd, 2⟩, ⟨bProdMk, cidProdMk, 2⟩
  , ⟨bEq, cidEq, 1⟩, ⟨bEqRefl, cidEqRefl, 1⟩, ⟨bRfl, cidRfl, 1⟩, ⟨bCongrArg, cidCongrArg, 2⟩
  , ⟨bQuot, cidQuot, 1⟩, ⟨bQuotMk, cidQuotMk, 1⟩, ⟨bQuotLift, cidQuotLift, 2⟩, ⟨bQuotInd, cidQuotInd, 1⟩
  , ⟨bBool, cidBool, 0⟩, ⟨bBoolFalse, cidBoolFalse, 0⟩, ⟨bFalseShort, cidBoolFalse, 0⟩
  , ⟨bBoolTrue, cidBoolTrue, 0⟩, ⟨bTrueShort, cidBoolTrue, 0⟩, ⟨bBoolRec, cidBoolRec, 1⟩
  , ⟨bNot, cidNot, 0⟩, ⟨bIff, cidIff, 0⟩, ⟨bExists, cidExists, 1⟩, ⟨bExistsIntro, cidExistsIntro, 1⟩ ]

structure ElabSt where
  env : Env
  syms : List SymEntry
  univs : List (List Nat × Nat)
  nextCid : Nat
  nextUid : Nat

def initElabSt : ElabSt :=
  { env := preludeEnv, syms := preludeSyms, univs := [], nextCid := 100, nextUid := 200 }

def lookupSym (nm : List Nat) : List SymEntry → Option SymEntry
  | [] => none
  | s :: rest => if bytesEq nm s.name then some s else lookupSym nm rest

def lookupUniv (nm : List Nat) : List (List Nat × Nat) → Option Nat
  | [] => none
  | p :: rest => if bytesEq nm p.1 then some p.2 else lookupUniv nm rest

def lookupLocal (nm : List Nat) (idx : Nat) : List (List Nat) → Option Nat
  | [] => none
  | n :: rest => if bytesEq nm n then some idx else lookupLocal nm (idx + 1) rest

def levelAddN : Level → Nat → Level
  | l, 0 => l
  | l, n + 1 => .succ (levelAddN l n)

def levelOfNat : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (levelOfNat n)

def elabLevel (us : List (List Nat × Nat)) : SLevel → Option Level
  | .zero => some .zero
  | .succ l => (elabLevel us l).map .succ
  | .add l n => (elabLevel us l).map (fun lv => levelAddN lv n)
  | .max a b => do
    let la ← elabLevel us a
    let lb ← elabLevel us b
    pure (.max la lb)
  | .imax a b => do
    let la ← elabLevel us a
    let lb ← elabLevel us b
    pure (.imax la lb)
  | .param nm => (lookupUniv nm us).map .param
  | .num n => some (levelOfNat n)

def asSort? : Expr → Option Level
  | .sort l => some l
  | .bvar _ => none | .const _ _ => none | .app _ _ => none | .lam _ _ => none
  | .forallE _ _ => none | .letE _ _ _ => none | .lit _ => none | .proj _ _ _ => none

def asForall? : Expr → Option (Expr × Expr)
  | .forallE d c => some (d, c)
  | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
  | .lam _ _ => none | .letE _ _ _ => none | .lit _ => none | .proj _ _ _ => none

def peelSucc? : Level → Option Level
  | .succ l => some l
  | .zero => none | .max _ _ => none | .imax _ _ => none | .param _ => none

def asApp? : Expr → Option (Expr × Expr)
  | .app f a => some (f, a)
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def asConst? : Expr → Option (Nat × List Level)
  | .const c ls => some (c, ls)
  | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def sortLevelOfType (env : Env) (ctx : List Expr) (e : Expr) : Option Level :=
  match inferType 128 env ctx e with
  | .error _ => none
  | .ok ty => asSort? (whnf 128 env ty)

def unwrapEq (env : Env) (_ctx : List Expr) (ty : Expr) : Option (Level × Expr × Expr × Expr) := do
  let (f, b) ← asApp? (whnf 128 env ty)
  let (f1, a) ← asApp? f
  let (f2, α) ← asApp? f1
  let (cid, ls) ← asConst? f2
  if cid == cidEq then
    match ls with
    | [] => none
    | u :: rest =>
      match rest with
      | [] => some (u, α, a, b)
      | _ :: _ => none
  else none

def unwrapOr (env : Env) (_ctx : List Expr) (ty : Expr) : Option (Expr × Expr) := do
  let (f, b) ← asApp? (whnf 128 env ty)
  let (f1, a) ← asApp? f
  let (cid, _) ← asConst? f1
  if cid == cidOr then some (a, b) else none

def unwrapAnd (env : Env) (_ctx : List Expr) (ty : Expr) : Option (Expr × Expr) := do
  let (f, b) ← asApp? (whnf 128 env ty)
  let (f1, a) ← asApp? f
  let (cid, _) ← asConst? f1
  if cid == cidAnd then some (a, b) else none

def unwrapProd (env : Env) (_ctx : List Expr) (ty : Expr) : Option (Level × Level × Expr × Expr) := do
  let (f, b) ← asApp? (whnf 128 env ty)
  let (f1, a) ← asApp? f
  let (cid, ls) ← asConst? f1
  if cid == cidProd then
    match ls with
    | [] => none
    | u :: r1 =>
      match r1 with
      | [] => none
      | v :: r2 =>
        match r2 with
        | [] => some (u, v, a, b)
        | _ :: _ => none
  else none

def unwrapExists (env : Env) (_ctx : List Expr) (ty : Expr) : Option (Level × Expr × Expr) := do
  let (f, p) ← asApp? (whnf 128 env ty)
  let (f1, α) ← asApp? f
  let (cid, ls) ← asConst? f1
  if cid == cidExists then
    match ls with
    | [] => none
    | u :: r1 =>
      match r1 with
      | [] => some (u, α, p)
      | _ :: _ => none
  else none

def unwrapQuot (env : Env) (_ctx : List Expr) (ty : Expr) : Option (Level × Expr × Expr) := do
  let (f, r) ← asApp? (whnf 128 env ty)
  let (f1, α) ← asApp? f
  let (cid, ls) ← asConst? f1
  if cid == cidQuot then
    match ls with
    | [] => none
    | u :: rest =>
      match rest with
      | [] => some (u, α, r)
      | _ :: _ => none
  else none

def sIdent? : SExpr → Option (List Nat × List SLevel)
  | .ident nm lvs => some (nm, lvs)
  | .natLit _ | .strLit _ | .prop | .type _ | .sort _ | .app _ _ | .lam _ _
  | .pi _ _ _ | .arrow _ _ | .letE _ _ _ _ | .eq _ _ | .orE _ _ | .andE _ _
  | .addE _ _ | .secAdd _ | .ifE _ _ _ | .notE _ | .neE _ _ | .iffE _ _
  | .existsE _ _ _ | .anonCtor _ _ | .projE _ _ | .subE _ _ | .mulE _ _
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _ => none

def sNatLit? : SExpr → Option Nat
  | .natLit k => some k
  | .ident _ _ | .strLit _ | .prop | .type _ | .sort _ | .app _ _ | .lam _ _
  | .pi _ _ _ | .arrow _ _ | .letE _ _ _ _ | .eq _ _ | .orE _ _ | .andE _ _
  | .addE _ _ | .secAdd _ | .ifE _ _ _ | .notE _ | .neE _ _ | .iffE _ _
  | .existsE _ _ _ | .anonCtor _ _ | .projE _ _ | .subE _ _ | .mulE _ _
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _ => none

def sApp? : SExpr → Option (SExpr × SExpr)
  | .app f a => some (f, a)
  | .ident _ _ | .natLit _ | .strLit _ | .prop | .type _ | .sort _ | .lam _ _
  | .pi _ _ _ | .arrow _ _ | .letE _ _ _ _ | .eq _ _ | .orE _ _ | .andE _ _
  | .addE _ _ | .secAdd _ | .ifE _ _ _ | .notE _ | .neE _ _ | .iffE _ _
  | .existsE _ _ _ | .anonCtor _ _ | .projE _ _ | .subE _ _ | .mulE _ _
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _ => none

def addNCons : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => .app (.const cidNatSucc []) (addNCons n e)

mutual
def elabPiList (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (ns : List (List Nat)) (ty body : SExpr) (loc : List (List Nat)) (cx : List Expr) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ns with
    | [] => elabExpr fuel' st us loc cx none body
    | n :: rest => do
      let kty ← elabExpr fuel' st us loc cx none ty
      let kbody ← elabPiList fuel' st us rest ty body (n :: loc) (kty :: cx)
      pure (.forallE kty kbody)

def elabLamList (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (bs : List (List Nat × Option SExpr)) (body : SExpr)
    (loc : List (List Nat)) (cx : List Expr) (curExp : Option Expr) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match bs with
    | [] => elabExpr fuel' st us loc cx curExp body
    | p :: rest =>
      let nm := p.1
      let tyOpt := p.2
      let (domTyOpt, nextExp) :=
        match tyOpt with
        | some sty =>
          match elabExpr fuel' st us loc cx none sty with
          | some t =>
            let nexp := match curExp with
              | some ce => (asForall? (whnf 128 st.env ce)).map Prod.snd
              | none => none
            (some t, nexp)
          | none => (none, none)
        | none =>
          match curExp with
          | some ce =>
            match asForall? (whnf 128 st.env ce) with
            | some (dom, cod) => (some dom, some cod)
            | none => (none, none)
          | none => (none, none)
      match domTyOpt with
      | none => none
      | some domTy => do
        let kb ← elabLamList fuel' st us rest body (nm :: loc) (domTy :: cx) nextExp
        pure (.lam domTy kb)

def findAssumption (env : Env) (ctx : List Expr) (exp : Expr) (idx : Nat) : List Expr → Option Expr
  | [] => none
  | ty :: rest =>
    if isDefEq 128 env (Expr.lift (idx + 1) 0 ty) exp then some (.bvar idx)
    else findAssumption env ctx exp (idx + 1) rest

def elabExpr (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (expOpt : Option Expr) (se : SExpr) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match se with
    | .prop => some kProp
    | .sort sl => (elabLevel us sl).map .sort
    | .type none => some kType0
    | .type (some sl) => (elabLevel us sl).map (fun l => .sort (.succ l))
    | .natLit n => some (.lit (.natVal n))
    | .strLit s => some (.lit (.strVal s))
    | .secAdd n =>
      some (.lam kNat (addNCons n (.bvar 0)))
    | .ifE c t e => do
      let kc ← elabExpr fuel' st us locals ctx (some (.const cidBool [])) c
      let kt ← elabExpr fuel' st us locals ctx expOpt t
      let ke ← elabExpr fuel' st us locals ctx expOpt e
      let ty ← match expOpt with
        | some ex => some ex
        | none => match inferType 128 st.env ctx kt with | .ok tty => some tty | .error _ => none
      let u ← sortLevelOfType st.env ctx ty
      let mot := Expr.lam (.const cidBool []) (Expr.lift 1 0 ty)
      pure (.app (.app (.app (.app (.const cidBoolRec [u]) mot) ke) kt) kc)
    | .tacRfl =>
      match expOpt with
      | some exp => do
        let (u, α, a, _) ← unwrapEq st.env ctx exp
        pure (.app (.app (.const cidRfl [u]) α) a)
      | none => none
    | .tacExact e =>
      elabExpr fuel' st us locals ctx expOpt e
    | .tacAssumption =>
      match expOpt with
      | some exp => findAssumption st.env ctx exp 0 ctx
      | none => none
    | .tacIntro nm body =>
      match expOpt with
      | some exp => do
        let (dom, cod) ← asForall? (whnf 128 st.env exp)
        let kb ← elabExpr fuel' st us (nm :: locals) (dom :: ctx) (some cod) body
        pure (.lam dom kb)
      | none => none
    | .tacApply f subOpt =>
      match expOpt with
      | some exp => do
        let kf ← elabExpr fuel' st us locals ctx none f
        let fty ← match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
        if isDefEq 128 st.env fty exp then pure kf
        else
          let (dom, _) ← asForall? (whnf 128 st.env fty)
          let sub ← subOpt
          let ksub ← elabExpr fuel' st us locals ctx (some dom) sub
          pure (.app kf ksub)
      | none => none
    | .addE a b =>
      match sNatLit? b with
      | some k => do
        let ka ← elabExpr fuel' st us locals ctx (some kNat) a
        pure (addNCons k ka)
      | none => do
        let ka ← elabExpr fuel' st us locals ctx (some kNat) a
        let kb ← elabExpr fuel' st us locals ctx (some kNat) b
        pure (.app (.app (.const cidNatAdd []) ka) kb)
    | .subE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kNat) a
      let kb ← elabExpr fuel' st us locals ctx (some kNat) b
      pure (.app (.app (.const cidNatSub []) ka) kb)
    | .mulE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kNat) a
      let kb ← elabExpr fuel' st us locals ctx (some kNat) b
      pure (.app (.app (.const cidNatMul []) ka) kb)
    | .divE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kNat) a
      let kb ← elabExpr fuel' st us locals ctx (some kNat) b
      pure (.app (.app (.const cidNatDiv []) ka) kb)
    | .ltE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kNat) a
      let kb ← elabExpr fuel' st us locals ctx (some kNat) b
      pure (.app (.app (.const cidNatLt []) ka) kb)
    | .leE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kNat) a
      let kb ← elabExpr fuel' st us locals ctx (some kNat) b
      pure (.app (.app (.const cidNatLe []) ka) kb)
    | .notE e => do
      let ke ← elabExpr fuel' st us locals ctx (some kProp) e
      pure (.app (.const cidNot []) ke)
    | .neE a b => do
      let ka ← elabExpr fuel' st us locals ctx none a
      let ty ← match inferType 128 st.env ctx ka with | .ok t => some t | .error _ => none
      let kb ← elabExpr fuel' st us locals ctx (some ty) b
      let sl ← sortLevelOfType st.env ctx ty
      pure (.app (.const cidNot []) (kEq sl ty ka kb))
    | .iffE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kProp) a
      let kb ← elabExpr fuel' st us locals ctx (some kProp) b
      pure (.app (.app (.const cidIff []) ka) kb)
    | .existsE nm sty body => do
      let kty ← elabExpr fuel' st us locals ctx none sty
      let u ← sortLevelOfType st.env ctx kty
      let kb ← elabExpr fuel' st us (nm :: locals) (kty :: ctx) (some kProp) body
      pure (.app (.app (.const cidExists [u]) kty) (.lam kty kb))
    | .prodE a b => do
      let ka ← elabExpr fuel' st us locals ctx none a
      let kb ← elabExpr fuel' st us locals ctx none b
      let su ← sortLevelOfType st.env ctx ka
      let sv ← sortLevelOfType st.env ctx kb
      let u ← peelSucc? su
      let v ← peelSucc? sv
      pure (.app (.app (.const cidProd [u, v]) ka) kb)
    | .anonCtor a b =>
      match expOpt with
      | some exp =>
        match unwrapAnd st.env ctx exp with
        | some (A, B) => do
          let ka ← elabExpr fuel' st us locals ctx (some A) a
          let kb ← elabExpr fuel' st us locals ctx (some B) b
          pure (.app (.app (.app (.app (.const cidAndIntro []) A) B) ka) kb)
        | none =>
          match unwrapProd st.env ctx exp with
          | some (u, v, A, B) => do
            let ka ← elabExpr fuel' st us locals ctx (some A) a
            let kb ← elabExpr fuel' st us locals ctx (some B) b
            pure (.app (.app (.app (.app (.const cidProdMk [u, v]) A) B) ka) kb)
          | none =>
            match unwrapExists st.env ctx exp with
            | some (u, α, p) => do
              let ka ← elabExpr fuel' st us locals ctx (some α) a
              let kb ← elabExpr fuel' st us locals ctx (some (.app p ka)) b
              pure (.app (.app (.app (.app (.const cidExistsIntro [u]) α) p) ka) kb)
            | none => none
      | none => do
        let ka ← elabExpr fuel' st us locals ctx none a
        let kb ← elabExpr fuel' st us locals ctx none b
        let A ← match inferType 128 st.env ctx ka with | .ok t => some t | .error _ => none
        let B ← match inferType 128 st.env ctx kb with | .ok t => some t | .error _ => none
        let su ← sortLevelOfType st.env ctx A
        let sv ← sortLevelOfType st.env ctx B
        let u ← peelSucc? su
        let v ← peelSucc? sv
        pure (.app (.app (.app (.app (.const cidProdMk [u, v]) A) B) ka) kb)
    | .projE e idx => do
      let ke ← elabExpr fuel' st us locals ctx none e
      let ty ← match inferType 128 st.env ctx ke with | .ok t => some t | .error _ => none
      let (head, _) := getAppFnArgs (whnf 128 st.env ty)
      match head with
      | .const sName _ =>
        if idx >= 1 && (st.env.findStruct sName).isSome then
          pure (.proj sName (idx - 1) ke)
        else none
      | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none
    | .eq a b => do
      let ka ← elabExpr fuel' st us locals ctx none a
      let ty ← match inferType 128 st.env ctx ka with | .ok t => some t | .error _ => none
      let kb ← elabExpr fuel' st us locals ctx (some ty) b
      let sl ← sortLevelOfType st.env ctx ty
      pure (kEq sl ty ka kb)
    | .orE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kProp) a
      let kb ← elabExpr fuel' st us locals ctx (some kProp) b
      pure (kOr ka kb)
    | .andE a b => do
      let ka ← elabExpr fuel' st us locals ctx (some kProp) a
      let kb ← elabExpr fuel' st us locals ctx (some kProp) b
      pure (kAnd ka kb)
    | .arrow a b => do
      let ka ← elabExpr fuel' st us locals ctx none a
      let kb ← elabExpr fuel' st us ([] :: locals) (ka :: ctx) none b
      pure (.forallE ka kb)
    | .pi nms ty body =>
      elabPiList fuel' st us nms ty body locals ctx
    | .letE nm tyOpt val body => do
      let kty ← match tyOpt with
        | some t => elabExpr fuel' st us locals ctx none t
        | none =>
          let kv ← elabExpr fuel' st us locals ctx none val
          match inferType 128 st.env ctx kv with | .ok t => some t | .error _ => none
      let kv ← elabExpr fuel' st us locals ctx (some kty) val
      let kb ← elabExpr fuel' st us (nm :: locals) (kty :: ctx) expOpt body
      pure (.letE kty kv kb)
    | .lam binders body =>
      elabLamList fuel' st us binders body locals ctx expOpt
    | .ident nm lvs =>
      match lookupLocal nm 0 locals with
      | some idx => some (.bvar idx)
      | none =>
        match lookupSym nm st.syms with
        | none => none
        | some sym =>
          if sym.cid == cidRfl then
            match expOpt with
            | some exp => do
              let (u, α, a, _) ← unwrapEq st.env ctx exp
              pure (.app (.app (.const cidRfl [u]) α) a)
            | none => none
          else if lvs.isEmpty && sym.numUnivs > 0 then
            some (.const sym.cid (List.replicate sym.numUnivs .zero))
          else do
            let klvs ← lvs.mapM (elabLevel us)
            if klvs.length != sym.numUnivs then none else some (.const sym.cid klvs)
    | .app f arg =>
      match sIdent? f with
      | some (nm, _) =>
        if bytesEq nm bFalseElim then
          match expOpt with
          | some target => do
            let u ← sortLevelOfType st.env ctx target
            let kh ← elabExpr fuel' st us locals ctx (some kFalse) arg
            pure (.app (.app (.const cidFalseElim [u]) target) kh)
          | none => none
        else if bytesEq nm bOrInl then
          match expOpt with
          | some target => do
            let (a, b) ← unwrapOr st.env ctx target
            let kh ← elabExpr fuel' st us locals ctx (some a) arg
            pure (.app (.app (.app (.const cidOrInl []) a) b) kh)
          | none => none
        else if bytesEq nm bOrInr then
          match expOpt with
          | some target => do
            let (a, b) ← unwrapOr st.env ctx target
            let kh ← elabExpr fuel' st us locals ctx (some b) arg
            pure (.app (.app (.app (.const cidOrInr []) a) b) kh)
          | none => none
        else (elabExpr fuel' st us locals ctx none f >>= fun kf =>
          let fty? := match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
          match fty? with
          | none => none
          | some fty =>
            let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
            (elabExpr fuel' st us locals ctx domOpt arg).map (.app kf))
      | none =>
        match sApp? f with
        | none => (elabExpr fuel' st us locals ctx none f >>= fun kf =>
          let fty? := match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
          match fty? with
          | none => none
          | some fty =>
            let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
            (elabExpr fuel' st us locals ctx domOpt arg).map (.app kf))
        | some (f1, arg1) =>
          match sIdent? f1 with
          | some (nm, _) =>
            if bytesEq nm bCongrArg then do
              let kf ← elabExpr fuel' st us locals ctx none arg1
              let fty ← match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
              match asForall? (whnf 128 st.env fty) with
              | some (α, β) => do
                let β' := Expr.instantiate (.bvar 0) 0 β
                let u ← sortLevelOfType st.env ctx α
                let v ← sortLevelOfType st.env ctx β'
                let kh ← elabExpr fuel' st us locals ctx none arg
                let hty ← match inferType 128 st.env ctx kh with | .ok t => some t | .error _ => none
                let (_, _, a1, a2) ← unwrapEq st.env ctx hty
                pure (.app (.app (.app (.app (.app (.app (.const cidCongrArg [u, v]) α) β') a1) a2) kf) kh)
              | none => none
            else if bytesEq nm bQuotMk then
              match sIdent? arg1 with
              | some (rnm, _) =>
                if bytesEq rnm bEq then do
                  let ka ← elabExpr fuel' st us locals ctx none arg
                  let α ← match inferType 128 st.env ctx ka with | .ok t => some t | .error _ => none
                  let u ← sortLevelOfType st.env ctx α
                  let kr := .app (.const cidEq [u]) α
                  pure (.app (.app (.app (.const cidQuotMk [u]) α) kr) ka)
                else do
                  let kr ← elabExpr fuel' st us locals ctx none arg1
                  let rty ← match inferType 128 st.env ctx kr with | .ok t => some t | .error _ => none
                  match asForall? (whnf 128 st.env rty) with
                  | some (α, _) => do
                    let u ← sortLevelOfType st.env ctx α
                    let ka ← elabExpr fuel' st us locals ctx (some α) arg
                    pure (.app (.app (.app (.const cidQuotMk [u]) α) kr) ka)
                  | none => none
              | none => do
                let kr ← elabExpr fuel' st us locals ctx none arg1
                let rty ← match inferType 128 st.env ctx kr with | .ok t => some t | .error _ => none
                match asForall? (whnf 128 st.env rty) with
                | some (α, _) => do
                  let u ← sortLevelOfType st.env ctx α
                  let ka ← elabExpr fuel' st us locals ctx (some α) arg
                  pure (.app (.app (.app (.const cidQuotMk [u]) α) kr) ka)
                | none => none
            else if bytesEq nm bProd then do
              let ka1 ← elabExpr fuel' st us locals ctx none arg1
              let ka2 ← elabExpr fuel' st us locals ctx none arg
              let su ← sortLevelOfType st.env ctx ka1
              let sv ← sortLevelOfType st.env ctx ka2
              let u ← peelSucc? su
              let v ← peelSucc? sv
              pure (.app (.app (.const cidProd [u, v]) ka1) ka2)
            else (elabExpr fuel' st us locals ctx none f >>= fun kf =>
          let fty? := match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
          match fty? with
          | none => none
          | some fty =>
            let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
            (elabExpr fuel' st us locals ctx domOpt arg).map (.app kf))
          | none =>
            match sApp? f1 with
            | none => (elabExpr fuel' st us locals ctx none f >>= fun kf =>
          let fty? := match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
          match fty? with
          | none => none
          | some fty =>
            let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
            (elabExpr fuel' st us locals ctx domOpt arg).map (.app kf))
            | some (f2, a1) =>
              match sIdent? f2 with
              | some (nm, _) =>
                if bytesEq nm bOrElim then do
                  let kh ← elabExpr fuel' st us locals ctx none a1
                  let hty ← match inferType 128 st.env ctx kh with | .ok t => some t | .error _ => none
                  let (a, b) ← unwrapOr st.env ctx hty
                  let c ← expOpt
                  let kf ← elabExpr fuel' st us locals ctx (some (.forallE a (Expr.lift 1 0 c))) arg1
                  let kg ← elabExpr fuel' st us locals ctx (some (.forallE b (Expr.lift 1 0 c))) arg
                  pure (.app (.app (.app (.app (.app (.app (.const cidOrElim []) a) b) c) kh) kf) kg)
                else if bytesEq nm bQuotLift then do
                  let kq ← elabExpr fuel' st us locals ctx none arg
                  let qty ← match inferType 128 st.env ctx kq with | .ok t => some t | .error _ => none
                  let (u, α, r) ← unwrapQuot st.env ctx qty
                  let kf ← elabExpr fuel' st us locals ctx none a1
                  let fty ← match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
                  let β ← match asForall? (whnf 128 st.env fty) with
                    | some (_, cod) => some (Expr.instantiate (.bvar 0) 0 cod)
                    | none => none
                  let v ← sortLevelOfType st.env ctx β
                  let hExp := .forallE α (.forallE (Expr.lift 1 0 α)
                    (.forallE (.app (.app (Expr.lift 2 0 r) (.bvar 1)) (.bvar 0))
                      (kEq v (Expr.lift 3 0 β) (.app (Expr.lift 3 0 kf) (.bvar 2)) (.app (Expr.lift 3 0 kf) (.bvar 1)))))
                  let kh ← elabExpr fuel' st us locals ctx (some hExp) arg1
                  pure (.app (.app (.app (.app (.app (.app (.const cidQuotLift [u, v]) α) r) β) kf) kh) kq)
                else (elabExpr fuel' st us locals ctx none f >>= fun kf =>
          let fty? := match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
          match fty? with
          | none => none
          | some fty =>
            let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
            (elabExpr fuel' st us locals ctx domOpt arg).map (.app kf))
              | none => (elabExpr fuel' st us locals ctx none f >>= fun kf =>
          let fty? := match inferType 128 st.env ctx kf with | .ok t => some t | .error _ => none
          match fty? with
          | none => none
          | some fty =>
            let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
            (elabExpr fuel' st us locals ctx domOpt arg).map (.app kf))
end

def allocUnivsLoop (uid : Nat) (acc : List (List Nat × Nat)) : List (List Nat) → List (List Nat × Nat) × Nat
  | [] => (acc.reverse, uid)
  | n :: rest => allocUnivsLoop (uid + 1) ((n, uid) :: acc) rest

def allocUnivs (st : ElabSt) (names : List (List Nat)) : List (List Nat × Nat) × Nat :=
  allocUnivsLoop st.nextUid [] names

def elabBinderNames (st : ElabSt) (us : List (List Nat × Nat)) (sty : SExpr)
    (ns : List (List Nat)) (acc : List (List Nat × Expr)) (loc : List (List Nat)) (cx : List Expr) :
    Option (List (List Nat × Expr) × List (List Nat) × List Expr) :=
  match ns with
  | [] => some (acc, loc, cx)
  | n :: nrest => do
    let ty ← elabExpr 256 st us loc cx none sty
    elabBinderNames st us sty nrest ((n, ty) :: acc) (n :: loc) (ty :: cx)

def elabBindersPrefixAux (st : ElabSt) (us : List (List Nat × Nat))
    (rem : List (List (List Nat) × SExpr))
    (acc : List (List Nat × Expr)) (loc : List (List Nat)) (cx : List Expr) :
    Option (List (List Nat × Expr) × List (List Nat) × List Expr) :=
  match rem with
  | [] => some (acc.reverse, loc, cx)
  | p :: rest => do
    let (acc', loc', cx') ← elabBinderNames st us p.2 p.1 acc loc cx
    elabBindersPrefixAux st us rest acc' loc' cx'

def elabBindersPrefix (st : ElabSt) (us : List (List Nat × Nat))
    (bs : List (List (List Nat) × SExpr)) : Option (List (List Nat × Expr) × List (List Nat) × List Expr) :=
  elabBindersPrefixAux st us bs [] [] []

def wrapPis (bs : List (List Nat × Expr)) (body : Expr) : Expr :=
  bs.foldr (fun p acc => .forallE p.2 acc) body

def wrapLams (bs : List (List Nat × Expr)) (body : Expr) : Expr :=
  bs.foldr (fun p acc => .lam p.2 acc) body

def collectDeps : Expr → List Nat
  | .const c _ => [c]
  | .app f a => collectDeps f ++ collectDeps a
  | .lam t b => collectDeps t ++ collectDeps b
  | .forallE t b => collectDeps t ++ collectDeps b
  | .letE t v b => collectDeps t ++ collectDeps v ++ collectDeps b
  | .proj s _ e => s :: collectDeps e
  | .bvar _ | .sort _ | .lit _ => []

def dedupNats (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.any (· == x) then acc else x :: acc) []

def elabCtorsList (stWithSelf : ElabSt) (us : List (List Nat × Nat))
    (nm : List Nat) (indCid : Nat) (uparams : List Nat) (kbs : List (List Nat × Expr))
    (loc : List (List Nat)) (cx : List Expr) (isProp : Bool)
    (cidAcc : Nat) (cAcc : List CtorInfo) (sAcc : List SymEntry) :
    List SCtor → Except String (List CtorInfo × List SymEntry × Nat)
  | [] => .ok (cAcc.reverse, sAcc, cidAcc)
  | c :: rest =>
    match elabBindersPrefix stWithSelf us c.binders with
    | none => .error "surface: invalid ctor binders"
    | some (cbs, cloc, ccx) =>
      let cBody := match c.retTy with
        | some rty => elabExpr 256 stWithSelf us (cloc ++ loc) (ccx ++ cx) none rty
        | none => some (.const indCid (uparams.map .param))
      match cBody with
      | none => .error "surface: invalid ctor return type"
      | some kb =>
        let cFull := wrapPis kbs (wrapPis cbs kb)
        let ci : CtorInfo :=
          { name := cidAcc, indName := indCid, numParams := kbs.length
          , numFields := cbs.length, cidx := cidAcc - indCid - 1
          , allFieldsProp := isProp, type := cFull }
        elabCtorsList stWithSelf us nm indCid uparams kbs loc cx isProp
          (cidAcc + 1) (ci :: cAcc) (⟨joinIdent nm c.name, cidAcc, uparams.length⟩ :: sAcc) rest

def elabOneDeclAux (st : ElabSt) (sd : SDecl) : Except String ElabSt :=
  match sd with
  | .noopDecl => .ok st
  | .universe unms =>
    let (newUs, nextU) := allocUnivs st unms
    .ok { st with univs := st.univs ++ newUs, nextUid := nextU }
  | .checkDecl se =>
    match elabExpr 256 st st.univs [] [] none se with
    | none => .error "surface: failed to elaborate #check"
    | some e =>
      match inferType 128 st.env [] e with
      | .error msg => .error msg
      | .ok _ => .ok st
  | .axiomDecl nm explicitUs bs tyS =>
    match lookupSym nm st.syms with
    | some _ => .error "surface: duplicate declaration"
    | none =>
    let (exUs, nextU) := allocUnivs st explicitUs
    let us := st.univs ++ exUs
    match elabBindersPrefix st us bs with
    | none => .error "surface: invalid axiom binders"
    | some (kbs, loc, cx) =>
      match elabExpr 256 st us loc cx none tyS with
      | none => .error "surface: invalid axiom type"
      | some kty =>
        let fullTy := wrapPis kbs kty
        let cid := st.nextCid
        let uparams := if explicitUs.isEmpty then us.map Prod.snd else exUs.map Prod.snd
        let decl : Decl :=
          { name := cid, levelParams := uparams, type := fullTy
          , deps := dedupNats (collectDeps fullTy), value := none }
        match checkDecl 128 st.env decl with
        | .error msg => .error msg
        | .ok env' =>
          .ok { st with
            env := env', syms := ⟨nm, cid, uparams.length⟩ :: st.syms
            nextCid := cid + 1, nextUid := nextU }
  | .defDecl _ nm explicitUs bs tyOpt valS =>
    match lookupSym nm st.syms with
    | some _ => .error "surface: duplicate declaration"
    | none =>
    let (exUs, nextU) := allocUnivs st explicitUs
    let us := st.univs ++ exUs
    match elabBindersPrefix st us bs with
    | none => .error "surface: invalid def binders"
    | some (kbs, loc, cx) =>
      match tyOpt with
      | some sty =>
        match elabExpr 256 st us loc cx none sty with
        | none => .error "surface: invalid def type"
        | some kty =>
          match elabExpr 256 st us loc cx (some kty) valS with
          | none => .error "surface: invalid def value"
          | some kval =>
            let fullTy := wrapPis kbs kty
            let fullVal := wrapLams kbs kval
            let cid := st.nextCid
            let uparams := if explicitUs.isEmpty then us.map Prod.snd else exUs.map Prod.snd
            let decl : Decl :=
              { name := cid, levelParams := uparams, type := fullTy
              , deps := dedupNats (collectDeps fullTy ++ collectDeps fullVal)
              , value := some fullVal }
            match checkDecl 128 st.env decl with
            | .error msg => .error msg
            | .ok env' =>
              .ok { st with
                env := env', syms := ⟨nm, cid, uparams.length⟩ :: st.syms
                nextCid := cid + 1, nextUid := nextU }
      | none =>
        match elabExpr 256 st us loc cx none valS with
        | none => .error "surface: invalid def value"
        | some kval =>
          match inferType 128 st.env cx kval with
          | .error msg => .error msg
          | .ok kty =>
            let fullTy := wrapPis kbs kty
            let fullVal := wrapLams kbs kval
            let cid := st.nextCid
            let uparams := if explicitUs.isEmpty then us.map Prod.snd else exUs.map Prod.snd
            let decl : Decl :=
              { name := cid, levelParams := uparams, type := fullTy
              , deps := dedupNats (collectDeps fullTy ++ collectDeps fullVal)
              , value := some fullVal }
            match checkDecl 128 st.env decl with
            | .error msg => .error msg
            | .ok env' =>
              .ok { st with
                env := env', syms := ⟨nm, cid, uparams.length⟩ :: st.syms
                nextCid := cid + 1, nextUid := nextU }
  | .indDecl nm explicitUs bs tyOpt ctors =>
    match lookupSym nm st.syms with
    | some _ => .error "surface: duplicate declaration"
    | none =>
    let (exUs, nextU) := allocUnivs st explicitUs
    let us := st.univs ++ exUs
    let indCid := st.nextCid
    let uparams := if explicitUs.isEmpty then us.map Prod.snd else exUs.map Prod.snd
    let stWithSelf : ElabSt :=
      { st with syms := ⟨nm, indCid, uparams.length⟩ :: st.syms, nextCid := indCid + 1, nextUid := nextU }
    match elabBindersPrefix stWithSelf us bs with
    | none => .error "surface: invalid inductive params"
    | some (kbs, loc, cx) =>
      let indBodyTy := match tyOpt with
        | some sty => elabExpr 256 stWithSelf us loc cx none sty
        | none => some kType0
      match indBodyTy with
      | none => .error "surface: invalid inductive type"
      | some kty =>
        let fullIndTy := wrapPis kbs kty
        let indDecl : Decl :=
          { name := indCid, levelParams := uparams, type := fullIndTy
          , deps := dedupNats (collectDeps fullIndTy), value := none }
        let isProp := match asSort? (whnf 128 st.env kty) with
          | some .zero => true
          | some (.succ _) | some (.max _ _) | some (.imax _ _) | some (.param _) | none => false
        match elabCtorsList stWithSelf us nm indCid uparams kbs loc cx isProp (indCid + 1) [] [] ctors with
        | .error msg => .error msg
        | .ok (cinfos, csyms, finalCid) =>
          let recInfo : RecInfo :=
            { name := finalCid, indName := indCid, levelParams := uparams
            , numParams := kbs.length, numMotives := 1, numMinors := cinfos.length
            , numIndices := 0, rules := [], isPropInd := isProp, canLargeElim := !isProp }
          match addInductive st.env indDecl cinfos recInfo (if isProp then .zero else .succ .zero) with
          | .error msg => .error msg
          | .ok env' =>
            .ok { stWithSelf with env := env', syms := csyms ++ stWithSelf.syms, nextCid := finalCid + 1 }
  | .structDecl _ _ _ _ _ =>
    .error "surface: structDecl handled in elabOneDecl"
  | .importDecl _ =>
    .error "surface: importDecl handled in elabOneDecl"

def elabOneDecl (st : ElabSt) (sd : SDecl) : Except String ElabSt :=
  match sd with
  | .structDecl nm explicitUs bs tyOpt fields =>
    let mkCtor : SCtor :=
      { name := [109, 107]
      , binders := fields.map (fun p => ([p.1], p.2))
      , retTy := none }
    elabOneDeclAux st (.indDecl nm explicitUs bs tyOpt [mkCtor])
  | .universe _ => elabOneDeclAux st sd
  | .axiomDecl _ _ _ _ => elabOneDeclAux st sd
  | .defDecl _ _ _ _ _ _ => elabOneDeclAux st sd
  | .indDecl _ _ _ _ _ => elabOneDeclAux st sd
  | .checkDecl _ => elabOneDeclAux st sd
  | .importDecl _ => .ok st
  | .noopDecl => .ok st

/-- Elaborate and kernel-check a list of surface declarations (0 axioms). -/
def checkSDecls (st : ElabSt) : List SDecl → Except String Env
  | [] => .ok st.env
  | d :: rest =>
    match elabOneDecl st d with
    | .error msg => .error msg
    | .ok st' => checkSDecls st' rest

/-- Detailed `.lean` source checker returning either the validated `Kernel.Env` or an error (0 axioms). -/
def checkLeanSourceDetailed (bs : List Nat) : Except String Env :=
  match tokenizeBytes bs with
  | none => .error "surface: lexer error"
  | some ts =>
    match parseTokens ts with
    | none => .error "surface: parse error"
    | some ds => checkSDecls initElabSt ds

/-- Boolean `.lean` source checker gated exclusively by `Titanium.Kernel` (0 axioms). -/
def checkLeanSource (bs : List Nat) : Bool :=
  match checkLeanSourceDetailed bs with
  | .ok _ => true
  | .error _ => false

def memBytesList (x : List Nat) : List (List Nat) → Bool
  | [] => false
  | y :: rest => bytesEq x y || memBytesList x rest

def lookupFile (files : List (List Nat × List Nat)) (nm : List Nat) : Option (List Nat) :=
  match files with
  | [] => none
  | (k, v) :: rest => if bytesEq nm k then some v else lookupFile rest nm

def checkLeanDeclsWithImports (fuel : Nat) (files : List (List Nat × List Nat))
    (visiting visited : List (List Nat)) (st : ElabSt)
    (ds : List SDecl) : Option (ElabSt × List (List Nat)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ds with
    | [] => some (st, visited)
    | d :: rest =>
      match d with
      | .importDecl modName =>
        if memBytesList modName visiting then none
        else if memBytesList modName visited then
          checkLeanDeclsWithImports fuel' files visiting visited st rest
        else
          match lookupFile files modName with
          | none => none
          | some src =>
            match tokenizeBytes src with
            | none => none
            | some ts =>
              match parseTokens ts with
              | none => none
              | some subDs =>
                match checkLeanDeclsWithImports fuel' files (modName :: visiting) visited st subDs with
                | none => none
                | some (st', visited') =>
                  checkLeanDeclsWithImports fuel' files visiting (modName :: visited') st' rest
      | .universe _ | .axiomDecl _ _ _ _ | .defDecl _ _ _ _ _ _ | .indDecl _ _ _ _ _
      | .structDecl _ _ _ _ _ | .checkDecl _ | .noopDecl =>
        match elabOneDecl st d with
        | .error _ => none
        | .ok st' => checkLeanDeclsWithImports fuel' files visiting visited st' rest

/-- Multi-module `.lean` project checker with cycle & missing-import rejection (0 axioms). -/
def checkLeanProject (files : List (List Nat × List Nat)) (entry : List Nat) : Bool :=
  match lookupFile files entry with
  | none => false
  | some src =>
    match tokenizeBytes src with
    | none => false
    | some ts =>
      match parseTokens ts with
      | none => false
      | some ds =>
        match checkLeanDeclsWithImports 32 files [entry] [] initElabSt ds with
        | some _ => true
        | none => false

end Titanium.Frontend
