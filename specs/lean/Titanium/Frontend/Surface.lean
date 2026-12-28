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
  | kwClass | kwInstance | kwFrom
  | lparen | rparen | lbrace | rbrace | lbrack | rbrack | dotBrace
  | colon | colonEq | arrow | fatArrow | eq | plus | orOp | andOp | semi | comma | pipe | dot | cdot
  | larrow | caretOp | sumOp | memOp | lfloorOp | rfloorOp | subPlus | modEqOp | transportOp | vectorOpen | upArrow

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
  | .kwClass => 78 | .kwInstance => 79 | .kwFrom => 81
  | .lparen => 30 | .rparen => 31 | .lbrace => 32 | .rbrace => 33
  | .lbrack => 34 | .rbrack => 35 | .dotBrace => 36
  | .colon => 37 | .colonEq => 38 | .arrow => 39 | .fatArrow => 40
  | .eq => 41 | .plus => 42 | .orOp => 43 | .andOp => 44
  | .semi => 45 | .comma => 46 | .pipe => 47 | .dot => 48 | .cdot => 49
  | .larrow => 80 | .caretOp => 82 | .sumOp => 83 | .memOp => 84
  | .lfloorOp => 85 | .rfloorOp => 86 | .subPlus => 87 | .modEqOp => 111 | .transportOp => 112 | .vectorOpen => 113 | .upArrow => 114

def tokIdent? : Tok → Option (List Nat)
  | .ident nm => some nm
  | .natLit _ | .strLit _
  | .kwUniverse | .kwAxiom | .kwDef | .kwTheorem | .kwInductive | .kwStructure | .kwWhere
  | .kwFun | .kwLet | .kwForall | .kwProp | .kwType | .kwSort | .kwMax | .kwImax | .kwCheck
  | .kwNamespace | .kwEnd | .kwSection | .kwOpen | .kwPrivate | .kwProtected | .kwBy
  | .kwIf | .kwThen | .kwElse | .kwImport
  | .kwExists | .notOp | .neOp | .iffOp | .langle | .rangle | .minus | .star | .slash
  | .ltOp | .gtOp | .leOp | .geOp | .timesOp | .atOp | .kwIn | .kwSetOption
  | .kwClass | .kwInstance | .kwFrom
  | .lparen | .rparen | .lbrace | .rbrace | .lbrack | .rbrack | .dotBrace
  | .colon | .colonEq | .arrow | .fatArrow | .eq | .plus | .orOp | .andOp | .semi | .comma | .pipe | .dot | .cdot | .larrow | .caretOp | .sumOp | .memOp | .lfloorOp | .rfloorOp | .subPlus | .modEqOp | .transportOp | .vectorOpen | .upArrow => none

def tokNat? : Tok → Option Nat
  | .natLit n => some n
  | .ident _ | .strLit _
  | .kwUniverse | .kwAxiom | .kwDef | .kwTheorem | .kwInductive | .kwStructure | .kwWhere
  | .kwFun | .kwLet | .kwForall | .kwProp | .kwType | .kwSort | .kwMax | .kwImax | .kwCheck
  | .kwNamespace | .kwEnd | .kwSection | .kwOpen | .kwPrivate | .kwProtected | .kwBy
  | .kwIf | .kwThen | .kwElse | .kwImport
  | .kwExists | .notOp | .neOp | .iffOp | .langle | .rangle | .minus | .star | .slash
  | .ltOp | .gtOp | .leOp | .geOp | .timesOp | .atOp | .kwIn | .kwSetOption
  | .kwClass | .kwInstance | .kwFrom
  | .lparen | .rparen | .lbrace | .rbrace | .lbrack | .rbrack | .dotBrace
  | .colon | .colonEq | .arrow | .fatArrow | .eq | .plus | .orOp | .andOp | .semi | .comma | .pipe | .dot | .cdot | .larrow | .caretOp | .sumOp | .memOp | .lfloorOp | .rfloorOp | .subPlus | .modEqOp | .transportOp | .vectorOpen | .upArrow => none

def tokStr? : Tok → Option (List Nat)
  | .strLit s => some s
  | .ident _ | .natLit _
  | .kwUniverse | .kwAxiom | .kwDef | .kwTheorem | .kwInductive | .kwStructure | .kwWhere
  | .kwFun | .kwLet | .kwForall | .kwProp | .kwType | .kwSort | .kwMax | .kwImax | .kwCheck
  | .kwNamespace | .kwEnd | .kwSection | .kwOpen | .kwPrivate | .kwProtected | .kwBy
  | .kwIf | .kwThen | .kwElse | .kwImport
  | .kwExists | .notOp | .neOp | .iffOp | .langle | .rangle | .minus | .star | .slash
  | .ltOp | .gtOp | .leOp | .geOp | .timesOp | .atOp | .kwIn | .kwSetOption
  | .kwClass | .kwInstance | .kwFrom
  | .lparen | .rparen | .lbrace | .rbrace | .lbrack | .rbrack | .dotBrace
  | .colon | .colonEq | .arrow | .fatArrow | .eq | .plus | .orOp | .andOp | .semi | .comma | .pipe | .dot | .cdot | .larrow | .caretOp | .sumOp | .memOp | .lfloorOp | .rfloorOp | .subPlus | .modEqOp | .transportOp | .vectorOpen | .upArrow => none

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
  (bytesPrefix [226, 134, 145] bs).isSome || -- ↑
  (bytesPrefix [226, 134, 146] bs).isSome || -- →
  (bytesPrefix [226, 134, 144] bs).isSome || -- ←
  (bytesPrefix [226, 134, 166] bs).isSome || -- ↦
  (bytesPrefix [226, 134, 148] bs).isSome || -- ↔
  (bytesPrefix [226, 136, 168] bs).isSome || -- ∨
  (bytesPrefix [226, 136, 167] bs).isSome || -- ∧
  (bytesPrefix [226, 137, 160] bs).isSome || -- ≠
  (bytesPrefix [226, 137, 161] bs).isSome || -- ≡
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
  if bytesEq bs [226, 132, 130] then .ident [67, 111, 109, 112, 108, 101, 120] -- ℂ -> Complex
  else if bytesEq bs [226, 132, 157] then .ident [82, 101, 97, 108] -- ℝ -> Real
  else if bytesEq bs [226, 132, 164] then .ident [73, 110, 116] -- ℤ -> Int
  else if bytesEq bs [226, 132, 154] then .ident [82, 97, 116] -- ℚ -> Rat
  else if bytesEq bs [117, 110, 105, 118, 101, 114, 115, 101] then .kwUniverse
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
  else if bytesEq bs [99, 108, 97, 115, 115] then .kwClass
  else if bytesEq bs [105, 110, 115, 116, 97, 110, 99, 101] then .kwInstance
  else if bytesEq bs [102, 114, 111, 109] then .kwFrom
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
      else if b == 94 then tokLoop fuel' (.caretOp :: acc) rest
      else if b == 126 then tokLoop fuel' (.notOp :: acc) rest
      else if b == 64 then tokLoop fuel' (.atOp :: acc) rest
      else if b == 33 then
        match rest with
        | [] => none
        | b2 :: r2 => if b2 == 61 then tokLoop fuel' (.neOp :: acc) r2 else none
      else if b == 63 then
        match rest with
        | [] => none
        | b2 :: r2 => if b2 == 95 then tokLoop fuel' (.ident [95] :: acc) r2 else none
      else if b == 60 then
        match rest with
        | [] => tokLoop fuel' (.ltOp :: acc) []
        | b2 :: r2 =>
          if b2 == 61 then tokLoop fuel' (.leOp :: acc) r2
          else if b2 == 45 then
            match r2 with
            | [] => tokLoop fuel' (.larrow :: acc) []
            | b3 :: r3 =>
              if b3 == 62 then tokLoop fuel' (.iffOp :: acc) r3
              else tokLoop fuel' (.larrow :: acc) r2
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
        match bytesPrefix [226, 134, 145] bs with
        | some r2 => tokLoop fuel' (.upArrow :: acc) r2
        | none =>
        match bytesPrefix [226, 134, 146] bs with
        | some r2 => tokLoop fuel' (.arrow :: acc) r2
        | none =>
        match bytesPrefix [226, 134, 144] bs with
        | some r2 => tokLoop fuel' (.larrow :: acc) r2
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
        match bytesPrefix [226, 137, 161] bs with
        | some r2 => tokLoop fuel' (.modEqOp :: acc) r2
        | none =>
        match bytesPrefix [226, 150, 184] bs with
        | some r2 => tokLoop fuel' (.transportOp :: acc) r2
        | none =>
        match bytesPrefix [33, 91] bs with
        | some r2 => tokLoop fuel' (.vectorOpen :: acc) r2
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
        match bytesPrefix [226, 136, 145] bs with
        | some r2 => tokLoop fuel' (.sumOp :: acc) r2
        | none =>
        match bytesPrefix [226, 136, 136] bs with
        | some r2 => tokLoop fuel' (.memOp :: acc) r2
        | none =>
        match bytesPrefix [226, 140, 138] bs with
        | some r2 => tokLoop fuel' (.lfloorOp :: acc) r2
        | none =>
        match bytesPrefix [226, 140, 139] bs with
        | some r2 => tokLoop fuel' (.rfloorOp :: acc) r2
        | none =>
        match bytesPrefix [226, 130, 138] bs with
        | some r2 => tokLoop fuel' (.subPlus :: acc) r2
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

/-- The congruence notation puts the modulus after the two operands.
    Both imported relations take the modulus first. -/
def modEqApp (rel lhs rhs modulus : Expr) : Expr :=
  .app (.app (.app rel modulus) lhs) rhs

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
  | annE : SExpr → SExpr → SExpr
  | negE : SExpr → SExpr
  | hole : SExpr
  | explicit : SExpr → SExpr
  | tacRfl : SExpr
  | tacExact : SExpr → SExpr
  | tacAssumption : SExpr
  | tacIntro : List Nat → SExpr → SExpr
  | tacApply : SExpr → Option SExpr → SExpr
  | tacHave : List Nat → SExpr → SExpr → SExpr → SExpr
  | tacLet : List Nat → Option SExpr → SExpr → SExpr → SExpr
  | tacConstructor : List SExpr → SExpr
  | tacLeft : SExpr → SExpr
  | tacRight : SExpr → SExpr
  | tacUse : SExpr → Option SExpr → SExpr
  | tacRefine : SExpr → List SExpr → SExpr
  | tacTrivial : SExpr
  | tacContradiction : SExpr
  | tacCases : List Nat → List (List Nat × List (List Nat) × SExpr) → SExpr
  | tacRw : List (Bool × SExpr) → Option SExpr → SExpr
  | tacSimp : List (Bool × SExpr) → Option SExpr → SExpr
  | tacExt : List Nat → SExpr → SExpr
  | tacObtain : List Nat → List Nat → SExpr → SExpr → SExpr
  | tacRcasesPair : List Nat → List Nat → List Nat → SExpr → SExpr
  | tacRcasesOr : List Nat → List Nat → List Nat → SExpr → SExpr → SExpr
  | tacUnfold : List Nat → Option (List Nat) → SExpr → SExpr
  | tacShow : SExpr → SExpr → SExpr
  | tacRwAt : List (Bool × SExpr) → List Nat → Option SExpr → SExpr
  | tacByCases : List Nat → SExpr → SExpr → SExpr → SExpr
  | tacByContra : List Nat → SExpr → SExpr
  | tacPushNeg : Option (List Nat) → Option SExpr → SExpr
  | tacSubst : List Nat → Option SExpr → SExpr
  | tacCongr : List SExpr → SExpr
  | tacSpecialize : List Nat → List SExpr → SExpr → SExpr
  | tacClear : List Nat → SExpr → SExpr
  | tacExfalso : SExpr → SExpr
  | tacDecision : SExpr

/-- Surface constructor AST. -/
structure SCtor where
  name : List Nat
  binders : List (List (List Nat) × SExpr × Nat)
  retTy : Option SExpr

/-- Surface instance field assignment. -/
structure SInstField where
  name : List Nat
  val : SExpr

/-- Surface instance body (`:= val` or `where f := v ...`). -/
inductive SInstBody where
  | term : SExpr → SInstBody
  | whereFields : List SInstField → SInstBody

/-- Surface declaration AST. -/
inductive SDecl where
  | universe : List (List Nat) → SDecl
  | axiomDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr × Nat) → SExpr → SDecl
  | defDecl : Bool → List Nat → List (List Nat) → List (List (List Nat) × SExpr × Nat) → Option SExpr → SExpr → SDecl
  | indDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr × Nat) → Option SExpr → List SCtor → SDecl
  | structDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr × Nat) → Option SExpr → List (List Nat × SExpr) → SDecl
  | classDecl : List Nat → List (List Nat) → List (List (List Nat) × SExpr × Nat) → Option SExpr → List (List Nat × SExpr) → SDecl
  | instDecl : Option (List Nat) → List (List Nat) → List (List (List Nat) × SExpr × Nat) → SExpr → SInstBody → SDecl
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
    let k1 := tokTag t1
    if k1 == 30 || k1 == 32 then
      match r1 with
      | [] => false
      | t2 :: r2 =>
        match tokIdent? t2 with
        | none => false
        | some _ =>
          match r2 with
          | [] => false
          | t3 :: _ => tokTag t3 == 37 || (tokIdent? t3).isSome
    else if k1 == 34 then
      match r1 with
      | [] => false
      | t2 :: _ => (tokIdent? t2).isSome || tokTag t2 == 30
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
    k == 1 || k == 2 || k == 3 || k == 20 || k == 21 || k == 22 || k == 30 || k == 56 || k == 57 || k == 62 || k == 65 || k == 75 || k == 114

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

def listGetMVar : List MVarEntry → Nat → Option MVarEntry
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetMVar xs n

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
                  some (bs.foldr (fun (nms, ty, _) acc => .pi nms ty acc) body, rem2)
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

  def parseBareIdents (fuel : Nat) (acc : List (List Nat)) (ts : List Tok) : List (List Nat) × List Tok :=
    match fuel with
    | 0 => (acc.reverse, ts)
    | fuel' + 1 =>
      match ts with
      | [] => (acc.reverse, [])
      | t :: rest =>
        match tokIdent? t with
        | some nm => parseBareIdents fuel' (nm :: acc) rest
        | none => (acc.reverse, ts)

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
                some (bs.foldr (fun (nms, ty, _) acc => .pi nms ty acc) body, rem2)
              | none => none
            else
              match parseForallBody fuel' rem0 with
              | some (body, rem2) =>
                some (bs.foldr (fun (nms, ty, _) acc => .pi nms ty acc) body, rem2)
              | none => none
      else
        let (nms, rest) := parseBareIdents fuel' [] ts
        if nms.isEmpty then none
        else
          match rest with
          | [] => none
          | tc :: rem =>
            if tokTag tc == 37 then
              match parseExpr fuel' rem with
              | none => none
              | some (ty, rem2) =>
                match rem2 with
                | [] => none
                | tcm :: rem3 =>
                  if tokTag tcm == 46 then
                    match parseArrowOrPi fuel' rem3 with
                    | some (body, rem4) => some (.pi nms ty body, rem4)
                    | none => none
                  else
                    match parseForallBody fuel' rem2 with
                    | some (body, rem4) => some (.pi nms ty body, rem4)
                    | none => none
            else if tokTag tc == 46 then
              match parseArrowOrPi fuel' rem with
              | some (body, rem2) => some (.pi nms (.type none) body, rem2)
              | none => none
            else none

  def parsePiBinderGroup (fuel : Nat) (ts : List Tok) : Option (List (List (List Nat) × SExpr × Nat) × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t :: rest =>
        let kt := tokTag t
        let closeTag := if kt == 30 then 31 else if kt == 32 then 33 else if kt == 34 then 35 else 0
        let bi := if kt == 30 then 0 else if kt == 32 then 1 else 2
        if closeTag == 0 then none
        else
          match collectIdentNames fuel' [] rest with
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
                    | some (more, rem4) => some ((nms, ty, bi) :: more, rem4)
                    | none => some ([(nms, ty, bi)], rem3)
                  else some ([(nms, ty, bi)], rem3)
                else none
          | none =>
            if kt == 34 then
              match parseExpr fuel' rest with
              | none => none
              | some (ty, rem2) =>
                match rem2 with
                | [] => none
                | tc :: rem3 =>
                  if tokTag tc == 35 then
                    if isBinderStart rem3 then
                      match parsePiBinderGroup fuel' rem3 with
                      | some (more, rem4) => some (([[]], ty, 2) :: more, rem4)
                      | none => some ([([[]], ty, 2)], rem3)
                    else some ([([[]], ty, 2)], rem3)
                  else none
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
      match ts with
      | [] => some (fn, ts)
      | first :: _ =>
        if tokTag first == 17 then
          match parseExpr fuel' ts with
          | some (arg, rest) => some (.app fn arg, rest)
          | none => none
        else if canStartAtom ts then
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
              if bytesEq nm [95] then
                some (.hole, rest)
              else if bytesEq nm [115, 104, 111, 119] then
                match parseExpr fuel' rest with
                | none => none
                | some (ty, r1) =>
                  match r1 with
                  | [] => none
                  | tfr :: r2 =>
                    if tokTag tfr == 81 then
                      match parseExpr fuel' r2 with
                      | some (val, r3) => some (.app (.lam [([120], some ty)] (.ident [120] [])) val, r3)
                      | none => none
                    else none
              else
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
                      | tr :: rem2 =>
                        if tokTag tr == 31 then some (e, rem2)
                        else if tokTag tr == 37 then
                          match parseExpr fuel' rem2 with
                          | none => none
                          | some (ty, rem3) =>
                            match rem3 with
                            | [] => none
                            | tr2 :: rem4 =>
                              if tokTag tr2 == 31 then
                                some (.annE e ty, rem4)
                              else none
                        else none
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
                match rest with
                | [] => none
                | nt :: _ =>
                  if tokTag nt == 61 || tokTag nt == 19 then
                    match parseExpr fuel' rest with
                    | some (e, r1) => some (.notE e, r1)
                    | none => none
                  else
                    match parseAtom fuel' rest with
                    | some (e, r1) => some (.notE e, r1)
                    | none => none
              else if k == 67 then
                match parseAtom fuel' rest with
                | some (e, r1) => some (.negE e, r1)
                | none => none
              else if k == 75 then
                match parseAtom fuel' rest with
                | some (e, r1) => some (.explicit e, r1)
                | none => none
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

  def skipTacSep (ts : List Tok) : List Tok :=
    match ts with
    | [] => []
    | t :: r =>
      let k := tokTag t
      if k == 45 || k == 49 then r else ts

  def isTacticHead (t : Tok) : Bool :=
    let k := tokTag t
    if k == 18 || k == 61 then true
    else match tokIdent? t with
      | none => false
      | some nm =>
        bytesEq nm [114, 102, 108] || -- rfl
        bytesEq nm [97, 115, 115, 117, 109, 112, 116, 105, 111, 110] || -- assumption
        bytesEq nm [101, 120, 97, 99, 116] || -- exact
        bytesEq nm [105, 110, 116, 114, 111] || -- intro
        bytesEq nm [97, 112, 112, 108, 121] || -- apply
        bytesEq nm [104, 97, 118, 101] || -- have
        bytesEq nm [99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114] || -- constructor
        bytesEq nm [108, 101, 102, 116] || -- left
        bytesEq nm [114, 105, 103, 104, 116] || -- right
        bytesEq nm [117, 115, 101] || -- use
        bytesEq nm [114, 101, 102, 105, 110, 101] || -- refine
        bytesEq nm [116, 114, 105, 118, 105, 97, 108] || -- trivial
        bytesEq nm [99, 111, 110, 116, 114, 97, 100, 105, 99, 116, 105, 111, 110] || -- contradiction
        bytesEq nm [99, 97, 115, 101, 115] || -- cases
        bytesEq nm [114, 119] || -- rw
        bytesEq nm [115, 105, 109, 112] || -- simp
        bytesEq nm [101, 120, 116] || -- ext
        bytesEq nm [111, 98, 116, 97, 105, 110] || -- obtain
        bytesEq nm [114, 99, 97, 115, 101, 115] || -- rcases
        bytesEq nm [117, 110, 102, 111, 108, 100] || -- unfold
        bytesEq nm [115, 104, 111, 119] || -- show
        bytesEq nm [98, 121, 95, 99, 97, 115, 101, 115] || -- by_cases
        bytesEq nm [98, 121, 95, 99, 111, 110, 116, 114, 97] || -- by_contra
        bytesEq nm [112, 117, 115, 104, 95, 110, 101, 103] || -- push_neg
        bytesEq nm [115, 117, 98, 115, 116] || -- subst
        bytesEq nm [99, 111, 110, 103, 114] || -- congr
        bytesEq nm [115, 112, 101, 99, 105, 97, 108, 105, 122, 101] || -- specialize
        bytesEq nm [99, 108, 101, 97, 114] || -- clear
        bytesEq nm [101, 120, 102, 97, 108, 115, 111] || -- exfalso
        bytesEq nm [110, 111, 114, 109, 95, 110, 117, 109] || -- norm_num
        bytesEq nm [111, 109, 101, 103, 97] || -- omega
        bytesEq nm [108, 105, 110, 97, 114, 105, 116, 104] || -- linarith
        bytesEq nm [114, 105, 110, 103] -- ring

  def isTacticStart (ts : List Tok) : Bool :=
    match skipTacSep ts with
    | [] => false
    | t :: _ => isTacticHead t

  def parseRwRules (fuel : Nat) (acc : List (Bool × SExpr)) (ts : List Tok) : Option (List (Bool × SExpr) × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ts with
      | [] => none
      | t0 :: r0 =>
        let (rev, r1) := if tokTag t0 == 80 then (true, r0) else (false, ts)
        match parseExpr fuel' r1 with
        | none => none
        | some (e, r2) =>
          match r2 with
          | [] => none
          | tsep :: r3 =>
            let ks := tokTag tsep
            if ks == 46 then parseRwRules fuel' ((rev, e) :: acc) r3
            else if ks == 35 then some (((rev, e) :: acc).reverse, r3)
            else none

  def parseTacticSubs (fuel : Nat) (acc : List SExpr) (ts : List Tok) : List SExpr × List Tok :=
    match fuel with
    | 0 => (acc.reverse, ts)
    | fuel' + 1 =>
      let ts1 := skipTacSep ts
      match ts1 with
      | [] => (acc.reverse, ts)
      | t0 :: _ =>
        if isTacticHead t0 then
          match parseTacticSeq fuel' ts1 with
          | some (sub, rest) => parseTacticSubs fuel' (sub :: acc) rest
          | none => (acc.reverse, ts)
        else (acc.reverse, ts)

  def parseTacIdentList (f : Nat) (a : List (List Nat)) (xs : List Tok) : List (List Nat) × List Tok :=
    match f with
    | 0 => (a.reverse, xs)
    | f' + 1 =>
      match xs with
      | [] => (a.reverse, [])
      | t :: xr =>
        if isTacticHead t then (a.reverse, xs)
        else match tokIdent? t with
          | some nm => parseTacIdentList f' (nm :: a) xr
          | none => (a.reverse, xs)

  def parseCasesArms (fuel : Nat) (acc : List (List Nat × List (List Nat) × SExpr)) (ts : List Tok) :
      List (List Nat × List (List Nat) × SExpr) × List Tok :=
    match fuel with
    | 0 => (acc.reverse, ts)
    | fuel' + 1 =>
      match ts with
      | [] => (acc.reverse, ts)
      | t0 :: r0 =>
        if tokTag t0 == 47 then
          match r0 with
          | [] => (acc.reverse, ts)
          | t1 :: r1 =>
            match tokIdent? t1 with
            | none => (acc.reverse, ts)
            | some cnm =>
              let (bvs, r2) := parseTacIdentList fuel' [] r1
              match r2 with
              | [] => (acc.reverse, ts)
              | tfa :: r3 =>
                if tokTag tfa == 40 then
                  match parseTacticSeq fuel' r3 with
                  | some (body, r4) => parseCasesArms fuel' ((cnm, bvs, body) :: acc) r4
                  | none => (acc.reverse, ts)
                else (acc.reverse, ts)
        else (acc.reverse, ts)

  def wrapTacIntros (body : SExpr) : List (List Nat) → SExpr
    | [] => body
    | nm :: rest => .tacIntro nm (wrapTacIntros body rest)

  def splitAtHyp? (ts : List Tok) : Option (List Nat × List Tok) :=
    match ts with
    | [] => none
    | tat :: r1 =>
      match tokIdent? tat with
      | none => none
      | some aNm =>
        if bytesEq aNm [97, 116] then
          match r1 with
          | [] => none
          | th :: r2 =>
            match tokIdent? th with
            | some hNm => some (hNm, r2)
            | none => none
        else none

  def parseTacArgs (fuel : Nat) (acc : List SExpr) (ts : List Tok) : List SExpr × List Tok :=
    match fuel with
    | 0 => (acc.reverse, ts)
    | fuel' + 1 =>
      match ts with
      | [] => (acc.reverse, [])
      | t0 :: _ =>
        let k0 := tokTag t0
        if k0 == 45 || k0 == 49 || isTacticHead t0 then (acc.reverse, ts)
        else match parseAtom fuel' ts with
          | some (a, r1) => parseTacArgs fuel' (a :: acc) r1
          | none => (acc.reverse, ts)

  def parseTacticSeq (fuel : Nat) (ts : List Tok) : Option (SExpr × List Tok) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let ts0 := skipTacSep ts
      match ts0 with
      | [] => none
      | t0 :: r0 =>
        let k0 := tokTag t0
        if k0 == 18 then
          match r0 with
          | [] => none
          | tnm :: r1 =>
            match tokIdent? tnm with
            | none => none
            | some xnm =>
              match r1 with
              | [] => none
              | tsep :: r2 =>
                if tokTag tsep == 37 then
                  match parseExpr fuel' r2 with
                  | none => none
                  | some (tyS, r3) =>
                    match r3 with
                    | [] => none
                    | tce :: r4 =>
                      if tokTag tce == 38 then
                        match parseExpr fuel' r4 with
                        | none => none
                        | some (vS, r5) =>
                          match parseTacticSeq fuel' r5 with
                          | some (body, r6) => some (.tacLet xnm (some tyS) vS body, r6)
                          | none => none
                      else none
                else if tokTag tsep == 38 then
                  match parseExpr fuel' r2 with
                  | none => none
                  | some (vS, r3) =>
                    match parseTacticSeq fuel' r3 with
                    | some (body, r4) => some (.tacLet xnm none vS body, r4)
                    | none => none
                else none
        else if k0 == 61 then
          match parseExpr fuel' r0 with
          | none => none
          | some (wS, r1) =>
            if isTacticStart r1 then
              match parseTacticSeq fuel' r1 with
              | some (sub, r2) => some (.tacUse wS (some sub), r2)
              | none => some (.tacUse wS none, r1)
            else some (.tacUse wS none, r1)
        else
        match tokIdent? t0 with
        | none => none
        | some nm =>
          if bytesEq nm [114, 102, 108] then some (.tacRfl, r0)
          else if bytesEq nm [97, 115, 115, 117, 109, 112, 116, 105, 111, 110] then some (.tacAssumption, r0)
          else if bytesEq nm [116, 114, 105, 118, 105, 97, 108] then some (.tacTrivial, r0)
          else if bytesEq nm [99, 111, 110, 116, 114, 97, 100, 105, 99, 116, 105, 111, 110] then some (.tacContradiction, r0)
          else if bytesEq nm [101, 120, 97, 99, 116] then
            match parseExpr fuel' r0 with
            | some (e, r1) => some (.tacExact e, r1)
            | none => none
          else if bytesEq nm [105, 110, 116, 114, 111] then
            let (xnms, r1) := parseTacIdentList fuel' [] r0
            match xnms with
            | [] => none
            | _ :: _ =>
              match parseTacticSeq fuel' r1 with
              | some (body, r2) => some (wrapTacIntros body xnms, r2)
              | none => none
          else if bytesEq nm [101, 120, 116] then
            match r0 with
            | [] => none
            | t1 :: r1 =>
              match tokIdent? t1 with
              | none => none
              | some xnm =>
                match parseTacticSeq fuel' r1 with
                | some (body, r2) => some (.tacExt xnm body, r2)
                | none => none
          else if bytesEq nm [97, 112, 112, 108, 121] then
            match parseAtom fuel' r0 with
            | none => none
            | some (fe, r1) =>
              if isTacticStart r1 then
                match parseTacticSeq fuel' r1 with
                | some (sub, r2) => some (.tacApply fe (some sub), r2)
                | none => none
              else some (.tacApply fe none, r1)
          else if bytesEq nm [104, 97, 118, 101] then
            match r0 with
            | [] => none
            | tnm :: r1 =>
              match tokIdent? tnm with
              | none => none
              | some hnm =>
                match r1 with
                | [] => none
                | tco :: r2 =>
                  if tokTag tco == 37 then
                    match parseExpr fuel' r2 with
                    | none => none
                    | some (hty, r3) =>
                      match r3 with
                      | [] => none
                      | tce :: r4 =>
                        if tokTag tce == 38 then
                          match parseExpr fuel' r4 with
                          | none => none
                          | some (hval, r5) =>
                            match parseTacticSeq fuel' r5 with
                            | some (body, r6) => some (.tacHave hnm hty hval body, r6)
                            | none => none
                        else none
                  else none
          else if bytesEq nm [99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114] then
            let (subs, r1) := parseTacticSubs fuel' [] r0
            some (.tacConstructor subs, r1)
          else if bytesEq nm [108, 101, 102, 116] then
            match parseTacticSeq fuel' r0 with
            | some (sub, r1) => some (.tacLeft sub, r1)
            | none => none
          else if bytesEq nm [114, 105, 103, 104, 116] then
            match parseTacticSeq fuel' r0 with
            | some (sub, r1) => some (.tacRight sub, r1)
            | none => none
          else if bytesEq nm [117, 115, 101] then
            match parseExpr fuel' r0 with
            | none => none
            | some (wS, r1) =>
              if isTacticStart r1 then
                match parseTacticSeq fuel' r1 with
                | some (sub, r2) => some (.tacUse wS (some sub), r2)
                | none => some (.tacUse wS none, r1)
              else some (.tacUse wS none, r1)
          else if bytesEq nm [114, 101, 102, 105, 110, 101] then
            match parseExpr fuel' r0 with
            | none => none
            | some (e, r1) =>
              let (subs, r2) := parseTacticSubs fuel' [] r1
              some (.tacRefine e subs, r2)
          else if bytesEq nm [99, 97, 115, 101, 115] then
            match r0 with
            | [] => none
            | th :: r1 =>
              match tokIdent? th with
              | none => none
              | some hnm =>
                match r1 with
                | [] => some (.tacCases hnm [], [])
                | tw :: r2 =>
                  let isWith :=
                    if tokTag tw == 16 then true
                    else match tokIdent? tw with
                      | some wnm => bytesEq wnm [119, 105, 116, 104]
                      | none => false
                  if isWith then
                    let (arms, r3) := parseCasesArms fuel' [] r2
                    some (.tacCases hnm arms, r3)
                  else some (.tacCases hnm [], r1)
          else if bytesEq nm [114, 119] then
            match r0 with
            | [] => none
            | tlb :: r1 =>
              if tokTag tlb == 34 then
                match parseRwRules fuel' [] r1 with
                | none => none
                | some (rules, r2) =>
                  match splitAtHyp? r2 with
                  | some (hNm, r3) =>
                    if isTacticStart r3 then
                      match parseTacticSeq fuel' r3 with
                      | some (sub, r4) => some (.tacRwAt rules hNm (some sub), r4)
                      | none => none
                    else some (.tacRwAt rules hNm none, r3)
                  | none =>
                    if isTacticStart r2 then
                      match parseTacticSeq fuel' r2 with
                      | some (sub, r3) => some (.tacRw rules (some sub), r3)
                      | none => none
                    else some (.tacRw rules none, r2)
              else none
          else if bytesEq nm [115, 105, 109, 112] then
            match r0 with
            | [] => some (.tacSimp [] none, [])
            | tlb :: r1 =>
              if tokTag tlb == 34 then
                match parseRwRules fuel' [] r1 with
                | none => none
                | some (rules, r2) =>
                  match splitAtHyp? r2 with
                  | some (hNm, r3) =>
                    if isTacticStart r3 then
                      match parseTacticSeq fuel' r3 with
                      | some (sub, r4) => some (.tacRwAt rules hNm (some sub), r4)
                      | none => none
                    else some (.tacRwAt rules hNm none, r3)
                  | none =>
                    if isTacticStart r2 then
                      match parseTacticSeq fuel' r2 with
                      | some (sub, r3) => some (.tacSimp rules (some sub), r3)
                      | none => none
                    else some (.tacSimp rules none, r2)
              else if isTacticStart r0 then
                match parseTacticSeq fuel' r0 with
                | some (sub, r2) => some (.tacSimp [] (some sub), r2)
                | none => some (.tacSimp [] none, r0)
              else some (.tacSimp [] none, r0)
          else if bytesEq nm [111, 98, 116, 97, 105, 110] then
            match r0 with
            | [] => none
            | tla :: r01 =>
              if tokTag tla != 65 then none
              else match r01 with
              | [] => none
              | tx :: r02 =>
                match tokIdent? tx with
                | none => none
                | some xnm =>
                  match r02 with
                  | [] => none
                  | tcm :: r03 =>
                    if tokTag tcm != 46 then none
                    else match r03 with
                    | [] => none
                    | ty :: r04 =>
                      match tokIdent? ty with
                      | none => none
                      | some ynm =>
                        match r04 with
                        | [] => none
                        | tra :: r05 =>
                          if tokTag tra != 66 then none
                          else match r05 with
                          | [] => none
                          | tce :: r1 =>
                            if tokTag tce != 38 then none
                            else match parseExpr fuel' r1 with
                            | some (e, r2) =>
                              match parseTacticSeq fuel' r2 with
                              | some (body, r3) => some (.tacObtain xnm ynm e body, r3)
                              | none => none
                            | none => none
          else if bytesEq nm [114, 99, 97, 115, 101, 115] then
            match r0 with
            | [] => none
            | th :: r01 =>
              match tokIdent? th with
              | none => none
              | some hnm =>
                match r01 with
                | [] => none
                | tw :: r1 =>
                  let isWith := match tokIdent? tw with | some wnm => bytesEq wnm [119, 105, 116, 104] | none => false
                  if !isWith then none
                  else match r1 with
                  | [] => none
                  | t1 :: r11 =>
                    if tokTag t1 == 65 then
                      match r11 with
                      | [] => none
                      | tx :: r12 =>
                        match tokIdent? tx with
                        | none => none
                        | some xnm =>
                          match r12 with
                          | [] => none
                          | tcm :: r13 =>
                            if tokTag tcm != 46 then none
                            else match r13 with
                            | [] => none
                            | ty :: r14 =>
                              match tokIdent? ty with
                              | none => none
                              | some ynm =>
                                match r14 with
                                | [] => none
                                | tra :: r2 =>
                                  if tokTag tra != 66 then none
                                  else match parseTacticSeq fuel' r2 with
                                  | some (body, r3) => some (.tacRcasesPair hnm xnm ynm body, r3)
                                  | none => none
                    else match tokIdent? t1 with
                    | none => none
                    | some xnm =>
                      match r11 with
                      | [] => none
                      | tp :: r12 =>
                        if tokTag tp != 47 then none
                        else match r12 with
                        | [] => none
                        | ty :: r2 =>
                          match tokIdent? ty with
                          | none => none
                          | some ynm =>
                            match parseTacticSeq fuel' r2 with
                            | some (b1, r3) =>
                              match parseTacticSeq fuel' r3 with
                              | some (b2, r4) => some (.tacRcasesOr hnm xnm ynm b1 b2, r4)
                              | none => none
                            | none => none
          else if bytesEq nm [117, 110, 102, 111, 108, 100] then
            match r0 with
            | [] => none
            | tf :: r1 =>
              match tokIdent? tf with
              | none => none
              | some fnm =>
                let (hOpt, r2) := match splitAtHyp? r1 with
                  | some (hNm, r1') => (some hNm, r1')
                  | none => (none, r1)
                match parseTacticSeq fuel' r2 with
                | some (body, r3) => some (.tacUnfold fnm hOpt body, r3)
                | none => none
          else if bytesEq nm [115, 104, 111, 119] then
            match parseExpr fuel' r0 with
            | some (tyS, r1) =>
              match parseTacticSeq fuel' r1 with
              | some (body, r2) => some (.tacShow tyS body, r2)
              | none => none
            | none => none
          else if bytesEq nm [98, 121, 95, 99, 97, 115, 101, 115] then
            match r0 with
            | [] => none
            | th :: r01 =>
              match tokIdent? th with
              | none => none
              | some hnm =>
                match r01 with
                | [] => none
                | tc :: r1 =>
                  if tokTag tc != 37 then none
                  else match parseExpr fuel' r1 with
                  | some (pS, r2) =>
                    match parseTacticSeq fuel' r2 with
                    | some (b1, r3) =>
                      match parseTacticSeq fuel' r3 with
                      | some (b2, r4) => some (.tacByCases hnm pS b1 b2, r4)
                      | none => none
                    | none => none
                  | none => none
          else if bytesEq nm [98, 121, 95, 99, 111, 110, 116, 114, 97] then
            let (hnm, r1) := match r0 with
              | [] => ([104], [])
              | th :: r0' =>
                if isTacticHead th then ([104], r0)
                else match tokIdent? th with | some h => (h, r0') | none => ([104], r0)
            match parseTacticSeq fuel' r1 with
            | some (body, r2) => some (.tacByContra hnm body, r2)
            | none => none
          else if bytesEq nm [112, 117, 115, 104, 95, 110, 101, 103] then
            let (hOpt, r1) := match splitAtHyp? r0 with
              | some (hNm, r0') => (some hNm, r0')
              | none => (none, r0)
            if isTacticStart r1 then
              match parseTacticSeq fuel' r1 with
              | some (body, r2) => some (.tacPushNeg hOpt (some body), r2)
              | none => none
            else some (.tacPushNeg hOpt none, r1)
          else if bytesEq nm [115, 117, 98, 115, 116] then
            match r0 with
            | th :: r1 =>
              match tokIdent? th with
              | some hnm =>
                if isTacticStart r1 then
                  match parseTacticSeq fuel' r1 with
                  | some (body, r2) => some (.tacSubst hnm (some body), r2)
                  | none => none
                else some (.tacSubst hnm none, r1)
              | none => none
            | [] => none
          else if bytesEq nm [99, 111, 110, 103, 114] then
            let (subs, r1) := parseTacticSubs fuel' [] r0
            some (.tacCongr subs, r1)
          else if bytesEq nm [115, 112, 101, 99, 105, 97, 108, 105, 122, 101] then
            match r0 with
            | th :: r1 =>
              match tokIdent? th with
              | some hnm =>
                let (args, r2) := parseTacArgs fuel' [] r1
                match parseTacticSeq fuel' r2 with
                | some (body, r3) => some (.tacSpecialize hnm args body, r3)
                | none => none
              | none => none
            | [] => none
          else if bytesEq nm [99, 108, 101, 97, 114] then
            match r0 with
            | th :: r1 =>
              match tokIdent? th with
              | some hnm =>
                match parseTacticSeq fuel' r1 with
                | some (body, r2) => some (.tacClear hnm body, r2)
                | none => none
              | none => none
            | [] => none
          else if bytesEq nm [101, 120, 102, 97, 108, 115, 111] then
            match parseTacticSeq fuel' r0 with
            | some (body, r1) => some (.tacExfalso body, r1)
            | none => none
          else if bytesEq nm [110, 111, 114, 109, 95, 110, 117, 109] ||
                  bytesEq nm [111, 109, 101, 103, 97] ||
                  bytesEq nm [108, 105, 110, 97, 114, 105, 116, 104] ||
                  bytesEq nm [114, 105, 110, 103] then
            some (.tacDecision, r0)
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

def parseInstFields (fuel : Nat) (acc : List SInstField) (ts : List Tok) : List SInstField × List Tok :=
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
          if tokTag t2 == 38 then
            match parseExpr fuel' rest with
            | some (fval, rem) => parseInstFields fuel' ({ name := fnm, val := fval } :: acc) rem
            | none => (acc.reverse, ts)
          else (acc.reverse, ts)

def skipOptBinderList (fuel : Nat) (ts : List Tok) : List Tok :=
  match fuel with
  | 0 => ts
  | fuel' + 1 =>
    if isBinderStart ts then
      match parsePiBinderGroup fuel' ts with
      | some (_, rem) => skipOptBinderList fuel' rem
      | none => ts
    else ts

def parseOpenIdentList (fuel : Nat) (acc : List (List Nat)) (ts : List Tok) : List (List Nat) × List Tok :=
  match fuel with
  | 0 => (acc.reverse, ts)
  | fuel' + 1 =>
    match ts with
    | [] => (acc.reverse, [])
    | t :: rest =>
      match tokIdent? t with
      | some nm =>
        if bytesEq nm [118, 97, 114, 105, 97, 98, 108, 101] then (acc.reverse, ts)
        else parseOpenIdentList fuel' (nm :: acc) rest
      | none => (acc.reverse, ts)

def isTopDeclStartTok (t : Tok) : Bool :=
  let k := tokTag t
  k == 10 || k == 11 || k == 12 || k == 13 || k == 14 || k == 15 || k == 25 ||
  k == 50 || k == 51 || k == 52 || k == 53 || k == 54 || k == 55 || k == 60 ||
  k == 77 || k == 78 || k == 79 ||
  (match tokIdent? t with
   | some nm =>
     bytesEq nm [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101] ||
     bytesEq nm [118, 97, 114, 105, 97, 98, 108, 101] ||
     bytesEq nm [97, 116, 116, 114, 105, 98, 117, 116, 101] ||
     bytesEq nm [114, 117, 110, 95, 99, 109, 100]
   | none => false)

def skipToNextDecl (fuel : Nat) (ts : List Tok) : List Tok :=
  match fuel with
  | 0 => ts
  | fuel' + 1 =>
    match ts with
    | [] => []
    | t :: r =>
      if isTopDeclStartTok t then ts else skipToNextDecl fuel' r

def parseOneDecl (fuel : Nat) (ts : List Tok) : Option (SDecl × List Tok) :=
  match ts with
  | [] => none
  | t0 :: rest =>
    let k := tokTag t0
    if k == 54 || k == 55 then
      match fuel with
      | 0 => none
      | fuel' + 1 => parseOneDecl fuel' rest
    else if k == 53 then
      let rOpen :=
        match rest with
        | [] => []
        | t1 :: r1 => if tokTag t1 == 54 then r1 else rest
      let (_, rem) := parseOpenIdentList fuel [] rOpen
      match rem with
      | tin :: r2 =>
        if tokTag tin == 76 then some (.noopDecl, r2) else some (.noopDecl, rem)
      | [] => some (.noopDecl, [])
    else if k == 50 then
      match rest with
      | [] => none
      | t1 :: r0 =>
        match tokIdent? t1 with
        | some _ => some (.noopDecl, r0)
        | none => none
    else if k == 1 && (match tokIdent? t0 with | some nm => bytesEq nm [110, 111, 110, 99, 111, 109, 112, 117, 116, 97, 98, 108, 101] | none => false) then
      match fuel with
      | 0 => none
      | fuel' + 1 => parseOneDecl fuel' rest
    else if k == 1 && (match tokIdent? t0 with | some nm => bytesEq nm [118, 97, 114, 105, 97, 98, 108, 101] | none => false) then
      some (.noopDecl, skipOptBinderList fuel rest)
    else if k == 1 && (match tokIdent? t0 with
      | some nm => bytesEq nm [97, 116, 116, 114, 105, 98, 117, 116, 101] || bytesEq nm [114, 117, 110, 95, 99, 109, 100]
      | none => false) then
      some (.noopDecl, skipToNextDecl fuel rest)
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
        | some nm =>
          if bytesEq nm [118, 97, 114, 105, 97, 98, 108, 101] then some (.noopDecl, rest)
          else some (.noopDecl, r0)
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
    else if k == 15 || k == 78 then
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
                if k == 78 then some (.classDecl nm us bs tyOpt fields, r5)
                else some (.structDecl nm us bs tyOpt fields, r5)
              else none
    else if k == 79 then
      let (nmOpt, r0) :=
        match rest with
        | [] => (none, [])
        | t1 :: rem1 =>
          match tokIdent? t1 with
          | some nm => (some nm, rem1)
          | none => (none, rest)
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
              | tw :: r5 =>
                let tk := tokTag tw
                if tk == 38 then
                  match parseExpr fuel r5 with
                  | some (val, r6) => some (.instDecl nmOpt us bs ty (.term val), r6)
                  | none => none
                else if tk == 16 then
                  let (flds, r6) := parseInstFields fuel [] r5
                  if flds.isEmpty then none
                  else some (.instDecl nmOpt us bs ty (.whereFields flds), r6)
                else none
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
  bInfos : List Nat := []

structure InstEntry where
  cid : Nat
  numUnivs : Nat
  bInfos : List Nat
  headCid : Nat
  type : Expr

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
def cidEqSymm : Nat := 41
def cidEqSubst : Nat := 42
def cidFunext : Nat := 43
def cidExistsElim : Nat := 44
def cidClassicalEm : Nat := 45
def cidClassicalByContra : Nat := 46
def cidCongr : Nat := 47
def cidEqTrans : Nat := 48
def cidNatLeRefl : Nat := 49
def cidNatLeTrans : Nat := 50
def cidNatLtIrrefl : Nat := 51
def cidNatAddComm : Nat := 52
def cidNatAddAssoc : Nat := 53
def cidNatAddZero : Nat := 54
def cidNatZeroAdd : Nat := 55
def cidOfNat : Nat := 56
def cidOfNatMk : Nat := 57
def cidOfNatOfNat : Nat := 58
def cidAdd : Nat := 59
def cidAddMk : Nat := 60
def cidAddAdd : Nat := 61
def cidSub : Nat := 62
def cidSubMk : Nat := 63
def cidSubSub : Nat := 64
def cidMul : Nat := 65
def cidMulMk : Nat := 66
def cidMulMul : Nat := 67
def cidDiv : Nat := 68
def cidDivMk : Nat := 69
def cidDivDiv : Nat := 70
def cidNeg : Nat := 71
def cidNegMk : Nat := 72
def cidNegNeg : Nat := 73
def cidLT : Nat := 74
def cidLTMk : Nat := 75
def cidLTLt : Nat := 76
def cidLE : Nat := 77
def cidLEMk : Nat := 78
def cidLELe : Nat := 79
def cidCoe : Nat := 80
def cidCoeMk : Nat := 81
def cidCoeCoe : Nat := 82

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
    , { name := cidEqSymm, levelParams := [100],
        type := .forallE sU (.forallE (.bvar 0) (.forallE (.bvar 1)
          (.forallE (kEq u0 (.bvar 2) (.bvar 1) (.bvar 0))
            (kEq u0 (.bvar 3) (.bvar 1) (.bvar 2))))),
        deps := [cidEq] }
    , { name := cidEqSubst, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) kProp) (.forallE (.bvar 1) (.forallE (.bvar 2)
          (.forallE (kEq u0 (.bvar 3) (.bvar 1) (.bvar 0))
            (.forallE (.app (.bvar 3) (.bvar 2)) (.app (.bvar 4) (.bvar 2))))))),
        deps := [cidEq] }
    , { name := cidFunext, levelParams := [100, 101],
        type := .forallE sU (.forallE (.forallE (.bvar 0) sV)
          (.forallE (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)))
            (.forallE (.forallE (.bvar 2) (.app (.bvar 2) (.bvar 0)))
              (.forallE (.forallE (.bvar 3) (kEq v0 (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0))))
                (kEq (.imax u0 v0) (.forallE (.bvar 4) (.app (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 1)))))),
        deps := [cidEq] }
    , { name := cidExistsElim, levelParams := [100],
        type := .forallE sU (.forallE (.forallE (.bvar 0) kProp) (.forallE kProp
          (.forallE (.app (.app (.const cidExists [u0]) (.bvar 2)) (.bvar 1))
            (.forallE (.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0)) (.bvar 3)))
              (.bvar 2))))),
        deps := [cidExists] }
    , { name := cidClassicalEm,
        type := .forallE kProp (kOr (.bvar 0) (.app (.const cidNot []) (.bvar 0))),
        deps := [cidOr, cidNot] }
    , { name := cidClassicalByContra,
        type := .forallE kProp (.forallE (.forallE (.app (.const cidNot []) (.bvar 0)) kFalse) (.bvar 1)),
        deps := [cidNot, cidFalse] }
    , { name := cidCongr, levelParams := [100, 101],
        type := .forallE sU (.forallE sV (.forallE (.forallE (.bvar 1) (.bvar 1)) (.forallE (.forallE (.bvar 2) (.bvar 2))
          (.forallE (.bvar 3) (.forallE (.bvar 4)
            (.forallE (kEq (.imax u0 v0) (.forallE (.bvar 5) (.bvar 5)) (.bvar 3) (.bvar 2))
              (.forallE (kEq u0 (.bvar 6) (.bvar 2) (.bvar 1))
                (kEq v0 (.bvar 6) (.app (.bvar 5) (.bvar 3)) (.app (.bvar 4) (.bvar 2)))))))))),
        deps := [cidEq] }
    , { name := cidEqTrans, levelParams := [100],
        type := .forallE sU (.forallE (.bvar 0) (.forallE (.bvar 1) (.forallE (.bvar 2)
          (.forallE (kEq u0 (.bvar 3) (.bvar 2) (.bvar 1))
            (.forallE (kEq u0 (.bvar 4) (.bvar 2) (.bvar 1))
              (kEq u0 (.bvar 5) (.bvar 4) (.bvar 2))))))),
        deps := [cidEq] }
    , { name := cidNatLeRefl,
        type := .forallE kNat (.app (.app (.const cidNatLe []) (.bvar 0)) (.bvar 0)),
        deps := [cidNat, cidNatLe] }
    , { name := cidNatLeTrans,
        type := .forallE kNat (.forallE kNat (.forallE kNat
          (.forallE (.app (.app (.const cidNatLe []) (.bvar 2)) (.bvar 1))
            (.forallE (.app (.app (.const cidNatLe []) (.bvar 2)) (.bvar 1))
              (.app (.app (.const cidNatLe []) (.bvar 4)) (.bvar 2)))))),
        deps := [cidNat, cidNatLe] }
    , { name := cidNatLtIrrefl,
        type := .forallE kNat (.app (.const cidNot []) (.app (.app (.const cidNatLt []) (.bvar 0)) (.bvar 0))),
        deps := [cidNat, cidNatLt, cidNot] }
    , { name := cidNatAddComm,
        type := .forallE kNat (.forallE kNat
          (kEq (.succ .zero) kNat (.app (.app (.const cidNatAdd []) (.bvar 1)) (.bvar 0))
            (.app (.app (.const cidNatAdd []) (.bvar 0)) (.bvar 1)))),
        deps := [cidNat, cidNatAdd, cidEq] }
    , { name := cidNatAddAssoc,
        type := .forallE kNat (.forallE kNat (.forallE kNat
          (kEq (.succ .zero) kNat
            (.app (.app (.const cidNatAdd []) (.app (.app (.const cidNatAdd []) (.bvar 2)) (.bvar 1))) (.bvar 0))
            (.app (.app (.const cidNatAdd []) (.bvar 2)) (.app (.app (.const cidNatAdd []) (.bvar 1)) (.bvar 0)))))),
        deps := [cidNat, cidNatAdd, cidEq] }
    , { name := cidNatAddZero,
        type := .forallE kNat
          (kEq (.succ .zero) kNat (.app (.app (.const cidNatAdd []) (.bvar 0)) (.const cidNatZero [])) (.bvar 0)),
        deps := [cidNat, cidNatZero, cidNatAdd, cidEq] }
    , { name := cidNatZeroAdd,
        type := .forallE kNat
          (kEq (.succ .zero) kNat (.app (.app (.const cidNatAdd []) (.const cidNatZero [])) (.bvar 0)) (.bvar 0)),
        deps := [cidNat, cidNatZero, cidNatAdd, cidEq] }
    -- OfNat (56..58)
    , { name := cidOfNat, levelParams := [100], type := .forallE tU (.forallE kNat tU), deps := [cidNat] }
    , { name := cidOfNatMk, levelParams := [100],
        type := .forallE tU (.forallE kNat (.forallE (.bvar 1) (.app (.app (.const cidOfNat [u0]) (.bvar 2)) (.bvar 1)))),
        deps := [cidOfNat, cidNat] }
    , { name := cidOfNatOfNat, levelParams := [100],
        type := .forallE tU (.forallE kNat (.forallE (.app (.app (.const cidOfNat [u0]) (.bvar 1)) (.bvar 0)) (.bvar 2))),
        value := some (.lam tU (.lam kNat (.lam (.app (.app (.const cidOfNat [u0]) (.bvar 1)) (.bvar 0)) (.proj cidOfNat 0 (.bvar 0))))),
        deps := [cidOfNat, cidNat] }
    -- Add (59..61)
    , { name := cidAdd, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidAddMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))) (.app (.const cidAdd [u0]) (.bvar 1))),
        deps := [cidAdd] }
    , { name := cidAddAdd, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidAdd [u0]) (.bvar 0)) (.forallE (.bvar 1) (.forallE (.bvar 2) (.bvar 3)))),
        value := some (.lam tU (.lam (.app (.const cidAdd [u0]) (.bvar 0)) (.proj cidAdd 0 (.bvar 0)))),
        deps := [cidAdd] }
    -- Sub (62..64)
    , { name := cidSub, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidSubMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))) (.app (.const cidSub [u0]) (.bvar 1))),
        deps := [cidSub] }
    , { name := cidSubSub, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidSub [u0]) (.bvar 0)) (.forallE (.bvar 1) (.forallE (.bvar 2) (.bvar 3)))),
        value := some (.lam tU (.lam (.app (.const cidSub [u0]) (.bvar 0)) (.proj cidSub 0 (.bvar 0)))),
        deps := [cidSub] }
    -- Mul (65..67)
    , { name := cidMul, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidMulMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))) (.app (.const cidMul [u0]) (.bvar 1))),
        deps := [cidMul] }
    , { name := cidMulMul, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidMul [u0]) (.bvar 0)) (.forallE (.bvar 1) (.forallE (.bvar 2) (.bvar 3)))),
        value := some (.lam tU (.lam (.app (.const cidMul [u0]) (.bvar 0)) (.proj cidMul 0 (.bvar 0)))),
        deps := [cidMul] }
    -- Div (68..70)
    , { name := cidDiv, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidDivMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))) (.app (.const cidDiv [u0]) (.bvar 1))),
        deps := [cidDiv] }
    , { name := cidDivDiv, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidDiv [u0]) (.bvar 0)) (.forallE (.bvar 1) (.forallE (.bvar 2) (.bvar 3)))),
        value := some (.lam tU (.lam (.app (.const cidDiv [u0]) (.bvar 0)) (.proj cidDiv 0 (.bvar 0)))),
        deps := [cidDiv] }
    -- Neg (71..73)
    , { name := cidNeg, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidNegMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.bvar 1)) (.app (.const cidNeg [u0]) (.bvar 1))),
        deps := [cidNeg] }
    , { name := cidNegNeg, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidNeg [u0]) (.bvar 0)) (.forallE (.bvar 1) (.bvar 2))),
        value := some (.lam tU (.lam (.app (.const cidNeg [u0]) (.bvar 0)) (.proj cidNeg 0 (.bvar 0)))),
        deps := [cidNeg] }
    -- LT (74..76)
    , { name := cidLT, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidLTMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) kProp)) (.app (.const cidLT [u0]) (.bvar 1))),
        deps := [cidLT] }
    , { name := cidLTLt, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidLT [u0]) (.bvar 0)) (.forallE (.bvar 1) (.forallE (.bvar 2) kProp))),
        value := some (.lam tU (.lam (.app (.const cidLT [u0]) (.bvar 0)) (.proj cidLT 0 (.bvar 0)))),
        deps := [cidLT] }
    -- LE (77..79)
    , { name := cidLE, levelParams := [100], type := .forallE tU tU, deps := [] }
    , { name := cidLEMk, levelParams := [100],
        type := .forallE tU (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) kProp)) (.app (.const cidLE [u0]) (.bvar 1))),
        deps := [cidLE] }
    , { name := cidLELe, levelParams := [100],
        type := .forallE tU (.forallE (.app (.const cidLE [u0]) (.bvar 0)) (.forallE (.bvar 1) (.forallE (.bvar 2) kProp))),
        value := some (.lam tU (.lam (.app (.const cidLE [u0]) (.bvar 0)) (.proj cidLE 0 (.bvar 0)))),
        deps := [cidLE] }
    -- Coe (80..82)
    , { name := cidCoe, levelParams := [100, 101],
        type := .forallE sU (.forallE sV (.sort (.max (.max (.succ .zero) u0) v0))), deps := [] }
    , { name := cidCoeMk, levelParams := [100, 101],
        type := .forallE sU (.forallE sV (.forallE (.forallE (.bvar 1) (.bvar 1)) (.app (.app (.const cidCoe [u0, v0]) (.bvar 2)) (.bvar 1)))),
        deps := [cidCoe] }
    , { name := cidCoeCoe, levelParams := [100, 101],
        type := .forallE sU (.forallE sV (.forallE (.app (.app (.const cidCoe [u0, v0]) (.bvar 1)) (.bvar 0)) (.forallE (.bvar 2) (.bvar 2)))),
        value := some (.lam sU (.lam sV (.lam (.app (.app (.const cidCoe [u0, v0]) (.bvar 1)) (.bvar 0)) (.proj cidCoe 0 (.bvar 0))))),
        deps := [cidCoe] }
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
    , { name := cidNot, type := .forallE kProp kProp, deps := [cidFalse],
        value := some (.lam kProp (.forallE (.bvar 0) kFalse)) }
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
    , { structName := cidOfNat, ctorName := cidOfNatMk, levelParams := [100], numParams := 2,
        fieldTypes := [.bvar 1], isPropStruct := false }
    , { structName := cidAdd, ctorName := cidAddMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))], isPropStruct := false }
    , { structName := cidSub, ctorName := cidSubMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))], isPropStruct := false }
    , { structName := cidMul, ctorName := cidMulMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))], isPropStruct := false }
    , { structName := cidDiv, ctorName := cidDivMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2))], isPropStruct := false }
    , { structName := cidNeg, ctorName := cidNegMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.bvar 1)], isPropStruct := false }
    , { structName := cidLT, ctorName := cidLTMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.forallE (.bvar 1) kProp)], isPropStruct := false }
    , { structName := cidLE, ctorName := cidLEMk, levelParams := [100], numParams := 1,
        fieldTypes := [.forallE (.bvar 0) (.forallE (.bvar 1) kProp)], isPropStruct := false }
    , { structName := cidCoe, ctorName := cidCoeMk, levelParams := [100, 101], numParams := 2,
        fieldTypes := [.forallE (.bvar 1) (.bvar 1)], isPropStruct := false }
    ]
  { decls := decls, capacity := 1024, recs := recs, structs := structs,
    quotLiftName := some cidQuotLift, quotMkName := some cidQuotMk,
    natTypeName := some cidNat, stringTypeName := some cidString,
    natZeroName := some cidNatZero, natSuccName := some cidNatSucc }

def preludeSyms : List SymEntry :=
  [ ⟨bNat, cidNat, 0, []⟩, ⟨bNatUnicode, cidNat, 0, []⟩, ⟨bNatZero, cidNatZero, 0, []⟩, ⟨bNatSucc, cidNatSucc, 0, []⟩, ⟨bNatAdd, cidNatAdd, 0, []⟩
  , ⟨bNatSub, cidNatSub, 0, []⟩, ⟨bNatMul, cidNatMul, 0, []⟩, ⟨bNatDiv, cidNatDiv, 0, []⟩, ⟨bNatLt, cidNatLt, 0, []⟩, ⟨bNatLe, cidNatLe, 0, []⟩
  , ⟨bString, cidString, 0, []⟩, ⟨bPUnit, cidPUnit, 1, []⟩, ⟨bPUnitUnit, cidPUnitUnit, 1, []⟩
  , ⟨bTrue, cidTrue, 0, []⟩, ⟨bTrueIntro, cidTrueIntro, 0, []⟩, ⟨bFalse, cidFalse, 0, []⟩, ⟨bFalseElim, cidFalseElim, 1, []⟩
  , ⟨bOr, cidOr, 0, []⟩, ⟨bOrInl, cidOrInl, 0, []⟩, ⟨bOrInr, cidOrInr, 0, []⟩, ⟨bOrElim, cidOrElim, 0, []⟩
  , ⟨bAnd, cidAnd, 0, []⟩, ⟨bAndIntro, cidAndIntro, 0, []⟩, ⟨bProd, cidProd, 2, []⟩, ⟨bProdMk, cidProdMk, 2, []⟩
  , ⟨bEq, cidEq, 1, []⟩, ⟨bEqRefl, cidEqRefl, 1, []⟩, ⟨bRfl, cidRfl, 1, []⟩, ⟨bCongrArg, cidCongrArg, 2, []⟩
  , ⟨[69, 113, 46, 115, 121, 109, 109], cidEqSymm, 1, [1, 1, 1, 0]⟩
  , ⟨[69, 113, 46, 115, 117, 98, 115, 116], cidEqSubst, 1, [1, 1, 1, 1, 0, 0]⟩
  , ⟨[102, 117, 110, 101, 120, 116], cidFunext, 2, [1, 1, 1, 1, 0]⟩
  , ⟨[69, 120, 105, 115, 116, 115, 46, 101, 108, 105, 109], cidExistsElim, 1, [1, 1, 1, 0, 0]⟩
  , ⟨[67, 108, 97, 115, 115, 105, 99, 97, 108, 46, 101, 109], cidClassicalEm, 0, []⟩
  , ⟨[67, 108, 97, 115, 115, 105, 99, 97, 108, 46, 98, 121, 67, 111, 110, 116, 114, 97, 100, 105, 99, 116, 105, 111, 110], cidClassicalByContra, 0, [1, 0]⟩
  , ⟨[99, 111, 110, 103, 114], cidCongr, 2, [1, 1, 1, 1, 1, 1, 0, 0]⟩
  , ⟨[69, 113, 46, 116, 114, 97, 110, 115], cidEqTrans, 1, [1, 1, 1, 1, 0, 0]⟩
  , ⟨[78, 97, 116, 46, 108, 101, 95, 114, 101, 102, 108], cidNatLeRefl, 0, []⟩
  , ⟨[78, 97, 116, 46, 108, 101, 95, 116, 114, 97, 110, 115], cidNatLeTrans, 0, [1, 1, 1, 0, 0]⟩
  , ⟨[78, 97, 116, 46, 108, 116, 95, 105, 114, 114, 101, 102, 108], cidNatLtIrrefl, 0, []⟩
  , ⟨[78, 97, 116, 46, 97, 100, 100, 95, 99, 111, 109, 109], cidNatAddComm, 0, []⟩
  , ⟨[78, 97, 116, 46, 97, 100, 100, 95, 97, 115, 115, 111, 99], cidNatAddAssoc, 0, []⟩
  , ⟨[78, 97, 116, 46, 97, 100, 100, 95, 122, 101, 114, 111], cidNatAddZero, 0, []⟩
  , ⟨[78, 97, 116, 46, 122, 101, 114, 111, 95, 97, 100, 100], cidNatZeroAdd, 0, []⟩
  , ⟨bQuot, cidQuot, 1, []⟩, ⟨bQuotMk, cidQuotMk, 1, []⟩, ⟨bQuotLift, cidQuotLift, 2, []⟩, ⟨bQuotInd, cidQuotInd, 1, []⟩
  , ⟨bBool, cidBool, 0, []⟩, ⟨bBoolFalse, cidBoolFalse, 0, []⟩, ⟨bFalseShort, cidBoolFalse, 0, []⟩
  , ⟨bBoolTrue, cidBoolTrue, 0, []⟩, ⟨bTrueShort, cidBoolTrue, 0, []⟩, ⟨bBoolRec, cidBoolRec, 1, []⟩
  , ⟨bNot, cidNot, 0, []⟩, ⟨bIff, cidIff, 0, []⟩, ⟨bExists, cidExists, 1, []⟩, ⟨bExistsIntro, cidExistsIntro, 1, []⟩
  , ⟨[79, 102, 78, 97, 116], cidOfNat, 1, []⟩
  , ⟨[79, 102, 78, 97, 116, 46, 109, 107], cidOfNatMk, 1, [0, 0, 0]⟩
  , ⟨[79, 102, 78, 97, 116, 46, 111, 102, 78, 97, 116], cidOfNatOfNat, 1, [1, 0, 2]⟩
  , ⟨[65, 100, 100], cidAdd, 1, []⟩, ⟨[65, 100, 100, 46, 109, 107], cidAddMk, 1, [0, 0]⟩, ⟨[65, 100, 100, 46, 97, 100, 100], cidAddAdd, 1, [1, 2]⟩
  , ⟨[83, 117, 98], cidSub, 1, []⟩, ⟨[83, 117, 98, 46, 109, 107], cidSubMk, 1, [0, 0]⟩, ⟨[83, 117, 98, 46, 115, 117, 98], cidSubSub, 1, [1, 2]⟩
  , ⟨[77, 117, 108], cidMul, 1, []⟩, ⟨[77, 117, 108, 46, 109, 107], cidMulMk, 1, [0, 0]⟩, ⟨[77, 117, 108, 46, 109, 117, 108], cidMulMul, 1, [1, 2]⟩
  , ⟨[68, 105, 118], cidDiv, 1, []⟩, ⟨[68, 105, 118, 46, 109, 107], cidDivMk, 1, [0, 0]⟩, ⟨[68, 105, 118, 46, 100, 105, 118], cidDivDiv, 1, [1, 2]⟩
  , ⟨[78, 101, 103], cidNeg, 1, []⟩, ⟨[78, 101, 103, 46, 109, 107], cidNegMk, 1, [0, 0]⟩, ⟨[78, 101, 103, 46, 110, 101, 103], cidNegNeg, 1, [1, 2]⟩
  , ⟨[76, 84], cidLT, 1, []⟩, ⟨[76, 84, 46, 109, 107], cidLTMk, 1, [0, 0]⟩, ⟨[76, 84, 46, 108, 116], cidLTLt, 1, [1, 2]⟩
  , ⟨[76, 69], cidLE, 1, []⟩, ⟨[76, 69, 46, 109, 107], cidLEMk, 1, [0, 0]⟩, ⟨[76, 69, 46, 108, 101], cidLELe, 1, [1, 2]⟩
  , ⟨[67, 111, 101], cidCoe, 2, []⟩, ⟨[67, 111, 101, 46, 109, 107], cidCoeMk, 2, [0, 0, 0]⟩, ⟨[67, 111, 101, 46, 99, 111, 101], cidCoeCoe, 2, [1, 1, 2]⟩ ]

structure ElabSt where
  env : Env
  syms : List SymEntry
  univs : List (List Nat × Nat)
  nextCid : Nat
  nextUid : Nat
  insts : List InstEntry := []

def initElabSt : ElabSt :=
  { env := preludeEnv, syms := preludeSyms, univs := [], nextCid := 100, nextUid := 200, insts := [] }

def lookupSym (nm : List Nat) : List SymEntry → Option SymEntry
  | [] => none
  | s :: rest => if bytesEq nm s.name then some s else lookupSym nm rest

def lookupSymByCid (cid : Nat) : List SymEntry → Option SymEntry
  | [] => none
  | s :: rest => if s.cid == cid then some s else lookupSymByCid cid rest

def splitLastDotGo (cur : List Nat) (best : Option (List Nat × List Nat)) :
    List Nat → Option (List Nat × List Nat)
  | [] => best
  | b :: rest =>
    if b == 46 then
      if cur.isEmpty || rest.isEmpty then splitLastDotGo (cur ++ [b]) best rest
      else splitLastDotGo (cur ++ [b]) (some (cur, rest)) rest
    else splitLastDotGo (cur ++ [b]) best rest

def headConstCid? : Expr → Option Nat
  | .const cid _ => some cid
  | .app f _ => headConstCid? f
  | .bvar _ | .sort _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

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

def asNotWhnf? (env : Env) (e : Expr) : Option Expr :=
  match whnf 128 env e with
  | .forallE dom cod =>
    match asConst? cod with
    | some (cf, _) => if cf == cidFalse then some dom else none
    | none => none
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def asNot? (env : Env) (e : Expr) : Option Expr :=
  match asApp? e with
  | some (hd, inner) =>
    match asConst? hd with
    | some (c, _) =>
      if c == cidNot then some inner else asNotWhnf? env e
    | none => asNotWhnf? env e
  | none => asNotWhnf? env e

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
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _ | .annE _ _ | .negE _ | .hole | .explicit _
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _
  | .tacHave _ _ _ _ | .tacLet _ _ _ _ | .tacConstructor _ | .tacLeft _ | .tacRight _
  | .tacUse _ _ | .tacRefine _ _ | .tacTrivial | .tacContradiction | .tacCases _ _
  | .tacRw _ _ | .tacSimp _ _ | .tacExt _ _
  | .tacObtain _ _ _ _ | .tacRcasesPair _ _ _ _ | .tacRcasesOr _ _ _ _ _
  | .tacUnfold _ _ _ | .tacShow _ _ | .tacRwAt _ _ _
  | .tacByCases _ _ _ _ | .tacByContra _ _ | .tacPushNeg _ _
  | .tacSubst _ _ | .tacCongr _ | .tacSpecialize _ _ _
  | .tacClear _ _ | .tacExfalso _ | .tacDecision => none

def sNatLit? : SExpr → Option Nat
  | .natLit k => some k
  | .ident _ _ | .strLit _ | .prop | .type _ | .sort _ | .app _ _ | .lam _ _
  | .pi _ _ _ | .arrow _ _ | .letE _ _ _ _ | .eq _ _ | .orE _ _ | .andE _ _
  | .addE _ _ | .secAdd _ | .ifE _ _ _ | .notE _ | .neE _ _ | .iffE _ _
  | .existsE _ _ _ | .anonCtor _ _ | .projE _ _ | .subE _ _ | .mulE _ _
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _ | .annE _ _ | .negE _ | .hole | .explicit _
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _
  | .tacHave _ _ _ _ | .tacLet _ _ _ _ | .tacConstructor _ | .tacLeft _ | .tacRight _
  | .tacUse _ _ | .tacRefine _ _ | .tacTrivial | .tacContradiction | .tacCases _ _
  | .tacRw _ _ | .tacSimp _ _ | .tacExt _ _
  | .tacObtain _ _ _ _ | .tacRcasesPair _ _ _ _ | .tacRcasesOr _ _ _ _ _
  | .tacUnfold _ _ _ | .tacShow _ _ | .tacRwAt _ _ _
  | .tacByCases _ _ _ _ | .tacByContra _ _ | .tacPushNeg _ _
  | .tacSubst _ _ | .tacCongr _ | .tacSpecialize _ _ _
  | .tacClear _ _ | .tacExfalso _ | .tacDecision => none

def sApp? : SExpr → Option (SExpr × SExpr)
  | .app f a => some (f, a)
  | .ident _ _ | .natLit _ | .strLit _ | .prop | .type _ | .sort _ | .lam _ _
  | .pi _ _ _ | .arrow _ _ | .letE _ _ _ _ | .eq _ _ | .orE _ _ | .andE _ _
  | .addE _ _ | .secAdd _ | .ifE _ _ _ | .notE _ | .neE _ _ | .iffE _ _
  | .existsE _ _ _ | .anonCtor _ _ | .projE _ _ | .subE _ _ | .mulE _ _
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _ | .annE _ _ | .negE _ | .hole | .explicit _
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _
  | .tacHave _ _ _ _ | .tacLet _ _ _ _ | .tacConstructor _ | .tacLeft _ | .tacRight _
  | .tacUse _ _ | .tacRefine _ _ | .tacTrivial | .tacContradiction | .tacCases _ _
  | .tacRw _ _ | .tacSimp _ _ | .tacExt _ _
  | .tacObtain _ _ _ _ | .tacRcasesPair _ _ _ _ | .tacRcasesOr _ _ _ _ _
  | .tacUnfold _ _ _ | .tacShow _ _ | .tacRwAt _ _ _
  | .tacByCases _ _ _ _ | .tacByContra _ _ | .tacPushNeg _ _
  | .tacSubst _ _ | .tacCongr _ | .tacSpecialize _ _ _
  | .tacClear _ _ | .tacExfalso _ | .tacDecision => none

def sExplicit? : SExpr → Option SExpr
  | .explicit e => some e
  | .ident _ _ | .natLit _ | .strLit _ | .prop | .type _ | .sort _ | .app _ _ | .lam _ _
  | .pi _ _ _ | .arrow _ _ | .letE _ _ _ _ | .eq _ _ | .orE _ _ | .andE _ _
  | .addE _ _ | .secAdd _ | .ifE _ _ _ | .notE _ | .neE _ _ | .iffE _ _
  | .existsE _ _ _ | .anonCtor _ _ | .projE _ _ | .subE _ _ | .mulE _ _
  | .divE _ _ | .ltE _ _ | .leE _ _ | .prodE _ _ | .annE _ _ | .negE _ | .hole
  | .tacRfl | .tacExact _ | .tacAssumption | .tacIntro _ _ | .tacApply _ _
  | .tacHave _ _ _ _ | .tacLet _ _ _ _ | .tacConstructor _ | .tacLeft _ | .tacRight _
  | .tacUse _ _ | .tacRefine _ _ | .tacTrivial | .tacContradiction | .tacCases _ _
  | .tacRw _ _ | .tacSimp _ _ | .tacExt _ _
  | .tacObtain _ _ _ _ | .tacRcasesPair _ _ _ _ | .tacRcasesOr _ _ _ _ _
  | .tacUnfold _ _ _ | .tacShow _ _ | .tacRwAt _ _ _
  | .tacByCases _ _ _ _ | .tacByContra _ _ | .tacPushNeg _ _
  | .tacSubst _ _ | .tacCongr _ | .tacSpecialize _ _ _
  | .tacClear _ _ | .tacExfalso _ | .tacDecision => none

-- Metavariables, unification, zonking, and typeclass synthesis (0 axioms).
def mvarBase : Nat := 3000000

structure MVarEntry where
  val : Option Expr
  ty : Expr
  isInst : Bool

abbrev MVarState := List MVarEntry

def mvarGet : MVarState → Nat → Option MVarEntry
  | [], _ => none
  | e :: _rest, 0 => some e
  | _ :: rest, k + 1 => mvarGet rest k

def mvarSetLoop (idx : Nat) (v : Expr) : MVarState → MVarState
  | [] => []
  | e :: rest =>
    match idx with
    | 0 => { e with val := some v } :: rest
    | k + 1 => e :: mvarSetLoop k v rest

def mvarAlloc (mvs : MVarState) (ty : Expr) (isInst : Bool) : Expr × MVarState :=
  let mid := mvs.length
  (.const (mvarBase + mid) [], mvs ++ [{ val := none, ty := ty, isInst := isInst }])

def asMVar? : Expr → Option Nat
  | .const c _ => if c >= mvarBase then some (c - mvarBase) else none
  | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def derefMVar (fuel : Nat) (mvs : MVarState) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match asMVar? e with
    | none => e
    | some mid =>
      match mvarGet mvs mid with
      | none => e
      | some entry =>
        match entry.val with
        | none => e
        | some v => derefMVar fuel' mvs v

def hasMVar (fuel : Nat) (mvs : MVarState) (targetMid : Nat) (e : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match e with
    | .const c _ =>
      if c >= mvarBase then
        let mid := c - mvarBase
        match mvarGet mvs mid with
        | none => targetMid == 9999999 || mid == targetMid
        | some entry =>
          match entry.val with
          | none => targetMid == 9999999 || mid == targetMid
          | some v => hasMVar fuel' mvs targetMid v
      else false
    | .app f a => hasMVar fuel' mvs targetMid f || hasMVar fuel' mvs targetMid a
    | .lam t b => hasMVar fuel' mvs targetMid t || hasMVar fuel' mvs targetMid b
    | .forallE t b => hasMVar fuel' mvs targetMid t || hasMVar fuel' mvs targetMid b
    | .letE t v b => hasMVar fuel' mvs targetMid t || hasMVar fuel' mvs targetMid v || hasMVar fuel' mvs targetMid b
    | .proj _ _ x => hasMVar fuel' mvs targetMid x
    | .bvar _ | .sort _ | .lit _ => false

def zonkExpr (fuel : Nat) (mvs : MVarState) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match e with
    | .const c _ =>
      if c >= mvarBase then
        match mvarGet mvs (c - mvarBase) with
        | none => e
        | some entry =>
          match entry.val with
          | none => e
          | some v => zonkExpr fuel' mvs v
      else e
    | .app f a => .app (zonkExpr fuel' mvs f) (zonkExpr fuel' mvs a)
    | .lam t b => .lam (zonkExpr fuel' mvs t) (zonkExpr fuel' mvs b)
    | .forallE t b => .forallE (zonkExpr fuel' mvs t) (zonkExpr fuel' mvs b)
    | .letE t v b => .letE (zonkExpr fuel' mvs t) (zonkExpr fuel' mvs v) (zonkExpr fuel' mvs b)
    | .proj s i x => .proj s i (zonkExpr fuel' mvs x)
    | .bvar _ | .sort _ | .lit _ => e

def asLam? : Expr → Option (Expr × Expr)
  | .lam t b => some (t, b)
  | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
  | .forallE _ _ => none | .letE _ _ _ => none | .lit _ => none | .proj _ _ _ => none

def asProj? : Expr → Option (Nat × Nat × Expr)
  | .proj s i x => some (s, i, x)
  | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
  | .lam _ _ => none | .forallE _ _ => none | .letE _ _ _ => none | .lit _ => none

def levelEqb : Level → Level → Bool
  | .zero, .zero => true
  | .zero, .succ _ | .zero, .max _ _ | .zero, .imax _ _ | .zero, .param _ => false
  | .succ a, .succ b => levelEqb a b
  | .succ _, .zero | .succ _, .max _ _ | .succ _, .imax _ _ | .succ _, .param _ => false
  | .max a1 a2, .max b1 b2 => levelEqb a1 b1 && levelEqb a2 b2
  | .max _ _, .zero | .max _ _, .succ _ | .max _ _, .imax _ _ | .max _ _, .param _ => false
  | .imax a1 a2, .imax b1 b2 => levelEqb a1 b1 && levelEqb a2 b2
  | .imax _ _, .zero | .imax _ _, .succ _ | .imax _ _, .max _ _ | .imax _ _, .param _ => false
  | .param a, .param b => a == b
  | .param _, .zero | .param _, .succ _ | .param _, .max _ _ | .param _, .imax _ _ => false

def levelListEqb : List Level → List Level → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: ar, b :: br => levelEqb a b && levelListEqb ar br

def exprEqb : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .bvar _, .sort _ | .bvar _, .const _ _ | .bvar _, .app _ _ | .bvar _, .lam _ _
  | .bvar _, .forallE _ _ | .bvar _, .letE _ _ _ | .bvar _, .lit _ | .bvar _, .proj _ _ _ => false
  | .sort u, .sort v => levelEqb u v
  | .sort _, .bvar _ | .sort _, .const _ _ | .sort _, .app _ _ | .sort _, .lam _ _
  | .sort _, .forallE _ _ | .sort _, .letE _ _ _ | .sort _, .lit _ | .sort _, .proj _ _ _ => false
  | .const c1 us1, .const c2 us2 => c1 == c2 && levelListEqb us1 us2
  | .const _ _, .bvar _ | .const _ _, .sort _ | .const _ _, .app _ _ | .const _ _, .lam _ _
  | .const _ _, .forallE _ _ | .const _ _, .letE _ _ _ | .const _ _, .lit _ | .const _ _, .proj _ _ _ => false
  | .app f1 a1, .app f2 a2 => exprEqb f1 f2 && exprEqb a1 a2
  | .app _ _, .bvar _ | .app _ _, .sort _ | .app _ _, .const _ _ | .app _ _, .lam _ _
  | .app _ _, .forallE _ _ | .app _ _, .letE _ _ _ | .app _ _, .lit _ | .app _ _, .proj _ _ _ => false
  | .lam t1 b1, .lam t2 b2 => exprEqb t1 t2 && exprEqb b1 b2
  | .lam _ _, .bvar _ | .lam _ _, .sort _ | .lam _ _, .const _ _ | .lam _ _, .app _ _
  | .lam _ _, .forallE _ _ | .lam _ _, .letE _ _ _ | .lam _ _, .lit _ | .lam _ _, .proj _ _ _ => false
  | .forallE t1 b1, .forallE t2 b2 => exprEqb t1 t2 && exprEqb b1 b2
  | .forallE _ _, .bvar _ | .forallE _ _, .sort _ | .forallE _ _, .const _ _ | .forallE _ _, .app _ _
  | .forallE _ _, .lam _ _ | .forallE _ _, .letE _ _ _ | .forallE _ _, .lit _ | .forallE _ _, .proj _ _ _ => false
  | .letE t1 v1 b1, .letE t2 v2 b2 => exprEqb t1 t2 && exprEqb v1 v2 && exprEqb b1 b2
  | .letE _ _ _, .bvar _ | .letE _ _ _, .sort _ | .letE _ _ _, .const _ _ | .letE _ _ _, .app _ _
  | .letE _ _ _, .lam _ _ | .letE _ _ _, .forallE _ _ | .letE _ _ _, .lit _ | .letE _ _ _, .proj _ _ _ => false
  | .lit l1, .lit l2 => Literal.eqb l1 l2
  | .lit _, .bvar _ | .lit _, .sort _ | .lit _, .const _ _ | .lit _, .app _ _
  | .lit _, .lam _ _ | .lit _, .forallE _ _ | .lit _, .letE _ _ _ | .lit _, .proj _ _ _ => false
  | .proj s1 i1 e1, .proj s2 i2 e2 => s1 == s2 && i1 == i2 && exprEqb e1 e2
  | .proj _ _ _, .bvar _ | .proj _ _ _, .sort _ | .proj _ _ _, .const _ _ | .proj _ _ _, .app _ _
  | .proj _ _ _, .lam _ _ | .proj _ _ _, .forallE _ _ | .proj _ _ _, .letE _ _ _ | .proj _ _ _, .lit _ => false

def unifyExpr (fuel : Nat) (env : Env) (mvs : MVarState) (e1 e2 : Expr) : Option MVarState :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let d1 := derefMVar 16 mvs e1
    let d2 := derefMVar 16 mvs e2
    if exprEqb d1 d2 then some mvs
    else
      match asMVar? d1 with
      | some m1 =>
        if hasMVar 32 mvs m1 d2 then none
        else some (mvarSetLoop m1 d2 mvs)
      | none =>
        match asMVar? d2 with
        | some m2 =>
          if hasMVar 32 mvs m2 d1 then none
          else some (mvarSetLoop m2 d1 mvs)
        | none =>
          let whnfOrDefEq : Option MVarState :=
            let w1 := whnf 32 env d1
            let w2 := whnf 32 env d2
            if !exprEqb w1 d1 || !exprEqb w2 d2 then unifyExpr fuel' env mvs w1 w2
            else if isDefEq 64 env d1 d2 then some mvs else none
          match asApp? d1 with
          | some p1 =>
            match asApp? d2 with
            | some p2 =>
              match unifyExpr fuel' env mvs p1.1 p2.1 with
              | some mvs1 => unifyExpr fuel' env mvs1 p1.2 p2.2
              | none => whnfOrDefEq
            | none => whnfOrDefEq
          | none =>
            match asLam? d1 with
            | some p1 =>
              match asLam? d2 with
              | some p2 =>
                match unifyExpr fuel' env mvs p1.1 p2.1 with
                | some mvs1 => unifyExpr fuel' env mvs1 p1.2 p2.2
                | none => none
              | none => whnfOrDefEq
            | none =>
              match asForall? d1 with
              | some p1 =>
                match asForall? d2 with
                | some p2 =>
                  match unifyExpr fuel' env mvs p1.1 p2.1 with
                  | some mvs1 => unifyExpr fuel' env mvs1 p1.2 p2.2
                  | none => none
                | none => whnfOrDefEq
              | none =>
                match asProj? d1 with
                | some p1 =>
                  match asProj? d2 with
                  | some p2 =>
                    if p1.1 == p2.1 && p1.2.1 == p2.2.1 then unifyExpr fuel' env mvs p1.2.2 p2.2.2 else none
                  | none => whnfOrDefEq
                | none => whnfOrDefEq

def headConstId? (env : Env) (e : Expr) : Option Nat :=
  let (hd, _) := getAppFnArgs (whnf 32 env e)
  match hd with
  | .const c _ => some c
  | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def synthSearchCtx (env : Env) (mvs : MVarState) (goalTy : Expr) (idx : Nat) : List Expr → Option (Expr × MVarState)
  | [] => none
  | ty :: rest =>
    let tyLifted := Expr.lift (idx + 1) 0 ty
    match unifyExpr 64 env mvs tyLifted goalTy with
    | some mvs' => some (.bvar idx, mvs')
    | none => synthSearchCtx env mvs goalTy (idx + 1) rest

def instApplyBinders (fuel : Nat) (env : Env) (mvs : MVarState) (bis : List Nat)
    (curTerm curTy : Expr) (pending : List (Expr × Expr)) : Option (Expr × Expr × List (Expr × Expr) × MVarState) :=
  match fuel with
  | 0 => some (curTerm, curTy, pending.reverse, mvs)
  | fuel' + 1 =>
    match bis with
    | [] => some (curTerm, curTy, pending.reverse, mvs)
    | bi :: brest =>
      match asForall? (whnf 64 env curTy) with
      | none => none
      | some (dom, cod) =>
        let (mv, mvs') := mvarAlloc mvs dom (bi == 2)
        let pending' := if bi == 2 then (mv, dom) :: pending else pending
        let nextTy := Expr.instantiate mv 0 cod
        instApplyBinders fuel' env mvs' brest (.app curTerm mv) nextTy pending'

mutual
  def synthInstList (fuel : Nat) (st : ElabSt) (ctx : List Expr) (mvs : MVarState) (goalTy : Expr)
      (goalHead? : Option Nat) (ies : List InstEntry) : Option (Expr × MVarState) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match ies with
      | [] => none
      | ie :: rest =>
        let matchesHead := match goalHead? with
          | none => true
          | some gh => ie.headCid == gh
        if !matchesHead then
          synthInstList fuel' st ctx mvs goalTy goalHead? rest
        else
          let instHead : Expr := .const ie.cid (List.replicate ie.numUnivs .zero)
          match instApplyBinders ie.bInfos.length st.env mvs ie.bInfos instHead ie.type [] with
          | none => synthInstList fuel' st ctx mvs goalTy goalHead? rest
          | some (appTerm, resTy, subGoals, mvs1) =>
            match unifyExpr 64 st.env mvs1 resTy goalTy with
            | none => synthInstList fuel' st ctx mvs goalTy goalHead? rest
            | some mvs2 =>
              match synthSubGoals fuel' st ctx mvs2 subGoals with
              | some mvs3 => some (zonkExpr 32 mvs3 appTerm, mvs3)
              | none => synthInstList fuel' st ctx mvs goalTy goalHead? rest

  def synthSubGoals (fuel : Nat) (st : ElabSt) (ctx : List Expr) (mvs : MVarState)
      (gs : List (Expr × Expr)) : Option MVarState :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match gs with
      | [] => some mvs
      | p :: rest =>
        let gty := zonkExpr 32 mvs p.2
        match synthInstance fuel' st ctx mvs gty with
        | none => none
        | some (sol, mvs1) =>
          match unifyExpr 64 st.env mvs1 p.1 sol with
          | none => none
          | some mvs2 => synthSubGoals fuel' st ctx mvs2 rest

  def synthInstance (fuel : Nat) (st : ElabSt) (ctx : List Expr) (mvs : MVarState) (goalTy : Expr) :
      Option (Expr × MVarState) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let gty := zonkExpr 32 mvs goalTy
      match synthSearchCtx st.env mvs gty 0 ctx with
      | some res => some res
      | none => synthInstList fuel' st ctx mvs gty (headConstId? st.env gty) st.insts
end

def addNCons : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => .app (.const cidNatSucc []) (addNCons n e)

def resolvePendingInstsLoop (idx : Nat) (fuel : Nat) (st : ElabSt) (ctx : List Expr) (mvs : MVarState) : Option MVarState :=
  match fuel with
  | 0 => some mvs
  | fuel' + 1 =>
    match mvarGet mvs idx with
    | none => some mvs
    | some entry =>
      if entry.isInst then
        match entry.val with
        | some _ => resolvePendingInstsLoop (idx + 1) fuel' st ctx mvs
        | none =>
          match synthInstance 32 st ctx mvs entry.ty with
          | none => none
          | some (sol, mvs1) =>
            resolvePendingInstsLoop (idx + 1) fuel' st ctx (mvarSetLoop idx sol mvs1)
      else resolvePendingInstsLoop (idx + 1) fuel' st ctx mvs

def inferExprType (fuel : Nat) (env : Env) (ctx : List Expr) (mvs : MVarState) (e : Expr) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let ez := derefMVar 16 mvs e
    match ez with
    | .bvar idx =>
      match listGetOpt ctx idx with
      | some ty => some (Expr.lift (idx + 1) 0 ty)
      | none => none
    | .sort l => some (.sort (.succ l))
    | .lit (.natVal _) => some kNat
    | .lit (.strVal _) => some (.const cidString [])
    | .const c ls =>
      if c >= mvarBase then
        match mvarGet mvs (c - mvarBase) with
        | some entry => some (zonkExpr 16 mvs entry.ty)
        | none => none
      else
        match inferType 128 env ctx (.const c ls) with
        | .ok t => some t
        | .error _ => none
    | .app f a => do
      let tf ← inferExprType fuel' env ctx mvs f
      let (_, cod) ← asForall? (whnf 64 env tf)
      pure (Expr.instantiate a 0 cod)
    | .lam t b => do
      let tb ← inferExprType fuel' env (t :: ctx) mvs b
      pure (.forallE t tb)
    | .forallE _ _ | .letE _ _ _ | .proj _ _ _ =>
      match inferType 128 env ctx (zonkExpr 16 mvs ez) with
      | .ok t => some t
      | .error _ => none

/-- Use an inferred field type to constrain holes in a constructor parameter.
    This step supplies hints only. The kernel checks every field of the result. -/
def constrainCtorField (env : Env) (ctx : List Expr) (mvs : MVarState)
    (expected field : Expr) : MVarState :=
  if hasMVar 512 mvs 9999999 expected then
    match inferExprType 512 env ctx mvs field with
    | some ty => (unifyExpr 512 env mvs expected ty).getD mvs
    | none => mvs
  else mvs

/-- Choose the first alternative that supplies a proof for the current goal. -/
def firstProof {α : Type} (valid : α → Bool) : List (Option α) → Option α
  | [] => none
  | none :: rest => firstProof valid rest
  | some term :: rest =>
    if valid term then some term else firstProof valid rest

def collectSAppSpine (fuel : Nat) (e : SExpr) (acc : List SExpr) : SExpr × List SExpr :=
  match fuel with
  | 0 => (e, acc)
  | fuel' + 1 =>
    match sApp? e with
    | some (f, a) => collectSAppSpine fuel' f (a :: acc)
    | none => (e, acc)

def hasImplicitBi : List Nat → Bool
  | [] => false
  | bi :: rest => (bi != 0) || hasImplicitBi rest

def findAssumption (env : Env) (ctx : List Expr) (exp : Expr) (idx : Nat) : List Expr → Option Expr
  | [] => none
  | ty :: rest =>
    if isDefEq 128 env (Expr.lift (idx + 1) 0 ty) exp then some (.bvar idx)
    else findAssumption env ctx exp (idx + 1) rest

def replaceExpr (fuel : Nat) (pat repl target : Expr) : Expr :=
  match fuel with
  | 0 => target
  | fuel' + 1 =>
    if exprEqb target pat then repl
    else
      match target with
      | .app f a => .app (replaceExpr fuel' pat repl f) (replaceExpr fuel' pat repl a)
      | .lam t b => .lam (replaceExpr fuel' pat repl t) (replaceExpr fuel' (Expr.lift 1 0 pat) (Expr.lift 1 0 repl) b)
      | .forallE t b => .forallE (replaceExpr fuel' pat repl t) (replaceExpr fuel' (Expr.lift 1 0 pat) (Expr.lift 1 0 repl) b)
      | .letE t v b => .letE (replaceExpr fuel' pat repl t) (replaceExpr fuel' pat repl v) (replaceExpr fuel' (Expr.lift 1 0 pat) (Expr.lift 1 0 repl) b)
      | .proj s i e => .proj s i (replaceExpr fuel' pat repl e)
      | .bvar _ | .sort _ | .const _ _ | .lit _ => target

def tacFindFalse (env : Env) (idx : Nat) : List Expr → Option Expr
  | [] => none
  | ty :: rest =>
    let tyL := Expr.lift (idx + 1) 0 ty
    match asConst? (whnf 32 env tyL) with
    | some (c, _) => if c == cidFalse then some (.bvar idx) else tacFindFalse env (idx + 1) rest
    | none => tacFindFalse env (idx + 1) rest

def tacFindContra (env : Env) (ctx : List Expr) (idx : Nat) : List Expr → Option Expr
  | [] => none
  | ty :: rest =>
    let tyL := Expr.lift (idx + 1) 0 ty
    match asForall? (whnf 32 env tyL) with
    | some (dom, cod) =>
      match asConst? (whnf 32 env cod) with
      | some (c, _) =>
        if c == cidFalse then
          match findAssumption env ctx dom 0 ctx with
          | some h2 => some (.app (.bvar idx) h2)
          | none => tacFindContra env ctx (idx + 1) rest
        else tacFindContra env ctx (idx + 1) rest
      | none => tacFindContra env ctx (idx + 1) rest
    | none => tacFindContra env ctx (idx + 1) rest

def listMaskAt (idx : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs =>
    match idx with
    | 0 => [] :: xs
    | k + 1 => x :: listMaskAt k xs

def unwrapNatBinary (cidTarget : Nat) (env : Env) (e : Expr) : Option (Expr × Expr) := do
  let (f1, b) ← asApp? (whnf 64 env e)
  let (hd, a) ← asApp? f1
  let (c, _) ← asConst? hd
  if c == cidTarget then some (a, b) else none

def findEqProof (env : Env) (ctx : List Expr) (a b : Expr) (idx : Nat) : List Expr → Option Expr
  | [] => none
  | ty :: rest =>
    let tyL := Expr.lift (idx + 1) 0 ty
    match unwrapEq env ctx tyL with
    | some (u, α, l, r) =>
      if isDefEq 64 env l a && isDefEq 64 env r b then some (.bvar idx)
      else if isDefEq 64 env l b && isDefEq 64 env r a then
        some (.app (.app (.app (.app (.const cidEqSymm [u]) α) l) r) (.bvar idx))
      else findEqProof env ctx a b (idx + 1) rest
    | none => findEqProof env ctx a b (idx + 1) rest

def findLeSecond (env : Env) (a m1 b : Expr) (i1 i2 : Nat) : List Expr → Option Expr
  | [] => none
  | ty2 :: rest2 =>
    let ty2L := Expr.lift (i2 + 1) 0 ty2
    match unwrapNatBinary cidNatLe env ty2L with
    | some (l2, r2) =>
      if isDefEq 64 env l2 m1 && isDefEq 64 env r2 b then
        some (.app (.app (.app (.app (.app (.const cidNatLeTrans []) a) m1) b) (.bvar i1)) (.bvar i2))
      else findLeSecond env a m1 b i1 (i2 + 1) rest2
    | none => findLeSecond env a m1 b i1 (i2 + 1) rest2

def findLeTransProof (env : Env) (ctx : List Expr) (a b : Expr) (i1 : Nat) : List Expr → Option Expr
  | [] => none
  | ty1 :: rest1 =>
    let ty1L := Expr.lift (i1 + 1) 0 ty1
    let hit? : Option Expr :=
      match unwrapNatBinary cidNatLe env ty1L with
      | some (l1, m1) =>
        if isDefEq 64 env l1 a then findLeSecond env a m1 b i1 0 ctx else none
      | none => none
    match hit? with
    | some res => some res
    | none => findLeTransProof env ctx a b (i1 + 1) rest1

def findEqSecond (env : Env) (ctx : List Expr) (u : Level) (α a m1 b : Expr) (i1 i2 : Nat) : List Expr → Option Expr
  | [] => none
  | ty2 :: rest2 =>
    let ty2L := Expr.lift (i2 + 1) 0 ty2
    match unwrapEq env ctx ty2L with
    | some (_, _, l2, r2) =>
      if isDefEq 64 env l2 m1 && isDefEq 64 env r2 b then
        some (.app (.app (.app (.app (.app (.app (.const cidEqTrans [u]) α) a) m1) b) (.bvar i1)) (.bvar i2))
      else findEqSecond env ctx u α a m1 b i1 (i2 + 1) rest2
    | none => findEqSecond env ctx u α a m1 b i1 (i2 + 1) rest2

def findEqTransProof (env : Env) (ctx : List Expr) (u : Level) (α a b : Expr) (i1 : Nat) : List Expr → Option Expr
  | [] => none
  | ty1 :: rest1 =>
    let ty1L := Expr.lift (i1 + 1) 0 ty1
    let hit? : Option Expr :=
      match unwrapEq env ctx ty1L with
      | some (_, _, l1, m1) =>
        if isDefEq 64 env l1 a then findEqSecond env ctx u α a m1 b i1 0 ctx else none
      | none => none
    match hit? with
    | some res => some res
    | none => findEqTransProof env ctx u α a b (i1 + 1) rest1

def findLtIrreflFalse (env : Env) (idx : Nat) : List Expr → Option Expr
  | [] => none
  | ty :: rest =>
    let tyL := Expr.lift (idx + 1) 0 ty
    match unwrapNatBinary cidNatLt env tyL with
    | some (a, b) =>
      if isDefEq 64 env a b then some (.app (.app (.const cidNatLtIrrefl []) a) (.bvar idx))
      else findLtIrreflFalse env (idx + 1) rest
    | none => findLtIrreflFalse env (idx + 1) rest

def tacFindCaseArm (cnm : List Nat) : List (List Nat × List (List Nat) × SExpr) → Option (List (List Nat) × SExpr)
  | [] => none
  | arm :: rest => if bytesEq arm.1 cnm then some (arm.2.1, arm.2.2) else tacFindCaseArm cnm rest

def tacTrivialBody (env : Env) (ctx : List Expr) (exp : Expr) : Option Expr :=
  let w := whnf 128 env exp
  let trueRes? : Option Expr :=
    match asConst? w with
    | some (c, _) => if c == cidTrue then some (.const cidTrueIntro []) else none
    | none => none
  match trueRes? with
  | some r => some r
  | none =>
    match unwrapEq env ctx w with
    | some (u, α, a, b) =>
      if isDefEq 128 env a b then some (.app (.app (.const cidRfl [u]) α) a)
      else findAssumption env ctx exp 0 ctx
    | none =>
      match findAssumption env ctx exp 0 ctx with
      | some r => some r
      | none =>
        match tacFindFalse env 0 ctx with
        | some hf =>
          match sortLevelOfType env ctx exp with
          | some u => some (.app (.app (.const cidFalseElim [u]) exp) hf)
          | none => none
        | none => none

def tacDecisionBody (env : Env) (ctx : List Expr) (exp : Expr) : Option Expr :=
  match tacTrivialBody env ctx exp with
  | some r => some r
  | none =>
    let w := whnf 128 env exp
    match tacFindContra env ctx 0 ctx with
    | some hc =>
      match sortLevelOfType env ctx exp with
      | some u => some (.app (.app (.const cidFalseElim [u]) exp) hc)
      | none => none
    | none =>
      match findLtIrreflFalse env 0 ctx with
      | some hlt =>
        match sortLevelOfType env ctx exp with
        | some u => some (.app (.app (.const cidFalseElim [u]) exp) hlt)
        | none => none
      | none =>
        match unwrapNatBinary cidNatLe env w with
        | some (a, b) =>
          if isDefEq 64 env a b then some (.app (.const cidNatLeRefl []) a)
          else findLeTransProof env ctx a b 0 ctx
        | none =>
          match unwrapEq env ctx w with
          | some (u, α, a, b) =>
            match findEqProof env ctx a b 0 ctx with
            | some r => some r
            | none =>
              match findEqTransProof env ctx u α a b 0 ctx with
              | some r => some r
              | none =>
                match unwrapNatBinary cidNatAdd env a with
                | some (a1, a2) =>
                  match unwrapNatBinary cidNatAdd env b with
                  | some (b1, b2) =>
                    if isDefEq 64 env a1 b2 && isDefEq 64 env a2 b1 then
                      some (.app (.app (.const cidNatAddComm []) a1) a2)
                    else
                      match unwrapNatBinary cidNatAdd env a1 with
                      | some (x, y) =>
                        match unwrapNatBinary cidNatAdd env b2 with
                        | some (y', z) =>
                          if isDefEq 64 env x b1 && isDefEq 64 env y y' && isDefEq 64 env a2 z then
                            some (.app (.app (.app (.const cidNatAddAssoc []) x) y) z)
                          else none
                        | none => none
                      | none => none
                  | none =>
                    if isDefEq 64 env a2 (.const cidNatZero []) && isDefEq 64 env a1 b then
                      some (.app (.const cidNatAddZero []) a1)
                    else if isDefEq 64 env a1 (.const cidNatZero []) && isDefEq 64 env a2 b then
                      some (.app (.const cidNatZeroAdd []) a2)
                    else none
                | none => none
          | none => none

mutual
def elabPiList (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (ns : List (List Nat)) (ty body : SExpr) (loc : List (List Nat)) (cx : List Expr)
    (mvs : MVarState) : Option (Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ns with
    | [] => elabExprM fuel' st us loc cx none body mvs
    | n :: rest => do
      let (kty, mvs1) ← elabExprM fuel' st us loc cx none ty mvs
      let (kbody, mvs2) ← elabPiList fuel' st us rest ty body (n :: loc) (kty :: cx) mvs1
      pure (.forallE kty kbody, mvs2)

def elabLamList (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (bs : List (List Nat × Option SExpr)) (body : SExpr)
    (loc : List (List Nat)) (cx : List Expr) (curExp : Option Expr)
    (mvs : MVarState) : Option (Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match bs with
    | [] => elabExprM fuel' st us loc cx curExp body mvs
    | p :: rest =>
      let nm := p.1
      let tyOpt := p.2
      let (domTyOpt, nextExp, mvs1) :=
        match tyOpt with
        | some sty =>
          match elabExprM fuel' st us loc cx none sty mvs with
          | some (t, mvs') =>
            let nexp := match curExp with
              | some ce => (asForall? (whnf 128 st.env ce)).map Prod.snd
              | none => none
            (some t, nexp, mvs')
          | none => (none, none, mvs)
        | none =>
          match curExp with
          | some ce =>
            match asForall? (whnf 128 st.env ce) with
            | some (dom, cod) => (some dom, some cod, mvs)
            | none => (none, none, mvs)
          | none => (none, none, mvs)
      match domTyOpt with
      | none => none
      | some domTy => do
        let (kb, mvs2) ← elabLamList fuel' st us rest body (nm :: loc) (domTy :: cx) nextExp mvs1
        pure (.lam domTy kb, mvs2)

def elabAppWithImplicits (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (loc : List (List Nat)) (cx : List Expr)
    (curTerm curTy : Expr) (bis : List Nat) (args : List SExpr)
    (mvs : MVarState) : Option (Expr × Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match bis with
    | [] =>
      match args with
      | [] => some (curTerm, curTy, mvs)
      | a :: arest => do
        let (dom, cod) ← asForall? (whnf 64 st.env curTy)
        let (ka, mvs1) ← elabExprM fuel' st us loc cx (some dom) a mvs
        let aty ← inferExprType 32 st.env cx mvs1 ka
        let mvs2 ← unifyExpr 64 st.env mvs1 aty dom
        elabAppWithImplicits fuel' st us loc cx (.app curTerm ka) (Expr.instantiate ka 0 cod) [] arest mvs2
    | bi :: brest =>
      if bi == 1 || bi == 2 then
        match asForall? (whnf 64 st.env curTy) with
        | none =>
          match args with
          | [] => some (curTerm, curTy, mvs)
          | _ :: _ => none
        | some (dom, cod) =>
          let (mv, mvs1) := mvarAlloc mvs dom (bi == 2)
          elabAppWithImplicits fuel' st us loc cx (.app curTerm mv) (Expr.instantiate mv 0 cod) brest args mvs1
      else
        match args with
        | [] => some (curTerm, curTy, mvs)
        | a :: arest => do
          let (dom, cod) ← asForall? (whnf 64 st.env curTy)
          let (ka, mvs1) ← elabExprM fuel' st us loc cx (some dom) a mvs
          let aty ← inferExprType 32 st.env cx mvs1 ka
          let mvs2 ← unifyExpr 64 st.env mvs1 aty dom
          elabAppWithImplicits fuel' st us loc cx (.app curTerm ka) (Expr.instantiate ka 0 cod) brest arest mvs2

def elabExprM (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (expOpt : Option Expr) (se : SExpr)
    (mvs : MVarState) : Option (Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match se with
    | .prop => some (kProp, mvs)
    | .sort sl => (elabLevel us sl).map (fun l => (.sort l, mvs))
    | .type none => some (kType0, mvs)
    | .type (some sl) => (elabLevel us sl).map (fun l => (.sort (.succ l), mvs))
    | .natLit n =>
      match expOpt with
      | none => some (.lit (.natVal n), mvs)
      | some exp =>
        let w := whnf 128 st.env (zonkExpr 32 mvs exp)
        match headConstCid? w with
        | some cid =>
          if cid == cidNat || cid >= mvarBase then some (.lit (.natVal n), mvs)
          else
            match sortLevelOfType st.env ctx w with
            | none => some (.lit (.natVal n), mvs)
            | some su =>
              match peelSucc? su with
              | none => some (.lit (.natVal n), mvs)
              | some u =>
                let goalTy := Expr.app (.app (.const cidOfNat [u]) w) (.lit (.natVal n))
                match synthInstance 16 st ctx mvs goalTy with
                | some (inst, mvs1) =>
                  some (.app (.app (.app (.const cidOfNatOfNat [u]) w) (.lit (.natVal n))) inst, mvs1)
                | none => some (.lit (.natVal n), mvs)
        | none =>
          match sortLevelOfType st.env ctx w with
          | none => some (.lit (.natVal n), mvs)
          | some su =>
            match peelSucc? su with
            | none => some (.lit (.natVal n), mvs)
            | some u =>
              let goalTy := Expr.app (.app (.const cidOfNat [u]) w) (.lit (.natVal n))
              match synthInstance 16 st ctx mvs goalTy with
              | some (inst, mvs1) =>
                some (.app (.app (.app (.const cidOfNatOfNat [u]) w) (.lit (.natVal n))) inst, mvs1)
              | none => some (.lit (.natVal n), mvs)
    | .strLit s => some (.lit (.strVal s), mvs)
    | .hole =>
      let hty := match expOpt with | some t => t | none => kType0
      some (mvarAlloc mvs hty false)
    | .explicit inner =>
      match sIdent? inner with
      | some (nm, lvs) =>
        match lookupLocal nm 0 locals with
        | some idx => some (.bvar idx, mvs)
        | none =>
          match lookupSym nm st.syms with
          | none => none
          | some sym =>
            if sym.cid == cidRfl then
              match expOpt with
              | some exp => do
                let (u, α, a, _) ← unwrapEq st.env ctx exp
                pure (.app (.app (.const cidRfl [u]) α) a, mvs)
              | none => none
            else if lvs.isEmpty && sym.numUnivs > 0 then
              let defU :=
                if sym.cid == cidCoe || sym.cid == cidCoeMk || sym.cid == cidCoeCoe then
                  Level.succ .zero
                else
                  .zero
              some (.const sym.cid (List.replicate sym.numUnivs defU), mvs)
            else do
              let klvs ← lvs.mapM (elabLevel us)
              if klvs.length != sym.numUnivs then none else some (.const sym.cid klvs, mvs)
      | none => elabExprM fuel' st us locals ctx expOpt inner mvs
    | .secAdd n =>
      some (.lam kNat (addNCons n (.bvar 0)), mvs)
    | .ifE c t e => do
      let (kc, mvs1) ← elabExprM fuel' st us locals ctx (some (.const cidBool [])) c mvs
      let (kt, mvs2) ← elabExprM fuel' st us locals ctx expOpt t mvs1
      let (ke, mvs3) ← elabExprM fuel' st us locals ctx expOpt e mvs2
      let ty ← match expOpt with
        | some ex => some ex
        | none => inferExprType 32 st.env ctx mvs3 kt
      let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs3 ty)
      let mot := Expr.lam (.const cidBool []) (Expr.lift 1 0 ty)
      pure (.app (.app (.app (.app (.const cidBoolRec [u]) mot) ke) kt) kc, mvs3)
    | .tacRfl =>
      match expOpt with
      | some exp => do
        let (u, α, a, _) ← unwrapEq st.env ctx (zonkExpr 32 mvs exp)
        pure (.app (.app (.const cidRfl [u]) α) a, mvs)
      | none => none
    | .tacExact e =>
      elabExprM fuel' st us locals ctx expOpt e mvs
    | .tacAssumption =>
      match expOpt with
      | some exp =>
        match findAssumption st.env ctx (zonkExpr 32 mvs exp) 0 ctx with
        | some res => some (res, mvs)
        | none => none
      | none => none
    | .tacIntro nm body =>
      match expOpt with
      | some exp => do
        let (dom, cod) ← asForall? (whnf 128 st.env (zonkExpr 32 mvs exp))
        let (kb, mvs1) ← elabExprM fuel' st us (nm :: locals) (dom :: ctx) (some cod) body mvs
        pure (.lam dom kb, mvs1)
      | none => none
    | .tacApply f subOpt =>
      match expOpt with
      | some exp => do
        let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
        let fty ← inferExprType 32 st.env ctx mvs1 kf
        if isDefEq 128 st.env (zonkExpr 32 mvs1 fty) (zonkExpr 32 mvs1 exp) then pure (kf, mvs1)
        else
          let (dom, _) ← asForall? (whnf 128 st.env fty)
          let sub ← subOpt
          let (ksub, mvs2) ← elabExprM fuel' st us locals ctx (some dom) sub mvs1
          pure (.app kf ksub, mvs2)
      | none => none
    | .tacHave nm tyS valS bodyS =>
      match expOpt with
      | some exp => do
        let (kty, mvs1) ← elabExprM fuel' st us locals ctx none tyS mvs
        let (kval, mvs2) ← elabExprM fuel' st us locals ctx (some kty) valS mvs1
        let (kbody, mvs3) ← elabExprM fuel' st us (nm :: locals) (kty :: ctx) (some (Expr.lift 1 0 exp)) bodyS mvs2
        pure (.app (.lam kty kbody) kval, mvs3)
      | none => none
    | .tacLet nm tyOpt valS bodyS =>
      match expOpt with
      | some exp => do
        let (kty, mvs1) ← match tyOpt with
          | some t => elabExprM fuel' st us locals ctx none t mvs
          | none => do
            let (kv, mvs') ← elabExprM fuel' st us locals ctx none valS mvs
            let t ← inferExprType 32 st.env ctx mvs' kv
            pure (t, mvs')
        let (kval, mvs2) ← elabExprM fuel' st us locals ctx (some kty) valS mvs1
        let (kbody, mvs3) ← elabExprM fuel' st us (nm :: locals) (kty :: ctx) (some (Expr.lift 1 0 exp)) bodyS mvs2
        pure (.letE kty kval kbody, mvs3)
      | none => none
    | .tacTrivial =>
      match expOpt with
      | some exp =>
        match tacTrivialBody st.env ctx (zonkExpr 32 mvs exp) with
        | some res => some (res, mvs)
        | none => none
      | none => none
    | .tacContradiction =>
      match expOpt with
      | some exp =>
        let zexp := zonkExpr 32 mvs exp
        match sortLevelOfType st.env ctx zexp with
        | none => none
        | some u =>
          match tacFindFalse st.env 0 ctx with
          | some hf => some (.app (.app (.const cidFalseElim [u]) zexp) hf, mvs)
          | none =>
            match tacFindContra st.env ctx 0 ctx with
            | some hc => some (.app (.app (.const cidFalseElim [u]) zexp) hc, mvs)
            | none => none
      | none => none
    | .tacLeft sub =>
      match expOpt with
      | some exp => do
        let (a, b) ← unwrapOr st.env ctx (zonkExpr 32 mvs exp)
        let (ks, mvs1) ← elabExprM fuel' st us locals ctx (some a) sub mvs
        pure (.app (.app (.app (.const cidOrInl []) a) b) ks, mvs1)
      | none => none
    | .tacRight sub =>
      match expOpt with
      | some exp => do
        let (a, b) ← unwrapOr st.env ctx (zonkExpr 32 mvs exp)
        let (ks, mvs1) ← elabExprM fuel' st us locals ctx (some b) sub mvs
        pure (.app (.app (.app (.const cidOrInr []) a) b) ks, mvs1)
      | none => none
    | .tacUse wS subOpt =>
      match expOpt with
      | some exp => do
        let (u, α, p) ← unwrapExists st.env ctx (zonkExpr 32 mvs exp)
        let (kw, mvs1) ← elabExprM fuel' st us locals ctx (some α) wS mvs
        let subGoal := Expr.app p kw
        let (ks, mvs2) ← match subOpt with
          | some sub => elabExprM fuel' st us locals ctx (some subGoal) sub mvs1
          | none =>
            match tacTrivialBody st.env ctx (zonkExpr 32 mvs1 subGoal) with
            | some r => some (r, mvs1)
            | none => none
        pure (.app (.app (.app (.app (.const cidExistsIntro [u]) α) p) kw) ks, mvs2)
      | none => none
    | .tacConstructor subs =>
      match expOpt with
      | some exp =>
        let w := whnf 128 st.env (zonkExpr 32 mvs exp)
        match asConst? w with
        | some (c, _) =>
          if c == cidTrue then some (.const cidTrueIntro [], mvs)
          else none
        | none =>
          match unwrapAnd st.env ctx w with
          | some (a, b) =>
            match subs with
            | s0 :: r1 =>
              match r1 with
              | s1 :: _ => do
                let (ka, mvs1) ← elabExprM fuel' st us locals ctx (some a) s0 mvs
                let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some b) s1 mvs1
                pure (.app (.app (.app (.app (.const cidAndIntro []) a) b) ka) kb, mvs2)
              | [] => none
            | [] => none
          | none =>
            match unwrapProd st.env ctx w with
            | some (u, v, a, b) =>
              match subs with
              | s0 :: r1 =>
                match r1 with
                | s1 :: _ => do
                  let (ka, mvs1) ← elabExprM fuel' st us locals ctx (some a) s0 mvs
                  let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some b) s1 mvs1
                  pure (.app (.app (.app (.app (.const cidProdMk [u, v]) a) b) ka) kb, mvs2)
                | [] => none
              | [] => none
            | none =>
              match unwrapExists st.env ctx w with
              | some (u, α, p) =>
                match subs with
                | s0 :: r1 =>
                  match r1 with
                  | s1 :: _ => do
                    let (kw, mvs1) ← elabExprM fuel' st us locals ctx (some α) s0 mvs
                    let (ks, mvs2) ← elabExprM fuel' st us locals ctx (some (.app p kw)) s1 mvs1
                    pure (.app (.app (.app (.app (.const cidExistsIntro [u]) α) p) kw) ks, mvs2)
                  | [] => none
                | [] => none
              | none => none
      | none => none
    | .tacRefine eS subs =>
      let startId := mvs.length
      match elabExprM fuel' st us locals ctx expOpt eS mvs with
      | none => none
      | some (ke, mvs1) => do
        let mvs2 ← elabRefineSubs fuel' st us locals ctx mvs1 ke startId subs
        pure (ke, mvs2)
    | .tacCases hnm arms =>
      match expOpt with
      | some exp =>
        let zexp := zonkExpr 32 mvs exp
        match lookupLocal hnm 0 locals with
        | none => none
        | some idx =>
          match listGetOpt ctx idx with
          | none => none
          | some rawTy =>
            let hty := whnf 128 st.env (Expr.lift (idx + 1) 0 rawTy)
            match unwrapOr st.env ctx hty with
            | some (a, b) => do
              let (b1, t1) ← tacFindCaseArm [105, 110, 108] arms
              let (b2, t2) ← tacFindCaseArm [105, 110, 114] arms
              let x1 := match b1 with | x :: _ => x | [] => []
              let x2 := match b2 with | x :: _ => x | [] => []
              let (kt1, mvs1) ← elabExprM fuel' st us (x1 :: locals) (a :: ctx) (some (Expr.lift 1 0 zexp)) t1 mvs
              let (kt2, mvs2) ← elabExprM fuel' st us (x2 :: locals) (b :: ctx) (some (Expr.lift 1 0 zexp)) t2 mvs1
              pure (.app (.app (.app (.app (.app (.const cidOrElim []) a) b) zexp) (.bvar idx)) (.lam a kt1) |> (fun fn => .app fn (.lam b kt2)), mvs2)
            | none =>
              match unwrapAnd st.env ctx hty with
              | some (a, b) => do
                let (bs, t) ← tacFindCaseArm [105, 110, 116, 114, 111] arms
                let x1 := match bs with | x :: _ => x | [] => []
                let x2 := match bs with | _ :: y :: _ => y | [] => [] | [_] => []
                let p0 := Expr.proj cidAnd 0 (.bvar idx)
                let p1 := Expr.proj cidAnd 1 (.bvar (idx + 1))
                let (kt, mvs1) ← elabExprM fuel' st us (x2 :: x1 :: locals) (Expr.lift 1 0 b :: a :: ctx) (some (Expr.lift 2 0 zexp)) t mvs
                pure (.letE a p0 (.letE (Expr.lift 1 0 b) p1 kt), mvs1)
              | none =>
                match asConst? hty with
                | some (c, _) =>
                  if c == cidBool then do
                    let u ← sortLevelOfType st.env ctx zexp
                    let (_, tF) ← tacFindCaseArm [102, 97, 108, 115, 101] arms
                    let (_, tT) ← tacFindCaseArm [116, 114, 117, 101] arms
                    let (kF, mvs1) ← elabExprM fuel' st us locals ctx (some zexp) tF mvs
                    let (kT, mvs2) ← elabExprM fuel' st us locals ctx (some zexp) tT mvs1
                    let mot := Expr.lam (.const cidBool []) (Expr.lift 1 0 zexp)
                    pure (.app (.app (.app (.app (.const cidBoolRec [u]) mot) kF) kT) (.bvar idx), mvs2)
                  else if c == cidFalse then do
                    let u ← sortLevelOfType st.env ctx zexp
                    pure (.app (.app (.const cidFalseElim [u]) zexp) (.bvar idx), mvs)
                  else none
                | none => none
      | none => none
    | .tacRw rules subOpt =>
      match expOpt with
      | some exp => elabRwRules fuel' st us locals ctx (zonkExpr 32 mvs exp) rules subOpt mvs
      | none => none
    | .tacSimp rules subOpt =>
      match expOpt with
      | some exp =>
        let zexp := zonkExpr 32 mvs exp
        match rules with
        | [] =>
          match subOpt with
          | some sub => elabExprM fuel' st us locals ctx (some zexp) sub mvs
          | none =>
            match tacTrivialBody st.env ctx zexp with
            | some r => some (r, mvs)
            | none => none
        | _ :: _ => elabRwRules fuel' st us locals ctx zexp rules subOpt mvs
      | none => none
    | .tacExt xnm body =>
      match expOpt with
      | some exp => do
        let (_, fnTy, f, g) ← unwrapEq st.env ctx (zonkExpr 32 mvs exp)
        let (α, β) ← asForall? (whnf 128 st.env fnTy)
        let u ← sortLevelOfType st.env ctx α
        let v ← sortLevelOfType st.env (α :: ctx) β
        let subGoal := kEq v β (.app (Expr.lift 1 0 f) (.bvar 0)) (.app (Expr.lift 1 0 g) (.bvar 0))
        let (kb, mvs1) ← elabExprM fuel' st us (xnm :: locals) (α :: ctx) (some subGoal) body mvs
        let βFun := Expr.lam α β
        pure (.app (.app (.app (.app (.app (.const cidFunext [u, v]) α) βFun) f) g) (.lam α kb), mvs1)
      | none => none
    | .tacShow tyS body =>
      match expOpt with
      | some exp => do
        let (kty, mvs1) ← elabExprM fuel' st us locals ctx none tyS mvs
        if isDefEq 128 st.env (zonkExpr 32 mvs1 kty) (zonkExpr 32 mvs1 exp) then
          elabExprM fuel' st us locals ctx (some kty) body mvs1
        else none
      | none => none
    | .tacExfalso body =>
      match expOpt with
      | some exp => do
        let zexp := zonkExpr 32 mvs exp
        let u ← sortLevelOfType st.env ctx zexp
        let (kf, mvs1) ← elabExprM fuel' st us locals ctx (some kFalse) body mvs
        pure (.app (.app (.const cidFalseElim [u]) zexp) kf, mvs1)
      | none => none
    | .tacClear hnm body =>
      match lookupLocal hnm 0 locals with
      | some idx => elabExprM fuel' st us (listMaskAt idx locals) ctx expOpt body mvs
      | none => none
    | .tacDecision =>
      match expOpt with
      | some exp =>
        match tacDecisionBody st.env ctx (zonkExpr 32 mvs exp) with
        | some r => some (r, mvs)
        | none => none
      | none => none
    | .tacByCases hnm pS b1 b2 =>
      match expOpt with
      | some exp => do
        let zexp := zonkExpr 32 mvs exp
        let (kp, mvs1) ← elabExprM fuel' st us locals ctx (some kProp) pS mvs
        let notKp := Expr.app (.const cidNot []) kp
        let (kb1, mvs2) ← elabExprM fuel' st us (hnm :: locals) (kp :: ctx) (some (Expr.lift 1 0 zexp)) b1 mvs1
        let (kb2, mvs3) ← elabExprM fuel' st us (hnm :: locals) (notKp :: ctx) (some (Expr.lift 1 0 zexp)) b2 mvs2
        let em := Expr.app (.const cidClassicalEm []) kp
        pure (.app (.app (.app (.app (.app (.app (.const cidOrElim []) kp) notKp) zexp) em) (.lam kp kb1)) (.lam notKp kb2), mvs3)
      | none => none
    | .tacByContra hnm body =>
      match expOpt with
      | some exp => do
        let zexp := zonkExpr 32 mvs exp
        let notExp := Expr.app (.const cidNot []) zexp
        let (kb, mvs1) ← elabExprM fuel' st us (hnm :: locals) (notExp :: ctx) (some kFalse) body mvs
        pure (.app (.app (.const cidClassicalByContra []) zexp) (.lam notExp kb), mvs1)
      | none => none
    | .tacPushNeg hOpt subOpt =>
      match hOpt with
      | some hnm => do
        let idx ← lookupLocal hnm 0 locals
        let rawTy ← listGetOpt ctx idx
        let hty := Expr.lift (idx + 1) 0 rawTy
        let inner1 ← asNot? st.env hty
        let p ← asNot? st.env inner1
        let proof := Expr.app (.app (.const cidClassicalByContra []) p) (.bvar idx)
        let expNext := expOpt.map (Expr.lift 1 0)
        let sub := match subOpt with | some s => s | none => .tacAssumption
        let (ksub, mvs1) ← elabExprM fuel' st us (hnm :: locals) (p :: ctx) expNext sub mvs
        pure (.letE p proof ksub, mvs1)
      | none =>
        match expOpt with
        | some exp =>
          let zexp := zonkExpr 32 mvs exp
          let handled? : Option (Expr × MVarState) :=
            match asNot? st.env zexp with
            | some inner1 =>
              match asNot? st.env inner1 with
              | some p =>
                match subOpt with
                | some sub =>
                  match elabExprM fuel' st us locals ctx (some p) sub mvs with
                  | some (kp, mvs1) => some (.lam (.app (.const cidNot []) p) (.app (.bvar 0) (Expr.lift 1 0 kp)), mvs1)
                  | none => none
                | none => none
              | none => none
            | none => none
          match handled? with
          | some r => some r
          | none =>
            match subOpt with
            | some sub => elabExprM fuel' st us locals ctx (some zexp) sub mvs
            | none =>
              match tacTrivialBody st.env ctx zexp with
              | some r => some (r, mvs)
              | none => none
        | none => none
    | .tacObtain xnm ynm valS body =>
      match expOpt with
      | some exp => do
        let zexp := zonkExpr 32 mvs exp
        let (kv, mvs1) ← elabExprM fuel' st us locals ctx none valS mvs
        let vty ← inferExprType 32 st.env ctx mvs1 kv
        let wvty := whnf 128 st.env (zonkExpr 32 mvs1 vty)
        match unwrapAnd st.env ctx wvty with
        | some (a, b) =>
          let (kb, mvs2) ← elabExprM fuel' st us (ynm :: xnm :: locals) (Expr.lift 1 0 b :: a :: ctx) (some (Expr.lift 2 0 zexp)) body mvs1
          pure (.letE wvty kv (.letE (Expr.lift 1 0 a) (.proj cidAnd 0 (.bvar 0)) (.letE (Expr.lift 2 0 b) (.proj cidAnd 1 (.bvar 1)) (Expr.lift 1 2 kb))), mvs2)
        | none =>
          match unwrapProd st.env ctx wvty with
          | some (_, _, a, b) =>
            let (kb, mvs2) ← elabExprM fuel' st us (ynm :: xnm :: locals) (Expr.lift 1 0 b :: a :: ctx) (some (Expr.lift 2 0 zexp)) body mvs1
            pure (.letE wvty kv (.letE (Expr.lift 1 0 a) (.proj cidProd 0 (.bvar 0)) (.letE (Expr.lift 2 0 b) (.proj cidProd 1 (.bvar 1)) (Expr.lift 1 2 kb))), mvs2)
          | none =>
            match unwrapExists st.env ctx wvty with
            | some (u, α, p) =>
              let p1 := Expr.app (Expr.lift 1 0 p) (.bvar 0)
              let (kb, mvs2) ← elabExprM fuel' st us (ynm :: xnm :: locals) (p1 :: α :: ctx) (some (Expr.lift 2 0 zexp)) body mvs1
              pure (.app (.app (.app (.app (.app (.const cidExistsElim [u]) α) p) zexp) kv) (.lam α (.lam p1 kb)), mvs2)
            | none => none
      | none => none
    | .tacRcasesPair hnm xnm ynm body =>
      elabExprM fuel' st us locals ctx expOpt (.tacObtain xnm ynm (.ident hnm []) body) mvs
    | .tacRcasesOr hnm xnm ynm b1 b2 =>
      elabExprM fuel' st us locals ctx expOpt (.tacCases hnm [([105, 110, 108], [xnm], b1), ([105, 110, 114], [ynm], b2)]) mvs
    | .tacUnfold fnm hOpt body =>
      match lookupSym fnm st.syms with
      | none => none
      | some sym =>
        match st.env.find sym.cid with
        | none => none
        | some d =>
          match d.value with
          | none => none
          | some fval =>
            let replFn (e : Expr) : Expr := replaceExpr 64 (.const sym.cid (List.replicate sym.numUnivs .zero)) fval e
            match hOpt with
            | none =>
              let expNext := expOpt.map replFn
              elabExprM fuel' st us locals ctx expNext body mvs
            | some hnm => do
              let idx ← lookupLocal hnm 0 locals
              let rawTy ← listGetOpt ctx idx
              let hty := Expr.lift (idx + 1) 0 rawTy
              let hty' := replFn hty
              let expNext := expOpt.map (Expr.lift 1 0)
              let (kb, mvs1) ← elabExprM fuel' st us (hnm :: locals) (hty' :: ctx) expNext body mvs
              pure (.letE hty' (.bvar idx) kb, mvs1)
    | .tacRwAt rules hnm subOpt =>
      elabRwAtRules fuel' st us locals ctx expOpt rules hnm subOpt mvs
    | .tacSubst hnm subOpt =>
      match expOpt with
      | some exp => do
        let zexp := zonkExpr 32 mvs exp
        let idx ← lookupLocal hnm 0 locals
        let rawTy ← listGetOpt ctx idx
        let hty := whnf 128 st.env (Expr.lift (idx + 1) 0 rawTy)
        let (u, α, lhs, rhs) ← unwrapEq st.env ctx hty
        let nextGoal := replaceExpr 64 lhs rhs zexp
        let (ksub, mvs1) ← match subOpt with
          | some sub => elabExprM fuel' st us locals ctx (some nextGoal) sub mvs
          | none =>
            match tacTrivialBody st.env ctx nextGoal with
            | some r => some (r, mvs)
            | none => none
        let mot := Expr.lam α (replaceExpr 64 (Expr.lift 1 0 lhs) (.bvar 0) (Expr.lift 1 0 zexp))
        let hRev := Expr.app (.app (.app (.app (.const cidEqSymm [u]) α) lhs) rhs) (.bvar idx)
        pure (.app (.app (.app (.app (.app (.app (.const cidEqSubst [u]) α) mot) rhs) lhs) hRev) ksub, mvs1)
      | none => none
    | .tacCongr subs =>
      match expOpt with
      | some exp => do
        let zexp := zonkExpr 32 mvs exp
        let (v, β, lhs, rhs) ← unwrapEq st.env ctx zexp
        let (fl, al) ← asApp? lhs
        let (fr, ar) ← asApp? rhs
        if isDefEq 64 st.env fl fr then do
          let α ← inferExprType 32 st.env ctx mvs al
          let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs α)
          let argGoal := kEq u α al ar
          let (karg, mvs1) ← match subs with
            | s0 :: _ => elabExprM fuel' st us locals ctx (some argGoal) s0 mvs
            | [] =>
              match tacDecisionBody st.env ctx argGoal with
              | some r => some (r, mvs)
              | none => none
          pure (.app (.app (.app (.app (.app (.app (.const cidCongrArg [u, v]) α) β) al) ar) fl) karg, mvs1)
        else do
          let α ← inferExprType 32 st.env ctx mvs al
          let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs α)
          let fnGoal := kEq (.imax u v) (.forallE α β) fl fr
          let argGoal := kEq u α al ar
          let (kf, mvs1, restSubs) ← match subs with
            | s0 :: rest => do
              let (kf', m') ← elabExprM fuel' st us locals ctx (some fnGoal) s0 mvs
              pure (kf', m', rest)
            | [] =>
              match tacDecisionBody st.env ctx fnGoal with
              | some r => some (r, mvs, [])
              | none => none
          let (ka, mvs2) ← match restSubs with
            | s1 :: _ => elabExprM fuel' st us locals ctx (some argGoal) s1 mvs1
            | [] =>
              match tacDecisionBody st.env ctx argGoal with
              | some r => some (r, mvs1)
              | none => none
          pure (.app (.app (.app (.app (.app (.app (.app (.app (.const cidCongr [u, v]) α) β) fl) fr) al) ar) kf) ka, mvs2)
      | none => none
    | .tacSpecialize hnm args body => do
      let idx ← lookupLocal hnm 0 locals
      let rawTy ← listGetOpt ctx idx
      let hty := Expr.lift (idx + 1) 0 rawTy
      let (kapp, rty, mvs1) ← elabSpecializeArgs fuel' st us locals ctx (.bvar idx) hty args mvs
      let expNext := expOpt.map (Expr.lift 1 0)
      let (kb, mvs2) ← elabExprM fuel' st us (hnm :: locals) (rty :: ctx) expNext body mvs1
      pure (.letE rty kapp kb, mvs2)
    | .annE e sty => do
      let (kty, mvs1) ← elabExprM fuel' st us locals ctx none sty mvs
      let (ke, mvs2) ← elabExprM fuel' st us locals ctx (some kty) e mvs1
      let eity ← inferExprType 32 st.env ctx mvs2 ke
      match unifyExpr 64 st.env mvs2 eity kty with
      | some mvs3 => pure (ke, mvs3)
      | none =>
        let ze := zonkExpr 32 mvs2 eity
        let zt := zonkExpr 32 mvs2 kty
        let su ← sortLevelOfType st.env ctx ze
        let sv ← sortLevelOfType st.env ctx zt
        let goalTy := Expr.app (.app (.const cidCoe [su, sv]) ze) zt
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidCoeCoe [su, sv]) ze) zt) inst) ke, mvs3)
    | .negE a => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx expOpt a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      let su ← sortLevelOfType st.env ctx w
      let u ← peelSucc? su
      let goalTy := Expr.app (.const cidNeg [u]) w
      let (inst, mvs2) ← synthInstance 16 st ctx mvs1 goalTy
      pure (.app (.app (.app (.const cidNegNeg [u]) w) inst) ka, mvs2)
    | .addE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx expOpt a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      if headConstCid? w == some cidNat then
        match sNatLit? b with
        | some k => pure (addNCons k ka, mvs1)
        | none => do
          let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kNat) b mvs1
          pure (.app (.app (.const cidNatAdd []) ka) kb, mvs2)
      else
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some w) b mvs1
        let su ← sortLevelOfType st.env ctx w
        let u ← peelSucc? su
        let goalTy := Expr.app (.const cidAdd [u]) w
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidAddAdd [u]) w) inst) ka) kb, mvs3)
    | .subE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx expOpt a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      if headConstCid? w == some cidNat then
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kNat) b mvs1
        pure (.app (.app (.const cidNatSub []) ka) kb, mvs2)
      else
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some w) b mvs1
        let su ← sortLevelOfType st.env ctx w
        let u ← peelSucc? su
        let goalTy := Expr.app (.const cidSub [u]) w
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidSubSub [u]) w) inst) ka) kb, mvs3)
    | .mulE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx expOpt a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      if headConstCid? w == some cidNat then
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kNat) b mvs1
        pure (.app (.app (.const cidNatMul []) ka) kb, mvs2)
      else
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some w) b mvs1
        let su ← sortLevelOfType st.env ctx w
        let u ← peelSucc? su
        let goalTy := Expr.app (.const cidMul [u]) w
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidMulMul [u]) w) inst) ka) kb, mvs3)
    | .divE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx expOpt a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      if headConstCid? w == some cidNat then
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kNat) b mvs1
        pure (.app (.app (.const cidNatDiv []) ka) kb, mvs2)
      else
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some w) b mvs1
        let su ← sortLevelOfType st.env ctx w
        let u ← peelSucc? su
        let goalTy := Expr.app (.const cidDiv [u]) w
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidDivDiv [u]) w) inst) ka) kb, mvs3)
    | .ltE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      if headConstCid? w == some cidNat then
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kNat) b mvs1
        pure (.app (.app (.const cidNatLt []) ka) kb, mvs2)
      else
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some w) b mvs1
        let su ← sortLevelOfType st.env ctx w
        let u ← peelSucc? su
        let goalTy := Expr.app (.const cidLT [u]) w
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidLTLt [u]) w) inst) ka) kb, mvs3)
    | .leE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let w := whnf 128 st.env (zonkExpr 32 mvs1 ty)
      if headConstCid? w == some cidNat then
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kNat) b mvs1
        pure (.app (.app (.const cidNatLe []) ka) kb, mvs2)
      else
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some w) b mvs1
        let su ← sortLevelOfType st.env ctx w
        let u ← peelSucc? su
        let goalTy := Expr.app (.const cidLE [u]) w
        let (inst, mvs3) ← synthInstance 16 st ctx mvs2 goalTy
        pure (.app (.app (.app (.app (.const cidLELe [u]) w) inst) ka) kb, mvs3)
    | .notE e => do
      let (ke, mvs1) ← elabExprM fuel' st us locals ctx (some kProp) e mvs
      pure (.app (.const cidNot []) ke, mvs1)
    | .neE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some ty) b mvs1
      let sl ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 ty)
      pure (.app (.const cidNot []) (kEq sl ty ka kb), mvs2)
    | .iffE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx (some kProp) a mvs
      let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kProp) b mvs1
      pure (.app (.app (.const cidIff []) ka) kb, mvs2)
    | .existsE nm sty body => do
      let (kty, mvs1) ← elabExprM fuel' st us locals ctx none sty mvs
      let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs1 kty)
      let (kb, mvs2) ← elabExprM fuel' st us (nm :: locals) (kty :: ctx) (some kProp) body mvs1
      pure (.app (.app (.const cidExists [u]) kty) (.lam kty kb), mvs2)
    | .prodE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
      let (kb, mvs2) ← elabExprM fuel' st us locals ctx none b mvs1
      let su ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 ka)
      let sv ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 kb)
      let u ← peelSucc? su
      let v ← peelSucc? sv
      pure (.app (.app (.const cidProd [u, v]) ka) kb, mvs2)
    | .anonCtor a b =>
      match expOpt with
      | some exp =>
        let ez := zonkExpr 32 mvs exp
        match unwrapAnd st.env ctx ez with
        | some (A, B) => do
          let (ka, afterA) ← elabExprM fuel' st us locals ctx (some A) a mvs
          let mvs1 := constrainCtorField st.env ctx afterA A ka
          let (kb, afterB) ← elabExprM fuel' st us locals ctx (some B) b mvs1
          let mvs2 := constrainCtorField st.env ctx afterB B kb
          pure (.app (.app (.app (.app (.const cidAndIntro []) A) B) ka) kb, mvs2)
        | none =>
          match unwrapProd st.env ctx ez with
          | some (u, v, A, B) => do
            let (ka, afterA) ← elabExprM fuel' st us locals ctx (some A) a mvs
            let mvs1 := constrainCtorField st.env ctx afterA A ka
            let (kb, afterB) ← elabExprM fuel' st us locals ctx (some B) b mvs1
            let mvs2 := constrainCtorField st.env ctx afterB B kb
            pure (.app (.app (.app (.app (.const cidProdMk [u, v]) A) B) ka) kb, mvs2)
          | none =>
            match unwrapExists st.env ctx ez with
            | some (u, α, p) => do
              let (ka, afterA) ← elabExprM fuel' st us locals ctx (some α) a mvs
              let mvs1 := constrainCtorField st.env ctx afterA α ka
              let (kb, afterB) ← elabExprM fuel' st us locals ctx (some (.app p ka)) b mvs1
              let mvs2 := constrainCtorField st.env ctx afterB (.app p ka) kb
              pure (.app (.app (.app (.app (.const cidExistsIntro [u]) α) p) ka) kb, mvs2)
            | none => none
      | none => do
        let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
        let (kb, mvs2) ← elabExprM fuel' st us locals ctx none b mvs1
        let A ← inferExprType 32 st.env ctx mvs2 ka
        let B ← inferExprType 32 st.env ctx mvs2 kb
        let su ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 A)
        let sv ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 B)
        let u ← peelSucc? su
        let v ← peelSucc? sv
        pure (.app (.app (.app (.app (.const cidProdMk [u, v]) A) B) ka) kb, mvs2)
    | .projE e idx => do
      let (ke, mvs1) ← elabExprM fuel' st us locals ctx none e mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ke
      let (head, _) := getAppFnArgs (whnf 128 st.env (zonkExpr 32 mvs1 ty))
      match head with
      | .const sName _ =>
        if idx >= 1 && (st.env.findStruct sName).isSome then
          pure (.proj sName (idx - 1) ke, mvs1)
        else none
      | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none
    | .eq a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
      let ty ← inferExprType 32 st.env ctx mvs1 ka
      let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some ty) b mvs1
      let sl ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 ty)
      pure (kEq sl ty ka kb, mvs2)
    | .orE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx (some kProp) a mvs
      let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kProp) b mvs1
      pure (kOr ka kb, mvs2)
    | .andE a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx (some kProp) a mvs
      let (kb, mvs2) ← elabExprM fuel' st us locals ctx (some kProp) b mvs1
      pure (kAnd ka kb, mvs2)
    | .arrow a b => do
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx none a mvs
      let (kb, mvs2) ← elabExprM fuel' st us ([] :: locals) (ka :: ctx) none b mvs1
      pure (.forallE ka kb, mvs2)
    | .pi nms ty body =>
      elabPiList fuel' st us nms ty body locals ctx mvs
    | .letE nm tyOpt val body => do
      let (kty, mvs1) ← match tyOpt with
        | some t => elabExprM fuel' st us locals ctx none t mvs
        | none => do
          let (kv, mvs') ← elabExprM fuel' st us locals ctx none val mvs
          let t ← inferExprType 32 st.env ctx mvs' kv
          pure (t, mvs')
      let (kv, mvs2) ← elabExprM fuel' st us locals ctx (some kty) val mvs1
      let (kb, mvs3) ← elabExprM fuel' st us (nm :: locals) (kty :: ctx) expOpt body mvs2
      pure (.letE kty kv kb, mvs3)
    | .lam binders body =>
      elabLamList fuel' st us binders body locals ctx expOpt mvs
    | .ident nm lvs =>
      match lookupLocal nm 0 locals with
      | some idx => some (.bvar idx, mvs)
      | none =>
        match lookupSym nm st.syms with
        | none =>
          match splitLastDotGo [] none nm with
          | none => none
          | some (baseNm, fieldNm) =>
            match elabExprM fuel' st us locals ctx none (.ident baseNm []) mvs with
            | none => none
            | some (eBase, mvs1) =>
              match inferExprType 32 st.env ctx mvs1 eBase with
              | none => none
              | some bTy =>
                match headConstCid? (whnf 64 st.env bTy) with
                | none => none
                | some tyCid =>
                  match lookupSymByCid tyCid st.syms with
                  | none => none
                  | some tySym =>
                    elabExprM fuel' st us locals ctx expOpt
                      (.app (.ident (tySym.name ++ [46] ++ fieldNm) lvs) (.ident baseNm [])) mvs1
        | some sym =>
          if sym.cid == cidRfl then
            match expOpt with
            | some exp => do
              let (u, α, a, _) ← unwrapEq st.env ctx (zonkExpr 32 mvs exp)
              pure (.app (.app (.const cidRfl [u]) α) a, mvs)
            | none => none
          else
            let hdExpr? : Option Expr :=
              if lvs.isEmpty && sym.numUnivs > 0 then
                some (.const sym.cid (List.replicate sym.numUnivs .zero))
              else
                match lvs.mapM (elabLevel us) with
                | none => none
                | some klvs => if klvs.length != sym.numUnivs then none else some (.const sym.cid klvs)
            match hdExpr? with
            | none => none
            | some hd =>
              if hasImplicitBi sym.bInfos then do
                let hdTy ← inferExprType 32 st.env ctx mvs hd
                let (resTerm, resTy, mvs1) ← elabAppWithImplicits fuel' st us locals ctx hd hdTy sym.bInfos [] mvs
                match expOpt with
                | some exp => do
                  let mvs2 ← unifyExpr 64 st.env mvs1 resTy exp
                  pure (resTerm, mvs2)
                | none => pure (resTerm, mvs1)
              else some (hd, mvs)
    | .app f arg =>
      let (spHead, spArgs) := collectSAppSpine 64 f [arg]
      let handledImplicits? : Option (Expr × MVarState) :=
        match sIdent? spHead with
        | none => none
        | some (nm, lvs) =>
          match lookupLocal nm 0 locals with
          | some _ => none
          | none =>
            match lookupSym nm st.syms with
            | none => none
            | some sym =>
              if !hasImplicitBi sym.bInfos then none
              else do
                let hd ←
                  if lvs.isEmpty && sym.numUnivs > 0 then
                    some (.const sym.cid (List.replicate sym.numUnivs .zero))
                  else
                    let klvs ← lvs.mapM (elabLevel us)
                    if klvs.length != sym.numUnivs then none else some (.const sym.cid klvs)
                let hdTy ← inferExprType 32 st.env ctx mvs hd
                let (resTerm, resTy, mvs1) ← elabAppWithImplicits fuel' st us locals ctx hd hdTy sym.bInfos spArgs mvs
                match expOpt with
                | some exp => do
                  let mvs2 ← unifyExpr 64 st.env mvs1 resTy exp
                  pure (resTerm, mvs2)
                | none => pure (resTerm, mvs1)
      match handledImplicits? with
      | some res => some res
      | none =>
      match sIdent? f with
      | some (nm, _) =>
        if bytesEq nm bFalseElim then
          match expOpt with
          | some target => do
            let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs target)
            let (kh, mvs1) ← elabExprM fuel' st us locals ctx (some kFalse) arg mvs
            pure (.app (.app (.const cidFalseElim [u]) target) kh, mvs1)
          | none => none
        else if bytesEq nm bOrInl then
          match expOpt with
          | some target => do
            let (a, b) ← unwrapOr st.env ctx (zonkExpr 32 mvs target)
            let (kh, mvs1) ← elabExprM fuel' st us locals ctx (some a) arg mvs
            pure (.app (.app (.app (.const cidOrInl []) a) b) kh, mvs1)
          | none => none
        else if bytesEq nm bOrInr then
          match expOpt with
          | some target => do
            let (a, b) ← unwrapOr st.env ctx (zonkExpr 32 mvs target)
            let (kh, mvs1) ← elabExprM fuel' st us locals ctx (some b) arg mvs
            pure (.app (.app (.app (.const cidOrInr []) a) b) kh, mvs1)
          | none => none
        else do
          let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
          let fty ← inferExprType 32 st.env ctx mvs1 kf
          let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
          let (ka, mvs2) ← elabExprM fuel' st us locals ctx domOpt arg mvs1
          match domOpt with
          | some dom => do
            let aty ← inferExprType 32 st.env ctx mvs2 ka
            let mvs3 ← unifyExpr 64 st.env mvs2 aty dom
            pure (.app kf ka, mvs3)
          | none => pure (.app kf ka, mvs2)
      | none =>
        match sApp? f with
        | none => do
          let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
          let fty ← inferExprType 32 st.env ctx mvs1 kf
          let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
          let (ka, mvs2) ← elabExprM fuel' st us locals ctx domOpt arg mvs1
          match domOpt with
          | some dom => do
            let aty ← inferExprType 32 st.env ctx mvs2 ka
            let mvs3 ← unifyExpr 64 st.env mvs2 aty dom
            pure (.app kf ka, mvs3)
          | none => pure (.app kf ka, mvs2)
        | some (f1, arg1) =>
          match sIdent? f1 with
          | some (nm, _) =>
            if bytesEq nm bCongrArg then do
              let (kf, mvs1) ← elabExprM fuel' st us locals ctx none arg1 mvs
              let fty ← inferExprType 32 st.env ctx mvs1 kf
              match asForall? (whnf 128 st.env fty) with
              | some (α, β) => do
                let β' := Expr.instantiate (.bvar 0) 0 β
                let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs1 α)
                let v ← sortLevelOfType st.env ctx (zonkExpr 32 mvs1 β')
                let (kh, mvs2) ← elabExprM fuel' st us locals ctx none arg mvs1
                let hty ← inferExprType 32 st.env ctx mvs2 kh
                let (_, _, a1, a2) ← unwrapEq st.env ctx (zonkExpr 32 mvs2 hty)
                pure (.app (.app (.app (.app (.app (.app (.const cidCongrArg [u, v]) α) β') a1) a2) kf) kh, mvs2)
              | none => none
            else if bytesEq nm bQuotMk then
              match sIdent? arg1 with
              | some (rnm, _) =>
                if bytesEq rnm bEq then do
                  let (ka, mvs1) ← elabExprM fuel' st us locals ctx none arg mvs
                  let α ← inferExprType 32 st.env ctx mvs1 ka
                  let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs1 α)
                  let kr := .app (.const cidEq [u]) α
                  pure (.app (.app (.app (.const cidQuotMk [u]) α) kr) ka, mvs1)
                else do
                  let (kr, mvs1) ← elabExprM fuel' st us locals ctx none arg1 mvs
                  let rty ← inferExprType 32 st.env ctx mvs1 kr
                  match asForall? (whnf 128 st.env rty) with
                  | some (α, _) => do
                    let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs1 α)
                    let (ka, mvs2) ← elabExprM fuel' st us locals ctx (some α) arg mvs1
                    pure (.app (.app (.app (.const cidQuotMk [u]) α) kr) ka, mvs2)
                  | none => none
              | none => do
                let (kr, mvs1) ← elabExprM fuel' st us locals ctx none arg1 mvs
                let rty ← inferExprType 32 st.env ctx mvs1 kr
                match asForall? (whnf 128 st.env rty) with
                | some (α, _) => do
                  let u ← sortLevelOfType st.env ctx (zonkExpr 32 mvs1 α)
                  let (ka, mvs2) ← elabExprM fuel' st us locals ctx (some α) arg mvs1
                  pure (.app (.app (.app (.const cidQuotMk [u]) α) kr) ka, mvs2)
                | none => none
            else if bytesEq nm bProd then do
              let (ka1, mvs1) ← elabExprM fuel' st us locals ctx none arg1 mvs
              let (ka2, mvs2) ← elabExprM fuel' st us locals ctx none arg mvs1
              let su ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 ka1)
              let sv ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 ka2)
              let u ← peelSucc? su
              let v ← peelSucc? sv
              pure (.app (.app (.const cidProd [u, v]) ka1) ka2, mvs2)
            else do
              let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
              let fty ← inferExprType 32 st.env ctx mvs1 kf
              let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
              let (ka, mvs2) ← elabExprM fuel' st us locals ctx domOpt arg mvs1
              match domOpt with
              | some dom => do
                let aty ← inferExprType 32 st.env ctx mvs2 ka
                let mvs3 ← unifyExpr 64 st.env mvs2 aty dom
                pure (.app kf ka, mvs3)
              | none => pure (.app kf ka, mvs2)
          | none =>
            match sApp? f1 with
            | none => do
              let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
              let fty ← inferExprType 32 st.env ctx mvs1 kf
              let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
              let (ka, mvs2) ← elabExprM fuel' st us locals ctx domOpt arg mvs1
              match domOpt with
              | some dom => do
                let aty ← inferExprType 32 st.env ctx mvs2 ka
                let mvs3 ← unifyExpr 64 st.env mvs2 aty dom
                pure (.app kf ka, mvs3)
              | none => pure (.app kf ka, mvs2)
            | some (f2, a1) =>
              match sIdent? f2 with
              | some (nm, _) =>
                if bytesEq nm bOrElim then do
                  let (kh, mvs1) ← elabExprM fuel' st us locals ctx none a1 mvs
                  let hty ← inferExprType 32 st.env ctx mvs1 kh
                  let (a, b) ← unwrapOr st.env ctx (zonkExpr 32 mvs1 hty)
                  let c ← expOpt
                  let (kf, mvs2) ← elabExprM fuel' st us locals ctx (some (.forallE a (Expr.lift 1 0 c))) arg1 mvs1
                  let (kg, mvs3) ← elabExprM fuel' st us locals ctx (some (.forallE b (Expr.lift 1 0 c))) arg mvs2
                  pure (.app (.app (.app (.app (.app (.app (.const cidOrElim []) a) b) c) kh) kf) kg, mvs3)
                else if bytesEq nm bQuotLift then do
                  let (kq, mvs1) ← elabExprM fuel' st us locals ctx none arg mvs
                  let qty ← inferExprType 32 st.env ctx mvs1 kq
                  let (u, α, r) ← unwrapQuot st.env ctx (zonkExpr 32 mvs1 qty)
                  let (kf, mvs2) ← elabExprM fuel' st us locals ctx none a1 mvs1
                  let fty ← inferExprType 32 st.env ctx mvs2 kf
                  let β ← match asForall? (whnf 128 st.env fty) with
                    | some (_, cod) => some (Expr.instantiate (.bvar 0) 0 cod)
                    | none => none
                  let v ← sortLevelOfType st.env ctx (zonkExpr 32 mvs2 β)
                  let hExp := .forallE α (.forallE (Expr.lift 1 0 α)
                    (.forallE (.app (.app (Expr.lift 2 0 r) (.bvar 1)) (.bvar 0))
                      (kEq v (Expr.lift 3 0 β) (.app (Expr.lift 3 0 kf) (.bvar 2)) (.app (Expr.lift 3 0 kf) (.bvar 1)))))
                  let (kh, mvs3) ← elabExprM fuel' st us locals ctx (some hExp) arg1 mvs2
                  pure (.app (.app (.app (.app (.app (.app (.const cidQuotLift [u, v]) α) r) β) kf) kh) kq, mvs3)
                else do
                  let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
                  let fty ← inferExprType 32 st.env ctx mvs1 kf
                  let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
                  let (ka, mvs2) ← elabExprM fuel' st us locals ctx domOpt arg mvs1
                  match domOpt with
                  | some dom => do
                    let aty ← inferExprType 32 st.env ctx mvs2 ka
                    let mvs3 ← unifyExpr 64 st.env mvs2 aty dom
                    pure (.app kf ka, mvs3)
                  | none => pure (.app kf ka, mvs2)
              | none => do
                let (kf, mvs1) ← elabExprM fuel' st us locals ctx none f mvs
                let fty ← inferExprType 32 st.env ctx mvs1 kf
                let domOpt := (asForall? (whnf 128 st.env fty)).map Prod.fst
                let (ka, mvs2) ← elabExprM fuel' st us locals ctx domOpt arg mvs1
                match domOpt with
                | some dom => do
                  let aty ← inferExprType 32 st.env ctx mvs2 ka
                  let mvs3 ← unifyExpr 64 st.env mvs2 aty dom
                  pure (.app kf ka, mvs3)
                | none => pure (.app kf ka, mvs2)

def elabRefineSubs (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (mvs : MVarState)
    (term : Expr) (id : Nat) (subs : List SExpr) : Option MVarState :=
  match fuel with
  | 0 => some mvs
  | fuel' + 1 =>
    match subs with
    | [] => some mvs
    | s :: srest =>
      if id >= mvs.length then none
      else
        match listGetMVar mvs id with
        | none => none
        | some ent =>
          if ent.isInst || !(hasMVar 512 mvs id term) then
            elabRefineSubs fuel' st us locals ctx mvs term (id + 1) subs
          else
            match ent.val with
            | some _ => elabRefineSubs fuel' st us locals ctx mvs term (id + 1) subs
            | none => do
              let (ks, mvs1) ← elabExprM fuel' st us locals ctx (some (zonkExpr 32 mvs ent.ty)) s mvs
              let mvs2 := mvarSetLoop id ks mvs1
              elabRefineSubs fuel' st us locals ctx mvs2 term (id + 1) srest

def elabRwRules (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (goal : Expr)
    (rules : List (Bool × SExpr)) (subOpt : Option SExpr) (mvs : MVarState) : Option (Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match rules with
    | [] =>
      match subOpt with
      | some sub => elabExprM fuel' st us locals ctx (some goal) sub mvs
      | none =>
        match tacTrivialBody st.env ctx (zonkExpr 32 mvs goal) with
        | some r => some (r, mvs)
        | none => none
    | rule :: rest => do
      let (kh, mvs1) ← elabExprM fuel' st us locals ctx none rule.2 mvs
      let hty ← inferExprType 32 st.env ctx mvs1 kh
      let (u, α, lhs, rhs) ← unwrapEq st.env ctx (zonkExpr 32 mvs1 hty)
      let src := if rule.1 then rhs else lhs
      let dst := if rule.1 then lhs else rhs
      let nextGoal := replaceExpr 64 src dst goal
      let (ksub, mvs2) ← elabRwRules fuel' st us locals ctx nextGoal rest subOpt mvs1
      let mot := Expr.lam α (replaceExpr 64 (Expr.lift 1 0 src) (.bvar 0) (Expr.lift 1 0 goal))
      let hRev :=
        if rule.1 then kh
        else .app (.app (.app (.app (.const cidEqSymm [u]) α) lhs) rhs) kh
      pure (.app (.app (.app (.app (.app (.app (.const cidEqSubst [u]) α) mot) dst) src) hRev) ksub, mvs2)

def elabRwAtRules (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (expOpt : Option Expr)
    (rules : List (Bool × SExpr)) (hnm : List Nat) (subOpt : Option SExpr)
    (mvs : MVarState) : Option (Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match rules with
    | [] =>
      match subOpt with
      | some sub => elabExprM fuel' st us locals ctx expOpt sub mvs
      | none =>
        match expOpt with
        | some exp =>
          match tacTrivialBody st.env ctx (zonkExpr 32 mvs exp) with
          | some r => some (r, mvs)
          | none => none
        | none => none
    | rule :: rest => do
      let idx ← lookupLocal hnm 0 locals
      let rawTy ← listGetOpt ctx idx
      let hypTy := Expr.lift (idx + 1) 0 rawTy
      let (kh, mvs1) ← elabExprM fuel' st us locals ctx none rule.2 mvs
      let hty ← inferExprType 32 st.env ctx mvs1 kh
      let (u, α, lhs, rhs) ← unwrapEq st.env ctx (zonkExpr 32 mvs1 hty)
      let src := if rule.1 then rhs else lhs
      let dst := if rule.1 then lhs else rhs
      let newHypTy := replaceExpr 64 src dst hypTy
      let mot := Expr.lam α (replaceExpr 64 (Expr.lift 1 0 src) (.bvar 0) (Expr.lift 1 0 hypTy))
      let hFwd :=
        if rule.1 then .app (.app (.app (.app (.const cidEqSymm [u]) α) lhs) rhs) kh
        else kh
      let proof := .app (.app (.app (.app (.app (.app (.const cidEqSubst [u]) α) mot) src) dst) hFwd) (.bvar idx)
      let expNext := expOpt.map (Expr.lift 1 0)
      let (kb, mvs2) ← elabRwAtRules fuel' st us (hnm :: locals) (newHypTy :: ctx) expNext rest hnm subOpt mvs1
      pure (.letE newHypTy proof kb, mvs2)

def elabSpecializeArgs (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (curTerm curTy : Expr)
    (args : List SExpr) (mvs : MVarState) : Option (Expr × Expr × MVarState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match args with
    | [] => some (curTerm, curTy, mvs)
    | a :: rest => do
      let (dom, cod) ← asForall? (whnf 64 st.env curTy)
      let (ka, mvs1) ← elabExprM fuel' st us locals ctx (some dom) a mvs
      elabSpecializeArgs fuel' st us locals ctx (.app curTerm ka) (Expr.instantiate ka 0 cod) rest mvs1
end

def elabExpr (fuel : Nat) (st : ElabSt) (us : List (List Nat × Nat))
    (locals : List (List Nat)) (ctx : List Expr) (expOpt : Option Expr) (se : SExpr) : Option Expr := do
  let (ke, mvs1) ← elabExprM fuel st us locals ctx expOpt se []
  let mvs2 ← resolvePendingInstsLoop 0 (mvs1.length + 1) st ctx mvs1
  let kz := zonkExpr 64 mvs2 ke
  if hasMVar 64 mvs2 9999999 kz then none else some kz

def allocUnivsLoop (uid : Nat) (acc : List (List Nat × Nat)) : List (List Nat) → List (List Nat × Nat) × Nat
  | [] => (acc.reverse, uid)
  | n :: rest => allocUnivsLoop (uid + 1) ((n, uid) :: acc) rest

def allocUnivs (st : ElabSt) (names : List (List Nat)) : List (List Nat × Nat) × Nat :=
  allocUnivsLoop st.nextUid [] names

def elabBinderNames (st : ElabSt) (us : List (List Nat × Nat)) (sty : SExpr) (bi : Nat)
    (ns : List (List Nat)) (acc : List (List Nat × Expr × Nat)) (loc : List (List Nat)) (cx : List Expr) :
    Option (List (List Nat × Expr × Nat) × List (List Nat) × List Expr) :=
  match ns with
  | [] => some (acc, loc, cx)
  | n :: nrest => do
    let ty ← elabExpr 256 st us loc cx none sty
    elabBinderNames st us sty bi nrest ((n, ty, bi) :: acc) (n :: loc) (ty :: cx)

def elabBindersPrefixAux (st : ElabSt) (us : List (List Nat × Nat))
    (rem : List (List (List Nat) × SExpr × Nat))
    (acc : List (List Nat × Expr × Nat)) (loc : List (List Nat)) (cx : List Expr) :
    Option (List (List Nat × Expr × Nat) × List (List Nat) × List Expr) :=
  match rem with
  | [] => some (acc.reverse, loc, cx)
  | p :: rest => do
    let (acc', loc', cx') ← elabBinderNames st us p.2.1 p.2.2 p.1 acc loc cx
    elabBindersPrefixAux st us rest acc' loc' cx'

def elabBindersPrefix (st : ElabSt) (us : List (List Nat × Nat))
    (bs : List (List (List Nat) × SExpr × Nat)) : Option (List (List Nat × Expr × Nat) × List (List Nat) × List Expr) :=
  elabBindersPrefixAux st us bs [] [] []

def wrapPis (bs : List (List Nat × Expr × Nat)) (body : Expr) : Expr :=
  bs.foldr (fun p acc => .forallE p.2.1 acc) body

def wrapLams (bs : List (List Nat × Expr × Nat)) (body : Expr) : Expr :=
  bs.foldr (fun p acc => .lam p.2.1 acc) body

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

def mkAppN : Expr → List Expr → Expr
  | f, [] => f
  | f, a :: rest => mkAppN (.app f a) rest

def mkParamBVarList : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar n :: mkParamBVarList n

def instBindersList (vals : List Expr) (e : Expr) : Expr :=
  match vals with
  | [] => e
  | v :: rest => instBindersList rest (Expr.instantiate v rest.length e)

def listGetOptPoly {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: rest, n =>
    match n with
    | 0 => some x
    | n' + 1 => listGetOptPoly rest n'

def peelStructFieldTysLoop (e : Expr) : List Expr :=
  match e with
  | .forallE dom body => dom :: peelStructFieldTysLoop body
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => []

def peelStructFieldTys (np : Nat) (e : Expr) : List Expr :=
  match np with
  | 0 => peelStructFieldTysLoop e
  | np' + 1 =>
    match e with
    | .forallE _ body => peelStructFieldTys np' body
    | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => []

def addCtorDeclsToEnv (uparams : List Nat) (env : Env) : List CtorInfo → Except String Env
  | [] => .ok env
  | ci :: rest =>
    let cd : Decl :=
      { name := ci.name, levelParams := uparams, type := ci.type
      , deps := dedupNats (collectDeps ci.type), value := none }
    match env.addDecl cd with
    | .error msg => .error msg
    | .ok env' => addCtorDeclsToEnv uparams env' rest

def elabCtorsList (stWithSelf : ElabSt) (us : List (List Nat × Nat))
    (nm : List Nat) (indCid : Nat) (uparams : List Nat) (kbs : List (List Nat × Expr × Nat))
    (loc : List (List Nat)) (cx : List Expr) (isProp : Bool)
    (cidAcc : Nat) (cAcc : List CtorInfo) (sAcc : List SymEntry) :
    List SCtor → Except String (List CtorInfo × List SymEntry × Nat)
  | [] => .ok (cAcc.reverse, sAcc, cidAcc)
  | c :: rest =>
    match elabBindersPrefixAux stWithSelf us c.binders [] loc cx with
    | none => .error "surface: invalid ctor binders"
    | some (cbs, cloc, ccx) =>
      let cBody := match c.retTy with
        | some rty => elabExpr 256 stWithSelf us cloc ccx none rty
        | none => some (mkAppN (.const indCid (uparams.map .param)) ((mkParamBVarList kbs.length).map (Expr.lift cbs.length 0)))
      match cBody with
      | none => .error "surface: invalid ctor return type"
      | some kb =>
        let cFull := wrapPis kbs (wrapPis cbs kb)
        let ci : CtorInfo :=
          { name := cidAcc, indName := indCid, numParams := kbs.length
          , numFields := cbs.length, cidx := cidAcc - indCid - 1
          , allFieldsProp := isProp, type := cFull }
        let ctorBis := List.replicate kbs.length 1 ++ cbs.map (fun p => p.2.2)
        elabCtorsList stWithSelf us nm indCid uparams kbs loc cx isProp
          (cidAcc + 1) (ci :: cAcc) (⟨joinIdent nm c.name, cidAcc, uparams.length, ctorBis⟩ :: sAcc) rest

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
          let bis := kbs.map (fun p => p.2.2)
          .ok { st with
            env := env', syms := ⟨nm, cid, uparams.length, bis⟩ :: st.syms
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
              let bis := kbs.map (fun p => p.2.2)
              .ok { st with
                env := env', syms := ⟨nm, cid, uparams.length, bis⟩ :: st.syms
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
              let bis := kbs.map (fun p => p.2.2)
              .ok { st with
                env := env', syms := ⟨nm, cid, uparams.length, bis⟩ :: st.syms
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
      { st with syms := ⟨nm, indCid, uparams.length, []⟩ :: st.syms, nextCid := indCid + 1, nextUid := nextU }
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
          | .ok env0 =>
            match addCtorDeclsToEnv uparams env0 cinfos with
            | .error msg => .error msg
            | .ok env' =>
              let envFin? : Except String Env :=
                match cinfos with
                | [] => .ok env'
                | ci :: cre =>
                  match cre with
                  | _ :: _ => .ok env'
                  | [] =>
                    let si : StructInfo :=
                      { structName := indCid, ctorName := ci.name
                      , levelParams := uparams, numParams := kbs.length
                      , fieldTypes := peelStructFieldTys kbs.length ci.type
                      , isPropStruct := isProp }
                    env'.addStructChecked si
              match envFin? with
              | .error msg => .error msg
              | .ok envFin =>
                .ok { stWithSelf with env := envFin, syms := csyms ++ stWithSelf.syms, nextCid := finalCid + 1 }
  | .structDecl _ _ _ _ _ =>
    .error "surface: structDecl handled in elabOneDecl"
  | .classDecl _ _ _ _ _ =>
    .error "surface: classDecl handled in elabOneDecl"
  | .instDecl _ _ _ _ _ =>
    .error "surface: instDecl handled in elabOneDecl"
  | .importDecl _ =>
    .error "surface: importDecl handled in elabOneDecl"

def elabClassFieldProjs (st : ElabSt) (clsNm : List Nat) (clsCid : Nat) (uparams : List Nat)
    (kbs : List (List Nat × Expr × Nat)) (selfTy : Expr) (fieldTys : List Expr)
    (idx : Nat) (priorProjs : List Expr) : List (List Nat × SExpr) → Except String ElabSt
  | [] => .ok st
  | f :: frest =>
    match listGetOpt fieldTys idx with
    | none => .error "surface: class field index out of bounds"
    | some rawFty =>
      let ftyInst := instBindersList ((mkParamBVarList kbs.length).map (Expr.lift 1 0) ++ priorProjs) rawFty
      let fullTy := wrapPis kbs (.forallE selfTy ftyInst)
      let fullVal := wrapLams kbs (.lam selfTy (.proj clsCid idx (.bvar 0)))
      let fcid := st.nextCid
      let decl : Decl :=
        { name := fcid, levelParams := uparams, type := fullTy
        , deps := dedupNats (collectDeps fullTy ++ collectDeps fullVal)
        , value := some fullVal }
      match checkDecl 128 st.env decl with
      | .error msg => .error msg
      | .ok env' =>
        let bis := List.replicate kbs.length 1 ++ [2]
        let st' : ElabSt :=
          { st with
            env := env'
            syms := ⟨joinIdent clsNm f.1, fcid, uparams.length, bis⟩ :: st.syms
            nextCid := fcid + 1 }
        elabClassFieldProjs st' clsNm clsCid uparams kbs selfTy fieldTys (idx + 1) (priorProjs ++ [.proj clsCid idx (.bvar 0)]) frest

def lookupInstFieldVal (fnm : List Nat) : List SInstField → Option SExpr
  | [] => none
  | f :: rest => if bytesEq f.name fnm then some f.val else lookupInstFieldVal fnm rest

def elabInstWhereFields (st : ElabSt) (us : List (List Nat × Nat)) (loc : List (List Nat)) (cx : List Expr)
    (typeArgs : List Expr) (priorVals : List Expr)
    (flds : List SInstField) : List Expr → Option (List Expr)
  | [] => some priorVals
  | rawFty :: rest => do
    let fty := instBindersList (typeArgs ++ priorVals.reverse) rawFty
    let idx := priorVals.length
    match listGetOptPoly flds idx with
    | none => none
    | some sf =>
      let kv ← elabExpr 256 st us loc cx (some fty) sf.val
      elabInstWhereFields st us loc cx typeArgs (kv :: priorVals) flds rest

def natToAsciiBytes (fuel n : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if n < 10 then (48 + n) :: acc
    else natToAsciiBytes fuel' (n / 10) ((48 + (n % 10)) :: acc)

def elabOneDecl (st : ElabSt) (sd : SDecl) : Except String ElabSt :=
  match sd with
  | .structDecl nm explicitUs bs tyOpt fields =>
    let mkCtor : SCtor :=
      { name := [109, 107]
      , binders := fields.map (fun p => ([p.1], p.2, 0))
      , retTy := none }
    elabOneDeclAux st (.indDecl nm explicitUs bs tyOpt [mkCtor])
  | .classDecl nm explicitUs bs tyOpt fields =>
    let clsCid := st.nextCid
    let mkCtor : SCtor :=
      { name := [109, 107]
      , binders := fields.map (fun p => ([p.1], p.2, 0))
      , retTy := none }
    match elabOneDeclAux st (.indDecl nm explicitUs bs tyOpt [mkCtor]) with
    | .error msg => .error msg
    | .ok st1 =>
      match st1.env.findStruct clsCid with
      | none => .error "surface: class missing struct info"
      | some si =>
        let (exUs, _) := allocUnivs st explicitUs
        let us := st.univs ++ exUs
        let uparams := if explicitUs.isEmpty then us.map Prod.snd else exUs.map Prod.snd
        match elabBindersPrefix st us bs with
        | none => .error "surface: invalid class params"
        | some (kbs, _, _) =>
          let selfTy := mkAppN (.const clsCid (uparams.map .param)) (mkParamBVarList kbs.length)
          elabClassFieldProjs st1 nm clsCid uparams kbs selfTy si.fieldTypes 0 [] fields
  | .instDecl nmOpt explicitUs bs tyS body =>
    let (exUs, nextU) := allocUnivs st explicitUs
    let us := st.univs ++ exUs
    let uparams := if explicitUs.isEmpty then us.map Prod.snd else exUs.map Prod.snd
    let cid := st.nextCid
    let nm := match nmOpt with
      | some n => n
      | none => [95, 105, 110, 115, 116] ++ natToAsciiBytes 16 cid []
    match elabBindersPrefix st us bs with
    | none => .error "surface: invalid instance binders"
    | some (kbs, loc, cx) =>
      match elabExpr 256 st us loc cx none tyS with
      | none => .error "surface: invalid instance type"
      | some kty =>
        let (hdExpr, typeArgs) := getAppFnArgs (whnf 64 st.env kty)
        let headCid? := match hdExpr with
          | .const c _ => some c
          | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none
        match headCid? with
        | none => .error "surface: instance target is not a class"
        | some headCid =>
          let kval? : Option Expr :=
            match body with
            | .term valS => elabExpr 256 st us loc cx (some kty) valS
            | .whereFields flds =>
              match st.env.findStruct headCid with
              | none => none
              | some si =>
                match elabInstWhereFields st us loc cx typeArgs [] flds si.fieldTypes with
                | none => none
                | some revVals =>
                  let hdLvls := match hdExpr with
                    | .const _ ls => ls
                    | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => []
                  some (mkAppN (.const si.ctorName hdLvls) (typeArgs ++ revVals.reverse))
          match kval? with
          | none => .error "surface: invalid instance body"
          | some kval =>
            let fullTy := wrapPis kbs kty
            let fullVal := wrapLams kbs kval
            let decl : Decl :=
              { name := cid, levelParams := uparams, type := fullTy
              , deps := dedupNats (collectDeps fullTy ++ collectDeps fullVal)
              , value := some fullVal }
            match checkDecl 128 st.env decl with
            | .error msg => .error msg
            | .ok env' =>
              let bis := kbs.map (fun p => p.2.2)
              let ie : InstEntry :=
                { cid := cid, numUnivs := uparams.length, bInfos := bis
                , headCid := headCid, type := fullTy }
              .ok { st with
                env := env'
                syms := ⟨nm, cid, uparams.length, bis⟩ :: st.syms
                insts := ie :: st.insts
                nextCid := cid + 1, nextUid := nextU }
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
      | .structDecl _ _ _ _ _ | .classDecl _ _ _ _ _ | .instDecl _ _ _ _ _
      | .checkDecl _ | .noopDecl =>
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

/-- A transparent binding's value was elaborated before the binding itself
    and all locals above it. A cleared binding only has a de Bruijn index. -/
def localReference (db : Nat) (value : Option Expr) : Expr :=
  match value with
  | some v => Expr.lift (db + 1) 0 v
  | none => .bvar db

/-- Eq.refl has an implicit type followed by one explicit value.
    The low two bits encode the first binder. -/
def reflBinders : Nat × Nat := (1, 2)

/-- Transport a proof in the direction selected by its source proposition. -/
def transportProof (substHead symmHead ty motive a b eqn value : Expr) (forward : Bool) : Expr :=
  let src := if forward then a else b
  let dst := if forward then b else a
  let h := if forward then eqn else Expr.app (.app (.app (.app symmHead ty) a) b) eqn
  .app (.app (.app (.app (.app (.app substHead ty) motive) src) dst) h) value

/-- Trim only applications introduced for the candidate. The first
    remaining hole and everything after it must be elaborated as usual. -/
def solvedPrefix (openTerm : Expr → Bool) (term : Expr) (budget : Nat) : Expr :=
  match budget with
  | 0 => term
  | k + 1 =>
    match term with
    | .app f a => if openTerm (.app f a) then solvedPrefix openTerm f k else .app f a
    | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => term
termination_by structural budget

/-- Specialize the class extensionality rule to the family parameters,
    the two members and a pointwise proof in an extended context. -/
def pointwiseExt (rule : Expr) (params : List Expr) (left right dom body : Expr) : Expr :=
  .app (.app (.app (params.foldl Expr.app rule) left) right) (.lam dom body)

/-- Build a disjunction injection from the chosen constructor. -/
def disjunctIntro (ctor left right h : Expr) : Expr :=
  .app (.app (.app ctor left) right) h

/-- The branch proofs are expressed one binder deeper than the major premise. -/
def disjunctCases (elim left right goal h first second : Expr) : Expr :=
  .app (.app (.app (.app (.app (.app elim left) right) goal) h) (.lam left first))
    (.lam right second)

/-- Extend a selected membership equivalence along the right branch of Or. -/
def extendMembership (trans congr refl p a b b' rule sub disj : Expr) : Expr :=
  let old := Expr.app (.app disj a) b
  let new := Expr.app (.app disj a) b'
  let right := Expr.app (.app (.app (.app (.app (.app congr a) a) b) b')
    (.app refl a)) sub
  .app (.app (.app (.app (.app trans p) old) new) rule) right

/-- Transport a hypothesis forward, scope its replacement, and transport the
    completed subproof back to the original target. -/
def simplifyAtBoth (iffId : Nat) (hyp goal proof ty body : Expr) : Expr :=
  .app (.proj iffId 1 goal) (.letE ty (.app (.proj iffId 0 hyp) proof) body)

/-- A selected rule must be a global declaration. Repeated or reordered
    selections have the same effect on that declaration. -/
def selectedRule (old cid : Nat) (sameName global : Bool) : Nat :=
  if sameName && global then cid else old

def focusMembership (iffId : Nat) (hEq gEq : Option Expr)
    (h hTy body : Expr) : Expr :=
  let inner := match hEq with
    | some eq => Expr.letE hTy (.app (.proj iffId 0 eq) h) body
    | none => body
  match gEq with
  | some eq => .app (.proj iffId 1 eq) inner
  | none => inner

/-- The two arrows required by the equivalence constructor. Lift the
    result of each implication into the scope of its premise. -/
def iffConstructorTargets (a b : Expr) : Expr × Expr :=
  (.forallE a (Expr.lift 1 0 b), .forallE b (Expr.lift 1 0 a))

def binaryConstructorProof (intro a b first second : Expr) : Expr :=
  .app (.app (.app (.app intro a) b) first) second

/-- Prefer the group projections for rigid quotients and reducible quotient
    carriers. The ordinary passes remain in the candidate stream. -/
def projectionCandidates (isQuotient : Bool) (preferred : Nat → Bool)
    (ordinary : List Nat) : List Nat :=
  if isQuotient then ordinary.filter preferred ++ ordinary else ordinary

/-- Select group projections when the local context has a group on the
    requested variable. A commutative parent requires the stronger instance. -/
def groupPreference (comm needGroup localComm localGroup : Bool) : Bool :=
  (comm && localComm) || (needGroup && (localComm || localGroup))

/-- Select the component of the original product carried by a fully applied
    projection. A projected operation is only a hint for building an equality. -/
def productComponent (prod source fst snd : Nat) (operand : Expr) : Option Expr :=
  if source = fst then some (.proj prod 0 operand)
  else if source = snd then some (.proj prod 1 operand)
  else none

def factorProjection (projTag plain first second : Bool) : Bool :=
  (projTag && plain) || (first || second)

/-- An overloaded natural literal can take its type from the opposite
    component. A bare literal on each side leaves the default in place. -/
def literalHint (leftLiteral rightLiteral defaults ground alreadyNat : Bool) : Bool :=
  (leftLiteral && !rightLiteral) && defaults && (ground && !alreadyNat)

/-- Only replay an infix expression when the operator and both endpoints
    still delimit exactly the same source expressions. -/
def replayProduct (oldRight oldEnd newRight newEnd : Nat) (parsed : Bool) : Bool :=
  (decide (oldRight = newRight) && decide (oldEnd = newEnd)) && parsed

def pairCarrier (prod a b : Expr) : Expr := .app (.app prod a) b

/-- In an existential pattern, the predicate is applied to the newly
    introduced witness. Its proof provides the next pair to split. -/
def nestedWitness (predicate : Expr) : Expr :=
  .app (Expr.lift 1 0 predicate) (.bvar 0)

def nestedIntroTerm (domain body : Expr) : Expr :=
  .lam domain body

def nestedPatternSubst (last conjunction eqPattern : Bool) : Bool :=
  last && conjunction && eqPattern

/-- Infer an omitted level from a domain of the form Sort u or Type u. -/
def argumentLevel (decl actual : Level) : Option (Nat × Level) :=
  match decl with
  | .param name => some (name, actual)
  | .succ base =>
    match base with
    | .param name =>
      match actual with
      | .succ u => some (name, u)
      | .zero | .max _ _ | .imax _ _ | .param _ => none
    | .zero | .succ _ | .max _ _ | .imax _ _ => none
  | .zero | .max _ _ | .imax _ _ => none

/-- A level replacement preserves the parameter order. -/
def reviseLevels (name : Nat) (value : Level) : List (Nat × Level) → List Level
  | [] => []
  | (n, u) :: us => (if n == name then value else u) :: reviseLevels name value us

/-- After revising a head constant, check each prior argument in order. -/
def replayLevels (check : Expr → Expr → Bool) (head : Expr) : List Expr → Option Expr
  | [] => some head
  | arg :: rest =>
    if check head arg then replayLevels check (.app head arg) rest else none

/-- The parser reads variable declarations with the ordinary binder grammar.
    Only a nonempty, completely parsed prefix can be replayed. -/
def sectionPrefix (count : Nat) (parsed complete : Bool) : Bool :=
  decide (0 < count) && parsed && complete

/-- Visit binder groups from right to left. A group used by the declaration
    or a later selected domain also requires its own prerequisites. -/
def sectionDemand (direct required : Bool) : Bool := direct || required

def sectionDependency (direct required prior mentions : Bool) : Bool :=
  prior || (sectionDemand direct required && mentions)

/-- An anonymous instance can join the telescope when all local names
    occurring in its domain are available. -/
def sectionReplay (requested instanceGroup dependenciesReady : Bool) : Bool :=
  requested || (instanceGroup && dependenciesReady)

def sectionCursor (prev stop body : Nat) : Nat := if prev = stop then body else prev

/-- A declaration may need only part of a shared binder. Keep all
    names during validation, and only the required ones during replay. -/
def sectionName (validating single direct required : Bool) : Bool :=
  validating || single || sectionDemand direct required

def sectionUnavailable (mentioned inContext : Bool) : Bool :=
  mentioned && !inContext

def sectionPrefixStart (prevStart prevEnd next : Nat) : Nat :=
  if prevStart < prevEnd ∧ prevEnd + 1 = next then prevStart else next

/-- Field projections may be relevant to either a local field or a subobject
    taken as a type. Scalar actions can use either argument as a carrier. -/
def fieldPreference (carrier localField coeSrc coeDst projection action source target : Bool) : Bool :=
  ((carrier || localField) && projection) ||
    (action && ((coeSrc && source) || (coeDst && target)))

/-- Recover the first partially applied class from an application spine.
    Fuel is the number of outer arguments remaining to strip. -/
def scalarPrefix (fuel : Nat) (term : Expr) : Expr :=
  match fuel with
  | 0 => term
  | n + 1 =>
    match term with
    | .app f _ => scalarPrefix n f
    | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => term
termination_by structural fuel

/-- A local field on the first parameter can supply scalar actions and
    unary parents. Priority is independent of candidate validation. -/
def scalarPriority (usual localField projection : Bool) : Bool :=
  usual || (localField && projection)

/-- A type argument may be a carrier presented by an instance of CoeSort.
Perform this conversion before comparing the sort or inferring its level.
The application still checks the inferred type of the returned term. -/
def sortArgument (coerce : Expr → Expr) (domain arg : Expr) : Expr :=
  match domain with
  | .sort _ => coerce arg
  | .bvar _ | .const _ _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => arg

/-- A binder that names a collection needs its carrier. Prefer the sort
    inferred from the collection before trying the default level. -/
def chooseBinderSort (inferred fallback : Expr) (changed : Bool) : Expr :=
  if changed then inferred else fallback

/-- Apply a carrier instance at the original declaration universes and
    arguments, followed by the subobject itself. -/
def carrierInstance (cid : Nat) (levels : List Level) (args : List Expr) (item : Expr) : Expr :=
  .app (args.foldl Expr.app (.const cid levels)) item

def checkedCarrierInstance (check : Expr → Expr → Bool) (goal term : Expr) : Option Expr :=
  if check term goal then some term else none

/-- Compose the two owner projections, taking parameters from the owner
    of each projection. The level lists can differ. -/
def viaSubobject (projection instanceId : Nat) (us vs : List Level)
    (ownerArgs baseArgs : List Expr) (obj : Expr) : Expr :=
  carrierInstance instanceId vs baseArgs (carrierInstance projection us ownerArgs obj)

/-- A local instance has priority at every search depth. A projected
    instance is eligible only after successful validation at this target. -/
def carrierSearch (check : Expr → Expr → Bool) (goal : Expr)
    (found : Option Expr) (term : Expr) (fallback : Option Expr) : Option Expr :=
  match found with
  | some v => some v
  | none =>
    match checkedCarrierInstance check goal term with
    | some out => some out
    | none => fallback

/-- A repeated ground application is a failed candidate. A later rule
    must still build the requested instance. Compare both child ids. -/
def directInstanceCycle (known : Bool) (parentTag childTag pf pa cf ca : Nat) : Bool :=
  known && parentTag == 3 && childTag == 3 && pf == cf && pa == ca

def resolveSubgoal (cycle : Bool) (search : Unit → Option Expr) : Option Expr :=
  if cycle then none else search ()

/-- A telescope returning its first parameter can recover a missing universe
from the sort of the expected type. The index counts intervening binders. -/
def returnedSortLevel (arity key : Nat) (result domain : Expr)
    (expected : Option Level) (fallback : Level) : Level :=
  match result with
  | .bvar i =>
    match domain with
    | .sort u =>
      match u with
      | .param k => if i + 1 == arity && k == key then expected.getD fallback else fallback
      | .zero | .succ _ | .max _ _ | .imax _ _ => fallback
    | .bvar _ | .const _ _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => fallback
  | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => fallback

/-- A ring is projected through a division ring, a commutative ring
    directly through the field. Check the local instance for the selected
    parent before deriving it from the field on the carrier. -/
def ringParent (asRing : Bool) (localComm localDiv localField : Option Expr)
    (owner : Expr) (parent : Bool → Expr → Option Expr)
    (ring : Expr → Option Expr) : Option Expr :=
  let source := match (if asRing then localDiv else localComm) with
    | some c => some c
    | none => parent asRing (localField.getD owner)
  if asRing then source.bind ring else source

def checkedRingParent (asRing : Bool) (localComm localDiv localField : Option Expr)
    (owner : Expr) (parent : Bool → Expr → Option Expr)
    (ring : Expr → Option Expr) (check : Expr → Bool) : Option Expr :=
  (ringParent asRing localComm localDiv localField owner parent ring).bind fun x =>
    if check x then some x else none

/-- Compose projections only when the preceding instance was found. -/
def classPath (project : Expr → Nat → Option Expr) (start : Expr) :
    List Nat → Option Expr
  | [] => some start
  | p :: ps =>
    match project start p with
    | none => none
    | some next => classPath project next ps

/-- Extend the base field's action to the carrier of an intermediate field.
The extra scalar universe and type are those of the base field. -/
def scalarExtension (decl : Nat) (u v : Level) (K L fieldK fieldL alg subfield
    comm action tower : Expr) : Expr :=
  [K, K, L, fieldK, fieldL, alg, subfield, comm, action, alg, tower].foldl
    Expr.app (.const decl [u, u, v])

/-- A class projection path gives only a candidate. Require the complete
inferred instance type to match the original goal at the current binders. -/
def validateClassPath (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal : Expr) (candidate : Option Expr) : Option Expr :=
  match candidate with
  | none => none
  | some proof =>
    match infer proof with
    | none => none
    | some ty => if check ty goal then some proof else none

/-- Preserve the levels on an owner when deriving its SetLike instance.
    An earlier instance takes precedence over the checked projection. -/
def sortFromSetLike (prior : Option Expr) (owner : Expr)
    (setLike coeSort infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal : Expr) : Option Expr :=
  match prior with
  | some p => some p
  | none => validateClassPath infer check goal ((setLike owner).bind coeSort)

/-- Replay a polymorphic application after discovering a sort argument.
    A supplied level is rigid. The type of the extended spine is inferred
    anew whenever replay changes the function. -/
def implicitLevelReplay (fixed failed sort : Bool) (original : Expr)
    (replay : Expr → Option Expr) : Expr :=
  if !fixed && failed && sort then (replay original).getD original else original

def replayResultType (changed : Bool) (fn arg : Expr)
    (previous : Option Expr) (infer : Expr → Option Expr) : Option Expr :=
  if changed then infer (.app fn arg) else previous

/-- Find the first explicit argument without consuming input. The mask
    encodes two bits per binder, in declaration order. -/
def firstVisibleDomain (fuel mask : Nat) (ty : Expr) : Option Expr :=
  Nat.rec (motive := fun _ => Nat → Expr → Option Expr) (fun _ _ => none)
    (fun _ tail info t =>
      match t with
      | .forallE dom body =>
        if info % 4 == 0 then some dom else tail (info / 4) body
      | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _
      | .letE _ _ _ | .lit _ | .proj _ _ _ => none) fuel mask ty

/-- Use a local argument's type only when no level has been determined
    and both types have the same known head. -/
def localArgumentLevel (prior head actual hint : Nat) : Nat :=
  if prior == 0 && head != 0 && head == actual then hint else prior

/-- Powers on a quotient or coerced type keep their original carrier.
This retains the instance head needed by a following numeral. -/
def powerCarrier (quotient coerced : Bool) (written reduced : Expr) : Expr :=
  if quotient || coerced then written else reduced

/-- Give local zero and one instances priority. The numeral projection
is usable only when its inferred type matches the whole OfNat goal. -/
def identityLiteral (n : Nat) (localValue inherited : Option Expr)
    (project infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal : Expr) : Option Expr :=
  if n < 2 then
    let source := match localValue with
      | some inst => some inst
      | none => inherited
    validateClassPath infer check goal (source.bind project)
  else none

/-- For a carrier with several paths to a nonassociative parent, choose a
    direct projection of the requested associative class. Select the local
    instance of that class before the field-derived one. -/
def directParent (near inherited : Option Expr) (proj : Expr → Option Expr) :
    Option Expr := (near.orElse fun _ => inherited).bind proj

def directParentChecked (near inherited : Option Expr)
    (proj infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal : Expr) : Option Expr :=
  validateClassPath infer check goal (directParent near inherited proj)

/-- A one-rule rewrite after a disjunction split runs in both contexts.
    Its rule name must be bound in each branch. -/
def sharedRewrite (kinds : List Nat) (op rw lhs rhs name : Nat) : Bool :=
  if bytesEq kinds [70, 45, 71, 1, 34, 1, 35] then
    op == rw && lhs == name && rhs == name
  else false

/-- The first branch resumes after the closing bracket. Only its consumed
    suffix can precede the second branch's continuation. -/
def rewriteContinuation (bracketEnd consumed limit : Nat) : Option Nat :=
  if decide (bracketEnd ≤ consumed) && decide (consumed ≤ limit) then some consumed
  else none

/-- Instantiate the candidate and its target with the same assignments
    before validation in the local context. -/
def finishBranch (solve : MVarState → MVarState) (mvs : MVarState)
    (validate : Expr → Expr → Bool) (target candidate : Expr) : Option Expr :=
  let resolved := solve mvs
  let proof := zonkExpr 256 resolved candidate
  if validate proof (zonkExpr 256 resolved target) then some proof else none

/-- A pair after the second alternative introduces a hidden disjunct.
    The binder types and the expected proposition are in the outer scope. -/
def rightBranchPattern (tokens : List Nat) : Bool :=
  (bytesPrefix [65, 1, 46, 1, 66] tokens).isSome

def disjunctBody (lift : Expr → Expr) (ty target : Expr)
    (eliminate : Expr → Expr → Expr → Expr) : Expr :=
  .lam ty (eliminate (.bvar 0) (lift ty) (lift target))

/-- A bullet starts a sibling goal. An unqualified simp must finish its
    current proof before the enclosing tactic can process that bullet. -/
def simpContinues (kind : Nat) (starts : Bool) : Bool :=
  if kind == 49 then false else starts

/-- Build a Fin-indexed function from the end of the literal towards the front.
    The first component records the exact length of the tail. -/
def vectorStep (cons : Expr) (tail : Nat × Expr) (x : Expr) : Nat × Expr :=
  (tail.1 + 1, .app (.app (.app cons (.lit (.natVal tail.1))) x) tail.2)

def vectorLiteral (nil cons : Expr) (xs : List Expr) : Nat × Expr :=
  xs.reverse.foldl (vectorStep cons) (0, nil)

/-- Count UTF-8 lead bytes, ASCII token widths and physical line breaks.
    Finishing a buffered identifier consumes no input byte. -/
def columnAfter (column byte width : Nat) : Nat :=
  if width == 0 then column
  else if byte == 10 || byte == 13 then 0
  else if byte < 128 then column + width
  else if byte < 192 then column else column + 1

/-- Only a following, ungrouped token can end a layout-sensitive value. -/
def endsLetValue (anchor start cursor depth column : Nat) : Bool :=
  decide (start < cursor) && depth == 0 && decide (column ≤ anchor)

def letValueLimit (anchor start : Nat) (cells : List (Nat × Nat)) : Nat :=
  let rec walk (cursor : Nat) : List (Nat × Nat) → Nat
    | [] => cursor
    | (depth, col) :: rest =>
      if endsLetValue anchor start cursor depth col then cursor
      else walk (cursor + 1) rest
  walk start cells

/-- Find an omitted level in a family argument. Only compare result sorts
after peeling the same number of binders. A proposal still requires checking
the complete argument type against the revised domain. -/
def familyLevel (fuel : Nat) (schema actual : Expr) : Option (Nat × Level) :=
  match schema with
  | .sort u =>
    match actual with
    | .sort v => argumentLevel u v
    | .forallE _ _ | .bvar _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none
  | .forallE _ f =>
    match actual with
    | .forallE _ g =>
      match fuel with
      | 0 => none
      | k + 1 => familyLevel k f g
    | .sort _ | .bvar _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none
  | .bvar _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => none
termination_by structural fuel

/-- The explicit application marker exposes term arguments. Only a
    universe list after the name fixes the head levels. -/
def explicitLevelSource (marker name following : Nat) (head : Expr) : Option Nat :=
  if marker == 75 && name == 1 && following != 36 then
    match head with
    | .const cid _ => some cid
    | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => none
  else none

/-- Dereferenced applications in the ambient scope may be compared directly
    when every name lies below the reserved range for unknowns. -/
def directComparison (cap locals context depth : Nat) (a b : Expr) : Bool :=
  (depth == locals && depth == context) && (a.constsBelow cap && b.constsBelow cap)

/-- Only the kernel can decide equality in the direct branch. -/
def groundUnification (cap locals context depth : Nat) (a b : Expr)
    (check : Expr → Expr → Bool) : Option Bool :=
  if directComparison cap locals context depth a b then some (check a b)
  else none

/-- An application can infer an earlier type argument from a value assigned
    to a later implicit parameter. Both slots must be local to this call. -/
def implicitTypeRange (start target child stop limit owner value depth : Nat) : Bool :=
  decide (start ≤ target) && decide (target < child) && decide (child < stop) &&
  decide (stop ≤ limit) && owner == depth && value == depth

/-- Only a fresh, ordinary sort parameter may receive a type this way.
    Both the solution and its inferred type must be free of unknown names. -/
def implicitTypeSource (bound target : Nat) (slot arg : MVarEntry) : Option (Expr × Expr) :=
  match slot.val with
  | some _ => none
  | none =>
    if slot.isInst || arg.isInst then none
    else
      match slot.ty with
      | .sort u =>
        match arg.val with
        | none => none
        | some value =>
          match arg.ty with
          | .const name _ =>
            if name == mvarBase + target && value.constsBelow bound then some (value, .sort u)
            else none
          | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
          | .lit _ | .proj _ _ _ => none
      | .bvar _ | .const _ _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
      | .lit _ | .proj _ _ _ => none

def implicitTypeHint (bound : Nat) (infer : Expr → Option Expr)
    (check : Expr → Expr → Bool) (value sort : Expr) : Option Expr :=
  match infer value with
  | none => none
  | some proposal =>
    if proposal.constsBelow bound && check proposal sort then some proposal else none

/-- Closed numeric negations use a checked decision proof. For divisibility
    prove that the remainder is nonzero and apply the imported implication. -/
def numericNegation (closed numeric equality divisibility : Bool) : Bool :=
  closed && numeric && (equality || divisibility)

def applyContra (implication negation domain : Expr) : Expr :=
  .lam domain (.app (Expr.lift 1 0 negation)
    (.app (Expr.lift 1 0 implication) (.bvar 0)))

/-- An explicit type following an anonymous constructor determines the
    structure before any constructor fields are elaborated. -/
def constructorAnnotation (first : Nat) (closed typed : Bool) : Bool :=
  first == tokTag .langle && (closed && typed)

def constructorField (sortOf : Expr → Expr) (ty : Expr) (parse : Expr → Option Expr) : Option Expr :=
  parse (sortOf ty)

/-- Descending to a tighter precedence on the same operand consumes
    no nesting budget. Re-entering a precedence or starting a nested
    expression takes one frame. -/
def parserFrame (depth : Nat) (nested : Bool) : Nat :=
  if nested then depth + 1 else depth

/-- A frame counts nested expressions and pending tactic continuations.
    Compare before descending and reject exhaustion. -/
def parserFrameBudget : Nat := 256

def parserFrameOpen (depth : Nat) : Bool := decide (depth < parserFrameBudget)

/-- A group tactic closes by reflexivity or pulls a checked equation
    back across the first matching rewrite. A step at zero fuel fails. -/
def groupRewriteSearch (trivial : Expr → Option Expr)
    (step : Expr → Option (Expr × Expr))
    (validate : Expr → Expr → Expr → Option Expr) : Nat → Expr → Option Expr
  | 0, goal => trivial goal
  | fuel + 1, goal =>
    match trivial goal with
    | some term => some term
    | none => do
      let (next, equation) ← step goal
      let tail ← groupRewriteSearch trivial step validate fuel next
      validate goal equation tail

/-- The last bare simp phase uses identity laws only when earlier
    simplification did not close the equation. -/
def finishSimpIdentity (first : Option Expr) (trivial : Expr → Option Expr)
    (step : Expr → Option (Expr × Expr))
    (check : Expr → Expr → Expr → Option Expr) (goal : Expr) : Option Expr :=
  match first with
  | some p => some p
  | none => groupRewriteSearch trivial step check 12 goal

/-- A group invocation after a rewrite continues the tactic sequence.
    A separator has already been consumed by lookahead. -/
def equationContinuation (ordinary identifier groupName : Bool) : Bool :=
  ordinary || (identifier && groupName)

/-- A group law can discharge a goal in either direction. Preserve the
    original target when checking the instantiated (possibly reversed)
    proof. Fall back to rewriting when no checked proof was obtained. -/
def groupLawChoice (goal : Expr) (candidate : Option Expr)
    (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (rewrite : Expr → Option Expr) : Option Expr :=
  match validateClassPath infer check goal candidate with
  | some p => some p
  | none => rewrite goal

def groupPairLaw (law carrier inst a b : Expr) : Expr :=
  .app (.app (.app (.app law carrier) inst) a) b

/-- Associativity can normalize two products with a left nesting. An
    unsuccessful normalization leaves the original goal to the full tactic. -/
def associateProducts (lhs rhs nestedL nestedR : Bool) : Bool :=
  lhs && rhs && (nestedL || nestedR)

def groupProofSearch (goal : Expr) (useAssoc : Bool)
    (assoc general : Expr → Option Expr) : Option Expr :=
  match (if useAssoc then assoc goal else none) with
  | some proof => some proof
  | none => general goal

/-- Elaborate an explicit coercion at a known expected type. A conversion
    can return the operand itself only if the resulting type still matches. -/
def explicitCast (target operand : Option Expr) (convert : Expr → Expr → Expr)
    (infer : Expr → Option Expr) (unify : Expr → Expr → Bool) : Option Expr := do
  let ty ← target
  let term ← operand
  let result := convert term ty
  let found ← infer result
  if unify found ty then some result else none

/-- A prefix operand belongs to its cast. It must not discard the result
type as a following argument of an ordinary application would. -/
def castHeadTarget (kind : Nat) (more intrinsic : Bool) (expected : Option Expr) :
    Option Expr :=
  if intrinsic || kind == 114 then expected
  else if more then none else expected

/-- At equality formation, a natural number on the right can be
    coerced to a known target. No conversion proves the equality. -/
def equalityOperand (actualNat targetNat known : Bool)
    (rhs : Expr) (coerce : Expr → Expr) : Expr :=
  if actualNat && !targetNat && known then coerce rhs else rhs

def equalityWithOperand (eq : Expr) (lhs rhs type : Expr)
    (actualNat targetNat known : Bool) (coerce : Expr → Expr) : Expr :=
  .app (.app (.app eq type) lhs) (equalityOperand actualNat targetNat known rhs coerce)

/-- A bare witness followed by membership binds a single variable. The
collection type gives a provisional domain for the witness. -/
def memberBinder (first second : Nat) : Bool :=
  first == 1 && second == 84

/-- Elaborate the collection and body under the witness binder. Both can
    refer to the witness. Membership is the left conjunct. -/
def boundedExists (existsId andId : Nat) (u : Level) (domain collection body : Expr)
    (membership : Expr → Expr → Option Expr) : Option Expr :=
  match membership collection (.bvar 0) with
  | none => none
  | some test =>
    let pair := Expr.app (.app (.const andId []) test) body
    some (.app (.app (.const existsId [u]) domain) (.lam domain pair))

/-- Each equality line checks a proof against its own endpoints. -/
def calcEquation (u : Level) (α a b : Expr) : Expr :=
  .app (.app (.app (.const cidEq [u]) α) a) b

def calcExtend (u : Level) (α a b c : Expr) (prior : Option Expr)
    (line : Expr) : Expr :=
  match prior with
  | none => line
  | some p =>
    .app (.app (.app (.app (.app (.app (.const cidEqTrans [u]) α) a) b) c) p) line

def calcLine (check : Expr → Expr → Option Expr)
    (u : Level) (α a b c : Expr) (prior : Option Expr) (proof : Expr) : Option Expr := do
  let line ← check (calcEquation u α b c) proof
  pure (calcExtend u α a b c prior line)

def nextCalcLine (kind name eq hole : Nat) : Bool :=
  kind == 1 && name == hole && eq == 41

/-- Order candidates for cardinality goals. Keep the ordinary search
    available when no preferred instance typechecks. -/
def cardinalityPriority (subgroup units residue nonempty one finite fintype : Bool) : Bool :=
  (subgroup && (nonempty || one || finite)) ||
    (units && (nonempty || one || finite)) || (residue && (finite || fintype))

def cardinalityCandidate (active : Bool) (candidate : Option Expr)
    (infer : Expr → Option Expr) (check : Expr → Expr → Bool)
    (goal : Expr) : Option Expr :=
  if active then validateClassPath infer check goal candidate else none

/-- A normalized subtype can obtain finiteness from its ambient type.
    This optimization changes only the initial set of candidates. -/
def preferSubtypeFinite (subtype finite prior : Bool) : Bool :=
  (subtype && finite) || prior

/-- When one side is a lambda applying a fresh predicate to its
    nearest bound variable, compare the predicate in the outer context.
    Only consider a function whose domain unifies with the binder type. -/
def etaPredicatePair (current localCount : Nat) (hole : Option Expr)
    (fn : Expr) (domFits : Bool) : Option (Expr × Expr) :=
  if current == localCount && domFits then
    match hole with
    | some p => some (p, fn)
    | none => none
  else none

/-- Check the complete application spine before projecting a group operand.
    Homogeneous multiplication has two fewer type arguments than HMul. -/
def groupOperandHead (inverse : Bool) (name arity mul hmul inv : Nat) : Bool :=
  if inverse then name == inv && arity == 3
  else (name == mul && arity == 4) || (name == hmul && arity == 6)

def groupInverseRank (localGroup goalInverse toInv prior : Bool) : Bool :=
  prior || (localGroup && goalInverse && toInv)

/-- Read the three arguments of the source of associativity. The
    explicit projections must succeed before building the rule. -/
def tripleProduct (mulLeft mulRight : Expr → Option Expr) (e : Expr) :
    Option (Expr × Expr × Expr) :=
  match mulLeft e with
  | none => none
  | some ab =>
    match mulRight e with
    | none => none
    | some c =>
      match mulLeft ab with
      | none => none
      | some a =>
        match mulRight ab with
        | none => none
        | some b => some (a, b, c)

def applyAssociativity (rule carrier inst a b c : Expr) : Expr :=
  .app (.app (.app (.app (.app rule carrier) inst) a) b) c

def associateCandidate (goal : Expr) (quick : Option Expr)
    (infer : Expr → Option Expr) (same : Expr → Expr → Bool) :
    Option Expr := validateClassPath infer same goal quick

/-- A tactic proof attached to a local fact ends before the next
    ungrouped token at or to the left of the declaration column.
    The surrounding tactic continues with its original token limit. -/
def haveProofEnd (kind anchor start limit : Nat) (cells : List (Nat × Nat)) : Nat :=
  if kind == 56 then min limit (letValueLimit anchor start cells) else limit

def haveValueParser (kind : Nat) : Bool := kind == 56

/-- When applying an order proof to a membership proof, compare the
    resolved element type with the first binder of the reduced relation.
    A mismatch preserves the original function for ordinary elaboration. -/
def orderMemberApplication (resolve : Expr → Expr) (same : Expr → Expr → Bool)
    (fn member elementType domain : Expr) : Expr :=
  if same (resolve elementType) (resolve domain) then .app fn member else fn

/-- A singleton equation may drive repeated simplification. The
    membership rules keep their separate treatment of local hypotheses. -/
def singleEquationSelection (global ident closed special shadowed : Bool) : Bool :=
  global && ident && closed && !special && !shadowed

def selectedEquationProof (before after : Expr) (step : Option Expr)
    (continueProof : Expr → Option Expr) (pull : Expr → Expr → Expr)
    (verify : Expr → Expr → Bool) : Option Expr :=
  match step with
  | none => none
  | some rule =>
    match continueProof after with
    | none => none
    | some proof =>
      let result := pull rule proof
      if verify result before then some result else none

/-- A natural literal supplies a predecessor for a positivity proof only
    when it is nonzero. The inferred proposition must match the entire goal. -/
def literalSuccessorProof (succPos : Nat) (n : Nat) (accept : Expr → Bool) : Option Expr :=
  match n with
  | 0 => none
  | n + 1 =>
    let proof := Expr.app (.const succPos []) (.lit (.natVal n))
    if accept proof then some proof else none

/-- A dependent coercion can expose its result as a lambda applied to
    the term argument. Instantiate just this binder before matching the
    expected type, keeping the head of a quotient or subtype visible. -/
def resultBetaStep (actual : Expr) : Expr :=
  match actual with
  | .app f arg =>
    match f with
    | .lam _ body => Expr.instantiate arg 0 body
    | .app _ _ | .bvar _ | .sort _ | .const _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => actual
  | .lam _ _ | .bvar _ | .sort _ | .const _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => actual

/-- A subgroup record extends two structures. The carrier and its
    multiplication proof belong to the innermost constructor. Check the
    fields in order against the domain of the constructor at each step. -/
def subgroupRecord (semigroup monoid group carrier mulMem oneMem invMem : Expr) : Expr :=
  let inner := Expr.app (.app semigroup carrier) mulMem
  let parent := Expr.app (.app monoid inner) oneMem
  Expr.app (.app group parent) invMem

def checkedSubgroupRecord (verify : Expr → Expr → Bool)
    (expected semigroup monoid group carrier mulMem oneMem invMem : Expr) : Option Expr :=
  let record := subgroupRecord semigroup monoid group carrier mulMem oneMem invMem
  if verify record expected then some record else none

/-- A rewrite searches the proposition of an applied motive. Reducing
    the immediate binder preserves the equality head and its operands. -/
def rewriteGoal (project : Expr → Expr) (simpMode : Bool) (goal : Expr) : Expr :=
  let reduced := resultBetaStep goal
  if simpMode then project reduced else reduced

/-- Reduce a membership predicate only after matching the instantiated
    declaration to both sides and checking conversion of the result. -/
def checkedPredicateBody (lemmaMatches : Bool) (convert : Expr → Expr → Bool)
    (original body value : Expr) : Option Expr :=
  let reduced := Expr.instantiate value 0 body
  if lemmaMatches && convert original reduced then some reduced else none

/-- A shadowing fact is local to the continuation and has the original
    proof as its value. No local assumption is discarded. -/
def predicateScope (ty : Expr) (db : Nat) (continuation : Expr) : Expr :=
  .letE ty (.bvar db) continuation

def predicateProgress (targetChanged contextChanged : Bool) : Bool :=
  targetChanged || contextChanged

/-- Pending names of declaration parameters survive parsing quantifiers
    in the domain. Each writer updates only the addressed slot. -/
def pendingBinderWrite (names : Nat → Nat) (slot name : Nat) : Nat → Nat :=
  fun i => if i == slot then name else names i

def pendingBinderSlot (base index : Nat) : Nat := base + index

/-- After rewriting, an explicit closing tactic, including a first
    alternative block, owns goals requiring conversion. -/
def rewriteAutoClose (explicit first syntactic convertible : Bool) : Bool :=
  if explicit || first then syntactic else convertible

/-- A bounded syntactic hint for the group equations. A zero identifier
    means an absent operand. The hint never supplies an equality proof. -/
def groupRuleFits (same : Nat → Nat → Bool) (unit : Nat → Bool)
    (rule left right inv ll lr rl il ir ilr irl ii ilhs : Nat) : Bool :=
  let pair := fun (a b : Nat) => a != 0 && b != 0 && same a b
  match rule with
  | 0 => pair lr ir
  | 1 => pair ilr right
  | 2 => pair left irl
  | 3 => pair il rl
  | 4 => pair left ir
  | 5 => pair il right
  | 6 => ii != 0
  | 7 => unit inv
  | 8 => unit right
  | 9 => unit left
  | 10 => ilhs != 0
  | 11 => ll != 0
  | _ => false

def groupHint (fits : Nat → Bool) (first second : Nat → Nat) :
    Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, term =>
    if term == 0 then 0
    else if fits term then term
    else
      let a := groupHint fits first second fuel (first term)
      if a != 0 then a else groupHint fits first second fuel (second term)

def groupHintSearch (goal : Expr) (hint fallback : Expr → Option Expr) : Option Expr :=
  match hint goal with
  | some proof => some proof
  | none => fallback goal

/-- Additional instances of the selected equation can be replaced
    directly when they convert. All other sites keep the ordinary
    rewrite proof and the original continuation. -/
def selectedConversion (check : Expr → Expr → Bool)
    (resolve : Expr → Option Expr) (original : Expr) : Expr :=
  match resolve original with
  | some target => if check original target then target else original
  | none => original

def selectedRepeat (same check : Expr → Expr → Bool) (resolve : Expr → Option Expr) :
    Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let next := selectedConversion check resolve e
    if same next e then e else selectedRepeat same check resolve n next

/-- Both the search term and its enclosing target cross a new binder.
    This also applies when a replacement descends under a let. -/
def rewriteLiftPair (left right : Expr) : Expr × Expr :=
  (Expr.lift 1 0 left, Expr.lift 1 0 right)

def rewriteLiftDepth : Nat := 128

/-- Splitting a finite domain requires a proof at zero and for every
    successor. An unavailable branch fails the entire construction. -/
def finAlternatives (step : Nat → Expr → Expr → Option Expr)
    (empty : Nat → Option Expr) (pick : Nat → Option Expr) : Nat → Nat → Option Expr
  | 0, start => empty start
  | n + 1, start => do
    let here ← pick start
    let rest ← finAlternatives step empty pick n (start + 1)
    step n here rest

def finContinuation (cases : Nat) (shared bare : Bool) : Bool :=
  cases == 0 || shared || (cases == 1 && bare)

/-- The finite index is abstracted from the lifted goal. -/
def finAbstract (replace : Expr → Expr → Expr → Expr) (ty x goal : Expr) : Expr :=
  .forallE ty (replace (Expr.lift 1 0 x) (.bvar 0) (Expr.lift 1 0 goal))

/-- A local rule with an explicit dependent parameter may also be
    specialized by matching its conclusion against the goal. -/
def applySpecializes (global implicitArg localRule : Bool) : Bool :=
  (implicitArg || global) || localRule

def finBranchTarget (reduce : Expr → Expr) (check : Expr → Expr → Bool)
    (requested progressed : Bool) (goal : Expr) : Option Expr :=
  let target := reduce goal
  if (!requested || progressed) && check goal target then some target else none

/-- Count every delimiter that can enclose separators while looking
    ahead for an outer tuple. The parser checks matching token kinds. -/
def hintDepth (depth token : Nat) : Nat :=
  if token == 30 || token == 32 || token == 34 || token == 36 || token == 65 then depth + 1
  else if token == 31 || token == 33 || token == 35 || token == 66 then depth - 1
  else depth

def hintComma (depth token : Nat) : Bool := token == 46 && depth == 1

def hintAnnotation (first : Nat) (colon : Bool) : Bool :=
  colon && !(first == 17 || first == 18 || first == 19 || first == 56 ||
             first == 61 || first == 83)

/-- Build an eliminator for a goal quantified over a product. The motive
    keeps the entire original codomain, including any later hypotheses. -/
def productMotive (ty body : Expr) : Expr := .lam ty body

def productIntro (recursor alpha beta motive branch : Expr) : Expr :=
  .app (.app (.app (.app recursor alpha) beta) motive) branch

def productIntroProof (check : Expr → Expr → Bool) (goal proof : Expr) : Option Expr :=
  if check proof goal then some proof else none

/-- A terminal done in a parenthesized alternative closes the parser
    span only if the prefix consumes every token and solves the goal. -/
def terminalDone (group semi named : Bool) (stop : Nat) : Nat :=
  if group && semi && named && 2 < stop then stop - 2 else stop

def closedAlternative (check : Expr → Expr → Bool) (goal : Expr)
    (atPos stop : Nat) (proof : Option Expr) : Option Expr :=
  if atPos == stop then
    match proof with
    | some e => if check e goal then some e else none
    | none => none
  else none

/-- A singleton table for associativity still uses the position of
    mul_assoc in the full group rule table. -/
def groupRuleIndex (start index : Nat) : Nat := start + index

def associationRule : Nat := 11

/-- Applying a subset to a membership goal inserts the implicit point
    before parsing the proof of membership in the smaller set. -/
def applyInclusion (check : Expr → Expr → Bool) (goal inclusion point : Expr)
    (premise : Option Expr) : Option Expr :=
  match premise with
  | none => none
  | some h =>
    let candidate := Expr.app (.app inclusion point) h
    if check candidate goal then some candidate else none

def inclusionSetArgument (check : Expr → Bool) (last : Option Expr) : Option Expr :=
  match last with
  | some s => if check s then some s else none
  | none => none

/-- Products with different implicit argument lists can share both
    operands. Supplying these constraints precedes full unification. -/
def productConstraints (split : Expr → Option (Expr × Expr × Expr)) :
    Nat → Expr → Expr → List (Expr × Expr)
  | 0, p, t => [(p, t)]
  | n + 1, p, t =>
    match split p with
    | none => [(p, t)]
    | some lhs =>
      match split t with
      | none => [(p, t)]
      | some rhs =>
        (lhs.1, rhs.1) ::
          (productConstraints split n lhs.2.1 rhs.2.1 ++
           productConstraints split n lhs.2.2 rhs.2.2)

def matchProducts (unify : Expr → Expr → Bool) (assign : Expr → Expr)
    (p t : Expr) : Bool := unify (assign p) (assign t)

/-- Instantiate solved assignments in the context of the witness
    before substituting under a dependent predicate. The enclosing
    constructor still uses the original witness. -/
def witnessTarget (zonk : Nat → Expr → Expr) (app : Expr → Expr → Expr)
    (context : Nat) (predicate witness : Expr) : Expr :=
  app predicate (zonk context witness)

/-- Compose a verified step for a pair with a step on its right
    component. The result has to prove the equivalence at the input. -/
def productOneStep (check : Expr → Expr → Bool)
    (liftRight : Expr → Expr → Expr) (input step : Expr)
    (sub : Option Expr) : Option Expr :=
  let term := match sub with
    | some p => liftRight step p
    | none => step
  if check term input then some term else none

def productOneSelected (single global unshadowed : Bool) : Bool :=
  single && global && unshadowed

/-- Instantiate the codomain of each argument in an application.
    Occurrences under further binders lift the whole argument. -/
def dependentApplicationBody (arg body : Expr) : Expr :=
  Expr.instantiate arg 0 body

def applicationSubstitutionDepth : Nat := 128

/-- A projected rule can already carry some implicit arguments. Infer
    the missing arguments against its conclusion before supplying premises. -/
def applicationRuleOpen (tag : Nat) : Bool := tag == 0 || tag == 2 || tag == 3

def applicationRuleType (infer kernel : Expr → Option Expr) (openArgs : Bool)
    (fn : Expr) : Option Expr :=
  if openArgs then infer fn else kernel fn

def applicationRuleResult (check : Expr → Expr → Bool) (p goal : Expr) : Option Expr :=
  if check p goal then some p else none

/-- A closing membership lemma must use the carrier and instance from
    the type of the actual subgroup. Check its result at the rewritten goal. -/
def subgroupIdentity (check : Expr → Expr → Bool) (goal lemma type group subgroup : Expr) :
    Option Expr :=
  let proof := Expr.app (.app (.app lemma type) group) subgroup
  if check proof goal then some proof else none

/-- The order of scripts may differ from the order in Or.elim.
    Bind each local with the corresponding proposition and restore
    constructor order when assembling the two functions. -/
def branchOrder {α : Type} (swap : Bool) (a b : α) : α × α :=
  if swap then (b, a) else (a, b)

def namedBranchSwap (imported isIdent isSwap rightPair : Bool) : Bool :=
  imported && isIdent && isSwap && !rightPair

/-- A local rewrite theorem obtained by existential elimination
    can have an applied predicate for its type. Expose the binder
    before specializing and again after consuming an argument. -/
def rewriteSchema (type : Expr) : Expr := resultBetaStep type

def rewriteSchemaNext (type arg : Expr) : Expr :=
  rewriteSchema (Expr.instantiate arg 0 type)

/-- Match the head and arity of applications of a local function.
    Its index in a nested candidate includes the intervening binders.
    The caller checks the arguments by unification or conversion. -/
def localRewriteSpine (shift : Nat) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, p, t =>
    match p with
    | .app f _ =>
      match t with
      | .app g _ => localRewriteSpine shift fuel f g
      | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => false
    | .bvar i =>
      match t with
      | .bvar j => i + shift == j
      | .app _ _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => false
    | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => false

/-- A comma after the first visible global starts a list of rewrite
    rules. Only the selected entries are eligible for conversion. -/
def equationListStart (visible opened ident closed comma : Bool) : Bool :=
  visible && opened && ident && (closed || comma)

/-- Recursion can expose another occurrence of the operator on a
    proper subterm. Refuse a replacement containing the whole redex. -/
def equationRepeat (inside containsSource : Bool) : Bool :=
  inside && !containsSource

/-- When the goal is a natural number inequality, each line can be
    an inequality or an equality. Transport reflexivity along an
    equality and compose the resulting bounds with Nat.le_trans. -/
def natCalcEvidence (a b : Expr) (byEq : Bool) (line : Expr) : Expr :=
  if byEq then
    let mot := Expr.app (.const cidNatLe []) a
    let refl := Expr.app (.const cidNatLeRefl []) a
    .app (.app (.app (.app (.app (.app (.const cidEqSubst [.succ .zero])
      (.const cidNat [])) mot) a) b) line) refl
  else line

def natCalcExtend (a b c : Expr) (prior : Option Expr) (edge : Expr) : Expr :=
  match prior with
  | none => edge
  | some p => .app (.app (.app (.app (.app (.const cidNatLeTrans []) a) b) c) p) edge

def natCalcStep (check : Expr → Expr → Option Expr) (a b c : Expr)
    (prior : Option Expr) (op : Nat) (proof : Expr) : Option Expr := do
  if op == 41 || op == 72 then
    let byEq := op == 41
    let expected := if byEq then calcEquation (.succ .zero) (.const cidNat []) b c
                    else Expr.app (.app (.const cidNatLe []) b) c
    let line ← check expected proof
    pure (natCalcExtend a b c prior (natCalcEvidence b c byEq line))
  else none

/-- A set abbreviation is expanded when the term is constructed.
    Recognize the lifted expansion at a membership site to avoid
    selecting a rule instance from inside the abbreviation first. -/
def expandedCollection (same : Expr → Expr → Bool) (slot : Option Expr)
    (shift : Nat) (collection : Expr) : Bool :=
  match slot with
  | none => false
  | some val => same (Expr.lift shift 0 val) collection

def membershipSearch (isMembership isAlias : Bool) (left element : Expr)
    (equality : Bool) : Option Expr :=
  if equality then some left else if isMembership && isAlias then some element else none

/-- During parenthesized lookahead, a top-level comma selects the
    first component of a known product as the expected type. The
    constructor parser still checks every field. -/
def tupleFirstHint (separated deferred : Bool) (fallback : Expr)
    (productDomain : Option Expr) : Expr :=
  if deferred then fallback
  else if separated then productDomain.getD fallback
  else fallback

/- Include the hidden scrutinee in the context before elaborating
   either projection or the rest of the proof. -/
def pairElimContext (pair left right : Expr) (outer : List Expr) : List Expr :=
  Expr.lift 2 0 right :: Expr.lift 1 0 left :: pair :: outer

def pairElimAt : List Expr → Nat → Option Expr
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => pairElimAt xs n

def pairElimBody (cid : Nat) (pair value left right body : Expr) : Expr :=
  .letE pair value
    (.letE (Expr.lift 1 0 left) (.proj cid 0 (.bvar 0))
      (.letE (Expr.lift 2 0 right) (.proj cid 1 (.bvar 1)) body))

/-- A have introduces a lambda and an application. Reserve two
    expression frames per parser frame when checking closed terms. -/
def declarationDepth : Nat := parserFrameBudget * 2

def closedDeclarationTypes (env : Env) (ty value : Expr) :
    Option (Expr × Expr) :=
  match inferType declarationDepth env [] ty with
  | .error _ => none
  | .ok sort =>
    match inferType declarationDepth env [] value with
    | .error _ => none
    | .ok inferred => some (sort, inferred)

/-- Keep the exit status. Only a nonquiet file I/O error carries a path line.
    The path is the original argument, without any formatting or decoding. -/
def cliInputPath (status : Nat) (quiet hasFile : Bool) (path : List Nat) :
    Nat × Option (List Nat) :=
  (status, if Nat.beq status 2 && !quiet && hasFile then some path else none)

end Titanium.Frontend
