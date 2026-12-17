import Titanium.Kernel.Expr

namespace Titanium.Frontend

open Titanium.Kernel

/-!
# Constructive `.olean` Binary Module Specification (0 axioms)
Supports both Lean 4 `ver = 2` (Lean 4.33.1 / Mathlib4) and `ver = 4` (Lean 4.37.0-rc2).
-/

def listDropNat : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => listDropNat n xs

def readByteAt (bs : List Nat) (off : Nat) : Option Nat :=
  match listDropNat off bs with
  | [] => none
  | b :: _ => some b

def readU16LE (bs : List Nat) (off : Nat) : Option Nat :=
  match listDropNat off bs with
  | b0 :: b1 :: _ => some (b0 + b1 * 256)
  | _ => none

def readU32LE (bs : List Nat) (off : Nat) : Option Nat :=
  match listDropNat off bs with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    some (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)
  | _ => none

def readU64LE (bs : List Nat) (off : Nat) : Option Nat :=
  match readU32LE bs off, readU32LE bs (off + 4) with
  | some lo, some hi => some (lo + hi * 4294967296)
  | _, _ => none

structure OleanHeader where
  version : Nat
  flags : Nat
  baseAddr : Nat
  hdrSize : Nat
  rootRaw : Nat

def hasOleanMagic : List Nat → Bool
  | 111 :: 108 :: 101 :: 97 :: 110 :: _ => true
  | _ => false

def parseOleanHeader (bs : List Nat) : Option OleanHeader :=
  if bs.length < 104 then none
  else if !hasOleanMagic bs then none
  else
    match readByteAt bs 5, readByteAt bs 6 with
    | some ver, some fl =>
      if ver == 1 || ver == 2 || ver == 4 then
        let hdrSz := if ver <= 2 then 88 else 96
        match readU64LE bs 80, readU64LE bs hdrSz with
        | some base, some rootRaw =>
          some { version := ver, flags := fl, baseAddr := base, hdrSize := hdrSz, rootRaw := rootRaw }
        | _, _ => none
      else none
    | _, _ => none

def derefOleanPtr (hdr : OleanHeader) (fileLen : Nat) (raw : Nat) : Option Nat :=
  if raw % 2 == 1 then none
  else if raw < hdr.baseAddr then none
  else
    let off := raw - hdr.baseAddr
    if off >= hdr.hdrSize && off + 8 <= fileLen && off % 8 == 0 then some off
    else none

def validateOleanArray (hdr : OleanHeader) (bs : List Nat) (arrRaw : Nat) : Option Nat :=
  match derefOleanPtr hdr bs.length arrRaw with
  | none => none
  | some off =>
    match readU32LE bs off, readByteAt bs (off + 7), readU64LE bs (off + 8) with
    | some rc, some tag, some sz =>
      if rc == 0 && tag == 246 && off + 24 + sz * 8 <= bs.length then some sz
      else none
    | _, _, _ => none

/-- Constructively validate a `.olean` (`ver = 1, 2, 4`) binary module buffer (0 axioms). -/
def validateOleanBytes (bs : List Nat) : Bool :=
  match parseOleanHeader bs with
  | none => false
  | some hdr =>
    match derefOleanPtr hdr bs.length hdr.rootRaw with
    | none => false
    | some rootOff =>
      match readU32LE bs rootOff, readByteAt bs (rootOff + 6), readByteAt bs (rootOff + 7) with
      | some rc, some numObjs, some tag =>
        if rc != 0 || tag != 0 || numObjs < 5 then false
        else
          match readU64LE bs (rootOff + 8), readU64LE bs (rootOff + 16), readU64LE bs (rootOff + 24) with
          | some impRaw, some cnamesRaw, some constsRaw =>
            match validateOleanArray hdr bs impRaw,
                  validateOleanArray hdr bs cnamesRaw,
                  validateOleanArray hdr bs constsRaw with
            | some _, some nNames, some nConsts => nNames == nConsts
            | _, _, _ => false
          | _, _, _ => false
      | _, _, _ => false

def oleanHashBytes (bs : List Nat) : Nat :=
  bs.foldl (fun h b => (h * 131 + b) % 18446744073709551616) 5381

def readBytesSlice (bs : List Nat) (off len : Nat) : List Nat :=
  match len with
  | 0 => []
  | len' + 1 =>
    match readByteAt bs off with
    | some b => b :: readBytesSlice bs (off + 1) len'
    | none => []

private def oleanNatToAsciiBytesGo (fuel n : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let d := 48 + (n % 10)
    let q := n / 10
    if q == 0 then d :: acc
    else oleanNatToAsciiBytesGo fuel' q (d :: acc)

private def oleanNatToAsciiBytes (n : Nat) : List Nat :=
  oleanNatToAsciiBytesGo 24 n []

def decodeOleanString (hdr : OleanHeader) (bs : List Nat) (raw : Nat) : Option (List Nat) :=
  match derefOleanPtr hdr bs.length raw with
  | none => none
  | some off =>
    match readByteAt bs (off + 7), readU64LE bs (off + 8) with
    | some 249, some sz =>
      if sz > 0 && off + 32 + (sz - 1) <= bs.length then
        some (readBytesSlice bs (off + 32) (sz - 1))
      else none
    | _, _ => none

def decodeOleanName (fuel : Nat) (hdr : OleanHeader) (bs : List Nat) (raw : Nat) : Option (List Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if raw % 2 == 1 then
      if raw / 2 == 0 then some [] else none
    else
      match derefOleanPtr hdr bs.length raw with
      | none => none
      | some off =>
        match readByteAt bs (off + 7), readU64LE bs (off + 8), readU64LE bs (off + 16) with
        | some 1, some preRaw, some strRaw =>
          match decodeOleanName fuel' hdr bs preRaw, decodeOleanString hdr bs strRaw with
          | some pre, some s =>
            if pre.isEmpty then some s else some (pre ++ [46] ++ s)
          | _, _ => none
        | some 2, some preRaw, some numRaw =>
          if numRaw % 2 == 1 then
            match decodeOleanName fuel' hdr bs preRaw with
            | some pre =>
              let ds := oleanNatToAsciiBytes (numRaw / 2)
              if pre.isEmpty then some ds else some (pre ++ [46] ++ ds)
            | none => none
          else none
        | _, _, _ => none

def decodeOleanLevel (fuel : Nat) (hdr : OleanHeader) (bs : List Nat) (raw : Nat) : Option Level :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if raw % 2 == 1 then
      if raw / 2 == 0 then some .zero else none
    else
      match derefOleanPtr hdr bs.length raw with
      | none => none
      | some off =>
        match readByteAt bs (off + 7) with
        | some 1 =>
          match readU64LE bs (off + 8) with
          | some uRaw => (decodeOleanLevel fuel' hdr bs uRaw).map .succ
          | none => none
        | some 2 =>
          match readU64LE bs (off + 8), readU64LE bs (off + 16) with
          | some aRaw, some bRaw =>
            match decodeOleanLevel fuel' hdr bs aRaw, decodeOleanLevel fuel' hdr bs bRaw with
            | some a, some b => some (.max a b)
            | _, _ => none
          | _, _ => none
        | some 3 =>
          match readU64LE bs (off + 8), readU64LE bs (off + 16) with
          | some aRaw, some bRaw =>
            match decodeOleanLevel fuel' hdr bs aRaw, decodeOleanLevel fuel' hdr bs bRaw with
            | some a, some b => some (.imax a b)
            | _, _ => none
          | _, _ => none
        | some 4 =>
          match readU64LE bs (off + 8) with
          | some nmRaw =>
            match decodeOleanName fuel' hdr bs nmRaw with
            | some nm => some (.param (oleanHashBytes nm))
            | none => none
          | none => none
        | _ => none

def decodeOleanLevelList (fuel : Nat) (hdr : OleanHeader) (bs : List Nat) (raw : Nat) : Option (List Level) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if raw % 2 == 1 then
      if raw / 2 == 0 then some [] else none
    else
      match derefOleanPtr hdr bs.length raw with
      | none => none
      | some off =>
        match readByteAt bs (off + 7), readU64LE bs (off + 8), readU64LE bs (off + 16) with
        | some 1, some hdRaw, some tlRaw =>
          match decodeOleanLevel fuel' hdr bs hdRaw, decodeOleanLevelList fuel' hdr bs tlRaw with
          | some u, some us => some (u :: us)
          | _, _ => none
        | _, _, _ => none

def decodeOleanExpr (fuel : Nat) (hdr : OleanHeader) (bs : List Nat) (raw : Nat) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if raw % 2 == 1 then none
    else
      match derefOleanPtr hdr bs.length raw with
      | none => none
      | some off =>
        match readByteAt bs (off + 7) with
        | some 0 =>
          match readU64LE bs (off + 8) with
          | some idxRaw =>
            if idxRaw % 2 == 1 then some (.bvar (idxRaw / 2)) else none
          | none => none
        | some 3 =>
          match readU64LE bs (off + 8) with
          | some uRaw => (decodeOleanLevel fuel' hdr bs uRaw).map .sort
          | none => none
        | some 4 =>
          match readU64LE bs (off + 8), readU64LE bs (off + 16) with
          | some nmRaw, some usRaw =>
            match decodeOleanName fuel' hdr bs nmRaw, decodeOleanLevelList fuel' hdr bs usRaw with
            | some nm, some us => some (.const (oleanHashBytes nm) us)
            | _, _ => none
          | _, _ => none
        | some 5 =>
          match readU64LE bs (off + 8), readU64LE bs (off + 16) with
          | some fnRaw, some argRaw =>
            match decodeOleanExpr fuel' hdr bs fnRaw, decodeOleanExpr fuel' hdr bs argRaw with
            | some fn, some arg => some (.app fn arg)
            | _, _ => none
          | _, _ => none
        | some 6 =>
          match readU64LE bs (off + 16), readU64LE bs (off + 24) with
          | some tyRaw, some bdRaw =>
            match decodeOleanExpr fuel' hdr bs tyRaw, decodeOleanExpr fuel' hdr bs bdRaw with
            | some ty, some bd => some (.lam ty bd)
            | _, _ => none
          | _, _ => none
        | some 7 =>
          match readU64LE bs (off + 16), readU64LE bs (off + 24) with
          | some tyRaw, some bdRaw =>
            match decodeOleanExpr fuel' hdr bs tyRaw, decodeOleanExpr fuel' hdr bs bdRaw with
            | some ty, some bd => some (.forallE ty bd)
            | _, _ => none
          | _, _ => none
        | some 8 =>
          match readU64LE bs (off + 16), readU64LE bs (off + 24), readU64LE bs (off + 32) with
          | some tyRaw, some valRaw, some bdRaw =>
            match decodeOleanExpr fuel' hdr bs tyRaw, decodeOleanExpr fuel' hdr bs valRaw, decodeOleanExpr fuel' hdr bs bdRaw with
            | some ty, some val, some bd => some (.letE ty val bd)
            | _, _, _ => none
          | _, _, _ => none
        | some 9 =>
          match readU64LE bs (off + 8) with
          | some litRaw =>
            match derefOleanPtr hdr bs.length litRaw with
            | none => none
            | some loff =>
              match readByteAt bs (loff + 7), readU64LE bs (loff + 8) with
              | some 0, some nRaw =>
                if nRaw % 2 == 1 then some (.lit (.natVal (nRaw / 2))) else none
              | some 1, some sRaw =>
                (decodeOleanString hdr bs sRaw).map (fun s => .lit (.strVal s))
              | _, _ => none
          | none => none
        | some 10 =>
          match readU64LE bs (off + 16) with
          | some innerRaw => decodeOleanExpr fuel' hdr bs innerRaw
          | none => none
        | some 11 =>
          match readU64LE bs (off + 8), readU64LE bs (off + 16), readU64LE bs (off + 24) with
          | some snRaw, some idxRaw, some stRaw =>
            if idxRaw % 2 == 1 then
              match decodeOleanName fuel' hdr bs snRaw, decodeOleanExpr fuel' hdr bs stRaw with
              | some sn, some st => some (.proj (oleanHashBytes sn) (idxRaw / 2) st)
              | _, _ => none
            else none
          | _, _, _ => none
        | _ => none

structure OleanModuleSummary where
  version : Nat
  numImports : Nat
  numConsts : Nat
  numAxioms : Nat
  numDefns : Nat
  numThms : Nat
  numInducts : Nat
  numCtors : Nat
  numRecs : Nat
  deriving Repr, BEq

private def countConstKinds (fuel : Nat) (hdr : OleanHeader) (bs : List Nat)
    (coH idx sz ax df th ind ct rc : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  match fuel with
  | 0 => if idx == sz then some (ax, df, th, ind, ct, rc) else none
  | fuel' + 1 =>
    if idx >= sz then some (ax, df, th, ind, ct, rc)
    else
      match readU64LE bs (coH + idx * 8) with
      | none => none
      | some ciRaw =>
        match derefOleanPtr hdr bs.length ciRaw with
        | none => none
        | some ciOff =>
          match readByteAt bs (ciOff + 7), readU64LE bs (ciOff + 8) with
          | some ctag, some innerRaw =>
            match derefOleanPtr hdr bs.length innerRaw with
            | none => none
            | some innerOff =>
              match readU64LE bs (innerOff + 8) with
              | none => none
              | some cvalRaw =>
                match derefOleanPtr hdr bs.length cvalRaw with
                | none => none
                | some cvalOff =>
                  match readU64LE bs (cvalOff + 24) with
                  | none => none
                  | some tyRaw =>
                    match decodeOleanExpr 64 hdr bs tyRaw with
                    | none => none
                    | some _ =>
                      let (ax', df', th', ind', ct', rc') :=
                        if ctag == 0 then (ax + 1, df, th, ind, ct, rc)
                        else if ctag == 1 then (ax, df + 1, th, ind, ct, rc)
                        else if ctag == 2 then (ax, df, th + 1, ind, ct, rc)
                        else if ctag == 5 then (ax, df, th, ind + 1, ct, rc)
                        else if ctag == 6 then (ax, df, th, ind, ct + 1, rc)
                        else if ctag == 7 then (ax, df, th, ind, ct, rc + 1)
                        else (ax, df, th, ind, ct, rc)
                      countConstKinds fuel' hdr bs coH (idx + 1) sz ax' df' th' ind' ct' rc'
          | _, _ => none

/-- Inspect a `.olean` binary module and verify all `ConstantInfo.type` expressions decode cleanly (0 axioms). -/
def inspectOleanBytes (bs : List Nat) : Option OleanModuleSummary :=
  match parseOleanHeader bs with
  | none => none
  | some hdr =>
    match derefOleanPtr hdr bs.length hdr.rootRaw with
    | none => none
    | some rootOff =>
      match readU32LE bs rootOff, readByteAt bs (rootOff + 6), readByteAt bs (rootOff + 7) with
      | some 0, some numObjs, some 0 =>
        if numObjs < 5 then none
        else
          match readU64LE bs (rootOff + 8), readU64LE bs (rootOff + 16), readU64LE bs (rootOff + 24) with
          | some impRaw, some cnamesRaw, some constsRaw =>
            match validateOleanArray hdr bs impRaw,
                  validateOleanArray hdr bs cnamesRaw,
                  validateOleanArray hdr bs constsRaw,
                  derefOleanPtr hdr bs.length constsRaw with
            | some nImps, some nNames, some nConsts, some coOff =>
              if nNames != nConsts then none
              else
                match countConstKinds (nConsts + 1) hdr bs (coOff + 24) 0 nConsts 0 0 0 0 0 0 with
                | some (ax, df, th, ind, ct, rc) =>
                  some
                    { version := hdr.version
                    , numImports := nImps
                    , numConsts := nConsts
                    , numAxioms := ax
                    , numDefns := df
                    , numThms := th
                    , numInducts := ind
                    , numCtors := ct
                    , numRecs := rc }
                | none => none
            | _, _, _, _ => none
          | _, _, _ => none
      | _, _, _ => none

end Titanium.Frontend
