namespace Titanium.Frontend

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

end Titanium.Frontend
