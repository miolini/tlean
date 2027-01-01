/-!
# TitaniumLEAN v2 Streaming Zero-Copy Frontend Specification (0 axioms, 0 unsafe)

Pure constructive zero-copy byte-slice lexer/parser specification for streaming
NDJSON, `.olean`, and Surface inputs, plus a deterministic `--self-check`
manifest verifier. All operations work over `Slice (off len : UInt32)` spans
without intermediate `List Nat` copies.
-/

namespace Titanium.Frontend.StreamingV2

/-- Compact zero-copy byte-slice span into an input buffer. -/
structure Slice where
  off : UInt32
  len : UInt32

def SLICE_LIMIT : Nat := 4294967296

def Slice.offNat (s : Slice) : Nat := s.off.toNat

def Slice.lenNat (s : Slice) : Nat := s.len.toNat

def Slice.endNat (s : Slice) : Nat := s.off.toNat + s.len.toNat

def Slice.empty : Slice :=
  { off := UInt32.ofNat 0, len := UInt32.ofNat 0 }

def Slice.mkNat (off len : Nat) : Slice :=
  { off := UInt32.ofNat off, len := UInt32.ofNat len }

def Slice.inBounds (s : Slice) (bufLen : Nat) : Bool :=
  s.off.toNat + s.len.toNat <= bufLen

/-- Zero-copy bounds-checked sub-slicing. -/
def Slice.subslice (s : Slice) (relOff subLen : Nat) : Option Slice :=
  if relOff + subLen <= s.len.toNat && s.off.toNat + relOff + subLen < SLICE_LIMIT then
    some (Slice.mkNat (s.off.toNat + relOff) subLen)
  else
    none

/-- Abstract O(1) indexed byte buffer (zero intermediate `List Nat` copies). -/
structure ByteBuf where
  len : Nat
  byteAt : Nat → Nat

def listGetByte : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listGetByte bs n

def ByteBuf.ofList (bs : List Nat) : ByteBuf :=
  { len := bs.length, byteAt := fun (i : Nat) => listGetByte bs i }

/-- SWAR 64-bit constants for 8-byte parallel ASCII decimal validation. -/
def SWAR_ASCII_ZERO : Nat := 3472328296227680304
def SWAR_DIGIT_BIAS : Nat := 8536140394893047414
def SWAR_MSB_MASK : Nat := 9259542123273814144

def isAsciiDigit (b : Nat) : Bool :=
  48 <= b && b <= 57

def isAsciiWs (b : Nat) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

def isJsonDelim (b : Nat) : Bool :=
  b == 123 || b == 125 || b == 91 || b == 93 || b == 58 || b == 44

def isIdentChar (b : Nat) : Bool :=
  (65 <= b && b <= 90) || (97 <= b && b <= 122) ||
  (48 <= b && b <= 57) || b == 95 || b == 46 || b == 39

/-- Constructive 8-bit bitwise XOR/OR/AND on `Nat` (0 axioms). -/
def bitXorGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, a, b, pow =>
    let bit := if (a % 2) == (b % 2) then 0 else pow
    bit + bitXorGo k (a / 2) (b / 2) (pow * 2)

def bitOrGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, a, b, pow =>
    let bit := if (a % 2) == 1 || (b % 2) == 1 then pow else 0
    bit + bitOrGo k (a / 2) (b / 2) (pow * 2)

def bitAndGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, a, b, pow =>
    let bit := if (a % 2) == 1 && (b % 2) == 1 then pow else 0
    bit + bitAndGo k (a / 2) (b / 2) (pow * 2)

/-- Single-byte lane of the 4-op XOR-SWAR non-digit predicate:
    `u = b ^^^ 0x30`, `nonDig = ((u ||| (u + 0x76)) &&& 0x80) != 0`. -/
def swarByteNonDigit (b : Nat) : Bool :=
  let u := bitXorGo 8 b 48 1
  let hi := bitAndGo 8 (bitOrGo 8 u (u + 118) 1) 128 1
  !(hi == 0)

/-- Zero-copy ASCII decimal scanner over `buf[pos .. pos + maxDigits)`.
    Returns `(consumed, value)`. -/
def scanDigitsGo (buf : ByteBuf) (pos rem acc consumed : Nat) : Nat × Nat :=
  match rem with
  | 0 => (consumed, acc)
  | rem' + 1 =>
    if pos < buf.len then
      let b := buf.byteAt pos
      if isAsciiDigit b then
        scanDigitsGo buf (pos + 1) rem' (acc * 10 + (b - 48)) (consumed + 1)
      else
        (consumed, acc)
    else
      (consumed, acc)

def scanDigitsSlice (buf : ByteBuf) (pos maxDigits : Nat) : Nat × Nat :=
  scanDigitsGo buf pos maxDigits 0 0

/-- Strict RFC 8259 decimal parser directly over a `Slice` (zero copies).
    Rejects empty slices, non-digit bytes, and multi-digit leading zeros. -/
def parseDecimalSlice (buf : ByteBuf) (s : Slice) : Option Nat :=
  let n := s.len.toNat
  let off := s.off.toNat
  if n == 0 || off + n > buf.len then
    none
  else
    let b0 := buf.byteAt off
    if !isAsciiDigit b0 then
      none
    else if n > 1 && b0 == 48 then
      none
    else
      let res := scanDigitsSlice buf off n
      if res.1 == n then some res.2 else none

/-- Zero-copy scanner advancing until `target` byte is found within `fuel` bytes. -/
def scanUntilGo (buf : ByteBuf) (start cur target fuel : Nat) : Option Slice :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if cur < buf.len then
      if buf.byteAt cur == target then
        let spanLen := cur - start
        if start + spanLen < SLICE_LIMIT then
          some (Slice.mkNat start spanLen)
        else
          none
      else
        scanUntilGo buf start (cur + 1) target fuel'
    else
      none

def scanUntilByte (buf : ByteBuf) (pos target fuel : Nat) : Option Slice :=
  scanUntilGo buf pos pos target fuel

/-- Reference byte materialization of a `Slice`, used only for soundness proofs. -/
def sliceBytesGo (buf : ByteBuf) (off len : Nat) : List Nat :=
  match len with
  | 0 => []
  | len' + 1 => buf.byteAt off :: sliceBytesGo buf (off + 1) len'

def sliceBytes (buf : ByteBuf) (s : Slice) : List Nat :=
  sliceBytesGo buf s.off.toNat s.len.toNat

/-- Zero-copy equality check between `buf[s]` and a static byte pattern. -/
def sliceEqBytesGo (buf : ByteBuf) (off len : Nat) (pat : List Nat) : Bool :=
  match len with
  | 0 =>
    match pat with
    | [] => true
    | _ :: _ => false
  | len' + 1 =>
    match pat with
    | [] => false
    | p :: ps =>
      if buf.byteAt off == p then
        sliceEqBytesGo buf (off + 1) len' ps
      else
        false

def sliceEqBytes (buf : ByteBuf) (s : Slice) (pat : List Nat) : Bool :=
  sliceEqBytesGo buf s.off.toNat s.len.toNat pat

/-- Input stream format classification. -/
inductive InputFormat where
  | ndjson
  | olean
  | surface

/-- Streaming token kinds shared across NDJSON, `.olean`, and Surface frontends. -/
inductive StreamTokKind where
  | lbrace
  | rbrace
  | lbracket
  | rbracket
  | colon
  | comma
  | ident
  | strLit
  | natLit
  | oleanMagic
  | eof
  | invalid

structure StreamTok where
  kind : StreamTokKind
  span : Slice
  natVal : Nat

def skipWs (buf : ByteBuf) (pos fuel : Nat) : Nat :=
  match fuel with
  | 0 => pos
  | fuel' + 1 =>
    if pos < buf.len && isAsciiWs (buf.byteAt pos) then
      skipWs buf (pos + 1) fuel'
    else
      pos

/-- O(1) format detection from leading magic bytes or first non-whitespace byte. -/
def detectFormat (buf : ByteBuf) : InputFormat :=
  if buf.len >= 5 &&
     buf.byteAt 0 == 111 && buf.byteAt 1 == 108 && buf.byteAt 2 == 101 &&
     buf.byteAt 3 == 97 && buf.byteAt 4 == 110 then
    InputFormat.olean
  else
    let p := skipWs buf 0 64
    if p < buf.len && buf.byteAt p == 123 then
      InputFormat.ndjson
    else
      InputFormat.surface

def scanIdentLen (buf : ByteBuf) (pos fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if pos < buf.len && isIdentChar (buf.byteAt pos) then
      scanIdentLen buf (pos + 1) fuel' (acc + 1)
    else
      acc

/-- Zero-copy single-token streaming lexer step. Returns `(tok, nextPos)`. -/
def lexNextTok (buf : ByteBuf) (pos : Nat) : StreamTok × Nat :=
  let p := skipWs buf pos (buf.len - pos)
  if p >= buf.len then
    ({ kind := StreamTokKind.eof, span := Slice.mkNat p 0, natVal := 0 }, p)
  else
    let b := buf.byteAt p
    if b == 123 then
      ({ kind := StreamTokKind.lbrace, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if b == 125 then
      ({ kind := StreamTokKind.rbrace, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if b == 91 then
      ({ kind := StreamTokKind.lbracket, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if b == 93 then
      ({ kind := StreamTokKind.rbracket, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if b == 58 then
      ({ kind := StreamTokKind.colon, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if b == 44 then
      ({ kind := StreamTokKind.comma, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if b == 34 then
      match scanUntilByte buf (p + 1) 34 (buf.len - (p + 1)) with
      | some sp =>
        ({ kind := StreamTokKind.strLit, span := sp, natVal := 0 }, p + 1 + sp.len.toNat + 1)
      | none =>
        ({ kind := StreamTokKind.invalid, span := Slice.mkNat p 1, natVal := 0 }, p + 1)
    else if isAsciiDigit b then
      let res := scanDigitsSlice buf p (buf.len - p)
      ({ kind := StreamTokKind.natLit, span := Slice.mkNat p res.1, natVal := res.2 }, p + res.1)
    else if isIdentChar b then
      let k := scanIdentLen buf p (buf.len - p) 0
      ({ kind := StreamTokKind.ident, span := Slice.mkNat p k, natVal := 0 }, p + k)
    else
      ({ kind := StreamTokKind.invalid, span := Slice.mkNat p 1, natVal := 0 }, p + 1)

/-- Module entry for deterministic `--self-check` verification. -/
structure SelfCheckModule where
  modId : Nat
  specHash : Nat
  irHash : Nat
  axiomCount : Nat
  unsafeCount : Nat

inductive SelfCheckStatus where
  | ok
  | hashMismatch
  | axiomViolation
  | unsafeViolation
  | emptyManifest

def selfCheckModuleOk (m : SelfCheckModule) : SelfCheckStatus :=
  match m.unsafeCount with
  | _ + 1 => SelfCheckStatus.unsafeViolation
  | 0 =>
    match m.axiomCount with
    | _ + 1 => SelfCheckStatus.axiomViolation
    | 0 =>
      if m.specHash == 0 then
        SelfCheckStatus.hashMismatch
      else if m.specHash == m.irHash then
        SelfCheckStatus.ok
      else
        SelfCheckStatus.hashMismatch

def selfCheckManifestGo : List SelfCheckModule → SelfCheckStatus
  | [] => SelfCheckStatus.ok
  | m :: ms =>
    match selfCheckModuleOk m with
    | SelfCheckStatus.ok => selfCheckManifestGo ms
    | SelfCheckStatus.hashMismatch => SelfCheckStatus.hashMismatch
    | SelfCheckStatus.axiomViolation => SelfCheckStatus.axiomViolation
    | SelfCheckStatus.unsafeViolation => SelfCheckStatus.unsafeViolation
    | SelfCheckStatus.emptyManifest => SelfCheckStatus.emptyManifest

/-- Deterministic total `--self-check` verifier over a module manifest. -/
def selfCheckManifest (mods : List SelfCheckModule) : SelfCheckStatus :=
  match mods with
  | [] => SelfCheckStatus.emptyManifest
  | _ :: _ => selfCheckManifestGo mods

def SELF_CHECK_MOD : Nat := 18446744073709551616

def selfCheckDigestStep (acc : Nat) (m : SelfCheckModule) : Nat :=
  let h1 := (acc * 1000003 + m.modId) % SELF_CHECK_MOD
  let h2 := (h1 * 1000003 + m.specHash) % SELF_CHECK_MOD
  (h2 * 1000003 + m.irHash) % SELF_CHECK_MOD

/-- Deterministic provenance digest for `--self-check` reporting. -/
def selfCheckDigest (mods : List SelfCheckModule) : Nat :=
  mods.foldl (fun (acc : Nat) => fun (m : SelfCheckModule) => selfCheckDigestStep acc m) 14695981039346656037

end Titanium.Frontend.StreamingV2
