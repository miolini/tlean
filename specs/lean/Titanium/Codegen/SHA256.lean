namespace Titanium.Codegen

/-- FIPS 180-4 SHA-256 round constants. -/
private def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padBytes (bs : List UInt8) : Array UInt8 :=
  let len := bs.length
  let bitLen : UInt64 := len.toUInt64 * 8
  let rem := (len + 1) % 64
  let zeros := if rem <= 56 then 56 - rem else 120 - rem
  let lenBytes : List UInt8 := [
    ((bitLen >>> 56) &&& 0xff).toUInt8,
    ((bitLen >>> 48) &&& 0xff).toUInt8,
    ((bitLen >>> 40) &&& 0xff).toUInt8,
    ((bitLen >>> 32) &&& 0xff).toUInt8,
    ((bitLen >>> 24) &&& 0xff).toUInt8,
    ((bitLen >>> 16) &&& 0xff).toUInt8,
    ((bitLen >>> 8) &&& 0xff).toUInt8,
    (bitLen &&& 0xff).toUInt8
  ]
  (bs ++ [0x80] ++ List.replicate zeros 0x00 ++ lenBytes).toArray

private def readBE32 (arr : Array UInt8) (idx : Nat) : UInt32 :=
  let b0 := (arr[idx]?.getD 0).toUInt32
  let b1 := (arr[idx + 1]?.getD 0).toUInt32
  let b2 := (arr[idx + 2]?.getD 0).toUInt32
  let b3 := (arr[idx + 3]?.getD 0).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def buildSchedule (padded : Array UInt8) (blockOffset : Nat) : Array UInt32 :=
  let init := (List.range 16).foldl (fun (acc : Array UInt32) i =>
    acc.push (readBE32 padded (blockOffset + i * 4))) #[]
  (List.range 48).foldl (fun (w : Array UInt32) k =>
    let i := k + 16
    let w15 := w[i - 15]?.getD 0
    let w2 := w[i - 2]?.getD 0
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    w.push ((w[i - 16]?.getD 0) + s0 + (w[i - 7]?.getD 0) + s1)) init

private def compressBlock (h : Array UInt32) (w : Array UInt32) : Array UInt32 :=
  let a0 := h[0]?.getD 0
  let b0 := h[1]?.getD 0
  let c0 := h[2]?.getD 0
  let d0 := h[3]?.getD 0
  let e0 := h[4]?.getD 0
  let f0 := h[5]?.getD 0
  let g0 := h[6]?.getD 0
  let h0 := h[7]?.getD 0
  let (a, b, c, d, e, f, g, hh) :=
    (List.range 64).foldl (fun (st : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) i =>
      let (a, b, c, d, e, f, g, hh) := st
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + (kTable[i]?.getD 0) + (w[i]?.getD 0)
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      (temp1 + temp2, a, b, c, d + temp1, e, f, g)
    ) (a0, b0, c0, d0, e0, f0, g0, h0)
  #[a0 + a, b0 + b, c0 + c, d0 + d, e0 + e, f0 + f, g0 + g, h0 + hh]

/-- Compute the 32-byte FIPS 180-4 SHA-256 digest of a byte list. -/
def sha256Bytes (bs : List UInt8) : List UInt8 :=
  let padded := padBytes bs
  let numBlocks := padded.size / 64
  let hInit : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let hFinal := (List.range numBlocks).foldl (fun h blk =>
    compressBlock h (buildSchedule padded (blk * 64))) hInit
  hFinal.toList.flatMap fun (word : UInt32) => [
    ((word >>> 24) &&& (0xff : UInt32)).toUInt8,
    ((word >>> 16) &&& (0xff : UInt32)).toUInt8,
    ((word >>> 8) &&& (0xff : UInt32)).toUInt8,
    (word &&& (0xff : UInt32)).toUInt8
  ]

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Compute lowercase 64-character SHA-256 hex digest of a UTF-8 string. -/
def sha256Hex (s : String) : String :=
  let bytes := sha256Bytes s.toUTF8.toList
  String.ofList (bytes.flatMap fun b =>
    let n := b.toNat
    [hexDigit (n / 16), hexDigit (n % 16)])

end Titanium.Codegen
