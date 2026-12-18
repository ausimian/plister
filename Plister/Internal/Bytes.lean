module

public import Plister.Error
public import Plister.Internal.Cursor

public section

namespace Plister.Internal

/-- Minimum signed 128-bit integer (`-2^127`). -/
def minInt128 : Int := -(Int.ofNat (2 ^ 127))

/-- Maximum signed 128-bit integer (`2^127 - 1`). -/
def maxInt128 : Int := Int.ofNat (2 ^ 127) - 1

/-- Minimum signed 64-bit integer (`-2^63`). -/
def minInt64 : Int := -(Int.ofNat (2 ^ 63))

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def maxInt64 : Int := Int.ofNat (2 ^ 63) - 1

/-- Big-endian unsigned integer reader over `width` bytes starting at `pos`. -/
def readNatBEAux (bytes : ByteArray) (pos : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
      let b := bytes.get! pos
      readNatBEAux bytes (pos + 1) n (acc * 256 + b.toNat)

/-- Read an unsigned big-endian `Nat` of `width` bytes starting at `pos`. -/
def readNatBE (bytes : ByteArray) (pos width : Nat) : Nat :=
  readNatBEAux bytes pos width 0

/-- Checked big-endian unsigned integer reader. -/
def readNatBEChecked (bytes : ByteArray) (pos width : Nat) (ctx : String) :
    Except DecodeError Nat :=
  if pos + width ≤ bytes.size then
    .ok (readNatBE bytes pos width)
  else
    .error (.unexpectedEof pos ctx)

/-- Extract the big-endian byte at big-endian index `idx` (0 = most significant) of a `width`-byte `val`. -/
@[inline]
def beByte (val : Nat) (width idx : Nat) : UInt8 :=
  let shift := (width - 1 - idx) * 8
  ((val >>> shift) &&& 0xFF).toUInt8

/-- Append the `width` least-significant bytes of `val` in big-endian order to `buf`. -/
def appendNatBE (buf : ByteArray) (val : Nat) (width : Nat) : ByteArray :=
  let rec loop (i : Nat) (acc : ByteArray) : ByteArray :=
    if i < width then
      loop (i + 1) (acc.push (beByte val width i))
    else
      acc
  termination_by width - i
  loop 0 buf

/-- Decode a `bplist00` integer payload of `byteCount` bytes at `pos`.
Per Apple's `CFBinaryPList.c`:
- 1, 2, 4 bytes are unsigned
- 8 bytes is signed 64-bit two's complement
- 16 bytes is signed 128-bit two's complement -/
def decodePlistIntBE (bytes : ByteArray) (pos byteCount : Nat) : Except DecodeError Int := do
  let u ← readNatBEChecked bytes pos byteCount "bplist00 integer"
  match byteCount with
  | 1 | 2 | 4 => return Int.ofNat u
  | 8 =>
      if u < 2 ^ 63 then
        return Int.ofNat u
      else
        return Int.ofNat u - Int.ofNat (2 ^ 64)
  | 16 =>
      if u < 2 ^ 127 then
        return Int.ofNat u
      else
        return Int.ofNat u - Int.ofNat (2 ^ 128)
  | _ =>
      throw (.invalidInteger pos s!"unsupported bplist00 integer width {byteCount} bytes")

/-- Choose minimal Apple-compliant `bplist00` integer encoding:
returns `(sizeExponent, byteCount, unsignedPayload)` where `byteCount = 2 ^ sizeExponent`. -/
def encodePlistIntSpec (v : Int) : Except EncodeError (UInt8 × Nat × Nat) :=
  if v < minInt128 || v > maxInt128 then
    .error (.intOutOfRange v)
  else if v < 0 then
    if v ≥ minInt64 then
      .ok (3, 8, (v + Int.ofNat (2 ^ 64)).toNat)
    else
      .ok (4, 16, (v + Int.ofNat (2 ^ 128)).toNat)
  else
    let n := v.toNat
    if n < 2 ^ 8 then
      .ok (0, 1, n)
    else if n < 2 ^ 16 then
      .ok (1, 2, n)
    else if n < 2 ^ 32 then
      .ok (2, 4, n)
    else if n < 2 ^ 63 then
      .ok (3, 8, n)
    else
      .ok (4, 16, n)

/-- Append a complete `bplist00` integer object (marker byte + BE payload). -/
def appendPlistInt (buf : ByteArray) (v : Int) : Except EncodeError ByteArray := do
  let (exp, width, payload) ← encodePlistIntSpec v
  let buf := buf.push (0x10 ||| exp)
  return appendNatBE buf payload width

/-- Decode an IEEE-754 big-endian binary32 float (`0x22`) into Lean `Float`. -/
def readFloat32BE (bytes : ByteArray) (pos : Nat) : Except DecodeError Float := do
  let bits ← readNatBEChecked bytes pos 4 "bplist00 float32"
  return (Float32.ofBits bits.toUInt32).toFloat

/-- Decode an IEEE-754 big-endian binary64 float (`0x23` / `0x33`) into Lean `Float`. -/
def readFloat64BE (bytes : ByteArray) (pos : Nat) : Except DecodeError Float := do
  let bits ← readNatBEChecked bytes pos 8 "bplist00 float64"
  return Float.ofBits bits.toUInt64

/-- Append an IEEE-754 big-endian binary64 float (`Float.toBits`). -/
def appendFloat64BE (buf : ByteArray) (f : Float) : ByteArray :=
  appendNatBE buf f.toBits.toNat 8

/-- Minimal byte width in `{1, 2, 4, 8}` able to represent `maxVal`. -/
def minWidth1248 (maxVal : Nat) : Option Nat :=
  if maxVal < 2 ^ 8 then some 1
  else if maxVal < 2 ^ 16 then some 2
  else if maxVal < 2 ^ 32 then some 4
  else if maxVal < 2 ^ 64 then some 8
  else none

/-- Minimal byte width in `{1, 2, 4, 8}` for a `bplist00` UID (`UInt64`). -/
def minUidWidth (v : UInt64) : Nat :=
  let n := v.toNat
  if n < 2 ^ 8 then 1
  else if n < 2 ^ 16 then 2
  else if n < 2 ^ 32 then 4
  else 8

end Plister.Internal
