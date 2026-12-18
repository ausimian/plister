module

public import Plister.Error
public import Plister.Internal.Bytes

public section

namespace Plister.Internal.Utf16

/-- Return `true` iff every UTF-8 byte in `s` is 7-bit ASCII (`< 0x80`). -/
def isAscii (s : String) : Bool :=
  let bs := s.toUTF8
  let rec loop (i : Nat) : Bool :=
    if h : i < bs.size then
      if (bs[i]'h) < 0x80 then
        loop (i + 1)
      else
        false
    else
      true
  termination_by bs.size - i
  loop 0

/-- Decode `len` ASCII bytes starting at `pos` into a `String`. -/
def decodeAscii (bytes : ByteArray) (pos len : Nat) : Except DecodeError String := do
  if pos + len > bytes.size then
    throw (.unexpectedEof pos "bplist00 ASCII string")
  let rec check (i : Nat) : Except DecodeError Unit :=
    if i < len then
      let b := bytes.get! (pos + i)
      if b < 0x80 then
        check (i + 1)
      else
        .error (.invalidString (pos + i) s!"non-ASCII byte 0x{String.ofList (Nat.toDigits 16 b.toNat)} in ASCII string")
    else
      .ok ()
  termination_by len - i
  check 0
  let slice := bytes.extract pos (pos + len)
  match String.fromUTF8? slice with
  | some s => return s
  | none => throw (.invalidString pos "invalid ASCII string bytes")

/-- Encode a single Unicode scalar `Char` into 1 or 2 UTF-16 code units. -/
def encodeCharUnits (c : Char) : List UInt16 :=
  let v := c.val.toNat
  if v < 0x10000 then
    [v.toUInt16]
  else
    let u := v - 0x10000
    let hi := 0xD800 + (u >>> 10)
    let lo := 0xDC00 + (u &&& 0x3FF)
    [hi.toUInt16, lo.toUInt16]

/-- Decode a list of UTF-16 code units into a list of Unicode scalar `Char`s. -/
def decodeUnits : List UInt16 → Except String (List Char)
  | [] => .ok []
  | u :: rest =>
      let n := u.toNat
      if 0xD800 ≤ n && n ≤ 0xDBFF then
        match rest with
        | lo :: rest' =>
            let l := lo.toNat
            if 0xDC00 ≤ l && l ≤ 0xDFFF then
              let cp := 0x10000 + ((n - 0xD800) <<< 10) + (l - 0xDC00)
              match decodeUnits rest' with
              | .ok cs => .ok (Char.ofNat cp :: cs)
              | .error e => .error e
            else
              .error "high surrogate not followed by low surrogate"
        | [] =>
            .error "trailing unpaired high surrogate"
      else if 0xDC00 ≤ n && n ≤ 0xDFFF then
        .error "unpaired low surrogate"
      else
        match decodeUnits rest with
        | .ok cs => .ok (Char.ofNat n :: cs)
        | .error e => .error e

/-- Encode a list of `Char`s into a list of UTF-16 code units. -/
def encodeUnits : List Char → List UInt16
  | [] => []
  | c :: cs => encodeCharUnits c ++ encodeUnits cs

/-- Count how many UTF-16 code units `s` requires (supplementary plane chars take 2). -/
def codeUnitCount (s : String) : Nat :=
  s.toList.foldl (init := 0) fun acc c =>
    acc + if c.val.toNat < 0x10000 then 1 else 2

/-- Encode a Lean `String` to UTF-16BE bytes (without BOM), returning `(codeUnits, bytes)`. -/
def encodeBE (s : String) : Nat × ByteArray :=
  let cs := s.toList
  let rec loop (rem : List Char) (units : Nat) (buf : ByteArray) : Nat × ByteArray :=
    match rem with
    | [] => (units, buf)
    | c :: rest =>
        let v := c.val.toNat
        if v < 0x10000 then
          let buf := buf
            |>.push ((v >>> 8) &&& 0xFF).toUInt8
            |>.push (v &&& 0xFF).toUInt8
          loop rest (units + 1) buf
        else
          let u := v - 0x10000
          let hi := 0xD800 + (u >>> 10)
          let lo := 0xDC00 + (u &&& 0x3FF)
          let buf := buf
            |>.push ((hi >>> 8) &&& 0xFF).toUInt8
            |>.push (hi &&& 0xFF).toUInt8
            |>.push ((lo >>> 8) &&& 0xFF).toUInt8
            |>.push (lo &&& 0xFF).toUInt8
          loop rest (units + 2) buf
  loop cs 0 (ByteArray.emptyWithCapacity (s.utf8ByteSize * 2))

/-- Decode `codeUnits` UTF-16BE code units (`2 * codeUnits` bytes) starting at `pos`. -/
def decodeBE (bytes : ByteArray) (pos codeUnits : Nat) : Except DecodeError String := do
  let byteLen := codeUnits * 2
  if pos + byteLen > bytes.size then
    throw (.unexpectedEof pos "bplist00 UTF-16BE string")
  let rec loop (i : Nat) (acc : String) : Except DecodeError String :=
    if i < codeUnits then
      let off := pos + i * 2
      let hiByte := (bytes.get! off).toNat
      let loByte := (bytes.get! (off + 1)).toNat
      let u := (hiByte <<< 8) ||| loByte
      if 0xD800 ≤ u && u ≤ 0xDBFF then
        if i + 1 < codeUnits then
          let off2 := pos + (i + 1) * 2
          let u2 := ((bytes.get! off2).toNat <<< 8) ||| (bytes.get! (off2 + 1)).toNat
          if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
            let cp := 0x10000 + ((u - 0xD800) <<< 10) + (u2 - 0xDC00)
            loop (i + 2) (acc.push (Char.ofNat cp))
          else
            .error (.invalidUtf16 off2 "high surrogate not followed by valid low surrogate")
        else
          .error (.invalidUtf16 off "trailing unpaired high surrogate")
      else if 0xDC00 ≤ u && u ≤ 0xDFFF then
        .error (.invalidUtf16 off "unpaired low surrogate")
      else
        loop (i + 1) (acc.push (Char.ofNat u))
    else
      .ok acc
  termination_by codeUnits - i
  loop 0 ""

end Plister.Internal.Utf16
