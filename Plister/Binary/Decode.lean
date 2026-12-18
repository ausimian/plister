module

public import Plister.Error
public import Plister.Value
public import Plister.Binary.Spec
public import Plister.Internal.Cursor
public import Plister.Internal.Bytes
public import Plister.Internal.Utf16

public section

namespace Plister.Binary

open Plister.Internal

/-- Parse and validate the 8-byte header and 32-byte trailer of a `bplist00` buffer. -/
def parseTrailer (bytes : ByteArray) : Except DecodeError Trailer := do
  if bytes.size < minFileSize then
    throw (.invalidHeader s!"input too small ({bytes.size} bytes; minimum bplist00 size is {minFileSize})")
  if !startsWithAt bytes 0 magicHeader then
    let prefixSlice := bytes.extract 0 (min 8 bytes.size)
    let found := (String.fromUTF8? prefixSlice).getD (toString prefixSlice.data)
    throw (.invalidHeader s!"expected 'bplist00', found {repr found}")
  let tStart := bytes.size - trailerSize
  let sortVersion := bytes.get! (tStart + 5)
  let offsetIntSize := (bytes.get! (tStart + 6)).toNat
  let objectRefSize := (bytes.get! (tStart + 7)).toNat
  let numObjects := readNatBE bytes (tStart + 8) 8
  let topObject := readNatBE bytes (tStart + 16) 8
  let offsetTableOffset := readNatBE bytes (tStart + 24) 8
  if offsetIntSize == 0 || offsetIntSize > 8 then
    throw (.invalidTrailer s!"invalid offsetIntSize {offsetIntSize} (expected 1..8)")
  if objectRefSize == 0 || objectRefSize > 8 then
    throw (.invalidTrailer s!"invalid objectRefSize {objectRefSize} (expected 1..8)")
  if numObjects == 0 then
    throw (.invalidTrailer "numObjects must be > 0")
  if topObject ≥ numObjects then
    throw (.invalidTrailer s!"topObject ({topObject}) >= numObjects ({numObjects})")
  if offsetTableOffset < headerSize then
    throw (.invalidTrailer s!"offsetTableOffset ({offsetTableOffset}) overlaps header")
  let offsetTableEnd := offsetTableOffset + numObjects * offsetIntSize
  if offsetTableEnd > tStart then
    throw (.invalidTrailer s!"offset table [{offsetTableOffset}, {offsetTableEnd}) exceeds trailer start ({tStart})")
  return {
    sortVersion
    offsetIntSize
    objectRefSize
    numObjects
    topObject
    offsetTableOffset
  }

/-- Look up the byte offset of object `objIdx` from the offset table and validate it lies in `[8, offsetTableOffset)`. -/
def readObjectOffset (bytes : ByteArray) (trailer : Trailer) (objIdx : Nat) :
    Except DecodeError Nat := do
  if objIdx ≥ trailer.numObjects then
    throw (.invalidObjectRef objIdx trailer.numObjects)
  let entryPos := trailer.offsetTableOffset + objIdx * trailer.offsetIntSize
  let off ← readNatBEChecked bytes entryPos trailer.offsetIntSize "bplist00 offset table entry"
  if off < headerSize || off ≥ trailer.offsetTableOffset then
    throw (.invalidOffset off trailer.offsetTableOffset)
  return off

/-- Read an object length: either inline (`lowNibble < 0xF`) or an extended `0x1n` integer immediately following. -/
def readLength (bytes : ByteArray) (pos : Nat) (lowNibble : UInt8) (limit : Nat) :
    Except DecodeError (Nat × Nat) := do
  if lowNibble < 0x0F then
    return (lowNibble.toNat, pos)
  if pos ≥ limit then
    throw (.unexpectedEof pos "bplist00 extended length marker")
  let marker ← readByteAt bytes pos "bplist00 extended length marker"
  if (marker &&& 0xF0) != 0x10 then
    throw (.invalidInteger pos s!"expected 0x1n extended length marker, got 0x{String.ofList (Nat.toDigits 16 marker.toNat)}")
  let exp := (marker &&& 0x0F).toNat
  if exp > 4 then
    throw (.invalidInteger pos s!"extended length exponent {exp} out of range 0..4")
  let byteCount := 1 <<< exp
  if pos + 1 + byteCount > limit then
    throw (.unexpectedEof (pos + 1) "bplist00 extended length payload")
  let v ← decodePlistIntBE bytes (pos + 1) byteCount
  if v < 0 then
    throw (.invalidInteger (pos + 1) s!"negative extended length {v}")
  return (v.toNat, pos + 1 + byteCount)

/-- Read `count` big-endian object references starting at `pos`. -/
def readRefs (bytes : ByteArray) (trailer : Trailer) (pos count : Nat) :
    Except DecodeError (Array Nat) := do
  let totalBytes := count * trailer.objectRefSize
  if pos + totalBytes > trailer.offsetTableOffset then
    throw (.unexpectedEof pos "bplist00 object reference array")
  let rec loop (i : Nat) (acc : Array Nat) : Except DecodeError (Array Nat) :=
    if i < count then
      let ref := readNatBE bytes (pos + i * trailer.objectRefSize) trailer.objectRefSize
      if ref ≥ trailer.numObjects then
        .error (.invalidObjectRef ref trailer.numObjects)
      else
        loop (i + 1) (acc.push ref)
    else
      .ok acc
  termination_by count - i
  loop 0 (Array.emptyWithCapacity count)

/-- Total recursive object decoder with explicit depth fuel, cycle detection, and node-budget guard. -/
def decodeObject (bytes : ByteArray) (trailer : Trailer) (opts : DecodeOptions)
    (fuel : Nat) (active : List Nat) (objIdx : Nat) :
    StateT Nat (Except DecodeError) Plist := do
  let nodesLeft ← get
  if nodesLeft == 0 then
    throw (.maxNodesExceeded opts.maxNodes)
  set (nodesLeft - 1)
  if active.contains objIdx then
    throw (.cycleDetected objIdx)
  let off ← readObjectOffset bytes trailer objIdx
  let marker ← readByteAt bytes off "bplist00 object marker"
  let limit := trailer.offsetTableOffset
  let hi := marker &&& 0xF0
  let lo := marker &&& 0x0F
  match hi with
  | 0x00 =>
      match marker with
      | 0x08 => return .bool false
      | 0x09 => return .bool true
      | 0x00 => throw (.unsupportedObject off "null (0x00)")
      | 0x0F => throw (.unsupportedObject off "fill (0x0F)")
      | _ => throw (.unknownMarker off marker)
  | 0x10 =>
      let exp := lo.toNat
      if exp > 4 then
        throw (.invalidInteger off s!"integer exponent {exp} exceeds 16-byte maximum")
      let byteCount := 1 <<< exp
      if off + 1 + byteCount > limit then
        throw (.unexpectedEof (off + 1) "bplist00 integer payload")
      let v ← decodePlistIntBE bytes (off + 1) byteCount
      return .int v
  | 0x20 =>
      match lo with
      | 0x02 =>
          if off + 5 > limit then
            throw (.unexpectedEof (off + 1) "bplist00 float32")
          let f ← readFloat32BE bytes (off + 1)
          return .real f
      | 0x03 =>
          if off + 9 > limit then
            throw (.unexpectedEof (off + 1) "bplist00 float64")
          let f ← readFloat64BE bytes (off + 1)
          return .real f
      | _ =>
          throw (.invalidFloat off s!"unsupported real size exponent {lo.toNat}")
  | 0x30 =>
      if lo != 0x03 then
        throw (.invalidDate off s!"expected date marker 0x33, got 0x{String.ofList (Nat.toDigits 16 marker.toNat)}")
      if off + 9 > limit then
        throw (.unexpectedEof (off + 1) "bplist00 date payload")
      let secs ← readFloat64BE bytes (off + 1)
      return .date ⟨secs⟩
  | 0x40 =>
      let (len, dataPos) ← readLength bytes (off + 1) lo limit
      if dataPos + len > limit then
        throw (.unexpectedEof dataPos "bplist00 data payload")
      let bs ← readSlice bytes dataPos len "bplist00 data payload"
      return .data bs
  | 0x50 =>
      let (len, dataPos) ← readLength bytes (off + 1) lo limit
      if dataPos + len > limit then
        throw (.unexpectedEof dataPos "bplist00 ASCII string")
      let s ← Utf16.decodeAscii bytes dataPos len
      return .string s
  | 0x60 =>
      let (codeUnits, dataPos) ← readLength bytes (off + 1) lo limit
      if dataPos + codeUnits * 2 > limit then
        throw (.unexpectedEof dataPos "bplist00 UTF-16BE string")
      let s ← Utf16.decodeBE bytes dataPos codeUnits
      return .string s
  | 0x70 =>
      let (len, dataPos) ← readLength bytes (off + 1) lo limit
      if dataPos + len > limit then
        throw (.unexpectedEof dataPos "bplist00 UTF-8 string")
      let slice ← readSlice bytes dataPos len "bplist00 UTF-8 string"
      match String.fromUTF8? slice with
      | some s => return .string s
      | none => throw (.invalidString dataPos "invalid UTF-8 bytes in bplist00 UTF-8 string")
  | 0x80 =>
      let byteCount := lo.toNat + 1
      if off + 1 + byteCount > limit then
        throw (.unexpectedEof (off + 1) "bplist00 UID payload")
      let v := readNatBE bytes (off + 1) byteCount
      if v ≥ 2 ^ 64 then
        throw (.invalidInteger (off + 1) s!"UID value {v} exceeds 64-bit unsigned range")
      return .uid ⟨v.toUInt64⟩
  | 0xA0 =>
      match fuel with
      | 0 => throw (.maxDepthExceeded opts.maxDepth)
      | fuel' + 1 =>
          let (count, dataPos) ← readLength bytes (off + 1) lo limit
          let refs ← readRefs bytes trailer dataPos count
          let active' := objIdx :: active
          let mut items : Array Plist := Array.emptyWithCapacity refs.size
          for r in refs do
            let v ← decodeObject bytes trailer opts fuel' active' r
            items := items.push v
          return .array items
  | 0xC0 =>
      throw (.unsupportedObject off "set (0xCn)")
  | 0xD0 =>
      match fuel with
      | 0 => throw (.maxDepthExceeded opts.maxDepth)
      | fuel' + 1 =>
          let (count, dataPos) ← readLength bytes (off + 1) lo limit
          let keysBytes := count * trailer.objectRefSize
          if dataPos + 2 * keysBytes > limit then
            throw (.unexpectedEof dataPos "bplist00 dict references")
          let keyRefs ← readRefs bytes trailer dataPos count
          let valRefs ← readRefs bytes trailer (dataPos + keysBytes) count
          let active' := objIdx :: active
          let mut entries : Array (String × Plist) := Array.emptyWithCapacity count
          for (kRef, vRef) in keyRefs.zip valRefs do
            let kVal ← decodeObject bytes trailer opts fuel' active' kRef
            let .string k := kVal
              | throw (.nonStringDictKey off)
            let v ← decodeObject bytes trailer opts fuel' active' vRef
            entries := entries.push (k, v)
          Plist.mkDict entries opts.duplicateKeys
  | _ =>
      throw (.unknownMarker off marker)

/-- Decode a binary (`bplist00`) property list from `bytes`. -/
def decode (bytes : ByteArray) (opts : DecodeOptions := {}) : Except DecodeError Plist := do
  let trailer ← parseTrailer bytes
  let (val, _) ← (decodeObject bytes trailer opts opts.maxDepth [] trailer.topObject).run opts.maxNodes
  return val

end Plister.Binary
