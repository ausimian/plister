module

public import Std.Data.HashMap
public import Plister.Error
public import Plister.Value
public import Plister.Binary.Spec
public import Plister.Internal.Bytes
public import Plister.Internal.Utf16

public section

namespace Plister.Binary

open Plister.Internal

/-- Hash helper for `ByteArray` (FNV-1a 64-bit). -/
private def hashByteArray (bs : ByteArray) : UInt64 :=
  let rec loop (i : Nat) (h : UInt64) : UInt64 :=
    if hi : i < bs.size then
      let h' := (h ^^^ (bs[i]'hi).toUInt64) * 1099511628211
      loop (i + 1) h'
    else
      h
  termination_by bs.size - i
  loop 0 14695981039346656037

/-- Flattened object table representation with bit-exact floats/dates for safe interning. -/
private inductive FlatObj where
  | bool (val : Bool)
  | int (val : Int)
  | real (bits : UInt64)
  | date (bits : UInt64)
  | data (bytes : ByteArray)
  | string (val : String)
  | uid (val : UInt64)
  | array (refs : Array Nat)
  | dict (keyRefs : Array Nat) (valRefs : Array Nat)
  deriving Inhabited

private instance : BEq FlatObj where
  beq a b :=
    match a, b with
    | .bool x, .bool y => x == y
    | .int x, .int y => x == y
    | .real x, .real y => x == y
    | .date x, .date y => x == y
    | .data x, .data y => x.data == y.data
    | .string x, .string y => x == y
    | .uid x, .uid y => x == y
    | .array x, .array y => x == y
    | .dict kx vx, .dict ky vy => kx == ky && vx == vy
    | _, _ => false

private instance : Hashable FlatObj where
  hash
    | .bool b => mixHash 1 (hash b)
    | .int i => mixHash 2 (hash i)
    | .real bits => mixHash 3 (hash bits)
    | .date bits => mixHash 4 (hash bits)
    | .data bs => mixHash 5 (hashByteArray bs)
    | .string s => mixHash 6 (hash s)
    | .uid u => mixHash 7 (hash u)
    | .array refs => mixHash 8 (hash refs)
    | .dict ks vs => mixHash 9 (mixHash (hash ks) (hash vs))

private structure InternState where
  objects : Array FlatObj := #[]
  table : Std.HashMap FlatObj Nat := {}

private def internObj (dedup : Bool) (obj : FlatObj) : StateM InternState Nat := do
  let st ← get
  if dedup then
    match st.table[obj]? with
    | some idx => return idx
    | none =>
        let idx := st.objects.size
        set ({ objects := st.objects.push obj, table := st.table.insert obj idx } : InternState)
        return idx
  else
    let idx := st.objects.size
    set ({ st with objects := st.objects.push obj } : InternState)
    return idx

mutual
/-- Recursively flatten a `Plist` into the object table, returning the root object index. -/
private def flatten (opts : EncodeOptions) : Plist → StateM InternState Nat
  | .bool b => internObj opts.deduplicate (.bool b)
  | .int v => internObj opts.deduplicate (.int v)
  | .real f => internObj opts.deduplicate (.real f.toBits)
  | .date d => internObj opts.deduplicate (.date d.secondsSince2001.toBits)
  | .data bs => internObj opts.deduplicate (.data bs)
  | .string s => internObj opts.deduplicate (.string s)
  | .uid u => internObj opts.deduplicate (.uid u.val)
  | .array items => do
      let refs ← flattenList opts items.toList (Array.emptyWithCapacity items.size)
      internObj opts.deduplicate (.array refs)
  | .dict entries => do
      let (keyRefs, valRefs) ← flattenEntries opts entries.toList
        (Array.emptyWithCapacity entries.size) (Array.emptyWithCapacity entries.size)
      internObj opts.deduplicate (.dict keyRefs valRefs)

private def flattenList (opts : EncodeOptions) :
    List Plist → Array Nat → StateM InternState (Array Nat)
  | [], acc => return acc
  | v :: rest, acc => do
      let r ← flatten opts v
      flattenList opts rest (acc.push r)

private def flattenEntries (opts : EncodeOptions) :
    List (String × Plist) → Array Nat → Array Nat → StateM InternState (Array Nat × Array Nat)
  | [], ks, vs => return (ks, vs)
  | (k, v) :: rest, ks, vs => do
      let kr ← internObj opts.deduplicate (.string k)
      let vr ← flatten opts v
      flattenEntries opts rest (ks.push kr) (vs.push vr)
end

/-- Write a `bplist00` marker byte with inline (`< 15`) or extended (`0xF` + int) count. -/
private def appendMarkerLen (buf : ByteArray) (highTag : UInt8) (len : Nat) :
    Except EncodeError ByteArray := do
  if len < 15 then
    return buf.push (highTag ||| len.toUInt8)
  else
    let buf := buf.push (highTag ||| 0x0F)
    appendPlistInt buf (Int.ofNat len)

/-- Serialize a single `FlatObj` onto `buf` using `refWidth` bytes per object reference. -/
private def appendFlatObj (buf : ByteArray) (refWidth : Nat) (obj : FlatObj) :
    Except EncodeError ByteArray := do
  match obj with
  | .bool false => return buf.push 0x08
  | .bool true => return buf.push 0x09
  | .int v => appendPlistInt buf v
  | .real bits =>
      let buf := buf.push 0x23
      return appendNatBE buf bits.toNat 8
  | .date bits =>
      let buf := buf.push 0x33
      return appendNatBE buf bits.toNat 8
  | .data bs =>
      let buf ← appendMarkerLen buf 0x40 bs.size
      return buf ++ bs
  | .string s =>
      if Utf16.isAscii s then
        let utf8 := s.toUTF8
        let buf ← appendMarkerLen buf 0x50 utf8.size
        return buf ++ utf8
      else
        let (codeUnits, utf16Bytes) := Utf16.encodeBE s
        let buf ← appendMarkerLen buf 0x60 codeUnits
        return buf ++ utf16Bytes
  | .uid u =>
      let w := minUidWidth u
      let buf := buf.push (0x80 ||| (w - 1).toUInt8)
      return appendNatBE buf u.toNat w
  | .array refs =>
      let mut buf ← appendMarkerLen buf 0xA0 refs.size
      for r in refs do
        buf := appendNatBE buf r refWidth
      return buf
  | .dict keyRefs valRefs =>
      let mut buf ← appendMarkerLen buf 0xD0 keyRefs.size
      for kr in keyRefs do
        buf := appendNatBE buf kr refWidth
      for vr in valRefs do
        buf := appendNatBE buf vr refWidth
      return buf

/-- Encode a `Plist` into Apple's binary (`bplist00`) format. -/
def encode (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError ByteArray := do
  let root := if opts.sortDictKeys then val.sortKeys else val
  let (topIdx, st) := (flatten opts root).run {}
  let numObjects := st.objects.size
  let some refWidth := minWidth1248 numObjects
    | throw (.tooManyObjects numObjects)
  let mut buf := ByteArray.emptyWithCapacity (headerSize + numObjects * 16 + trailerSize)
  buf := buf ++ magicHeader
  let mut offsets : Array Nat := Array.emptyWithCapacity numObjects
  for obj in st.objects do
    offsets := offsets.push buf.size
    buf ← appendFlatObj buf refWidth obj
  let offsetTableOffset := buf.size
  let some offsetWidth := minWidth1248 offsetTableOffset
    | throw (.offsetOverflow offsetTableOffset)
  for off in offsets do
    buf := appendNatBE buf off offsetWidth
  -- 32-byte trailer: 5 unused bytes, 1 sortVersion byte, offsetIntSize, objectRefSize,
  -- numObjects (8B), topObject (8B), offsetTableOffset (8B).
  buf := appendNatBE buf 0 6
  buf := buf.push offsetWidth.toUInt8
  buf := buf.push refWidth.toUInt8
  buf := appendNatBE buf numObjects 8
  buf := appendNatBE buf topIdx 8
  buf := appendNatBE buf offsetTableOffset 8
  return buf

end Plister.Binary
