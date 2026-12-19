module

public import Plister
public import Tests.Harness

public section

namespace Tests.BinaryTests

open Plister
open Plister.Internal

/-- Craft a raw `bplist00` file with arbitrary object table bytes and offsets for adversarial testing. -/
private def mkRawBplist (objects : Array ByteArray) (topObj : Nat := 0) : ByteArray := Id.run do
  let mut buf := Binary.magicHeader
  let mut offsets : Array Nat := #[]
  for obj in objects do
    offsets := offsets.push buf.size
    buf := buf ++ obj
  let offTableOffset := buf.size
  for off in offsets do
    buf := buf.push off.toUInt8
  buf := appendNatBE buf 0 6
  buf := buf.push 1 -- offsetIntSize
  buf := buf.push 1 -- objectRefSize
  buf := appendNatBE buf objects.size 8
  buf := appendNatBE buf topObj 8
  buf := appendNatBE buf offTableOffset 8
  return buf

def run : StateT TestRunner IO Unit := do
  -- 1. Primitive round-trips (including exact float bits, negative ints, 128-bit ints, UTF-16 surrogate pairs)
  let samples : List (String × Plist) := [
    ("bool true", .bool true),
    ("bool false", .bool false),
    ("int 0", .int 0),
    ("int 1B max", .int 255),
    ("int 2B min", .int 256),
    ("int 2B max", .int 65535),
    ("int 4B max", .int (2 ^ 32 - 1)),
    ("int 8B max", .int (2 ^ 63 - 1)),
    ("int -1", .int (-1)),
    ("int -128", .int (-128)),
    ("int Int64 min", .int (-(2 ^ 63))),
    ("int UInt64 max (16B)", .int (2 ^ 64 - 1)),
    ("int Int128 min", .int minInt128),
    ("int Int128 max", .int maxInt128),
    ("real 0.0", .real 0.0),
    ("real -0.0", .real (-0.0)),
    ("real pi", .real 3.141592653589793),
    ("real inf", .real (1.0 / 0.0)),
    ("real -inf", .real (-1.0 / 0.0)),
    ("real nan", .real (0.0 / 0.0)),
    ("date apple epoch", .date ⟨0.0⟩),
    ("date pre-2001", .date ⟨-978307200.0⟩),
    ("date fractional", .date ⟨787141983.5⟩),
    ("data empty", .data ByteArray.empty),
    ("data 3 bytes", .data (ByteArray.mk #[0xDE, 0xAD, 0xBE])),
    ("data 20 bytes (ext len)", .data (ByteArray.mk (Array.replicate 20 0x42))),
    ("string empty", .string ""),
    ("string ascii", .string "Hello, Apple plist!"),
    ("string ascii ext len", .string (String.ofList (List.replicate 30 'a'))),
    ("string unicode BMP", .string "日本語 • café • €"),
    ("string emoji surrogate pair", .string "Lean 4 🚀🍎🧪"),
    ("uid small", .uid ⟨0⟩),
    ("uid 1B", .uid ⟨42⟩),
    ("uid 4B", .uid ⟨0x123456⟩),
    ("uid 8B", .uid ⟨0x123456789ABCDEF0⟩),
    ("empty array", .array #[]),
    ("empty dict", .dict #[]),
    ("nested mixed", .dict #[
      ("name", .string "plister"),
      ("nums", .array #[.int (-1), .int 0, .int 1, .real 2.5]),
      ("blob", .data (ByteArray.mk #[1, 2, 3, 4])),
      ("uid", .uid ⟨7⟩),
      ("meta", .dict #[("ok", .bool true), ("when", .date ⟨1000.0⟩)])
    ])
  ]

  for (label, val) in samples do
    assertOk s!"bplist encode {label}" (encodeBinary val) fun bytes => do
      assertEq s!"bplist detectFormat {label}" (detectFormat bytes) .binary
      assertOk s!"bplist decode {label}" (decode bytes) fun decoded =>
        assertTrue s!"bplist exact roundtrip {label}" (Plist.beqExact decoded val)
          s!"expected {repr val}, got {repr decoded}"

  -- 2. Deduplication reduces size vs deduplicate := false
  let repeated := Plist.array (Array.replicate 20 (.string "repeated-key-name-for-dedup"))
  assertOk "bplist dedup encode" (encodeBinary repeated { deduplicate := true }) fun bDedup =>
    assertOk "bplist no-dedup encode" (encodeBinary repeated { deduplicate := false }) fun bNoDedup => do
      assertTrue "bplist dedup smaller" (bDedup.size < bNoDedup.size)
        s!"dedup={bDedup.size}, noDedup={bNoDedup.size}"
      assertOk "bplist dedup decode" (decodeBinary bDedup) fun dec =>
        assertTrue "bplist dedup value eq" (Plist.beqExact dec repeated)

  -- 3. Out-of-range integer (> Int128 max) fails cleanly on encode
  assertErr "bplist int > Int128 max" (encodeBinary (.int (maxInt128 + 1))) fun
    | .intOutOfRange _ => true
    | _ => false
  assertErr "bplist int < Int128 min" (encodeBinary (.int (minInt128 - 1))) fun
    | .intOutOfRange _ => true
    | _ => false

  -- 4. Decode IEEE-754 binary32 real (0x22) directly
  let float32Obj := ByteArray.mk #[0x22, 0x3F, 0xC0, 0x00, 0x00] -- 1.5f
  let f32Bytes := mkRawBplist #[float32Obj]
  assertOk "bplist decode float32" (decodeBinary f32Bytes) fun dec =>
    assertEq "bplist float32 value" dec (.real 1.5)

  -- 5. Security: Self-cycle detection (array[0] -> array[0])
  let cyclicBytes := mkRawBplist #[ByteArray.mk #[0xA1, 0x00]]
  assertErr "bplist self-cycle" (decodeBinary cyclicBytes) fun
    | .cycleDetected 0 => true
    | _ => false

  -- 6. Security: Mutual 2-cycle detection (0 -> 1 -> 0)
  let twoCycleBytes := mkRawBplist #[ByteArray.mk #[0xA1, 0x01], ByteArray.mk #[0xA1, 0x00]]
  assertErr "bplist 2-cycle" (decodeBinary twoCycleBytes) fun
    | .cycleDetected 0 => true
    | _ => false

  -- 7. Security: DAG-amplification bomb guarded by maxNodes
  -- Build depth-20 binary DAG: node i is array [i+1, i+1] => 2^20 leaves in 21 objects!
  let mut dagObjs : Array ByteArray := #[]
  for i in [0:20] do
    dagObjs := dagObjs.push (ByteArray.mk #[0xA2, (i + 1).toUInt8, (i + 1).toUInt8])
  dagObjs := dagObjs.push (ByteArray.mk #[0x09]) -- leaf true
  let dagBytes := mkRawBplist dagObjs 0
  assertErr "bplist DAG bomb maxNodes" (decodeBinary dagBytes { maxNodes := 1000 }) fun
    | .maxNodesExceeded 1000 => true
    | _ => false

  -- 8. Security: Truncated header / invalid magic / invalid object ref
  assertErr "bplist too short" (decodeBinary "bplist00".toUTF8)
  assertErr "bplist bad magic" (decodeBinary (ByteArray.mk (Array.replicate 50 0x41)))
  let badRefBytes := mkRawBplist #[ByteArray.mk #[0xA1, 0x05]]
  assertErr "bplist bad object ref" (decodeBinary badRefBytes) fun
    | .invalidObjectRef 5 1 => true
    | _ => false

  -- 9. Unpaired UTF-16BE surrogate rejected
  let badUtf16 := mkRawBplist #[ByteArray.mk #[0x61, 0xD8, 0x00]]
  assertErr "bplist unpaired UTF-16 surrogate" (decodeBinary badUtf16) fun
    | .invalidUtf16 _ _ => true
    | _ => false

end Tests.BinaryTests
