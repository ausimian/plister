module

public import Plister
public import Tests.Harness

public section

namespace Tests.PropertyTests

open Plister

/-- Deterministic splitmix64-style PRNG for reproducible property tests. -/
private structure Rng where
  state : UInt64

private def nextU64 : StateM Rng UInt64 := do
  let s := (← get).state + 0x9E3779B97F4A7C15
  set ({ state := s } : Rng)
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

private def nextBound (n : Nat) : StateM Rng Nat := do
  if n == 0 then return 0
  return (← nextU64).toNat % n

private def genString : StateM Rng String := do
  let alphabet : Array Char := #[
    'a', 'b', 'Z', '0', ' ', '\t', '\n', '<', '>', '&', '"', '\'',
    'é', '日', '本', '€', '🚀', '🍎'
  ]
  let len ← nextBound 12
  let mut s := ""
  for _ in [0:len] do
    let idx ← nextBound alphabet.size
    s := s.push alphabet[idx]!
  return s

private def genBytes : StateM Rng ByteArray := do
  let len ← nextBound 24
  let mut bs := ByteArray.emptyWithCapacity len
  for _ in [0:len] do
    bs := bs.push (← nextBound 256).toUInt8
  return bs

private def genPlist : Nat → StateM Rng Plist
  | 0 => do
      let tag ← nextBound 7
      match tag with
      | 0 => return .bool ((← nextBound 2) == 1)
      | 1 =>
          let mag ← nextU64
          let neg := (← nextBound 2) == 1
          let v : Int := if neg then -(Int.ofNat (mag.toNat % (2 ^ 63))) else Int.ofNat mag.toNat
          return .int v
      | 2 =>
          -- Whole-and-half floats that round-trip cleanly in both binary and XML
          let k ← nextBound 20000
          let neg := (← nextBound 2) == 1
          let f := Float.ofNat k / 4.0
          return .real (if neg then -f else f)
      | 3 => return .string (← genString)
      | 4 => return .data (← genBytes)
      | 5 =>
          -- Whole-second dates within Gregorian range so both binary & XML ISO-8601 match
          let secs ← nextBound 1_500_000_000
          let neg := (← nextBound 2) == 1
          let appleSecs : Int := if neg then -(Int.ofNat secs) else Int.ofNat secs
          return .date ⟨Float.ofInt appleSecs⟩
      | _ => return .uid ⟨(← nextU64) % 100000⟩
  | depth + 1 => do
      let tag ← nextBound 9
      if tag < 6 then
        genPlist 0
      else if tag == 6 then
        let len ← nextBound 5
        let mut items : Array Plist := #[]
        for _ in [0:len] do
          items := items.push (← genPlist depth)
        return .array items
      else
        let len ← nextBound 5
        let mut entries : Array (String × Plist) := #[]
        for i in [0:len] do
          -- Guarantee unique keys and avoid colliding with single-entry CF$UID dict
          let k := s!"k{i}_" ++ (← genString)
          let v ← genPlist depth
          entries := entries.push (k, v)
        return .dict entries

def run : StateT TestRunner IO Unit := do
  let mut rng : Rng := ⟨0xC0FFEE1234567890⟩
  for i in [0:100] do
    let (p, rng') := (genPlist 3).run rng
    rng := rng'
    -- Binary round-trip
    assertOk s!"prop[{i}] bin encode" (encodeBinary p) fun binBytes =>
      assertOk s!"prop[{i}] bin decode" (decode binBytes) fun decBin =>
        assertTrue s!"prop[{i}] bin roundtrip" (Plist.beqExact decBin p)
          s!"expected {repr p}, got {repr decBin}"
    -- XML round-trip & cross-format equivalence
    assertOk s!"prop[{i}] xml encode" (encodeXmlBytes p) fun xmlBytes =>
      assertOk s!"prop[{i}] xml decode" (decode xmlBytes) fun decXml =>
        assertTrue s!"prop[{i}] xml roundtrip" (decXml == p)
          s!"expected {repr p}, got {repr decXml}"

end Tests.PropertyTests
