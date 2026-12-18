module

public import Plister.Error

public section

namespace Plister.Internal.Base64

/-- Map a 6-bit value (`0..63`) to its RFC 4648 Base64 ASCII byte. -/
@[inline]
def encodeSextet (v : Nat) : UInt8 :=
  if v < 26 then (65 + v).toUInt8            -- 'A'..'Z'
  else if v < 52 then (97 + (v - 26)).toUInt8 -- 'a'..'z'
  else if v < 62 then (48 + (v - 52)).toUInt8 -- '0'..'9'
  else if v == 62 then 43                     -- '+'
  else 47                                     -- '/'

/-- Map an RFC 4648 Base64 ASCII byte back to its 6-bit value (`0..63`). -/
@[inline]
def decodeSextet (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then some (n - 48 + 52)
  else if n == 43 then some 62
  else if n == 47 then some 63
  else none

@[inline]
def isAsciiWhitespace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- Fast unboxed 6-bit `UInt32` -> Base64 ASCII byte mapper (no heap table lookup or `Nat` ops). -/
@[inline]
private def encodeSextetU32 (v : UInt32) : UInt8 :=
  if v < 26 then (65 + v).toUInt8
  else if v < 52 then (71 + v).toUInt8  -- 'a'..'z' (97 + v - 26)
  else if v < 62 then (v - 4).toUInt8   -- '0'..'9' (48 + v - 52)
  else if v == 62 then 43
  else 47

/-- Fast unboxed Base64 ASCII byte classifier:
- `0..63`: valid 6-bit sextet
- `64`: padding `'='`
- `65`: ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`)
- `255`: invalid byte -/
@[inline]
private def classifyByteU32 (b : UInt8) : UInt32 :=
  if 65 ≤ b && b ≤ 90 then (b - 65).toUInt32
  else if 97 ≤ b && b ≤ 122 then (b - 71).toUInt32       -- (b - 97) + 26
  else if 48 ≤ b && b ≤ 57 then (b + 4).toUInt32         -- (b - 48) + 52
  else if b == 43 then 62
  else if b == 47 then 63
  else if b == 61 then 64
  else if b == 32 || b == 10 || b == 13 || b == 9 then 65
  else 255

/-- Encode raw bytes to RFC 4648 Base64 ASCII bytes (no line breaks). -/
def encodeBytes (bs : ByteArray) : ByteArray :=
  let outCap := ((bs.size + 2) / 3) * 4
  let rec loop (i : Nat) (out : ByteArray) : ByteArray :=
    if h : i < bs.size then
      let b0 := (bs[i]'h).toUInt32
      if h1 : i + 1 < bs.size then
        let b1 := (bs[i + 1]'h1).toUInt32
        if h2 : i + 2 < bs.size then
          let b2 := (bs[i + 2]'h2).toUInt32
          let triple := (b0 <<< 16) ||| (b1 <<< 8) ||| b2
          let out := out
            |>.push (encodeSextetU32 ((triple >>> 18) &&& 0x3F))
            |>.push (encodeSextetU32 ((triple >>> 12) &&& 0x3F))
            |>.push (encodeSextetU32 ((triple >>> 6) &&& 0x3F))
            |>.push (encodeSextetU32 (triple &&& 0x3F))
          loop (i + 3) out
        else
          let pair := (b0 <<< 16) ||| (b1 <<< 8)
          out
            |>.push (encodeSextetU32 ((pair >>> 18) &&& 0x3F))
            |>.push (encodeSextetU32 ((pair >>> 12) &&& 0x3F))
            |>.push (encodeSextetU32 ((pair >>> 6) &&& 0x3F))
            |>.push 61 -- '='
      else
        let single := b0 <<< 16
        out
          |>.push (encodeSextetU32 ((single >>> 18) &&& 0x3F))
          |>.push (encodeSextetU32 ((single >>> 12) &&& 0x3F))
          |>.push 61 -- '='
          |>.push 61 -- '='
    else
      out
  termination_by bs.size - i
  loop 0 (ByteArray.emptyWithCapacity outCap)

/-- Encode raw bytes to an RFC 4648 Base64 `String` (no line breaks). -/
def encode (bs : ByteArray) : String :=
  String.fromUTF8! (encodeBytes bs)

/-- Append all bytes of `src` onto `dst` in-place. -/
private def pushAll (dst src : ByteArray) : ByteArray :=
  let rec loop (i : Nat) (acc : ByteArray) : ByteArray :=
    if h : i < src.size then
      loop (i + 1) (acc.push (src[i]'h))
    else
      acc
  termination_by src.size - i
  loop 0 dst

/-- Single-pass wrapped Base64 encoder using unboxed `UInt32` bit-packing and zero per-line allocations. -/
def encodeWrapped (bs : ByteArray) (lineWidth : Nat := 68) (indent : String := "") : String :=
  if bs.size == 0 then
    ""
  else
    match lineWidth with
    | 0 => encode bs
    | lw + 1 =>
        let step := lw + 1
        let rawLen := ((bs.size + 2) / 3) * 4
        let indentBytes := indent.toUTF8
        let numLines := (rawLen + lw) / step
        let outCap := rawLen + numLines * (indentBytes.size + 1)
        let pushWrapped (out : ByteArray) (col : Nat) (b : UInt8) : ByteArray × Nat :=
          if col == step then
            let out := pushAll (out.push 10) indentBytes
            (out.push b, 1)
          else
            (out.push b, col + 1)
        let rec loop (i : Nat) (col : Nat) (out : ByteArray) : ByteArray :=
          if h : i < bs.size then
            let b0 := (bs[i]'h).toUInt32
            if h1 : i + 1 < bs.size then
              let b1 := (bs[i + 1]'h1).toUInt32
              if h2 : i + 2 < bs.size then
                let b2 := (bs[i + 2]'h2).toUInt32
                let triple := (b0 <<< 16) ||| (b1 <<< 8) ||| b2
                let q0 := encodeSextetU32 ((triple >>> 18) &&& 0x3F)
                let q1 := encodeSextetU32 ((triple >>> 12) &&& 0x3F)
                let q2 := encodeSextetU32 ((triple >>> 6) &&& 0x3F)
                let q3 := encodeSextetU32 (triple &&& 0x3F)
                if col + 4 ≤ step then
                  let out := out |>.push q0 |>.push q1 |>.push q2 |>.push q3
                  loop (i + 3) (col + 4) out
                else if col == step then
                  let out := pushAll (out.push 10) indentBytes
                  if 4 ≤ step then
                    let out := out |>.push q0 |>.push q1 |>.push q2 |>.push q3
                    loop (i + 3) 4 out
                  else
                    let (out, col) := pushWrapped out 0 q0
                    let (out, col) := pushWrapped out col q1
                    let (out, col) := pushWrapped out col q2
                    let (out, col) := pushWrapped out col q3
                    loop (i + 3) col out
                else
                  let (out, col) := pushWrapped out col q0
                  let (out, col) := pushWrapped out col q1
                  let (out, col) := pushWrapped out col q2
                  let (out, col) := pushWrapped out col q3
                  loop (i + 3) col out
              else
                let pair := (b0 <<< 16) ||| (b1 <<< 8)
                let q0 := encodeSextetU32 ((pair >>> 18) &&& 0x3F)
                let q1 := encodeSextetU32 ((pair >>> 12) &&& 0x3F)
                let q2 := encodeSextetU32 ((pair >>> 6) &&& 0x3F)
                if col + 4 ≤ step then
                  out |>.push q0 |>.push q1 |>.push q2 |>.push 61
                else
                  let (out, col) := pushWrapped out col q0
                  let (out, col) := pushWrapped out col q1
                  let (out, col) := pushWrapped out col q2
                  (pushWrapped out col 61).1
            else
              let single := b0 <<< 16
              let q0 := encodeSextetU32 ((single >>> 18) &&& 0x3F)
              let q1 := encodeSextetU32 ((single >>> 12) &&& 0x3F)
              if col + 4 ≤ step then
                out |>.push q0 |>.push q1 |>.push 61 |>.push 61
              else
                let (out, col) := pushWrapped out col q0
                let (out, col) := pushWrapped out col q1
                let (out, col) := pushWrapped out col 61
                (pushWrapped out col 61).1
          else
            out
        termination_by bs.size - i
        let initBuf := pushAll (ByteArray.emptyWithCapacity outCap) indentBytes
        String.fromUTF8! (loop 0 0 initBuf)

/-- Single-pass RFC 4648 Base64 decoder directly over `input[start..stop]` using unboxed
`UInt32` bit-packing, skipping ASCII whitespace inline with zero intermediate buffer copies. -/
def decodeRange (input : ByteArray) (start stop : Nat) (offset : Nat := 0) :
    Except DecodeError ByteArray :=
  let limit := min stop input.size
  if start ≥ limit then
    .ok ByteArray.empty
  else
    let outCap := ((limit - start) / 4) * 3 + 3
    let rec loop (i : Nat) (cnt : UInt32) (acc : UInt32) (padCount : UInt32) (out : ByteArray) :
        Except DecodeError ByteArray :=
      if h : i < min stop input.size then
        have hIn : i < input.size := by omega
        let b := input[i]'hIn
        let code := classifyByteU32 b
        if code < 64 then
          if padCount > 0 then
            .error (.invalidBase64 (offset + (i - start)) "Base64 character encountered after padding '='")
          else if cnt < 3 then
            loop (i + 1) (cnt + 1) ((acc <<< 6) ||| code) 0 out
          else
            let triple := (acc <<< 6) ||| code
            let out := out
              |>.push ((triple >>> 16) &&& 0xFF).toUInt8
              |>.push ((triple >>> 8) &&& 0xFF).toUInt8
              |>.push (triple &&& 0xFF).toUInt8
            loop (i + 1) 0 0 0 out
        else if code == 65 then
          loop (i + 1) cnt acc padCount out
        else if code == 64 then
          if padCount == 0 then
            if cnt == 2 then
              loop (i + 1) 3 acc 1 out
            else if cnt == 3 then
              let out := out
                |>.push ((acc >>> 10) &&& 0xFF).toUInt8
                |>.push ((acc >>> 2) &&& 0xFF).toUInt8
              loop (i + 1) 0 0 2 out
            else
              .error (.invalidBase64 (offset + (i - start)) "unexpected Base64 padding '='")
          else if padCount == 1 then
            let out := out.push ((acc >>> 4) &&& 0xFF).toUInt8
            loop (i + 1) 0 0 2 out
          else
            .error (.invalidBase64 (offset + (i - start)) "excess Base64 padding '='")
        else
          .error (.invalidBase64 (offset + (i - start)) "invalid Base64 character")
      else
        if padCount == 1 then
          .error (.invalidBase64 (offset + (min stop input.size - start)) "incomplete Base64 padding (expected '==')")
        else if cnt != 0 then
          .error (.invalidBase64 (offset + (min stop input.size - start)) "Base64 length is not a multiple of 4")
        else
          .ok out
    termination_by min stop input.size - i
    loop start 0 0 0 (ByteArray.emptyWithCapacity outCap)

/-- Decode RFC 4648 Base64 bytes (ignoring ASCII whitespace). -/
def decodeBytes (input : ByteArray) (offset : Nat := 0) : Except DecodeError ByteArray :=
  decodeRange input 0 input.size offset

/-- Decode an RFC 4648 Base64 `String` (ignoring ASCII whitespace). -/
def decode (input : String) (offset : Nat := 0) : Except DecodeError ByteArray :=
  decodeBytes input.toUTF8 offset

end Plister.Internal.Base64
