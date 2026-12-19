module

public import Plister.Error
public import Plister.Value
public import Plister.Xml.Lexer
public import Plister.Internal.Base64
public import Plister.Internal.Iso8601

public section

namespace Plister.Xml

open Plister.Internal

@[inline]
private def isAsciiWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- Zero-allocation check that `bytes[start..stop]` contains only ASCII XML whitespace. -/
private def isSliceWhitespace (bytes : ByteArray) (start stop : Nat) : Bool :=
  let limit := min stop bytes.size
  let rec loop (i : Nat) : Bool :=
    if h : i < limit then
      if isAsciiWsByte (bytes.get! i) then
        loop (i + 1)
      else
        false
    else
      true
  termination_by limit - i
  loop start

/-- Zero-allocation check that `s` contains only ASCII XML whitespace. -/
private def isWhitespaceOnly (s : String) : Bool :=
  let bs := s.toUTF8
  isSliceWhitespace bs 0 bs.size

private def skipWsTokens (bytes : ByteArray) (tokens : Array Token) (idx : Nat) : Nat :=
  if h : idx < tokens.size then
    match tokens[idx]'h with
    | .slice start stop =>
        if isSliceWhitespace bytes start stop then
          skipWsTokens bytes tokens (idx + 1)
        else
          idx
    | .text s _ =>
        if isWhitespaceOnly s then
          skipWsTokens bytes tokens (idx + 1)
        else
          idx
    | _ => idx
  else
    idx
termination_by tokens.size - idx

private def eofPos (bytes : ByteArray) (tokens : Array Token) : XmlPos :=
  if h : tokens.size > 0 then
    match tokens[tokens.size - 1]'(by omega) with
    | .openTag _ _ off | .closeTag _ off | .text _ off | .slice off _ =>
        posToXmlPos bytes off
  else
    { byteOffset := 0, line := 1, col := 1 }

/-- Decode a zero-copy `.slice start stop` as UTF-8 `String`. -/
@[inline]
private def decodeSlice (bytes : ByteArray) (start stop : Nat) : Except DecodeError String :=
  match String.fromUTF8? (bytes.extract start stop) with
  | some s => .ok s
  | none => .error (.xmlSyntax (posToXmlPos bytes start) "invalid UTF-8 in XML text content")

/-- Collect all text/slice tokens up to the matching `</expectedTag>`.
Fast-paths the common single-slice case with zero intermediate string concatenation. -/
private def collectTextUntilClose (bytes : ByteArray) (tokens : Array Token) (idx : Nat)
    (expectedTag : String) : Except DecodeError (String × Nat) :=
  -- Fast path: single `.slice` followed immediately by `</expectedTag>` (common case for <key>, <string>, etc.)
  match tokens[idx]?, tokens[idx + 1]? with
  | some (.slice start stop), some (.closeTag name _) =>
      if name == expectedTag then do
        let s ← decodeSlice bytes start stop
        return (s, idx + 2)
      else
        .error (.unexpectedTag (posToXmlPos bytes stop) s!"</{expectedTag}>" s!"</{name}>")
  | some (.closeTag name off), _ =>
      if name == expectedTag then
        .ok ("", idx + 1)
      else
        .error (.unexpectedTag (posToXmlPos bytes off) s!"</{expectedTag}>" s!"</{name}>")
  | _, _ =>
      let rec loop (i : Nat) (acc : String) : Except DecodeError (String × Nat) :=
        if h : i < tokens.size then
          match tokens[i]'h with
          | .slice start stop =>
              match decodeSlice bytes start stop with
              | .ok s => loop (i + 1) (acc ++ s)
              | .error e => .error e
          | .text s _ => loop (i + 1) (acc ++ s)
          | .closeTag name off =>
              if name == expectedTag then
                .ok (acc, i + 1)
              else
                .error (.unexpectedTag (posToXmlPos bytes off) s!"</{expectedTag}>" s!"</{name}>")
          | .openTag name _ off =>
              .error (.unexpectedTag (posToXmlPos bytes off) s!"</{expectedTag}>" s!"<{name}>")
        else
          .error (.unexpectedTag (eofPos bytes tokens) s!"</{expectedTag}>" "EOF")
      termination_by tokens.size - i
      loop idx ""

/-- Trim ASCII whitespace bounds within `bytes[start..stop]`. -/
private def trimSliceBounds (bytes : ByteArray) (start stop : Nat) : Nat × Nat :=
  let limit := min stop bytes.size
  let rec trimLeft (i : Nat) : Nat :=
    if h : i < limit then
      if isAsciiWsByte (bytes.get! i) then trimLeft (i + 1) else i
    else i
  termination_by limit - i
  let l := trimLeft start
  let rec trimRight (j : Nat) : Nat :=
    if h : l < j then
      if isAsciiWsByte (bytes.get! (j - 1)) then trimRight (j - 1) else j
    else j
  termination_by j - l
  (l, trimRight limit)

/-- Zero-allocation parser for signed decimal or `0x`-prefixed hex integers directly from `bytes[start..stop]`. -/
private def parseXmlIntBytes (bytes : ByteArray) (start stop offset : Nat) : Except DecodeError Int := do
  let (l, r) := trimSliceBounds bytes start stop
  if l ≥ r then
    throw (.invalidInteger offset "empty <integer> element")
  let b0 := bytes.get! l
  let (neg, p1) :=
    if b0 == 45 then (true, l + 1)       -- '-'
    else if b0 == 43 then (false, l + 1) -- '+'
    else (false, l)
  let (base, p2) :=
    if p1 + 1 < r && bytes.get! p1 == 48 && (bytes.get! (p1 + 1) == 120 || bytes.get! (p1 + 1) == 88) then
      (16, p1 + 2)
    else
      (10, p1)
  if p2 ≥ r then
    throw (.invalidInteger offset "invalid <integer> element")
  let rec loop (i : Nat) (acc : Nat) : Except DecodeError Nat :=
    if h : i < r then
      let b := bytes.get! i
      if 48 ≤ b && b ≤ 57 then
        loop (i + 1) (acc * base + (b.toNat - 48))
      else if base == 16 && 97 ≤ b && b ≤ 102 then
        loop (i + 1) (acc * 16 + (b.toNat - 97 + 10))
      else if base == 16 && 65 ≤ b && b ≤ 70 then
        loop (i + 1) (acc * 16 + (b.toNat - 65 + 10))
      else
        .error (.invalidInteger offset s!"invalid digit in <integer> element")
    else
      .ok acc
  termination_by r - i
  let acc ← loop p2 0
  return if neg then -(Int.ofNat acc) else Int.ofNat acc

/-- Parse a signed decimal or `0x`-prefixed hexadecimal integer from `<integer>`. -/
private def parseXmlInt (raw : String) (offset : Nat) : Except DecodeError Int :=
  let bs := raw.toUTF8
  parseXmlIntBytes bs 0 bs.size offset

/-- Scale a `Float` by `10 ^ exp` without overflowing intermediate powers of 10. -/
private def scalePow10 (x : Float) (exp : Int) : Float :=
  if exp == 0 || x == 0.0 then
    x
  else if exp > 0 then
    let rec mulLoop (k : Nat) (val : Float) : Float :=
      if k = 0 then val
      else if k ≥ 16 then mulLoop (k - 16) (val * 1.0e16)
      else mulLoop (k - 1) (val * 10.0)
    termination_by k
    mulLoop exp.toNat x
  else
    let rec divLoop (k : Nat) (val : Float) : Float :=
      if k = 0 then val
      else if k ≥ 16 then divLoop (k - 16) (val / 1.0e16)
      else divLoop (k - 1) (val / 10.0)
    termination_by k
    divLoop (-exp).toNat x

/-- Parse an XML `<real>` value (decimal, scientific notation, `nan`, `inf`, `-inf`). -/
private def parseXmlReal (raw : String) (offset : Nat) : Except DecodeError Float := do
  let s := raw.trimAscii.toString
  if s.isEmpty then
    throw (.invalidFloat offset "empty <real> element")
  let lower := s.toLower
  if lower == "nan" || lower == "+nan" || lower == "-nan" then
    return 0.0 / 0.0
  if lower == "inf" || lower == "+inf" || lower == "infinity" || lower == "+infinity" then
    return 1.0 / 0.0
  if lower == "-inf" || lower == "-infinity" then
    return -1.0 / 0.0
  let chars := s.toList
  let (neg, rest) :=
    match chars with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let rec takeDigits (cs : List Char) (acc : List Char) : List Char × List Char :=
    match cs with
    | c :: r =>
        if '0' ≤ c && c ≤ '9' then takeDigits r (c :: acc)
        else (acc.reverse, cs)
    | [] => (acc.reverse, [])
  let (intDigits, afterInt) := takeDigits rest []
  let (fracDigits, afterFrac) :=
    match afterInt with
    | '.' :: r => takeDigits r []
    | _ => ([], afterInt)
  if intDigits.isEmpty && fracDigits.isEmpty then
    throw (.invalidFloat offset s!"invalid real number {repr s}")
  let (expVal, trailing) ←
    match afterFrac with
    | 'e' :: r | 'E' :: r =>
        let (expNeg, expRest) :=
          match r with
          | '-' :: rr => (true, rr)
          | '+' :: rr => (false, rr)
          | rr => (false, rr)
        let (expDigits, tail) := takeDigits expRest []
        if expDigits.isEmpty then
          throw (.invalidFloat offset s!"missing exponent digits in real {repr s}")
        let expNat := expDigits.foldl (init := 0) fun acc c => acc * 10 + (c.toNat - '0'.toNat)
        let signedExp : Int := if expNeg then -(Int.ofNat expNat) else Int.ofNat expNat
        pure (signedExp, tail)
    | other => pure (0, other)
  if !trailing.isEmpty then
    throw (.invalidFloat offset s!"unexpected trailing characters in real {repr s}")
  let allDigits := intDigits ++ fracDigits
  let trimmedDigits := allDigits.dropWhile (· == '0')
  let mut mantissa : Nat := 0
  let mut sigCount : Nat := 0
  let mut extraDigits : Nat := 0
  for c in trimmedDigits do
    if sigCount < 19 then
      mantissa := mantissa * 10 + (c.toNat - '0'.toNat)
      sigCount := sigCount + 1
    else
      extraDigits := extraDigits + 1
  let totalExp : Int := expVal - Int.ofNat fracDigits.length + Int.ofNat extraDigits
  let mag :=
    if mantissa == 0 then 0.0
    else scalePow10 (Float.ofNat mantissa) totalExp
  return if neg then -mag else mag

/-- Convert Apple's `NSKeyedArchiver` XML UID dictionary `<dict><key>CF$UID</key><integer>N</integer></dict>`
into `.uid ⟨N⟩` when valid. -/
private def maybeDecodeUidDict (dictVal : Plist) : Plist :=
  match dictVal with
  | .dict entries =>
      match entries.toList with
      | [("CF$UID", .int v)] =>
          if v ≥ 0 && v < Int.ofNat (2 ^ 64) then
            .uid ⟨v.toNat.toUInt64⟩
          else
            dictVal
      | _ => dictVal
  | other => other

mutual
/-- Recursively decode one XML plist value starting at token index `idx`. -/
private def parseValue (bytes : ByteArray) (tokens : Array Token) (opts : DecodeOptions)
    (fuel : Nat) (idx : Nat) : StateT Nat (Except DecodeError) (Plist × Nat) := do
  let nodesLeft ← get
  if nodesLeft == 0 then
    throw (.maxNodesExceeded opts.maxNodes)
  set (nodesLeft - 1)
  let i := skipWsTokens bytes tokens idx
  let some tok := tokens[i]?
    | throw (.unexpectedTag (eofPos bytes tokens) "plist value element" "EOF")
  match tok with
  | .openTag name selfClosing off =>
      match name with
      | "true" =>
          if selfClosing then return (.bool true, i + 1)
          else
            let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "true"
            if !isWhitespaceOnly txt then
              throw (.xmlSyntax (posToXmlPos bytes off) "<true> element must be empty")
            return (.bool true, next)
      | "false" =>
          if selfClosing then return (.bool false, i + 1)
          else
            let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "false"
            if !isWhitespaceOnly txt then
              throw (.xmlSyntax (posToXmlPos bytes off) "<false> element must be empty")
            return (.bool false, next)
      | "string" =>
          if selfClosing then return (.string "", i + 1)
          else
            let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "string"
            return (.string txt, next)
      | "data" =>
          if selfClosing then return (.data ByteArray.empty, i + 1)
          else
            -- Fast path: decode Base64 directly from the raw input ByteArray slice (zero intermediate copies).
            match tokens[i + 1]?, tokens[i + 2]? with
            | some (.slice start stop), some (.closeTag "data" _) =>
                let bs ← Base64.decodeRange bytes start stop off
                return (.data bs, i + 3)
            | some (.closeTag "data" _), _ =>
                return (.data ByteArray.empty, i + 2)
            | _, _ =>
                let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "data"
                let bs ← Base64.decode txt off
                return (.data bs, next)
      | "date" =>
          if selfClosing then
            throw (.invalidDate off "empty <date/> element")
          else
            let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "date"
            let d ← Iso8601.parse txt off
            return (.date d, next)
      | "integer" =>
          if selfClosing then
            throw (.invalidInteger off "empty <integer/> element")
          else
            -- Fast path: parse integer directly from raw ByteArray slice (zero String allocation).
            match tokens[i + 1]?, tokens[i + 2]? with
            | some (.slice start stop), some (.closeTag "integer" _) =>
                let v ← parseXmlIntBytes bytes start stop off
                return (.int v, i + 3)
            | _, _ =>
                let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "integer"
                let v ← parseXmlInt txt off
                return (.int v, next)
      | "real" =>
          if selfClosing then
            throw (.invalidFloat off "empty <real/> element")
          else
            let (txt, next) ← collectTextUntilClose bytes tokens (i + 1) "real"
            let f ← parseXmlReal txt off
            return (.real f, next)
      | "array" =>
          if selfClosing then return (.array #[], i + 1)
          else
            match fuel with
            | 0 => throw (.maxDepthExceeded opts.maxDepth)
            | fuel' + 1 =>
                let (items, next) ← parseArrayItems bytes tokens opts fuel' off (tokens.size - i + 1) (i + 1) #[]
                return (.array items, next)
      | "dict" =>
          if selfClosing then return (.dict #[], i + 1)
          else
            match fuel with
            | 0 => throw (.maxDepthExceeded opts.maxDepth)
            | fuel' + 1 =>
                let (rawEntries, next) ← parseDictEntries bytes tokens opts fuel' off (tokens.size - i + 1) (i + 1) #[]
                let dictVal ← Plist.mkDict rawEntries opts.duplicateKeys
                if opts.decodeXmlUidDicts then
                  return (maybeDecodeUidDict dictVal, next)
                else
                  return (dictVal, next)
      | other =>
          throw (.unexpectedTag (posToXmlPos bytes off) "plist value tag" s!"<{other}>")
  | .closeTag name off =>
      throw (.unexpectedTag (posToXmlPos bytes off) "plist value tag" s!"</{name}>")
  | .text _ off | .slice off _ =>
      throw (.xmlSyntax (posToXmlPos bytes off) "unexpected text where plist value element was expected")
termination_by (fuel, 0)

private def parseArrayItems (bytes : ByteArray) (tokens : Array Token) (opts : DecodeOptions)
    (childFuel : Nat) (openOff : Nat) (steps : Nat) (cur : Nat) (acc : Array Plist) :
    StateT Nat (Except DecodeError) (Array Plist × Nat) := do
  match steps with
  | 0 => throw (.xmlSyntax (posToXmlPos bytes openOff) "unexpected loop bound in <array>")
  | steps' + 1 =>
      let j := skipWsTokens bytes tokens cur
      match tokens[j]? with
      | some (.closeTag "array" _) => return (acc, j + 1)
      | some (.closeTag other off) =>
          throw (.unexpectedTag (posToXmlPos bytes off) "</array>" s!"</{other}>")
      | none =>
          throw (.unexpectedTag (eofPos bytes tokens) "</array>" "EOF")
      | some _ =>
          let (v, next) ← parseValue bytes tokens opts childFuel j
          parseArrayItems bytes tokens opts childFuel openOff steps' next (acc.push v)
termination_by (childFuel, steps + 1)

private def parseDictEntries (bytes : ByteArray) (tokens : Array Token) (opts : DecodeOptions)
    (childFuel : Nat) (openOff : Nat) (steps : Nat) (cur : Nat) (acc : Array (String × Plist)) :
    StateT Nat (Except DecodeError) (Array (String × Plist) × Nat) := do
  match steps with
  | 0 => throw (.xmlSyntax (posToXmlPos bytes openOff) "unexpected loop bound in <dict>")
  | steps' + 1 =>
      let j := skipWsTokens bytes tokens cur
      match tokens[j]? with
      | some (.closeTag "dict" _) => return (acc, j + 1)
      | some (.openTag "key" keySelfClose _) =>
          let (keyStr, afterKey) ←
            if keySelfClose then pure ("", j + 1)
            else collectTextUntilClose bytes tokens (j + 1) "key"
          let (val, afterVal) ← parseValue bytes tokens opts childFuel afterKey
          parseDictEntries bytes tokens opts childFuel openOff steps' afterVal (acc.push (keyStr, val))
      | some (.openTag other _ off) =>
          throw (.unexpectedTag (posToXmlPos bytes off) "<key> or </dict>" s!"<{other}>")
      | some (.closeTag other off) =>
          throw (.unexpectedTag (posToXmlPos bytes off) "</dict>" s!"</{other}>")
      | some (.text _ off) | some (.slice off _) =>
          throw (.xmlSyntax (posToXmlPos bytes off) "unexpected character data inside <dict>")
      | none =>
          throw (.unexpectedTag (eofPos bytes tokens) "</dict>" "EOF")
termination_by (childFuel, steps + 1)
end

/-- Decode an XML (`plist 1.0`) property list from UTF-8 bytes. -/
def decode (bytes : ByteArray) (opts : DecodeOptions := {}) : Except DecodeError Plist := do
  let tokens ← tokenize bytes
  let i0 := skipWsTokens bytes tokens 0
  let some (.openTag "plist" selfClosing plistOff) := tokens[i0]?
    | match tokens[i0]? with
      | some (.openTag other _ off) => throw (.unexpectedTag (posToXmlPos bytes off) "<plist>" s!"<{other}>")
      | some (.closeTag other off) => throw (.unexpectedTag (posToXmlPos bytes off) "<plist>" s!"</{other}>")
      | some (.text _ off) | some (.slice off _) => throw (.xmlSyntax (posToXmlPos bytes off) "unexpected text before <plist>")
      | none => throw (.xmlSyntax (eofPos bytes tokens) "empty XML plist document")
  if selfClosing then
    throw (.xmlSyntax (posToXmlPos bytes plistOff) "empty <plist/> element has no root object")
  let ((val, afterVal), _) ← (parseValue bytes tokens opts opts.maxDepth (i0 + 1)).run opts.maxNodes
  let iClose := skipWsTokens bytes tokens afterVal
  match tokens[iClose]? with
  | some (.closeTag "plist" _) =>
      let iEnd := skipWsTokens bytes tokens (iClose + 1)
      if iEnd < tokens.size then
        match tokens[iEnd]? with
        | some (.openTag name _ off) => throw (.unexpectedTag (posToXmlPos bytes off) "EOF" s!"<{name}>")
        | some (.closeTag name off) => throw (.unexpectedTag (posToXmlPos bytes off) "EOF" s!"</{name}>")
        | some (.text _ off) | some (.slice off _) => throw (.xmlSyntax (posToXmlPos bytes off) "unexpected trailing content after </plist>")
        | none => return val
      else
        return val
  | some (.openTag name _ off) => throw (.unexpectedTag (posToXmlPos bytes off) "</plist>" s!"<{name}>")
  | some (.closeTag name off) => throw (.unexpectedTag (posToXmlPos bytes off) "</plist>" s!"</{name}>")
  | some (.text _ off) | some (.slice off _) => throw (.xmlSyntax (posToXmlPos bytes off) "unexpected text before </plist>")
  | none => throw (.unexpectedTag (eofPos bytes tokens) "</plist>" "EOF")

/-- Decode an XML (`plist 1.0`) property list from a Lean `String`. -/
def decodeString (input : String) (opts : DecodeOptions := {}) : Except DecodeError Plist :=
  decode input.toUTF8 opts

end Plister.Xml
