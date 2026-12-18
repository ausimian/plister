module

public import Plister.Error
public import Plister.Value
public import Plister.Internal.Base64
public import Plister.Internal.Iso8601

public section

namespace Plister.Xml

open Plister.Internal

/-- Standard Apple XML plist 1.0 prologue. -/
def xmlHeader : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
  "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n" ++
  "<plist version=\"1.0\">\n"

/-- Compact XML plist 1.0 prologue. -/
def xmlHeaderCompact : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>" ++
  "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">" ++
  "<plist version=\"1.0\">"

/-- XML 1.0 §2.2 Char production check. -/
def isValidXmlChar (c : Char) : Bool :=
  let v := c.val.toNat
  v == 0x09 || v == 0x0A || v == 0x0D ||
  (0x20 ≤ v && v ≤ 0xD7FF) ||
  (0xE000 ≤ v && v ≤ 0xFFFD) ||
  (0x10000 ≤ v && v ≤ 0x10FFFF)

/-- Escape XML text content (`&`, `<`, `>`), rejecting characters illegal in XML 1.0. -/
def escapeXmlText (s : String) : Except EncodeError String := do
  let mut out := ""
  for c in s.toList do
    if !isValidXmlChar c then
      throw (.invalidXmlChar c.val)
    match c with
    | '&' => out := out ++ "&amp;"
    | '<' => out := out ++ "&lt;"
    | '>' => out := out ++ "&gt;"
    | _   => out := out.push c
  return out

private def makeIndent (pretty : Bool) (depth : Nat) : String :=
  if pretty then String.ofList (List.replicate depth '\t') else ""

/-- Format a `Float` for Apple XML `<real>` with full round-trip precision where possible. -/
private def formatReal (f : Float) : String :=
  if f.isNaN then
    "nan"
  else if f.isInf then
    if (f.toBits >>> 63) == 1 then "-inf" else "inf"
  else if f == 0.0 then
    if (f.toBits >>> 63) == 1 then "-0.0" else "0.0"
  else
    toString f

mutual
/-- Recursively serialize a `Plist` value into XML, appending to a `String` accumulator. -/
private def writeValue (opts : EncodeOptions) (depth : Nat) (val : Plist) (acc : String) :
    Except EncodeError String := do
  let ind := makeIndent opts.pretty depth
  let nl := if opts.pretty then "\n" else ""
  match val with
  | .bool true =>
      return acc ++ ind ++ "<true/>" ++ nl
  | .bool false =>
      return acc ++ ind ++ "<false/>" ++ nl
  | .int v =>
      return acc ++ ind ++ "<integer>" ++ toString v ++ "</integer>" ++ nl
  | .real f =>
      return acc ++ ind ++ "<real>" ++ formatReal f ++ "</real>" ++ nl
  | .string s =>
      let esc ← escapeXmlText s
      return acc ++ ind ++ "<string>" ++ esc ++ "</string>" ++ nl
  | .date d =>
      let iso ← Iso8601.format d
      return acc ++ ind ++ "<date>" ++ iso ++ "</date>" ++ nl
  | .data bs =>
      if bs.size == 0 then
        return acc ++ ind ++ "<data></data>" ++ nl
      else if opts.pretty then
        let wrapped := Base64.encodeWrapped bs 68 ind
        return acc ++ ind ++ "<data>\n" ++ wrapped ++ "\n" ++ ind ++ "</data>\n"
      else
        return acc ++ "<data>" ++ Base64.encode bs ++ "</data>"
  | .uid u =>
      if opts.encodeUidAsXmlDict then
        let innerInd := makeIndent opts.pretty (depth + 1)
        return acc ++ ind ++ "<dict>" ++ nl
          ++ innerInd ++ "<key>CF$UID</key>" ++ nl
          ++ innerInd ++ "<integer>" ++ toString u.val ++ "</integer>" ++ nl
          ++ ind ++ "</dict>" ++ nl
      else
        throw (.uidNotSupportedInXml u.val)
  | .array items =>
      if items.isEmpty then
        return acc ++ ind ++ "<array/>" ++ nl
      else
        let buf := acc ++ ind ++ "<array>" ++ nl
        let buf ← writeArrayItems opts (depth + 1) items.toList buf
        return buf ++ ind ++ "</array>" ++ nl
  | .dict entries =>
      if entries.isEmpty then
        return acc ++ ind ++ "<dict/>" ++ nl
      else
        let buf := acc ++ ind ++ "<dict>" ++ nl
        let buf ← writeDictEntries opts (depth + 1) entries.toList buf
        return buf ++ ind ++ "</dict>" ++ nl

private def writeArrayItems (opts : EncodeOptions) (depth : Nat) :
    List Plist → String → Except EncodeError String
  | [], buf => .ok buf
  | v :: rest, buf => do
      let buf ← writeValue opts depth v buf
      writeArrayItems opts depth rest buf

private def writeDictEntries (opts : EncodeOptions) (depth : Nat) :
    List (String × Plist) → String → Except EncodeError String
  | [], buf => .ok buf
  | (k, v) :: rest, buf => do
      let escKey ← escapeXmlText k
      let ind := makeIndent opts.pretty depth
      let nl := if opts.pretty then "\n" else ""
      let buf := buf ++ ind ++ "<key>" ++ escKey ++ "</key>" ++ nl
      let buf ← writeValue opts depth v buf
      writeDictEntries opts depth rest buf
end

/-- Encode a `Plist` into an Apple XML (`plist 1.0`) `String`. -/
def encode (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError String := do
  let root := if opts.sortDictKeys then val.sortKeys else val
  let header := if opts.pretty then xmlHeader else xmlHeaderCompact
  let body ← writeValue opts 0 root header
  let footer := if opts.pretty then "</plist>\n" else "</plist>"
  return body ++ footer

/-- Encode a `Plist` into UTF-8 XML (`plist 1.0`) bytes. -/
def encodeBytes (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError ByteArray := do
  let s ← encode val opts
  return s.toUTF8

end Plister.Xml
