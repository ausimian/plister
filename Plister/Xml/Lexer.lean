module

public import Plister.Error
public import Plister.Internal.Cursor

public section

namespace Plister.Xml

open Plister.Internal

/-- Token produced by the total XML plist lexer.
Plain entity-free, CR-free text is represented as a zero-copy byte range `.slice start stop`
into the original input buffer. -/
inductive Token where
  | openTag (name : String) (selfClosing : Bool) (offset : Nat)
  | closeTag (name : String) (offset : Nat)
  | slice (start : Nat) (stop : Nat)
  | text (content : String) (offset : Nat)
  deriving BEq, Repr, Inhabited

/-- Compute 1-based `(line, col)` for a byte offset on demand (only called on error paths). -/
def posToXmlPos (bytes : ByteArray) (offset : Nat) : XmlPos :=
  let limit := min offset bytes.size
  let rec loop (i line col : Nat) : XmlPos :=
    if h : i < limit then
      if bytes.get! i == 10 then
        loop (i + 1) (line + 1) 1
      else
        loop (i + 1) line (col + 1)
    else
      { byteOffset := offset, line := line, col := col }
  termination_by limit - i
  loop 0 1 1

@[inline]
private def isXmlSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

@[inline]
private def isNameStartByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95 || b == 58 || b ≥ 128

@[inline]
private def isNameByte (b : UInt8) : Bool :=
  isNameStartByte b || (48 ≤ b && b ≤ 57) || b == 45 || b == 46

-- Pre-encoded static byte patterns so the lexer never allocates them inside loops.
private def patCommentOpen : ByteArray := "<!--".toUTF8
private def patCommentClose : ByteArray := "-->".toUTF8
private def patCDataOpen : ByteArray := "<![CDATA[".toUTF8
private def patCDataClose : ByteArray := "]]>".toUTF8
private def patPiClose : ByteArray := "?>".toUTF8
private def patDoctypeUpper : ByteArray := "<!DOCTYPE".toUTF8
private def patDoctypeLower : ByteArray := "<!doctype".toUTF8

private def patKey : ByteArray := "key".toUTF8
private def patDict : ByteArray := "dict".toUTF8
private def patReal : ByteArray := "real".toUTF8
private def patData : ByteArray := "data".toUTF8
private def patDate : ByteArray := "date".toUTF8
private def patTrue : ByteArray := "true".toUTF8
private def patArray : ByteArray := "array".toUTF8
private def patFalse : ByteArray := "false".toUTF8
private def patPlist : ByteArray := "plist".toUTF8
private def patString : ByteArray := "string".toUTF8
private def patInteger : ByteArray := "integer".toUTF8

@[inline]
private def skipSpaces (bytes : ByteArray) (pos : Nat) : Nat :=
  if h : pos < bytes.size then
    if isXmlSpace (bytes[pos]'h) then
      skipSpaces bytes (pos + 1)
    else
      pos
  else
    pos
termination_by bytes.size - pos

/-- Scan forward until byte sequence `delim` is matched, returning offset immediately AFTER `delim`. -/
private def skipUntil (bytes : ByteArray) (start : Nat) (delim : ByteArray) (ctx : String) :
    Except DecodeError Nat :=
  let rec loop (pos : Nat) : Except DecodeError Nat :=
    if h : pos < bytes.size ∧ pos + delim.size ≤ bytes.size then
      have _ := h.2
      if startsWithAt bytes pos delim then
        .ok (pos + delim.size)
      else
        loop (pos + 1)
    else
      .error (.xmlSyntax (posToXmlPos bytes start) s!"unterminated {ctx}")
  termination_by bytes.size - pos
  loop start

/-- Skip a `<!DOCTYPE ...>` declaration, including optional `[ ... ]` internal subset. -/
private def skipDoctype (bytes : ByteArray) (start : Nat) : Except DecodeError Nat :=
  let rec loop (pos : Nat) (bracketDepth : Nat) (inQuote : Option UInt8) :
      Except DecodeError Nat :=
    if h : pos < bytes.size then
      let b := bytes[pos]'h
      match inQuote with
      | some q =>
          if b == q then loop (pos + 1) bracketDepth none
          else loop (pos + 1) bracketDepth (some q)
      | none =>
          if b == 34 || b == 39 then
            loop (pos + 1) bracketDepth (some b)
          else if b == 91 then
            loop (pos + 1) (bracketDepth + 1) none
          else if b == 93 then
            loop (pos + 1) (bracketDepth - 1) none
          else if b == 62 && bracketDepth == 0 then
            .ok (pos + 1)
          else
            loop (pos + 1) bracketDepth none
    else
      .error (.xmlSyntax (posToXmlPos bytes start) "unterminated DOCTYPE declaration")
  termination_by bytes.size - pos
  loop start 0 none

/-- Fast-path tag-name matching for the 11 standard plist XML tags (zero allocation). -/
@[inline]
private def matchKnownTag (bytes : ByteArray) (start len : Nat) : Option String :=
  match len with
  | 3 =>
      if startsWithAt bytes start patKey then some "key" else none
  | 4 =>
      let b0 := bytes.get! start
      if b0 == 100 then -- 'd'
        if startsWithAt bytes start patDict then some "dict"
        else if startsWithAt bytes start patData then some "data"
        else if startsWithAt bytes start patDate then some "date"
        else none
      else if b0 == 114 then -- 'r'
        if startsWithAt bytes start patReal then some "real" else none
      else if b0 == 116 then -- 't'
        if startsWithAt bytes start patTrue then some "true" else none
      else none
  | 5 =>
      let b0 := bytes.get! start
      if b0 == 97 then -- 'a'
        if startsWithAt bytes start patArray then some "array" else none
      else if b0 == 102 then -- 'f'
        if startsWithAt bytes start patFalse then some "false" else none
      else if b0 == 112 then -- 'p'
        if startsWithAt bytes start patPlist then some "plist" else none
      else none
  | 6 =>
      if startsWithAt bytes start patString then some "string" else none
  | 7 =>
      if startsWithAt bytes start patInteger then some "integer" else none
  | _ => none

/-- Parse an XML tag name starting at `start`, returning `(name, nextOffset)`. -/
private def readName (bytes : ByteArray) (start : Nat) : Except DecodeError (String × Nat) := do
  let rec loop (pos : Nat) : Nat :=
    if h : pos < bytes.size then
      if isNameByte (bytes[pos]'h) then
        loop (pos + 1)
      else
        pos
    else
      pos
  termination_by bytes.size - pos
  let stop := loop start
  if stop == start then
    throw (.xmlSyntax (posToXmlPos bytes start) "expected XML tag name")
  match matchKnownTag bytes start (stop - start) with
  | some known => return (known, stop)
  | none =>
      let slice := bytes.extract start stop
      match String.fromUTF8? slice with
      | some s => return (s, stop)
      | none => throw (.xmlSyntax (posToXmlPos bytes start) "invalid UTF-8 in XML tag name")

/-- Parse decimal or hex digits for a numeric character reference. -/
private def parseCharRefNum (s : String) (isHex : Bool) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty then none
  else
    cs.foldlM (init := 0) fun acc c =>
      if isHex then
        if '0' ≤ c && c ≤ '9' then some (acc * 16 + (c.toNat - '0'.toNat))
        else if 'a' ≤ c && c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
        else if 'A' ≤ c && c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
        else none
      else
        if '0' ≤ c && c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat))
        else none

/-- Resolve an XML entity or numeric character reference (text between `&` and `;`). -/
private def decodeEntity (entity : String) (bytes : ByteArray) (offset : Nat) :
    Except DecodeError String :=
  match entity with
  | "amp" => .ok "&"
  | "lt" => .ok "<"
  | "gt" => .ok ">"
  | "quot" => .ok "\""
  | "apos" => .ok "'"
  | _ =>
      if entity.startsWith "#x" || entity.startsWith "#X" then
        let hex := (entity.drop 2).toString
        match parseCharRefNum hex true with
        | some cp =>
            if Nat.isValidChar cp then .ok (String.singleton (Char.ofNat cp))
            else .error (.xmlSyntax (posToXmlPos bytes offset) s!"invalid Unicode scalar in character reference &{entity};")
        | none => .error (.xmlSyntax (posToXmlPos bytes offset) s!"invalid hex character reference &{entity};")
      else if entity.startsWith "#" then
        let dec := (entity.drop 1).toString
        match parseCharRefNum dec false with
        | some cp =>
            if Nat.isValidChar cp then .ok (String.singleton (Char.ofNat cp))
            else .error (.xmlSyntax (posToXmlPos bytes offset) s!"invalid Unicode scalar in character reference &{entity};")
        | none => .error (.xmlSyntax (posToXmlPos bytes offset) s!"invalid decimal character reference &{entity};")
      else
        .error (.xmlSyntax (posToXmlPos bytes offset) s!"unknown XML entity &{entity};")

/-- Slow path for text containing `&` entities or `\r` line endings. -/
private def readTextSlow (bytes : ByteArray) (tokenStart resumePos : Nat) (initAcc : ByteArray) :
    Except DecodeError (String × Nat) := do
  let rec loop (pos : Nat) (acc : ByteArray) : Except DecodeError (ByteArray × Nat) :=
    if h : pos < bytes.size then
      let b := bytes[pos]'h
      if b == 60 then -- '<'
        .ok (acc, pos)
      else if b == 38 then -- '&'
        let rec findSemi (c : Nat) (hge : pos < c) :
            Except DecodeError { s : Nat // pos < s ∧ s < bytes.size } :=
          if hc : c < bytes.size then
            let cb := bytes[c]'hc
            if cb == 59 then -- ';'
              .ok ⟨c, hge, hc⟩
            else if cb == 60 || cb == 38 then
              .error (.xmlSyntax (posToXmlPos bytes pos) "unterminated XML entity reference")
            else
              findSemi (c + 1) (by omega)
          else
            .error (.xmlSyntax (posToXmlPos bytes pos) "unterminated XML entity reference")
        termination_by bytes.size - c
        match findSemi (pos + 1) (by omega) with
        | .error e => .error e
        | .ok ⟨semiPos, hgt, hltBytes⟩ =>
            let entBytes := bytes.extract (pos + 1) semiPos
            match String.fromUTF8? entBytes with
            | none => .error (.xmlSyntax (posToXmlPos bytes pos) "invalid UTF-8 in XML entity")
            | some entStr =>
                match decodeEntity entStr bytes pos with
                | .error e => .error e
                | .ok resolved =>
                    loop (semiPos + 1) (acc ++ resolved.toUTF8)
      else if b == 13 then -- '\r' -> normalize '\r\n' or '\r' to '\n'
        let next := pos + 1
        if h2 : next < bytes.size then
          if bytes[next]'h2 == 10 then
            loop (next + 1) (acc.push 10)
          else
            loop next (acc.push 10)
        else
          loop next (acc.push 10)
      else
        loop (pos + 1) (acc.push b)
    else
      .ok (acc, pos)
  termination_by bytes.size - pos
  let (raw, endPos) ← loop resumePos initAcc
  match String.fromUTF8? raw with
  | some s => return (s, endPos)
  | none => throw (.xmlSyntax (posToXmlPos bytes tokenStart) "invalid UTF-8 in XML text content")

/-- Fast-path text scanner: scans straight over `bytes` with zero allocation while no `&` or `\r`
appears, returning `.slice start stop`. Falls back to `readTextSlow` only on entities or `\r`. -/
private def readTextOrSlice (bytes : ByteArray) (start : Nat) : Except DecodeError (Token × Nat) :=
  let rec scan (pos : Nat) : Except DecodeError (Token × Nat) :=
    if h : pos < bytes.size then
      let b := bytes[pos]'h
      if b == 60 then -- '<'
        .ok (.slice start pos, pos)
      else if b == 38 || b == 13 then -- '&' or '\r'
        match readTextSlow bytes start pos (bytes.extract start pos) with
        | .ok (txt, endPos) => .ok (.text txt start, endPos)
        | .error e => .error e
      else
        scan (pos + 1)
    else
      .ok (.slice start pos, pos)
  termination_by bytes.size - pos
  scan start

/-- Read `<![CDATA[ ... ]]>` content (starting immediately after `<![CDATA[`). -/
private def readCData (bytes : ByteArray) (start : Nat) : Except DecodeError (String × Nat) := do
  let rec loop (pos : Nat) (acc : ByteArray) : Except DecodeError (ByteArray × Nat) :=
    if h : pos + 3 ≤ bytes.size then
      have hpos : pos < bytes.size := by omega
      if startsWithAt bytes pos patCDataClose then
        .ok (acc, pos + 3)
      else
        let b := bytes[pos]'hpos
        if b == 13 then
          let next := pos + 1
          if h2 : next < bytes.size then
            if bytes[next]'h2 == 10 then
              loop (next + 1) (acc.push 10)
            else
              loop next (acc.push 10)
          else
            loop next (acc.push 10)
        else
          loop (pos + 1) (acc.push b)
    else
      .error (.xmlSyntax (posToXmlPos bytes start) "unterminated CDATA section")
  termination_by bytes.size - pos
  let (raw, endPos) ← loop start ByteArray.empty
  match String.fromUTF8? raw with
  | some s => return (s, endPos)
  | none => throw (.xmlSyntax (posToXmlPos bytes start) "invalid UTF-8 in CDATA section")

/-- Skip attributes inside an open tag until `>` or `/>`, returning `(selfClosing, nextOffset)`. -/
private def finishOpenTag (bytes : ByteArray) (start tagOffset : Nat) :
    Except DecodeError (Bool × Nat) :=
  let rec loop (pos : Nat) (inQuote : Option UInt8) : Except DecodeError (Bool × Nat) :=
    if h : pos < bytes.size then
      let b := bytes[pos]'h
      match inQuote with
      | some q =>
          if b == q then loop (pos + 1) none
          else loop (pos + 1) (some q)
      | none =>
          if b == 62 then -- '>' (common fast case first)
            .ok (false, pos + 1)
          else if b == 47 then -- '/'
            let next := pos + 1
            if h2 : next < bytes.size then
              if bytes[next]'h2 == 62 then -- '>'
                .ok (true, next + 1)
              else
                .error (.xmlSyntax (posToXmlPos bytes pos) "expected '>' after '/' in self-closing tag")
            else
              .error (.xmlSyntax (posToXmlPos bytes tagOffset) "unterminated self-closing XML tag")
          else if b == 34 || b == 39 then
            loop (pos + 1) (some b)
          else
            loop (pos + 1) none
    else
      .error (.xmlSyntax (posToXmlPos bytes tagOffset) "unterminated XML open tag")
  termination_by bytes.size - pos
  loop start none

/-- Tokenize a UTF-8 XML document into an array of XML tokens.
Strips optional UTF-8 BOM, XML declarations, processing instructions, DOCTYPE, and comments. -/
def tokenize (bytes : ByteArray) : Except DecodeError (Array Token) := do
  let initPos :=
    if bytes.size ≥ 3 && bytes.get! 0 == 0xEF && bytes.get! 1 == 0xBB && bytes.get! 2 == 0xBF then
      3
    else
      0
  let rec loop (fuel : Nat) (pos : Nat) (acc : Array Token) : Except DecodeError (Array Token) :=
    match fuel with
    | 0 => .error (.xmlSyntax (posToXmlPos bytes pos) "XML lexer fuel exhausted")
    | fuel' + 1 =>
        if h : pos < bytes.size then
          let b := bytes[pos]'h
          if b == 60 then -- '<'
            let nextPos := pos + 1
            if h1 : nextPos < bytes.size then
              let b1 := bytes[nextPos]'h1
              if b1 == 47 then -- '</' closing tag
                match readName bytes (pos + 2) with
                | .error e => .error e
                | .ok (name, afterName) =>
                    let afterSp := skipSpaces bytes afterName
                    if hgt : afterSp < bytes.size then
                      if bytes[afterSp]'hgt == 62 then
                        loop fuel' (afterSp + 1) (acc.push (.closeTag name pos))
                      else
                        .error (.xmlSyntax (posToXmlPos bytes afterSp) s!"expected '>' closing </{name}>")
                    else
                      .error (.xmlSyntax (posToXmlPos bytes pos) s!"unterminated closing tag </{name}>")
              else if b1 == 33 then -- '<!' comment, CDATA, or DOCTYPE
                if startsWithAt bytes pos patCommentOpen then
                  match skipUntil bytes (pos + 4) patCommentClose "XML comment" with
                  | .ok next => loop fuel' next acc
                  | .error e => .error e
                else if startsWithAt bytes pos patCDataOpen then
                  match readCData bytes (pos + 9) with
                  | .ok (txt, next) => loop fuel' next (acc.push (.text txt pos))
                  | .error e => .error e
                else if startsWithAt bytes pos patDoctypeUpper || startsWithAt bytes pos patDoctypeLower then
                  match skipDoctype bytes (pos + 9) with
                  | .ok next => loop fuel' next acc
                  | .error e => .error e
                else
                  .error (.xmlSyntax (posToXmlPos bytes pos) "unexpected '<!' construct")
              else if b1 == 63 then -- '<?' processing instruction
                match skipUntil bytes (pos + 2) patPiClose "XML processing instruction" with
                | .ok next => loop fuel' next acc
                | .error e => .error e
              else
                match readName bytes nextPos with
                | .error e => .error e
                | .ok (name, afterName) =>
                    match finishOpenTag bytes afterName pos with
                    | .error e => .error e
                    | .ok (selfClosing, next) =>
                        loop fuel' next (acc.push (.openTag name selfClosing pos))
            else
              .error (.xmlSyntax (posToXmlPos bytes pos) "unexpected '<' at EOF")
          else
            match readTextOrSlice bytes pos with
            | .error e => .error e
            | .ok (tok, next) =>
                loop fuel' next (acc.push tok)
        else
          .ok acc
  loop (bytes.size + 1) initPos (Array.emptyWithCapacity (bytes.size / 12 + 8))

end Plister.Xml
