module

public section

namespace Plister

/-- Serialized Property List wire format. -/
inductive Format where
  | binary
  | xml
  deriving BEq, DecidableEq, Repr, Inhabited

instance : ToString Format where
  toString
    | .binary => "binary"
    | .xml => "xml"

/-- Policy for handling duplicate keys in a `<dict>` or binary dictionary on decode. -/
inductive DuplicateKeyStrategy where
  /-- Match Apple `CFPropertyList` / `NSDictionary`: later value replaces earlier entry. -/
  | lastWins
  /-- Keep all entries verbatim in file order. -/
  | preserveAll
  /-- Reject duplicate dictionary keys with `DecodeError.duplicateKey`. -/
  | error
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration options for decoding binary or XML property lists. -/
structure DecodeOptions where
  /-- Maximum container nesting depth. Also proves decoder termination. -/
  maxDepth : Nat := 256
  /-- Maximum total decoded AST nodes (prevents `bplist00` DAG-amplification bombs). -/
  maxNodes : Nat := 1_000_000
  /-- Policy for duplicate dictionary keys. Defaults to Apple's last-wins behavior. -/
  duplicateKeys : DuplicateKeyStrategy := .lastWins
  /-- Decode Apple `NSKeyedArchiver` XML dicts `<dict><key>CF$UID</key><integer>N</integer></dict>` as `.uid`. -/
  decodeXmlUidDicts : Bool := true
  deriving BEq, Repr, Inhabited

/-- Configuration options for encoding binary or XML property lists. -/
structure EncodeOptions where
  /-- Emit indented XML and 68-column wrapped Base64 `<data>` blocks. -/
  pretty : Bool := true
  /-- Sort dictionary keys lexicographically before encoding for canonical output. -/
  sortDictKeys : Bool := false
  /-- Deduplicate (intern) identical values in `bplist00` object tables. -/
  deduplicate : Bool := true
  /-- Encode `.uid` values in XML using Apple's `<dict><key>CF$UID</key><integer>N</integer></dict>` convention. -/
  encodeUidAsXmlDict : Bool := true
  deriving BEq, Repr, Inhabited

/-- Source location for XML diagnostics (1-based line and column). -/
structure XmlPos where
  byteOffset : Nat
  line : Nat
  col : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

instance : ToString XmlPos where
  toString p := s!"line {p.line}, col {p.col} (byte {p.byteOffset})"

/-- Structured decoding errors for binary, XML, and `FromPlist` conversion. -/
inductive DecodeError where
  | unexpectedEof (offset : Nat) (context : String)
  | invalidHeader (found : String)
  | invalidTrailer (reason : String)
  | invalidOffset (offset : Nat) (limit : Nat)
  | invalidObjectRef (ref : Nat) (numObjects : Nat)
  | unknownMarker (offset : Nat) (marker : UInt8)
  | unsupportedObject (offset : Nat) (kind : String)
  | invalidInteger (offset : Nat) (reason : String)
  | invalidFloat (offset : Nat) (reason : String)
  | invalidString (offset : Nat) (reason : String)
  | invalidUtf16 (offset : Nat) (reason : String)
  | invalidBase64 (offset : Nat) (reason : String)
  | invalidDate (offset : Nat) (reason : String)
  | nonStringDictKey (offset : Nat)
  | duplicateKey (key : String)
  | cycleDetected (objectIndex : Nat)
  | maxDepthExceeded (limit : Nat)
  | maxNodesExceeded (limit : Nat)
  | xmlSyntax (pos : XmlPos) (message : String)
  | unexpectedTag (pos : XmlPos) (expected : String) (found : String)
  | typeMismatch (expected : String) (actual : String)
  | missingKey (key : String)
  | invalidValue (context : String) (reason : String)
  deriving BEq, Repr, Inhabited

instance : ToString DecodeError where
  toString
    | .unexpectedEof off ctx => s!"unexpected EOF at byte {off} while reading {ctx}"
    | .invalidHeader found => s!"invalid plist header: {found}"
    | .invalidTrailer reason => s!"invalid bplist00 trailer: {reason}"
    | .invalidOffset off lim => s!"object offset {off} out of bounds (limit {lim})"
    | .invalidObjectRef ref n => s!"object reference {ref} out of bounds (numObjects = {n})"
    | .unknownMarker off m => s!"unknown bplist00 marker 0x{String.ofList (Nat.toDigits 16 m.toNat)} at byte {off}"
    | .unsupportedObject off kind => s!"unsupported bplist00 object '{kind}' at byte {off}"
    | .invalidInteger off reason => s!"invalid integer at byte {off}: {reason}"
    | .invalidFloat off reason => s!"invalid float at byte {off}: {reason}"
    | .invalidString off reason => s!"invalid string at byte {off}: {reason}"
    | .invalidUtf16 off reason => s!"invalid UTF-16BE string at byte {off}: {reason}"
    | .invalidBase64 off reason => s!"invalid Base64 data at byte {off}: {reason}"
    | .invalidDate off reason => s!"invalid date at byte {off}: {reason}"
    | .nonStringDictKey off => s!"dictionary key at byte {off} is not a string"
    | .duplicateKey key => s!"duplicate dictionary key: {repr key}"
    | .cycleDetected idx => s!"reference cycle detected at object index {idx}"
    | .maxDepthExceeded lim => s!"maximum container nesting depth ({lim}) exceeded"
    | .maxNodesExceeded lim => s!"maximum decoded node count ({lim}) exceeded"
    | .xmlSyntax pos msg => s!"XML syntax error at {pos}: {msg}"
    | .unexpectedTag pos exp found => s!"unexpected XML tag at {pos}: expected {exp}, found {found}"
    | .typeMismatch exp act => s!"plist type mismatch: expected {exp}, got {act}"
    | .missingKey key => s!"missing required dictionary key: {repr key}"
    | .invalidValue ctx reason => s!"invalid value in {ctx}: {reason}"

/-- Structured encoding errors for binary and XML property list serialization. -/
inductive EncodeError where
  | intOutOfRange (value : Int)
  | uidNotSupportedInXml (uid : UInt64)
  | invalidDate (secondsSince2001 : Float) (reason : String)
  | invalidXmlChar (codePoint : UInt32)
  | tooManyObjects (count : Nat)
  | offsetOverflow (offset : Nat)
  deriving BEq, Repr, Inhabited

instance : ToString EncodeError where
  toString
    | .intOutOfRange v => s!"integer {v} cannot be encoded in bplist00 (must fit in signed 128-bit range)"
    | .uidNotSupportedInXml u => s!"UID ({u}) cannot be encoded in XML plist when encodeUidAsXmlDict = false"
    | .invalidDate s reason => s!"cannot encode date ({s}s since 2001): {reason}"
    | .invalidXmlChar cp => s!"Unicode scalar U+{String.ofList (Nat.toDigits 16 cp.toNat)} is not legal in XML 1.0"
    | .tooManyObjects n => s!"object count ({n}) exceeds bplist00 64-bit limit"
    | .offsetOverflow off => s!"byte offset ({off}) exceeds bplist00 64-bit limit"

end Plister
