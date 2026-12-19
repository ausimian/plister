module

public import Plister.Error
public import Plister.Value
public import Plister.Class
public import Plister.Binary.Spec
public import Plister.Binary.Decode
public import Plister.Binary.Encode
public import Plister.Xml.Decode
public import Plister.Xml.Encode
public import Plister.Internal.Cursor

public section

namespace Plister

/-- Auto-detect whether `bytes` is a binary (`bplist00`) or XML (`plist 1.0`) property list. -/
def detectFormat (bytes : ByteArray) : Format :=
  if Internal.startsWithAt bytes 0 Binary.magicHeader then
    .binary
  else
    .xml

/-- Decode a binary (`bplist00`) property list. -/
def decodeBinary (bytes : ByteArray) (opts : DecodeOptions := {}) : Except DecodeError Plist :=
  Binary.decode bytes opts

/-- Decode an XML (`plist 1.0`) property list from UTF-8 bytes. -/
def decodeXml (bytes : ByteArray) (opts : DecodeOptions := {}) : Except DecodeError Plist :=
  Xml.decode bytes opts

/-- Decode an XML (`plist 1.0`) property list from a `String`. -/
def decodeXmlStr (input : String) (opts : DecodeOptions := {}) : Except DecodeError Plist :=
  Xml.decodeString input opts

/-- Auto-detect format and decode either a binary or XML property list. -/
def decode (bytes : ByteArray) (opts : DecodeOptions := {}) : Except DecodeError Plist :=
  match detectFormat bytes with
  | .binary => decodeBinary bytes opts
  | .xml => decodeXml bytes opts

/-- Encode a `Plist` into binary (`bplist00`) format. -/
def encodeBinary (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError ByteArray :=
  Binary.encode val opts

/-- Encode a `Plist` into an XML (`plist 1.0`) `String`. -/
def encodeXml (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError String :=
  Xml.encode val opts

/-- Encode a `Plist` into UTF-8 XML (`plist 1.0`) bytes. -/
def encodeXmlBytes (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError ByteArray :=
  Xml.encodeBytes val opts

/-- Encode a `Plist` into the specified wire `Format`. -/
def encode (fmt : Format) (val : Plist) (opts : EncodeOptions := {}) : Except EncodeError ByteArray :=
  match fmt with
  | .binary => encodeBinary val opts
  | .xml => encodeXmlBytes val opts

/-- Auto-detect format, decode `bytes`, and convert into `α` via `FromPlist`. -/
def decodeAs [FromPlist α] (bytes : ByteArray) (opts : DecodeOptions := {}) :
    Except DecodeError α := do
  let p ← decode bytes opts
  fromPlist? p

/-- Convert `x : α` via `ToPlist` and serialize to `fmt`. -/
def encodeFrom [ToPlist α] (fmt : Format) (x : α) (opts : EncodeOptions := {}) :
    Except EncodeError ByteArray :=
  encode fmt (toPlist x) opts

end Plister
