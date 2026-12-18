module

public import Plister
public import Tests.Harness

public section

namespace Tests.XmlTests

open Plister

def run : StateT TestRunner IO Unit := do
  -- 1. Comprehensive XML encode -> decode round-trip (pretty and compact)
  let sample : Plist := .dict #[
    ("boolT", .bool true),
    ("boolF", .bool false),
    ("intNeg", .int (-42)),
    ("intBig", .int (2 ^ 63 - 1)),
    ("realPos", .real 123.5),
    ("realNegZero", .real (-0.0)),
    ("realInf", .real (1.0 / 0.0)),
    ("realNegInf", .real (-1.0 / 0.0)),
    ("realNaN", .real (0.0 / 0.0)),
    ("strEsc", .string "a < b & c > d \"quoted\" 'apos'\n  indented  "),
    ("strUnicode", .string "Café 日本語 🚀"),
    ("strEmpty", .string ""),
    ("dataEmpty", .data ByteArray.empty),
    ("dataLong", .data (ByteArray.mk ((List.range 100).map (·.toUInt8)).toArray)),
    ("dateEpoch", .date ⟨0.0⟩),
    ("dateModern", .date ⟨787141983.0⟩),
    ("datePre1970", .date ⟨-1000000000.0⟩),
    ("uid", .uid ⟨99⟩),
    ("emptyArr", .array #[]),
    ("emptyDict", .dict #[])
  ]

  for pretty in [true, false] do
    assertOk s!"xml encode (pretty={pretty})" (encodeXml sample { pretty }) fun xml => do
      assertEq s!"xml detectFormat (pretty={pretty})" (detectFormat xml.toUTF8) .xml
      assertOk s!"xml decode (pretty={pretty})" (decodeXmlStr xml) fun dec =>
        assertTrue s!"xml roundtrip (pretty={pretty})" (Plist.beqExact dec sample)
          s!"decoded mismatch:\n  expected: {repr sample}\n  actual:   {repr dec}"

  -- 2. XML quirks: BOM, comments, CDATA, numeric char refs, hex ints, whitespace preservation, self-closing tags
  let quirkyXml :=
    "\uFEFF<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
    "<!-- leading comment -->\n" ++
    "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n" ++
    "<plist version=\"1.0\">\n" ++
    "  <dict>\n" ++
    "    <key>ws</key><string>  keep spaces\t&amp; &lt;tags&gt; &#65; &#x1F680; <![CDATA[<raw & text>]]>  </string>\n" ++
    "    <key>hex</key><integer>0x1A</integer>\n" ++
    "    <key>sci</key><real>-2.5e2</real>\n" ++
    "    <key>emptyStr</key><string/>\n" ++
    "    <key>emptyData</key><data/>\n" ++
    "    <key>emptyDict</key><dict/>\n" ++
    "    <key>emptyArr</key><array/>\n" ++
    "    <key>boolPair</key><array><true></true><false></false></array>\n" ++
    "    <key>b64ws</key><data>\n  SGVs\t bG8=\r\n</data>\n" ++
    "    <key>fracDate</key><date>2001-01-01T00:00:00.5Z</date>\n" ++
    "  </dict>\n" ++
    "</plist>\n"
  assertOk "xml quirky decode" (decodeXmlStr quirkyXml) fun dec => do
    assertEq "xml quirky ws" (dec.get? "ws") (some (.string "  keep spaces\t& <tags> A 🚀 <raw & text>  "))
    assertEq "xml quirky hex" (dec.get? "hex") (some (.int 26))
    assertEq "xml quirky sci" (dec.get? "sci") (some (.real (-250.0)))
    assertEq "xml quirky emptyStr" (dec.get? "emptyStr") (some (.string ""))
    assertEq "xml quirky emptyData" (dec.get? "emptyData") (some (.data ByteArray.empty))
    assertEq "xml quirky emptyDict" (dec.get? "emptyDict") (some (.dict #[]))
    assertEq "xml quirky emptyArr" (dec.get? "emptyArr") (some (.array #[]))
    assertEq "xml quirky boolPair" (dec.get? "boolPair") (some (.array #[.bool true, .bool false]))
    assertEq "xml quirky b64ws" (dec.get? "b64ws") (some (.data "Hello".toUTF8))
    assertEq "xml quirky fracDate" (dec.get? "fracDate") (some (.date ⟨0.5⟩))

  -- 3. Duplicate key strategies: lastWins (default), preserveAll, error
  let dupXml :=
    "<?xml version=\"1.0\" encoding=\"UTF-8\"?>" ++
    "<plist version=\"1.0\"><dict>" ++
    "<key>a</key><integer>1</integer>" ++
    "<key>b</key><integer>2</integer>" ++
    "<key>a</key><integer>3</integer>" ++
    "</dict></plist>"
  assertOk "xml dup lastWins" (decodeXmlStr dupXml { duplicateKeys := .lastWins }) fun dec =>
    assertEq "xml dup lastWins value" dec (.dict #[("a", .int 3), ("b", .int 2)])
  assertOk "xml dup preserveAll" (decodeXmlStr dupXml { duplicateKeys := .preserveAll }) fun dec =>
    assertEq "xml dup preserveAll value" dec (.dict #[("a", .int 1), ("b", .int 2), ("a", .int 3)])
  assertErr "xml dup error" (decodeXmlStr dupXml { duplicateKeys := .error }) fun
    | .duplicateKey "a" => true
    | _ => false

  -- 4. Apple CF$UID XML encoding/decoding options
  let uidVal : Plist := .uid ⟨7⟩
  assertOk "xml uid default encode" (encodeXml uidVal) fun xml => do
    assertOk "xml uid default decode" (decodeXmlStr xml) fun dec =>
      assertEq "xml uid decoded as .uid" dec uidVal
    assertOk "xml uid raw dict decode" (decodeXmlStr xml { decodeXmlUidDicts := false }) fun dec =>
      assertEq "xml uid decoded as raw dict" dec (.dict #[("CF$UID", .int 7)])
  assertErr "xml uid strict encode" (encodeXml uidVal { encodeUidAsXmlDict := false }) fun
    | .uidNotSupportedInXml 7 => true
    | _ => false

  -- 5. Reject illegal XML 1.0 control characters on encode
  assertErr "xml NUL char rejected" (encodeXml (.string (String.singleton (Char.ofNat 0)))) fun
    | .invalidXmlChar 0 => true
    | _ => false

  -- 6. Reject invalid XML syntax / bad dates / bad Base64
  assertErr "xml mismatched tag" (decodeXmlStr "<plist version=\"1.0\"><string>hi</integer></plist>")
  assertErr "xml invalid date Feb 29 1900" (decodeXmlStr "<plist version=\"1.0\"><date>1900-02-29T00:00:00Z</date></plist>")
  assertErr "xml invalid Base64" (decodeXmlStr "<plist version=\"1.0\"><data>!!!</data></plist>")

end Tests.XmlTests
