module

public import Plister
public import Tests.Harness

public section

namespace Tests.PlutilDiff

open Plister

private def runPlutil (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := "/usr/bin/plutil", args := args }
  return (out.exitCode, out.stdout, out.stderr)

/-- Differential tests verifying byte-level interoperability with Apple's `/usr/bin/plutil`. -/
def run : StateT TestRunner IO Unit := do
  let plutilExists ← System.FilePath.pathExists "/usr/bin/plutil"
  if !plutilExists then
    IO.println "SKIP [plutil differential tests]: /usr/bin/plutil not available"
    return

  -- Rich fixture covering every standard Apple plist type (note: exclude NaN/Inf since plutil xml1 rejects or alters them)
  let fixture : Plist := .dict #[
    ("CFBundleName", .string "PlisterApp"),
    ("CFBundleIdentifier", .string "org.lean.plister"),
    ("UnicodeText", .string "Hello 日本語 🚀 <a & b>"),
    ("Enabled", .bool true),
    ("Disabled", .bool false),
    ("IntZero", .int 0),
    ("IntNeg", .int (-123456789)),
    ("IntBig", .int 9223372036854775807),
    ("IntU64Max", .int 18446744073709551615),
    ("RealVal", .real 42.25),
    ("RawData", .data (ByteArray.mk #[0x00, 0x01, 0x02, 0xFE, 0xFF, 0x42])),
    ("EmptyData", .data ByteArray.empty),
    ("Timestamp", .date ⟨787141983.0⟩),
    ("EpochDate", .date ⟨0.0⟩),
    ("EmptyArray", .array #[]),
    ("EmptyDict", .dict #[]),
    ("Nested", .array #[
      .dict #[("k1", .string "v1"), ("k2", .int 2)],
      .string "repeated",
      .string "repeated"
    ])
  ]

  let tmpDir : System.FilePath := "/tmp/plister-plutil-test"
  IO.FS.createDirAll tmpDir
  let leanBinPath := tmpDir / "lean_out.bplist"
  let leanXmlPath := tmpDir / "lean_out.xml.plist"
  let appleXmlPath := tmpDir / "apple_from_lean_bin.xml.plist"
  let appleBinPath := tmpDir / "apple_from_lean_xml.bplist"

  -- 1. Encode binary with plister -> validate with `plutil -lint` -> convert to xml1 with plutil -> decode with plister
  assertOk "plutil: plister encodeBinary" (encodeBinary fixture) fun binBytes => do
    IO.FS.writeBinFile leanBinPath binBytes
    let (lintCode, lintOut, lintErr) ← runPlutil #["-lint", leanBinPath.toString]
    assertTrue "plutil -lint accepts plister bplist00" (lintCode == 0)
      s!"exit={lintCode}, stdout={lintOut}, stderr={lintErr}"
    let (convCode, convOut, convErr) ←
      runPlutil #["-convert", "xml1", "-o", appleXmlPath.toString, leanBinPath.toString]
    assertTrue "plutil converts plister bplist00 to xml1" (convCode == 0)
      s!"exit={convCode}, stdout={convOut}, stderr={convErr}"
    let appleXmlBytes ← IO.FS.readBinFile appleXmlPath
    assertOk "plister decodes plutil-generated xml1" (decode appleXmlBytes) fun dec =>
      assertEq "plister(bplist) -> plutil(xml1) -> plister matches" dec.sortKeys fixture.sortKeys

  -- 2. Encode XML with plister -> validate with `plutil -lint` -> convert to binary1 with plutil -> decode with plister
  assertOk "plutil: plister encodeXmlBytes" (encodeXmlBytes fixture) fun xmlBytes => do
    IO.FS.writeBinFile leanXmlPath xmlBytes
    let (lintCode, lintOut, lintErr) ← runPlutil #["-lint", leanXmlPath.toString]
    assertTrue "plutil -lint accepts plister xml1" (lintCode == 0)
      s!"exit={lintCode}, stdout={lintOut}, stderr={lintErr}"
    let (convCode, convOut, convErr) ←
      runPlutil #["-convert", "binary1", "-o", appleBinPath.toString, leanXmlPath.toString]
    assertTrue "plutil converts plister xml1 to binary1" (convCode == 0)
      s!"exit={convCode}, stdout={convOut}, stderr={convErr}"
    let appleBinBytes ← IO.FS.readBinFile appleBinPath
    assertEq "plutil binary1 detected as .binary" (detectFormat appleBinBytes) .binary
    assertOk "plister decodes plutil-generated binary1" (decode appleBinBytes) fun dec =>
      assertEq "plister(xml1) -> plutil(bplist) -> plister matches" dec.sortKeys fixture.sortKeys

end Tests.PlutilDiff
