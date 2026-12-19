module

public import Plister
public import Tests.Harness

public section

namespace Tests.ClassAndDslTests

open Plister
open Plister.DSL

inductive BuildMode where
  | debug
  | release
  | custom (profile : String) (optLevel : Nat)
  deriving BEq, Repr, ToPlist, FromPlist

structure AppBundle where
  bundleId : String
  version : Nat
  enabled : Bool
  notes : Option String
  tags : Array String
  mode : BuildMode
  deriving BEq, Repr, ToPlist, FromPlist

def run : StateT TestRunner IO Unit := do
  -- 1. Derived structure + inductive round-trip through both binary and XML
  let app1 : AppBundle := {
    bundleId := "com.example.plister"
    version := 42
    enabled := true
    notes := some "Ship it 🚀"
    tags := #["lean4", "plist"]
    mode := .custom "lto" 3
  }
  let app2 : AppBundle := {
    bundleId := "com.example.minimal"
    version := 1
    enabled := false
    notes := none
    tags := #[]
    mode := .release
  }

  for (label, app) in [("app1 (some notes, custom)", app1), ("app2 (none notes, release)", app2)] do
    for fmt in [Format.binary, Format.xml] do
      assertOk s!"derive encode {label} ({fmt})" (encodeFrom fmt app) fun bytes =>
        assertOk s!"derive decode {label} ({fmt})" (decodeAs (α := AppBundle) bytes) fun dec =>
          assertEq s!"derive roundtrip {label} ({fmt})" dec app

  -- Verify `Option` field `none` is omitted from serialized dict
  let p2 := toPlist app2
  assertEq "optional none omitted" (p2.get? "notes") none

  -- 2. `plist%` DSL syntax test (including antiquotations and identifiers)
  let dynamicKey := "CFBundleVersion"
  let versionNum : Nat := 7
  let dslVal : Plist := plist% {
    CFBundleIdentifier: "com.example.dsl",
    $(dynamicKey): $(versionNum),
    enabled: true,
    disabled: false,
    ratio: 1.5,
    neg: -10,
    items: ["a", 2, -3.25, [true, false]]
  }
  let expected : Plist := .dict #[
    ("CFBundleIdentifier", .string "com.example.dsl"),
    ("CFBundleVersion", .int 7),
    ("enabled", .bool true),
    ("disabled", .bool false),
    ("ratio", .real 1.5),
    ("neg", .int (-10)),
    ("items", .array #[.string "a", .int 2, .real (-3.25), .array #[.bool true, .bool false]])
  ]
  assertEq "plist% DSL matches AST" dslVal expected

  -- 3. Typed accessors & error reporting
  assertOk "getAs? String" (dslVal.getAs? (α := String) "CFBundleIdentifier") fun s =>
    assertEq "getAs? String value" s "com.example.dsl"
  assertOk "getAsOpt? missing" (dslVal.getAsOpt? (α := Nat) "NoSuchKey") fun o =>
    assertEq "getAsOpt? missing value" o none
  assertOk "getAsD missing" (dslVal.getAsD (α := Nat) "NoSuchKey" 99) fun v =>
    assertEq "getAsD missing value" v 99
  assertErr "getAs? missing key" (dslVal.getAs? (α := String) "Missing") fun
    | .missingKey "Missing" => true
    | _ => false
  assertErr "getAs? wrong type" (dslVal.getAs? (α := Bool) "CFBundleIdentifier") fun
    | .typeMismatch "bool" "string" => true
    | _ => false

end Tests.ClassAndDslTests
