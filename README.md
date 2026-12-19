# plister

A pure Lean 4 library for encoding and decoding Apple Property Lists in both **binary (`bplist00`)** and **XML (`plist 1.0`)** formats.

## Features

- **Zero external dependencies** — built strictly on Lean 4 core (`Init` / `Std`).
- **Total codecs (no `partial`)** — every parser, serializer, and binary object-graph walker is proven terminating in the Lean kernel, with explicit cycle detection, depth limits, and DAG-amplification node budgets.
- **Full `bplist00` support** — 1/2/4-byte unsigned and 8/16-byte signed two's-complement integers (including `UInt64` values $\ge 2^{63}$), IEEE-754 float32/float64, Apple 2001-epoch dates, ASCII and UTF-16BE (with surrogate pairs) strings, raw data, `CF$UID`, and value-based object interning.
- **Full XML `plist 1.0` support** — UTF-8 BOM, comments, CDATA, XML entities & numeric character references, Base64 data, ISO-8601 UTC dates, special reals (`nan`, `inf`, `-inf`), Apple `CF$UID` dict convention, and pretty or compact output.
- **Idiomatic Lean 4 ergonomics** — `ToPlist` / `FromPlist` typeclasses, `deriving ToPlist, FromPlist` for structures and inductives, and `plist%` literal syntax.
- **Kernel-verified proofs (`Plister.Proofs`)** — sorry-free proofs for big-endian integer packing, Apple `bplist00` signed/unsigned 128-bit integer round-trips, Base64 sextet round-trip & length invariants, UTF-16 surrogate pair round-trips, and format auto-detection.

## Requirements

Lean `v4.37.1`. plister is written as Lean modules, so it can be imported both from `module` files
(`import Plister` or `public import Plister`) and from files that don't use the module system.

## Quick Start

```lean
import Plister

open Plister
open Plister.DSL

structure AppConfig where
  bundleId : String
  version : Nat
  notes : Option String
  deriving BEq, Repr, ToPlist, FromPlist

-- Construct with the `plist%` DSL
def sample : Plist := plist% {
  CFBundleIdentifier: "org.lean.plister",
  CFBundleVersion: 1,
  enabled: true,
  tags: ["lean4", "plist"]
}

-- Encode & auto-detect decode (the codecs have distinct error types, so unify them as strings)
#eval show Except String Bool from do
  let bin ← (encodeBinary sample).mapError toString
  let decoded ← (decode bin).mapError toString
  pure (decoded == sample)
```

## Building & Testing

```bash
lake build
lake test
```

On macOS, `lake test` also runs differential interoperability tests against `/usr/bin/plutil` (`plutil -lint`, `-convert xml1`, and `-convert binary1`).
