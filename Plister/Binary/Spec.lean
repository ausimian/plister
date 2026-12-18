module

public section

namespace Plister.Binary

/-- 8-byte magic header for Apple binary property list format v00 (`"bplist00"`). -/
def magicHeader : ByteArray := "bplist00".toUTF8

/-- Size of the `bplist00` header in bytes. -/
def headerSize : Nat := 8

/-- Size of the `bplist00` trailer in bytes. -/
def trailerSize : Nat := 32

/-- Minimum valid size of a `bplist00` file (header + trailer). -/
def minFileSize : Nat := headerSize + trailerSize

/-- Parsed 32-byte `bplist00` trailer. -/
structure Trailer where
  sortVersion : UInt8
  offsetIntSize : Nat
  objectRefSize : Nat
  numObjects : Nat
  topObject : Nat
  offsetTableOffset : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

end Plister.Binary
