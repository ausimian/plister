module

public import Plister.Error

public section

namespace Plister.Internal

/-- Read a single byte at `pos`, returning `DecodeError.unexpectedEof` if out of bounds. -/
@[inline]
def readByteAt (bytes : ByteArray) (pos : Nat) (ctx : String) : Except DecodeError UInt8 :=
  if h : pos < bytes.size then
    .ok (bytes[pos]'h)
  else
    .error (.unexpectedEof pos ctx)

/-- Extract `len` bytes starting at `pos` after verifying bounds in `Nat` arithmetic. -/
@[inline]
def readSlice (bytes : ByteArray) (pos len : Nat) (ctx : String) : Except DecodeError ByteArray :=
  if pos + len ≤ bytes.size then
    .ok (bytes.extract pos (pos + len))
  else
    .error (.unexpectedEof pos ctx)

/-- Check that `bytes` starts with `prefixBytes` at `pos`. -/
def startsWithAt (bytes : ByteArray) (pos : Nat) (prefixBytes : ByteArray) : Bool :=
  if pos + prefixBytes.size ≤ bytes.size then
    let rec loop (i : Nat) : Bool :=
      if h : i < prefixBytes.size then
        if bytes.get! (pos + i) == prefixBytes[i] then
          loop (i + 1)
        else
          false
      else
        true
    termination_by prefixBytes.size - i
    loop 0
  else
    false

end Plister.Internal
