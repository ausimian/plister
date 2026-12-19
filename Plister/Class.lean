module

public import Std.Data.HashMap
public import Plister.Error
public import Plister.Value

public section

namespace Plister

/-- Typeclass for serializing Lean values into `Plist`. -/
class ToPlist (α : Type u) where
  toPlist : α → Plist

/-- Typeclass for deserializing Lean values from `Plist`. -/
class FromPlist (α : Type u) where
  fromPlist? : Plist → Except DecodeError α

export ToPlist (toPlist)
export FromPlist (fromPlist?)

namespace Plist

/-- Extract and decode a required key from a `.dict` value. -/
def getAs? [FromPlist α] (p : Plist) (key : String) : Except DecodeError α := do
  match p with
  | .dict _ =>
      match p.get? key with
      | some v => fromPlist? v
      | none => throw (.missingKey key)
  | other => throw (.typeMismatch "dict" other.typeName)

/-- Extract and decode an optional key from a `.dict` value (`none` if key is absent). -/
def getAsOpt? [FromPlist α] (p : Plist) (key : String) : Except DecodeError (Option α) := do
  match p with
  | .dict _ =>
      match p.get? key with
      | some v => return some (← fromPlist? v)
      | none => return none
  | other => throw (.typeMismatch "dict" other.typeName)

/-- Extract and decode a key from a `.dict` value, returning `default` if the key is absent. -/
def getAsD [FromPlist α] (p : Plist) (key : String) (default : α) : Except DecodeError α := do
  match ← p.getAsOpt? key with
  | some v => return v
  | none => return default

end Plist

/-! ### Core `ToPlist` / `FromPlist` Instances -/

instance : ToPlist Plist where
  toPlist := id

instance : FromPlist Plist where
  fromPlist? := .ok

instance : ToPlist Bool where
  toPlist := .bool

instance : FromPlist Bool where
  fromPlist?
    | .bool b => .ok b
    | other => .error (.typeMismatch "bool" other.typeName)

instance : ToPlist Int where
  toPlist := .int

instance : FromPlist Int where
  fromPlist?
    | .int v => .ok v
    | other => .error (.typeMismatch "integer" other.typeName)

instance : ToPlist Nat where
  toPlist n := .int (Int.ofNat n)

instance : FromPlist Nat where
  fromPlist?
    | .int v =>
        if v ≥ 0 then .ok v.toNat
        else .error (.invalidValue "Nat" s!"expected non-negative integer, got {v}")
    | other => .error (.typeMismatch "integer" other.typeName)

/-- Decode an integer within `[lo, hi]`. Public only because the bounded-integer `FromPlist`
instances below expose their bodies under the module system. -/
def decodeBoundedInt (ctx : String) (lo hi : Int) : Plist → Except DecodeError Int
  | .int v =>
      if lo ≤ v && v ≤ hi then .ok v
      else .error (.invalidValue ctx s!"integer {v} out of range [{lo}, {hi}]")
  | other => .error (.typeMismatch "integer" other.typeName)

instance : ToPlist Int8 where toPlist v := .int v.toInt
instance : FromPlist Int8 where
  fromPlist? p := do
    let v ← decodeBoundedInt "Int8" (-128) 127 p
    return Int8.ofInt v

instance : ToPlist Int16 where toPlist v := .int v.toInt
instance : FromPlist Int16 where
  fromPlist? p := do
    let v ← decodeBoundedInt "Int16" (-32768) 32767 p
    return Int16.ofInt v

instance : ToPlist Int32 where toPlist v := .int v.toInt
instance : FromPlist Int32 where
  fromPlist? p := do
    let v ← decodeBoundedInt "Int32" (-2147483648) 2147483647 p
    return Int32.ofInt v

instance : ToPlist Int64 where toPlist v := .int v.toInt
instance : FromPlist Int64 where
  fromPlist? p := do
    let v ← decodeBoundedInt "Int64" (-(Int.ofNat (2 ^ 63))) (Int.ofNat (2 ^ 63) - 1) p
    return Int64.ofInt v

instance : ToPlist UInt8 where toPlist v := .int (Int.ofNat v.toNat)
instance : FromPlist UInt8 where
  fromPlist? p := do
    let v ← decodeBoundedInt "UInt8" 0 255 p
    return v.toNat.toUInt8

instance : ToPlist UInt16 where toPlist v := .int (Int.ofNat v.toNat)
instance : FromPlist UInt16 where
  fromPlist? p := do
    let v ← decodeBoundedInt "UInt16" 0 65535 p
    return v.toNat.toUInt16

instance : ToPlist UInt32 where toPlist v := .int (Int.ofNat v.toNat)
instance : FromPlist UInt32 where
  fromPlist? p := do
    let v ← decodeBoundedInt "UInt32" 0 (Int.ofNat (2 ^ 32) - 1) p
    return v.toNat.toUInt32

instance : ToPlist UInt64 where toPlist v := .int (Int.ofNat v.toNat)
instance : FromPlist UInt64 where
  fromPlist? p := do
    let v ← decodeBoundedInt "UInt64" 0 (Int.ofNat (2 ^ 64) - 1) p
    return v.toNat.toUInt64

instance : ToPlist Float where
  toPlist := .real

instance : FromPlist Float where
  fromPlist?
    | .real f => .ok f
    | .int v => .ok (Float.ofInt v)
    | other => .error (.typeMismatch "real" other.typeName)

instance : ToPlist Float32 where
  toPlist f := .real f.toFloat

instance : FromPlist Float32 where
  fromPlist?
    | .real f => .ok f.toFloat32
    | .int v => .ok (Float.ofInt v).toFloat32
    | other => .error (.typeMismatch "real" other.typeName)

instance : ToPlist String where
  toPlist := .string

instance : FromPlist String where
  fromPlist?
    | .string s => .ok s
    | other => .error (.typeMismatch "string" other.typeName)

instance : ToPlist ByteArray where
  toPlist := .data

instance : FromPlist ByteArray where
  fromPlist?
    | .data bs => .ok bs
    | other => .error (.typeMismatch "data" other.typeName)

instance : ToPlist Date where
  toPlist := .date

instance : FromPlist Date where
  fromPlist?
    | .date d => .ok d
    | other => .error (.typeMismatch "date" other.typeName)

instance : ToPlist Uid where
  toPlist := .uid

instance : FromPlist Uid where
  fromPlist?
    | .uid u => .ok u
    | other => .error (.typeMismatch "uid" other.typeName)

instance [ToPlist α] : ToPlist (Array α) where
  toPlist xs := .array (xs.map toPlist)

instance [FromPlist α] : FromPlist (Array α) where
  fromPlist?
    | .array xs => xs.mapM fromPlist?
    | other => .error (.typeMismatch "array" other.typeName)

instance [ToPlist α] : ToPlist (List α) where
  toPlist xs := .array (xs.toArray.map toPlist)

instance [FromPlist α] : FromPlist (List α) where
  fromPlist?
    | .array xs => return (← xs.mapM fromPlist?).toList
    | other => .error (.typeMismatch "array" other.typeName)

instance [ToPlist α] : ToPlist (Std.HashMap String α) where
  toPlist m :=
    let entries := m.toArray.map fun (k, v) => (k, toPlist v)
    .dict entries

instance [FromPlist α] : FromPlist (Std.HashMap String α) where
  fromPlist?
    | .dict entries => do
        let mut m : Std.HashMap String α := {}
        for (k, v) in entries do
          m := m.insert k (← fromPlist? v)
        return m
    | other => .error (.typeMismatch "dict" other.typeName)

end Plister
