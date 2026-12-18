module

public import Std.Data.HashMap
public import Plister.Error

public section

namespace Plister

/-- Seconds between Unix epoch (1970-01-01T00:00:00Z) and Apple epoch (2001-01-01T00:00:00Z). -/
def appleEpochOffsetSeconds : Int := 978307200

/-- Timestamp represented as IEEE-754 binary64 seconds since 2001-01-01T00:00:00Z (`CFAbsoluteTime`). -/
structure Date where
  secondsSince2001 : Float
  deriving Inhabited

namespace Date

/-- Standard IEEE-754 floating-point equality. -/
instance : BEq Date where
  beq a b := a.secondsSince2001 == b.secondsSince2001

/-- Bit-exact equality over IEEE-754 binary64 representations (distinguishes `-0.0`, `+0.0`, and `NaN`s). -/
def beqExact (a b : Date) : Bool :=
  a.secondsSince2001.toBits == b.secondsSince2001.toBits

instance : Repr Date where
  reprPrec d p := Repr.addAppParen (f!"Plister.Date.mk ({repr d.secondsSince2001})") p

/-- Construct a `Date` from whole seconds since 2001-01-01T00:00:00Z. -/
def ofAppleSeconds (secs : Int) : Date :=
  ⟨Float.ofInt secs⟩

/-- Construct a `Date` from seconds since the Unix epoch (1970-01-01T00:00:00Z). -/
def ofUnixSeconds (secs : Float) : Date :=
  ⟨secs - Float.ofInt appleEpochOffsetSeconds⟩

/-- Convert a `Date` to seconds since the Unix epoch (1970-01-01T00:00:00Z). -/
def toUnixSeconds (d : Date) : Float :=
  d.secondsSince2001 + Float.ofInt appleEpochOffsetSeconds

end Date

/-- CoreFoundation `CF$UID` reference value (used by `NSKeyedArchiver` in `bplist00`). -/
structure Uid where
  val : UInt64
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

/-- Core Apple Property List value tree. -/
inductive Plist where
  | dict   (entries : Array (String × Plist))
  | array  (items : Array Plist)
  | string (val : String)
  | data   (bytes : ByteArray)
  | date   (val : Date)
  | bool   (val : Bool)
  | int    (val : Int)
  | real   (val : Float)
  | uid    (val : Uid)
  deriving Inhabited

namespace Plist

/-- Human-readable type name for diagnostics. -/
def typeName : Plist → String
  | .dict _ => "dict"
  | .array _ => "array"
  | .string _ => "string"
  | .data _ => "data"
  | .date _ => "date"
  | .bool _ => "bool"
  | .int _ => "integer"
  | .real _ => "real"
  | .uid _ => "uid"

mutual
/-- Structural equality (with IEEE-754 float equality). -/
def beq : Plist → Plist → Bool
  | .dict xs, .dict ys => beqEntries xs.toList ys.toList
  | .array xs, .array ys => beqList xs.toList ys.toList
  | .string a, .string b => a == b
  | .data a, .data b => a.data == b.data
  | .date a, .date b => a == b
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .real a, .real b => a == b
  | .uid a, .uid b => a == b
  | _, _ => false

private def beqList : List Plist → List Plist → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqList xs ys
  | _, _ => false

private def beqEntries : List (String × Plist) → List (String × Plist) → Bool
  | [], [] => true
  | (kx, vx) :: xs, (ky, vy) :: ys => kx == ky && beq vx vy && beqEntries xs ys
  | _, _ => false
end

instance : BEq Plist := ⟨beq⟩

mutual
/-- Bit-exact structural equality (compares floats and dates via `Float.toBits`). -/
def beqExact : Plist → Plist → Bool
  | .dict xs, .dict ys => beqExactEntries xs.toList ys.toList
  | .array xs, .array ys => beqExactList xs.toList ys.toList
  | .string a, .string b => a == b
  | .data a, .data b => a.data == b.data
  | .date a, .date b => Date.beqExact a b
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .real a, .real b => a.toBits == b.toBits
  | .uid a, .uid b => a == b
  | _, _ => false

private def beqExactList : List Plist → List Plist → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqExact x y && beqExactList xs ys
  | _, _ => false

private def beqExactEntries : List (String × Plist) → List (String × Plist) → Bool
  | [], [] => true
  | (kx, vx) :: xs, (ky, vy) :: ys => kx == ky && beqExact vx vy && beqExactEntries xs ys
  | _, _ => false
end

mutual
/-- Pretty `Repr` implementation for `Plist`. -/
def reprAux : Plist → Nat → Std.Format
  | .dict entries, p =>
      let items := reprEntries entries.toList
      Repr.addAppParen (f!"Plister.Plist.dict #[" ++ Std.Format.joinSep items ", " ++ "]") p
  | .array xs, p =>
      let items := reprList xs.toList
      Repr.addAppParen (f!"Plister.Plist.array #[" ++ Std.Format.joinSep items ", " ++ "]") p
  | .string s, p => Repr.addAppParen f!"Plister.Plist.string {repr s}" p
  | .data bs, p => Repr.addAppParen f!"Plister.Plist.data (ByteArray.mk {repr bs.data})" p
  | .date d, p => Repr.addAppParen f!"Plister.Plist.date ({repr d})" p
  | .bool b, p => Repr.addAppParen f!"Plister.Plist.bool {repr b}" p
  | .int i, p => Repr.addAppParen f!"Plister.Plist.int ({repr i})" p
  | .real r, p => Repr.addAppParen f!"Plister.Plist.real ({repr r})" p
  | .uid u, p => Repr.addAppParen f!"Plister.Plist.uid ({repr u})" p

private def reprList : List Plist → List Std.Format
  | [] => []
  | v :: vs => reprAux v 0 :: reprList vs

private def reprEntries : List (String × Plist) → List Std.Format
  | [] => []
  | (k, v) :: rest => f!"({repr k}, {reprAux v 0})" :: reprEntries rest
end

instance : Repr Plist where
  reprPrec := reprAux

/-- Construct a dictionary, deduplicating keys using the chosen `DuplicateKeyStrategy`. -/
def mkDict (entries : Array (String × Plist)) (strategy : DuplicateKeyStrategy := .lastWins) :
    Except DecodeError Plist := do
  match strategy with
  | .preserveAll => return .dict entries
  | .error =>
      let mut seen : Std.HashMap String Unit := {}
      for (k, _) in entries do
        if seen.contains k then
          throw (.duplicateKey k)
        seen := seen.insert k ()
      return .dict entries
  | .lastWins =>
      let mut idxMap : Std.HashMap String Nat := {}
      let mut out : Array (String × Plist) := Array.emptyWithCapacity entries.size
      for (k, v) in entries do
        match idxMap[k]? with
        | some i =>
            out := out.set! i (k, v)
        | none =>
            idxMap := idxMap.insert k out.size
            out := out.push (k, v)
      return .dict out

/-- Look up a key in a `.dict` value (last matching entry wins if duplicates exist). -/
def get? (p : Plist) (key : String) : Option Plist :=
  match p with
  | .dict entries =>
      let rec loop (i : Nat) : Option Plist :=
        match i with
        | 0 => none
        | j + 1 =>
            if h : j < entries.size then
              let (k, v) := entries[j]
              if k == key then some v else loop j
            else loop j
      loop entries.size
  | _ => none

/-- Look up a nested path of keys in nested `.dict` values. -/
def getPath? (p : Plist) (path : List String) : Option Plist :=
  match path with
  | [] => some p
  | k :: rest =>
      match p.get? k with
      | some child => child.getPath? rest
      | none => none

/-- Insert or replace a key in a `.dict` value. Non-dicts are returned unchanged. -/
def set (p : Plist) (key : String) (val : Plist) : Plist :=
  match p with
  | .dict entries =>
      match entries.findIdx? (fun (k, _) => k == key) with
      | some idx => .dict (entries.set! idx (key, val))
      | none => .dict (entries.push (key, val))
  | other => other

/-- Remove all occurrences of `key` from a `.dict` value. -/
def erase (p : Plist) (key : String) : Plist :=
  match p with
  | .dict entries => .dict (entries.filter fun (k, _) => k != key)
  | other => other

/-- Convert a `.dict` to a `Std.HashMap String Plist` (last entry wins on duplicates). -/
def toHashMap? : Plist → Option (Std.HashMap String Plist)
  | .dict entries =>
      let m := entries.foldl (init := ({} : Std.HashMap String Plist)) fun acc (k, v) =>
        acc.insert k v
      some m
  | _ => none

mutual
/-- Recursively sort all dictionary keys lexicographically for canonical comparison or encoding. -/
def sortKeys : Plist → Plist
  | .dict entries =>
      let mapped := (sortKeyEntries entries.toList).toArray
      .dict (mapped.qsort fun a b => a.1 < b.1)
  | .array items =>
      .array (sortKeyList items.toList).toArray
  | other => other

private def sortKeyList : List Plist → List Plist
  | [] => []
  | v :: vs => sortKeys v :: sortKeyList vs

private def sortKeyEntries : List (String × Plist) → List (String × Plist)
  | [] => []
  | (k, v) :: rest => (k, sortKeys v) :: sortKeyEntries rest
end

def asDict? : Plist → Option (Array (String × Plist))
  | .dict xs => some xs
  | _ => none

def asArray? : Plist → Option (Array Plist)
  | .array xs => some xs
  | _ => none

def asString? : Plist → Option String
  | .string s => some s
  | _ => none

def asData? : Plist → Option ByteArray
  | .data bs => some bs
  | _ => none

def asDate? : Plist → Option Date
  | .date d => some d
  | _ => none

def asBool? : Plist → Option Bool
  | .bool b => some b
  | _ => none

def asInt? : Plist → Option Int
  | .int i => some i
  | _ => none

def asReal? : Plist → Option Float
  | .real f => some f
  | _ => none

def asUid? : Plist → Option Uid
  | .uid u => some u
  | _ => none

end Plist
end Plister
