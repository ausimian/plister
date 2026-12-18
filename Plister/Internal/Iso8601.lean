module

public import Plister.Error
public import Plister.Value

public section

namespace Plister.Internal.Iso8601

/-- Whether `year` is a proleptic Gregorian leap year. -/
def isLeapYear (year : Int) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0)

/-- Number of days in Gregorian `(year, month)` for `month ∈ 1..12`. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear year then 29 else 28
  | _ => 0

/-- Days since Unix epoch (1970-01-01) from proleptic Gregorian `(year, month, day)`.
Uses Howard Hinnant's exact Euclidean civil-from-days formula. -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := Int.ediv y' 400
  let yoe : Nat := (y' - era * 400).toNat
  let m' : Nat := if m > 2 then m - 3 else m + 9
  let doy : Nat := (153 * m' + 2) / 5 + d - 1
  let doe : Nat := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + Int.ofNat doe - 719468

/-- Proleptic Gregorian `(year, month, day)` from days since Unix epoch (1970-01-01). -/
def civilFromDays (z : Int) : Int × Nat × Nat :=
  let z' : Int := z + 719468
  let era : Int := Int.ediv z' 146097
  let doe : Nat := (z' - era * 146097).toNat
  let yoe : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := Int.ofNat yoe + era * 400
  let doy : Nat := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Nat := (5 * doy + 2) / 153
  let d : Nat := doy - (153 * mp + 2) / 5 + 1
  let m : Nat := if mp < 10 then mp + 3 else mp - 9
  let yFinal : Int := if m ≤ 2 then y + 1 else y
  (yFinal, m, d)

private def padNat (width : Nat) (n : Nat) : String :=
  let s := toString n
  if s.length < width then
    String.ofList (List.replicate (width - s.length) '0') ++ s
  else
    s

private def padYear (y : Int) : String :=
  if y < 0 then
    "-" ++ padNat 4 (-y).toNat
  else
    padNat 4 y.toNat

private def roundSecondsToInt (secs : Float) : Int :=
  if secs ≥ 0.0 then
    Int.ofNat (Float.floor (secs + 0.5)).toUInt64.toNat
  else
    let negFloor := Float.floor ((-secs) + 0.5)
    Int.negOfNat negFloor.toUInt64.toNat

/-- Format a `Date` as Apple's canonical XML plist timestamp `YYYY-MM-DDTHH:MM:SSZ`. -/
def format (d : Date) : Except EncodeError String := do
  let secs := d.secondsSince2001
  if !secs.isFinite then
    throw (.invalidDate secs "date timestamp is NaN or infinite")
  -- Bound within a reasonable Gregorian range so Float -> Int conversion stays exact.
  if secs < -62135596800.0 || secs > 253402300799.0 then
    throw (.invalidDate secs "date out of supported ISO-8601 range (0001..9999)")
  let wholeApple : Int := roundSecondsToInt secs
  let unixSecs : Int := wholeApple + appleEpochOffsetSeconds
  let days : Int := Int.ediv unixSecs 86400
  let secOfDay : Nat := (unixSecs - days * 86400).toNat
  let hour := secOfDay / 3600
  let minute := (secOfDay % 3600) / 60
  let second := secOfDay % 60
  let (year, month, day) := civilFromDays days
  return s!"{padYear year}-{padNat 2 month}-{padNat 2 day}T{padNat 2 hour}:{padNat 2 minute}:{padNat 2 second}Z"

private def parseDigits (chars : List Char) (count : Nat) : Option (Nat × List Char) :=
  let rec loop (k : Nat) (rem : List Char) (acc : Nat) : Option (Nat × List Char) :=
    match k, rem with
    | 0, r => some (acc, r)
    | k' + 1, c :: r =>
        if '0' ≤ c && c ≤ '9' then
          loop k' r (acc * 10 + (c.toNat - '0'.toNat))
        else
          none
    | _ + 1, [] => none
  loop count chars 0

private def parseFraction (chars : List Char) : Option (Float × List Char) :=
  let rec loop (rem : List Char) (num : Nat) (scale : Float) (seen : Bool) : Option (Float × List Char) :=
    match rem with
    | c :: r =>
        if '0' ≤ c && c ≤ '9' then
          loop r (num * 10 + (c.toNat - '0'.toNat)) (scale * 10.0) true
        else if seen then
          some (Float.ofNat num / scale, rem)
        else
          none
    | [] =>
        if seen then some (Float.ofNat num / scale, []) else none
  loop chars 0 1.0 false

/-- Parse an ISO-8601 UTC timestamp `YYYY-MM-DDTHH:MM:SS[.fff]Z` into a `Date`. -/
def parse (input : String) (offset : Nat := 0) : Except DecodeError Date := do
  let s := input.trimAscii.toString
  let chars := s.toList
  let (negYear, chars) :=
    match chars with
    | '-' :: rest => (true, rest)
    | _ => (false, chars)
  let some (yearNat, '-' :: r1) := parseDigits chars 4
    | throw (.invalidDate offset s!"expected YYYY-MM-DDTHH:MM:SSZ, got {repr s}")
  let some (month, '-' :: r2) := parseDigits r1 2
    | throw (.invalidDate offset s!"invalid month in date {repr s}")
  let some (day, sep :: r3) := parseDigits r2 2
    | throw (.invalidDate offset s!"invalid day in date {repr s}")
  if sep != 'T' && sep != 't' then
    throw (.invalidDate offset s!"expected 'T' separator in date {repr s}")
  let some (hour, ':' :: r4) := parseDigits r3 2
    | throw (.invalidDate offset s!"invalid hour in date {repr s}")
  let some (minute, ':' :: r5) := parseDigits r4 2
    | throw (.invalidDate offset s!"invalid minute in date {repr s}")
  let some (second, r6) := parseDigits r5 2
    | throw (.invalidDate offset s!"invalid second in date {repr s}")
  let (frac, r7) ←
    match r6 with
    | '.' :: rest =>
        match parseFraction rest with
        | some res => pure res
        | none => throw (.invalidDate offset s!"invalid fractional seconds in date {repr s}")
    | other => pure (0.0, other)
  match r7 with
  | ['Z'] | ['z'] => pure ()
  | _ => throw (.invalidDate offset s!"expected trailing 'Z' in UTC date {repr s}")
  let year : Int := if negYear then -(Int.ofNat yearNat) else Int.ofNat yearNat
  if month < 1 || month > 12 then
    throw (.invalidDate offset s!"month {month} out of range 1..12")
  let maxDay := daysInMonth year month
  if day < 1 || day > maxDay then
    throw (.invalidDate offset s!"day {day} out of range 1..{maxDay} for {year}-{month}")
  if hour > 23 || minute > 59 || second > 59 then
    throw (.invalidDate offset s!"time {hour}:{minute}:{second} out of range")
  let days := daysFromCivil year month day
  let unixSecs : Int := days * 86400 + Int.ofNat (hour * 3600 + minute * 60 + second)
  let appleSecs : Int := unixSecs - appleEpochOffsetSeconds
  return ⟨Float.ofInt appleSecs + frac⟩

end Plister.Internal.Iso8601
