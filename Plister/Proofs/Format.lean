module

public import Plister.Codec
import all Plister.Codec
public import Plister.Internal.Iso8601
import all Plister.Internal.Iso8601
import all Plister.Internal.Cursor
import all Plister.Binary.Spec
import all Plister.Value

public section

namespace Plister.Proofs

open Plister
open Plister.Internal

private theorem byteArray_get!_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b).get! i = a[i]'h := by
  have hab : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have habd : i < (a ++ b).data.size := hab
  have h1 : (a ++ b).get! i = (a ++ b)[i]'hab := by
    change (a ++ b).data[i]! = (a ++ b).data[i]'habd
    rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left habd]
    rfl
  rw [h1]
  exact ByteArray.getElem_append_left h

private theorem startsWithAt_loop_append_self (p r : ByteArray) (i : Nat) :
    startsWithAt.loop (p ++ r) 0 p i = true := by
  unfold startsWithAt.loop
  split
  · rename_i h
    simp only [Nat.zero_add]
    rw [byteArray_get!_append_left p r i h]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact startsWithAt_loop_append_self p r (i + 1)
  · rfl
termination_by p.size - i

/-- `startsWithAt (p ++ r) 0 p` is always `true`. -/
theorem startsWithAt_append_self (p r : ByteArray) :
    startsWithAt (p ++ r) 0 p = true := by
  unfold startsWithAt
  have hsz : 0 + p.size ≤ (p ++ r).size := by
    simp [ByteArray.size_append]
  simp only [hsz, ↓reduceIte]
  exact startsWithAt_loop_append_self p r 0

/-- Any buffer starting with `"bplist00"` is detected as `.binary`. -/
theorem detectFormat_of_prefix_magic (rest : ByteArray) :
    detectFormat (Binary.magicHeader ++ rest) = .binary := by
  unfold detectFormat
  rw [startsWithAt_append_self]
  rfl

private theorem magicHeader_zero : Binary.magicHeader.get! 0 = 0x62 := by
  decide

private theorem xmlPrefix_zero : "<?xml".toUTF8.get! 0 ≠ 0x62 := by
  decide

/-- Any buffer whose first byte is not `'b'` (`0x62`) is detected as `.xml`. -/
theorem detectFormat_of_first_byte_ne (bs : ByteArray) (hne : bs.get! 0 ≠ 0x62) :
    detectFormat bs = .xml := by
  unfold detectFormat
  have hfalse : startsWithAt bs 0 Binary.magicHeader = false := by
    unfold startsWithAt
    split
    · unfold startsWithAt.loop
      have h0 : 0 < Binary.magicHeader.size := by decide
      simp only [h0, ↓reduceDIte, Nat.add_zero]
      have hm0 : Binary.magicHeader[0]'h0 = 0x62 := by
        have := magicHeader_zero
        change Binary.magicHeader.data[0]'h0 = 0x62
        simpa [ByteArray.get!, Array.getElem!_eq_getD, Array.getD, h0] using this
      rw [hm0]
      have hbeq : (bs.get! 0 == 0x62) = false := beq_false_of_ne hne
      simp [hbeq]
    · rfl
  simp [hfalse]

/-- Any XML buffer starting with `"<?xml"` is always detected as `.xml`, never `.binary`. -/
theorem detectFormat_xml_prefix_bytes (rest : ByteArray) :
    detectFormat ("<?xml".toUTF8 ++ rest) = .xml := by
  apply detectFormat_of_first_byte_ne
  have h0 : 0 < "<?xml".toUTF8.size := by decide
  have h0d : 0 < "<?xml".toUTF8.data.size := h0
  rw [byteArray_get!_append_left "<?xml".toUTF8 rest 0 h0]
  have hne := xmlPrefix_zero
  have heq : "<?xml".toUTF8.get! 0 = "<?xml".toUTF8[0]'h0 := by
    change "<?xml".toUTF8.data[0]! = "<?xml".toUTF8.data[0]'h0d
    rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left h0d]
    rfl
  rw [← heq]
  exact hne

/-- Exact verification of Apple's CoreFoundation epoch offset (2001-01-01T00:00:00Z). -/
theorem appleEpoch_exact :
    Iso8601.daysFromCivil 2001 1 1 * 86400 = appleEpochOffsetSeconds := by
  decide

/-- Civil-from-days / days-from-civil round-trip on key Gregorian dates (epochs, leap years, century years). -/
theorem civilFromDays_keyDates :
    Iso8601.civilFromDays (Iso8601.daysFromCivil 1970 1 1) = (1970, 1, 1) ∧
    Iso8601.civilFromDays (Iso8601.daysFromCivil 2001 1 1) = (2001, 1, 1) ∧
    Iso8601.civilFromDays (Iso8601.daysFromCivil 2000 2 29) = (2000, 2, 29) ∧
    Iso8601.civilFromDays (Iso8601.daysFromCivil 1900 3 1) = (1900, 3, 1) ∧
    Iso8601.civilFromDays (Iso8601.daysFromCivil 2026 12 11) = (2026, 12, 11) := by
  decide

end Plister.Proofs
