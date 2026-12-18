module

public import Plister.Internal.Utf16
import all Plister.Internal.Utf16

public section

namespace Plister.Proofs

open Plister.Internal.Utf16

private theorem char_ofNat_val_toNat (c : Char) : Char.ofNat c.val.toNat = c := by
  exact Char.ofNat_toNat c

/-- Every Unicode scalar value `c : Char` round-trips through UTF-16 code unit encoding/decoding,
preserving both BMP characters and supplementary-plane surrogate pairs. -/
theorem decodeUnits_encodeCharUnits_append (c : Char) (rest : List UInt16) :
    decodeUnits (encodeCharUnits c ++ rest) =
      match decodeUnits rest with
      | .ok cs => .ok (c :: cs)
      | .error e => .error e := by
  have hvalid : c.val.toNat < 0xd800 ∨ (0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid
  unfold encodeCharUnits
  dsimp only
  by_cases hbmp : c.val.toNat < 0x10000
  · simp only [hbmp, ↓reduceIte, List.cons_append, List.nil_append]
    conv => lhs; unfold decodeUnits
    dsimp only
    have htoNat : c.val.toNat.toUInt16.toNat = c.val.toNat := by
      simp [Nat.toUInt16]
      exact hbmp
    rw [htoNat]
    have hcond1 : (decide (0xD800 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0xDBFF)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcond2 : (decide (0xDC00 ≤ c.val.toNat) && decide (c.val.toNat ≤ 0xDFFF)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, char_ofNat_val_toNat]
    rfl
  · simp only [hbmp, ↓reduceIte, List.cons_append, List.nil_append]
    conv => lhs; unfold decodeUnits
    dsimp only
    have hrange : 0x10000 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x10FFFF := by omega
    have hhiNat : (0xD800 + ((c.val.toNat - 0x10000) >>> 10)).toUInt16.toNat =
        0xD800 + (c.val.toNat - 0x10000) / 1024 := by
      rw [Nat.shiftRight_eq_div_pow]
      simp [Nat.toUInt16, -Char.toNat_val]
      omega
    have hloNat : (0xDC00 + ((c.val.toNat - 0x10000) &&& 0x3FF)).toUInt16.toNat =
        0xDC00 + (c.val.toNat - 0x10000) % 1024 := by
      have hmask : (0x3FF : Nat) = 2 ^ 10 - 1 := rfl
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
      simp [Nat.toUInt16, -Char.toNat_val]
      omega
    rw [hhiNat]
    have hhiCond : (decide (0xD800 ≤ 0xD800 + (c.val.toNat - 0x10000) / 1024) &&
                    decide (0xD800 + (c.val.toNat - 0x10000) / 1024 ≤ 0xDBFF)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hhiCond, ↓reduceIte]
    rw [hloNat]
    have hloCond : (decide (0xDC00 ≤ 0xDC00 + (c.val.toNat - 0x10000) % 1024) &&
                    decide (0xDC00 + (c.val.toNat - 0x10000) % 1024 ≤ 0xDFFF)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hloCond, ↓reduceIte]
    have hcp : 0x10000 + ((0xD800 + (c.val.toNat - 0x10000) / 1024 - 0xD800) <<< 10) +
        (0xDC00 + (c.val.toNat - 0x10000) % 1024 - 0xDC00) = c.val.toNat := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [hcp, char_ofNat_val_toNat]
    rfl

/-- Exact round-trip theorem for UTF-16 code unit serialization of any list of Unicode scalars. -/
theorem decodeUnits_encodeUnits (cs : List Char) :
    decodeUnits (encodeUnits cs) = .ok cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      unfold encodeUnits
      rw [decodeUnits_encodeCharUnits_append, ih]

end Plister.Proofs
