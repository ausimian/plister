module

public import Plister.Internal.Bytes
import all Plister.Internal.Bytes

public section

namespace Plister.Proofs

open Plister.Internal

private theorem byteArray_get!_push_lt (bs : ByteArray) (b : UInt8) (i : Nat) (h : i < bs.size) :
    (bs.push b).get! i = bs.get! i := by
  have hd : i < bs.data.size := h
  have h1 : i < (bs.data.push b).size := by simp; omega
  change (bs.data.push b)[i]! = bs.data[i]!
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD, Array.getD,
      dite_eq_left h1, dite_eq_left hd]
  exact Array.getElem_push_lt hd

private theorem byteArray_get!_push_eq (bs : ByteArray) (b : UInt8) :
    (bs.push b).get! bs.size = b := by
  have h1 : bs.data.size < (bs.data.push b).size := by simp
  change (bs.data.push b)[bs.data.size]! = b
  rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left h1]
  exact Array.getElem_push_eq

private theorem appendNatBE_loop_size (val width i : Nat) (acc : ByteArray) (hi : i ≤ width) :
    (appendNatBE.loop val width i acc).size = acc.size + (width - i) := by
  induction h : width - i generalizing i acc with
  | zero =>
      have : ¬ i < width := by omega
      unfold appendNatBE.loop
      simp [this]
  | succ k ih =>
      have hlt : i < width := by omega
      unfold appendNatBE.loop
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (acc.push (beByte val width i)) (by omega) (by omega)]
      simp [ByteArray.size_push]
      omega

theorem appendNatBE_size (buf : ByteArray) (val width : Nat) :
    (appendNatBE buf val width).size = buf.size + width := by
  unfold appendNatBE
  simpa using appendNatBE_loop_size val width 0 buf (Nat.zero_le width)

private theorem appendNatBE_loop_get!_lt (val width i : Nat) (acc : ByteArray) (pos : Nat)
    (hi : i ≤ width) (hpos : pos < acc.size) :
    (appendNatBE.loop val width i acc).get! pos = acc.get! pos := by
  induction h : width - i generalizing i acc with
  | zero =>
      have : ¬ i < width := by omega
      unfold appendNatBE.loop
      simp [this]
  | succ k ih =>
      have hlt : i < width := by omega
      unfold appendNatBE.loop
      simp only [hlt, ↓reduceIte]
      have hpos' : pos < (acc.push (beByte val width i)).size := by
        simp [ByteArray.size_push]; omega
      rw [ih (i + 1) (acc.push (beByte val width i)) (by omega) hpos' (by omega)]
      exact byteArray_get!_push_lt acc (beByte val width i) pos hpos

private theorem appendNatBE_loop_get! (val width i j : Nat) (acc : ByteArray)
    (hi : i ≤ width) (hj : j < width - i) :
    (appendNatBE.loop val width i acc).get! (acc.size + j) = beByte val width (i + j) := by
  induction h : width - i generalizing i j acc with
  | zero => omega
  | succ k ih =>
      have hlt : i < width := by omega
      unfold appendNatBE.loop
      simp only [hlt, ↓reduceIte]
      cases j with
      | zero =>
          have hpos : acc.size < (acc.push (beByte val width i)).size := by
            simp [ByteArray.size_push]
          simp only [Nat.add_zero]
          rw [appendNatBE_loop_get!_lt val width (i + 1) (acc.push (beByte val width i)) acc.size (by omega) hpos]
          exact byteArray_get!_push_eq acc (beByte val width i)
      | succ j' =>
          have heq : acc.size + (j' + 1) = (acc.push (beByte val width i)).size + j' := by
            simp [ByteArray.size_push]; omega
          rw [heq]
          rw [ih (i + 1) j' (acc.push (beByte val width i)) (by omega) (by omega) (by omega)]
          have : i + 1 + j' = i + (j' + 1) := by omega
          rw [this]

theorem appendNatBE_get! (buf : ByteArray) (val width j : Nat) (hj : j < width) :
    (appendNatBE buf val width).get! (buf.size + j) = beByte val width j := by
  unfold appendNatBE
  simpa using appendNatBE_loop_get! val width 0 j buf (Nat.zero_le width) (by omega)

theorem beByte_toNat (val width idx : Nat) :
    (beByte val width idx).toNat = (val / 2 ^ ((width - 1 - idx) * 8)) % 256 := by
  unfold beByte
  dsimp only
  have hmask : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
  rw [Nat.shiftRight_eq_div_pow, hmask, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.toUInt8]

private theorem mod_mul_decomp (val b m : Nat) :
    (val / m) % b * m + val % m = val % (b * m) := by
  have h1 := Nat.div_add_mod val m
  have h2 := Nat.div_add_mod (val / m) b
  have h3 := Nat.div_add_mod val (b * m)
  have h4 : val / (b * m) = (val / m) / b := by
    rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
  have hmul : val = (b * m) * (val / (b * m)) + ((val / m) % b * m + val % m) := by
    calc
      val = m * (val / m) + val % m := h1.symm
      _ = m * (b * ((val / m) / b) + (val / m) % b) + val % m := by rw [h2]
      _ = (b * m) * ((val / m) / b) + ((val / m) % b * m + val % m) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m b, Nat.add_assoc, Nat.mul_comm m]
      _ = (b * m) * (val / (b * m)) + ((val / m) % b * m + val % m) := by rw [← h4]
  omega

private theorem readNatBEAux_appendNatBE (buf : ByteArray) (val width k : Nat) (hk : k ≤ width) :
    ∀ acc, readNatBEAux (appendNatBE buf val width) (buf.size + (width - k)) k acc =
      acc * 256 ^ k + val % 256 ^ k := by
  induction k with
  | zero =>
      intro acc
      simp [readNatBEAux, Nat.mod_one]
  | succ k ih =>
      intro acc
      unfold readNatBEAux
      have hidx : width - (k + 1) < width := by omega
      rw [appendNatBE_get! buf val width (width - (k + 1)) hidx]
      have hpos : buf.size + (width - (k + 1)) + 1 = buf.size + (width - k) := by omega
      rw [hpos, ih (by omega)]
      rw [beByte_toNat]
      have hexp : (width - 1 - (width - (k + 1))) * 8 = k * 8 := by omega
      rw [hexp]
      have hpow : (2 : Nat) ^ (k * 8) = 256 ^ k := by
        rw [Nat.mul_comm, Nat.pow_mul]
      rw [hpow]
      have hpowSucc : 256 ^ (k + 1) = 256 * 256 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : (val / 256 ^ k) % 256 * 256 ^ k + val % 256 ^ k = val % (256 * 256 ^ k) :=
        mod_mul_decomp val 256 (256 ^ k)
      calc
        (acc * 256 + val / 256 ^ k % 256) * 256 ^ k + val % 256 ^ k
            = acc * (256 * 256 ^ k) + ((val / 256 ^ k) % 256 * 256 ^ k + val % 256 ^ k) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        _ = acc * 256 ^ (k + 1) + val % 256 ^ (k + 1) := by
              rw [hdiv, hpowSucc]

/-- Exact round-trip theorem for big-endian `Nat` packing/unpacking of arbitrary byte width. -/
theorem readNatBE_appendNatBE (buf : ByteArray) (val width : Nat) (h : val < 256 ^ width) :
    readNatBE (appendNatBE buf val width) buf.size width = val := by
  unfold readNatBE
  have := readNatBEAux_appendNatBE buf val width width (Nat.le_refl width) 0
  simpa [Nat.sub_self, Nat.mod_eq_of_lt h] using this

/-- Out-of-range integers are rejected with `EncodeError.intOutOfRange`. -/
theorem encodePlistIntSpec_outOfRange (v : Int) (h : v < minInt128 ∨ v > maxInt128) :
    encodePlistIntSpec v = .error (.intOutOfRange v) := by
  unfold encodePlistIntSpec
  rcases h with hlt | hgt
  · have h1 : decide (v < minInt128) = true := decide_eq_true hlt
    simp [h1]
  · have h2 : decide (v > maxInt128) = true := decide_eq_true hgt
    simp [h2]

/-- Exact round-trip theorem for Apple `bplist00` signed/unsigned integer serialization
over the entire signed 128-bit range `[-2^127, 2^127 - 1]`. -/
theorem decodePlistIntBE_encodePlistIntSpec (buf : ByteArray) (v : Int)
    (hlo : minInt128 ≤ v) (hhi : v ≤ maxInt128) :
    ∃ exp width payload,
      encodePlistIntSpec v = .ok (exp, width, payload) ∧
      decodePlistIntBE (appendNatBE buf payload width) buf.size width = .ok v := by
  unfold encodePlistIntSpec
  have hnotOut : (decide (v < minInt128) || decide (v > maxInt128)) = false := by
    have h1 : ¬ v < minInt128 := by omega
    have h2 : ¬ v > maxInt128 := by omega
    simp [h1, h2]
  simp only [hnotOut, Bool.false_eq_true, ↓reduceIte]
  unfold minInt128 maxInt128 minInt64 at *
  simp only [Int.ofNat_eq_natCast] at hlo hhi ⊢
  split
  · rename_i hneg
    split
    · rename_i hge64
      refine ⟨3, 8, (v + (2 ^ 64 : Nat)).toNat, rfl, ?_⟩
      unfold decodePlistIntBE readNatBEChecked
      have hsz : buf.size + 8 ≤ (appendNatBE buf (v + (2 ^ 64 : Nat)).toNat 8).size := by
        rw [appendNatBE_size]; exact Nat.le_refl _
      have hlt : (v + (2 ^ 64 : Nat)).toNat < 256 ^ 8 := by omega
      simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [readNatBE_appendNatBE buf _ 8 hlt]
      have hgeHalf : ¬ (v + (2 ^ 64 : Nat)).toNat < 2 ^ 63 := by omega
      simp only [hgeHalf, ↓reduceIte, Int.ofNat_eq_natCast]
      congr 1
      omega
    · rename_i hlt64
      refine ⟨4, 16, (v + (2 ^ 128 : Nat)).toNat, rfl, ?_⟩
      unfold decodePlistIntBE readNatBEChecked
      have hsz : buf.size + 16 ≤ (appendNatBE buf (v + (2 ^ 128 : Nat)).toNat 16).size := by
        rw [appendNatBE_size]; exact Nat.le_refl _
      have hlt : (v + (2 ^ 128 : Nat)).toNat < 256 ^ 16 := by omega
      simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [readNatBE_appendNatBE buf _ 16 hlt]
      have hgeHalf : ¬ (v + (2 ^ 128 : Nat)).toNat < 2 ^ 127 := by omega
      simp only [hgeHalf, ↓reduceIte, Int.ofNat_eq_natCast]
      congr 1
      omega
  · rename_i hnonneg
    split
    · rename_i h8
      refine ⟨0, 1, v.toNat, rfl, ?_⟩
      unfold decodePlistIntBE readNatBEChecked
      have hsz : buf.size + 1 ≤ (appendNatBE buf v.toNat 1).size := by
        rw [appendNatBE_size]; exact Nat.le_refl _
      simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.ofNat_eq_natCast]
      rw [readNatBE_appendNatBE buf v.toNat 1 (by omega)]
      congr 1; omega
    · rename_i h8
      split
      · rename_i h16
        refine ⟨1, 2, v.toNat, rfl, ?_⟩
        unfold decodePlistIntBE readNatBEChecked
        have hsz : buf.size + 2 ≤ (appendNatBE buf v.toNat 2).size := by
          rw [appendNatBE_size]; exact Nat.le_refl _
        simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.ofNat_eq_natCast]
        rw [readNatBE_appendNatBE buf v.toNat 2 (by omega)]
        congr 1; omega
      · rename_i h16
        split
        · rename_i h32
          refine ⟨2, 4, v.toNat, rfl, ?_⟩
          unfold decodePlistIntBE readNatBEChecked
          have hsz : buf.size + 4 ≤ (appendNatBE buf v.toNat 4).size := by
            rw [appendNatBE_size]; exact Nat.le_refl _
          simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.ofNat_eq_natCast]
          rw [readNatBE_appendNatBE buf v.toNat 4 (by omega)]
          congr 1; omega
        · rename_i h32
          split
          · rename_i h63
            refine ⟨3, 8, v.toNat, rfl, ?_⟩
            unfold decodePlistIntBE readNatBEChecked
            have hsz : buf.size + 8 ≤ (appendNatBE buf v.toNat 8).size := by
              rw [appendNatBE_size]; exact Nat.le_refl _
            simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.ofNat_eq_natCast]
            rw [readNatBE_appendNatBE buf v.toNat 8 (by omega)]
            simp only [h63, ↓reduceIte]
            congr 1; omega
          · rename_i h63
            refine ⟨4, 16, v.toNat, rfl, ?_⟩
            unfold decodePlistIntBE readNatBEChecked
            have hsz : buf.size + 16 ≤ (appendNatBE buf v.toNat 16).size := by
              rw [appendNatBE_size]; exact Nat.le_refl _
            simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure, Int.ofNat_eq_natCast]
            rw [readNatBE_appendNatBE buf v.toNat 16 (by omega)]
            have h127 : v.toNat < 2 ^ 127 := by omega
            simp only [h127, ↓reduceIte]
            congr 1; omega

end Plister.Proofs
