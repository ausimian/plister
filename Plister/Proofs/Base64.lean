module

public import Plister.Internal.Base64
import all Plister.Internal.Base64

public section

namespace Plister.Proofs

open Plister.Internal.Base64

/-- Every 6-bit value (`0..63`) round-trips exactly through `encodeSextet` / `decodeSextet`. -/
theorem decodeSextet_encodeSextet (v : Nat) (hv : v < 64) :
    decodeSextet (encodeSextet v) = some v := by
  have : ∀ n : Fin 64, decodeSextet (encodeSextet n.val) = some n.val := by decide
  exact this ⟨v, hv⟩

/-- No encoded Base64 sextet equals the padding byte `'='` (61). -/
theorem encodeSextet_ne_pad (v : Nat) (hv : v < 64) :
    encodeSextet v ≠ 61 := by
  have : ∀ n : Fin 64, encodeSextet n.val ≠ 61 := by decide
  exact this ⟨v, hv⟩

/-- No encoded Base64 sextet is ASCII whitespace. -/
theorem encodeSextet_not_ws (v : Nat) (hv : v < 64) :
    isAsciiWhitespace (encodeSextet v) = false := by
  have : ∀ n : Fin 64, isAsciiWhitespace (encodeSextet n.val) = false := by decide
  exact this ⟨v, hv⟩

private theorem encodeBytes_loop_size_mod (bs : ByteArray) (i : Nat) (out : ByteArray)
    (hout : out.size % 4 = 0) :
    (encodeBytes.loop bs i out).size % 4 = 0 := by
  unfold encodeBytes.loop
  split
  · rename_i h
    split
    · rename_i h1
      split
      · rename_i h2
        apply encodeBytes_loop_size_mod bs (i + 3)
        simp [ByteArray.size_push]
        omega
      · simp [ByteArray.size_push]; omega
    · simp [ByteArray.size_push]; omega
  · exact hout
termination_by bs.size - i

/-- Every Base64-encoded byte buffer has length divisible by 4. -/
theorem encodeBytes_size_mod_four (bs : ByteArray) :
    (encodeBytes bs).size % 4 = 0 := by
  unfold encodeBytes
  apply encodeBytes_loop_size_mod
  simp [ByteArray.emptyWithCapacity, ByteArray.size]
  decide

end Plister.Proofs
