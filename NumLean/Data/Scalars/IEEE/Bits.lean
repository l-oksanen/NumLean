module

public import Init.Data.Float.Model.Float
public import Batteries.Data.Float.Lemmas

/-!
# Packing after unpacking, for any `Format`

Unpacking a valid bit pattern and packing it again gives back the same bit pattern. This is
`Float.Model.UnpackedFloat.pack_unpack_of_valid` of `Batteries.Data.Float.Lemmas`, generically in
the `Format`, which this file imports publicly (with the `unpackSign_packComponents` and
`Sign.ofBitVec_toBitVec` family it comes with). It is what makes `ofBits` a left inverse of
`toBits` for `Float` (`Float64/Bits.lean`) and `Float32` (`Float32/Bits.lean`), where Batteries
also states `Float.ofBits_toBits` and `Float32.ofBits_toBits`. The converse direction (`unpack`
after `pack`, canonical unpacking, overflow) is in `NumLean.Data.Scalars.IEEE.Pack`.

The only lemma left here is `toNat_one_append`.
-/

@[expose] public section

namespace Float.Model.UnpackedFloat

/-- Prepending the implicit bit to a mantissa adds `2 ^ n`. -/
theorem toNat_one_append {n : Nat} (m : BitVec n) : (1#1 ++ m).toNat = 2 ^ n + m.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, BitVec.toNat_one, Nat.one_mul,
    ← Nat.mul_one (2 ^ n), Nat.two_pow_add_eq_or_of_lt m.isLt 1]
  decide

end Float.Model.UnpackedFloat
