module

public import Init.Data.Float.Float
public import Init.Data.Float.Model.Float
public import NumLean.Data.Scalars.IEEE.Bits

/-!
# `Float.ofBits` is a left inverse of `Float.toBits`

Every `Float` round trips through its bit pattern: `Float.ofBits x.toBits = x`. The proof goes
through the logical model: `Float.Model.ofBits` unpacks the bit pattern into an `UnpackedFloat`
and packs it again, and unpacking then packing a valid bit pattern (one whose `NaN`s are the
canonical `NaN`) is the identity, generically in the `Format`
(`Float.Model.UnpackedFloat.pack_unpack_of_valid`, in `Batteries.Data.Float.Lemmas`, which
`NumLean/Data/Scalars/IEEE/Bits.lean` imports). `Float.ofBits_toBits` itself is now Batteries' (it
is stated there with the same proof); this file keeps the model version `Float.Model.ofBits_toBits`
and `Float.toBits_injective`. The converse direction (`unpack` after `pack`, canonical unpacking, overflow) is in
`NumLean.Data.Scalars.IEEE.Pack`.
-/

@[expose] public section

namespace Float.Model

theorem ofBits_toBits (x : Float.Model) : Float.Model.ofBits x.toBits = x := by
  cases x with
  | mk bits valid =>
    simp only [ofBits, pack, UnpackedFloat.pack_unpack_of_valid valid, UInt64.ofBitVec_toBitVec]

end Float.Model

namespace Float

theorem toBits_injective : Function.Injective Float.toBits := fun x y h => by
  rw [← Float.ofBits_toBits x, h, Float.ofBits_toBits]

end Float
