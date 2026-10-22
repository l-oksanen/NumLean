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
(`Float.Model.UnpackedFloat.pack_unpack`, in `NumLean/Data/Scalars/IEEE/Bits.lean`, which this file
imports). The converse direction (`unpack` after `pack`, canonical unpacking, overflow) is in
`NumLean.Data.Scalars.IEEE.Pack`.
-/

@[expose] public section

namespace Float.Model

theorem ofBits_toBits (x : Float.Model) : Float.Model.ofBits x.toBits = x := by
  cases x with
  | mk bits valid =>
    simp only [ofBits, pack, UnpackedFloat.pack_unpack valid, UInt64.ofBitVec_toBitVec]

end Float.Model

namespace Float

@[simp]
theorem ofBits_toBits (x : Float) : Float.ofBits x.toBits = x := by
  cases x with
  | ofModel x => simp only [Float.ofBits, Float.toBits, Float.Model.ofBits_toBits]

theorem toBits_injective : Function.Injective Float.toBits := fun x y h => by
  rw [← ofBits_toBits x, h, ofBits_toBits]

end Float
