module

public import Init.Data.Float.Float32
public import NumLean.Data.Scalars.IEEE.Bits

/-!
# `Float32.ofBits` is a left inverse of `Float32.toBits`

From the generic `Float.Model.UnpackedFloat.pack_unpack_of_valid` of
`Batteries.Data.Float.Lemmas` (imported by `NumLean/Data/Scalars/IEEE/Bits.lean`).
`Float32.ofBits_toBits` itself is Batteries' too; this file keeps the model version
`Float32.Model.ofBits_toBits` and `Float32.toBits_injective`.
-/

@[expose] public section

namespace Float32.Model

theorem ofBits_toBits (x : Float32.Model) : Float32.Model.ofBits x.toBits = x := by
  cases x with
  | mk bits valid =>
    simp only [ofBits, pack, Float.Model.UnpackedFloat.pack_unpack_of_valid valid,
      UInt32.ofBitVec_toBitVec]

end Float32.Model

namespace Float32

theorem toBits_injective : Function.Injective Float32.toBits := fun x y h => by
  rw [← Float32.ofBits_toBits x, h, Float32.ofBits_toBits]

end Float32
