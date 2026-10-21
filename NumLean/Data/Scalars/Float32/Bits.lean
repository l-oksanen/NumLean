module

public import Init.Data.Float.Float32
public import NumLean.Data.Scalars.Float64.Bits

/-!
# `Float32.ofBits` is a left inverse of `Float32.toBits`

The `Float32` analogue of `NumLean/Data/Scalars/Float64/Bits.lean`, from the generic
`Float.Model.UnpackedFloat.pack_unpack`. This file only imports `Init` (and the `Float` file), so
it could be upstreamed to core.
-/

@[expose] public section

namespace Float32.Model

theorem ofBits_toBits (x : Float32.Model) : Float32.Model.ofBits x.toBits = x := by
  cases x with
  | mk bits valid =>
    simp only [ofBits, pack, Float.Model.UnpackedFloat.pack_unpack valid,
      UInt32.ofBitVec_toBitVec]

end Float32.Model

namespace Float32

@[simp]
theorem ofBits_toBits (x : Float32) : Float32.ofBits x.toBits = x := by
  cases x with
  | ofModel x => simp only [Float32.ofBits, Float32.toBits, Float32.Model.ofBits_toBits]

theorem toBits_injective : Function.Injective Float32.toBits := fun x y h => by
  rw [← ofBits_toBits x, h, ofBits_toBits]

end Float32
