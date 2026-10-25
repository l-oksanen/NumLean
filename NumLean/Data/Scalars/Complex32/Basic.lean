module

public import Init.Data.Float
public import NumLean.Data.Scalars.FastLiterals

@[expose] public section

namespace NumLean

@[unbox]
structure Complex32 where
  (re im : Float32)

attribute [ext] Complex32

/-- Decimal literals: the real part is the `Float32` literal (fast, see
`NumLean.Data.Scalars.FastLiterals`), the imaginary part zero. This replaces Mathlib's
`NNRatCast.toOfScientific` path (a `Rat` built with a gcd, then `Float64.ofRat`), so it is not
definitionally equal to it. The rounding laws of `Complex32` are in `Complex32/Rounding.lean`
(`LawfulRoundingRCOps`) and `Complex32/TensorRounding.lean`
(`LawfulRoundingComplexTensorRingOps`). -/
instance (priority := high) instOfScientificComplex32 : OfScientific Complex32 :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

end NumLean
