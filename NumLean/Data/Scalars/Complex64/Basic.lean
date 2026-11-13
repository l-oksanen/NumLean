module

public import NumLean.Data.Scalars.Float64.Basic

@[expose] public section

namespace NumLean

@[unbox]
structure Complex64 where
  (re im : Float64)

/-- Decimal literals: the real part is the `Float64` literal (fast, see
`NumLean.Data.Scalars.FastLiterals`), the imaginary part zero. This replaces Mathlib's
`NNRatCast.toOfScientific` path (a `Rat` built with a gcd, then `Float64.ofRat`), so it is not
definitionally equal to it. The rounding laws of `Complex64` are in `Complex64/Rounding.lean`
(`LawfulRoundingRCOps`) and `Complex64/TensorRounding.lean`
(`LawfulRoundingComplexTensorRingOps`). -/
instance (priority := high) instOfScientificComplex64 : OfScientific Complex64 :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

/-- `(re, im)`, the same format as `CLComplex32` of NumLeanOpenCL. -/
instance : ToString Complex64 := ⟨fun z => s!"({z.re}, {z.im})"⟩

instance : Repr Complex64 where
  reprPrec z _ := "⟨" ++ repr z.re ++ ", " ++ repr z.im ++ "⟩"

end NumLean
