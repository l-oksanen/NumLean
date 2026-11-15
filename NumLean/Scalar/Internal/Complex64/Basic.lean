module

public import NumLean.Scalar.Internal.Float64.Basic

/-! The type `Complex64`, its literals, `ToString` and `Repr`. Internal to `Scalar/Complex64.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

@[unbox]
structure Complex64 where
  (re im : Float64)

/-- Decimal literals: the real part is the `Float64` literal (fast, see
`NumLean.Scalar.Internal.FastLiterals`), the imaginary part zero. This replaces Mathlib's
`NNRatCast.toOfScientific` path (a `Rat` built with a gcd, then `Float64.ofRat`), so it is not
definitionally equal to it. The rounding laws of `Complex64` are in `Rounding/Instances.lean`
(`LawfulRoundingRCOps`) and `Rounding/Instances.lean`
(`LawfulRoundingComplexTensorRingOps`). -/
instance (priority := high) instOfScientificComplex64 : OfScientific Complex64 :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

/-- `(re, im)`, the same format as `CLComplex32` of NumLeanOpenCL. -/
instance : ToString Complex64 := ⟨fun z => s!"({z.re}, {z.im})"⟩

instance : Repr Complex64 where
  reprPrec z _ := "⟨" ++ repr z.re ++ ", " ++ repr z.im ++ "⟩"

end NumLean
