module

public import Init.Data.Float
public import NumLean.Scalar.Internal.FastLiterals

/-! The type `Complex32`, its literals, `ToString` and `Repr`. Internal to `Scalar/Complex32.lean`, which lists the instances. -/

@[expose] public section

namespace NumLean

@[unbox]
structure Complex32 where
  (re im : Float32)

attribute [ext] Complex32

/-- Decimal literals: the real part is the `Float32` literal (fast, see
`NumLean.Scalar.Internal.FastLiterals`), the imaginary part zero. This replaces Mathlib's
`NNRatCast.toOfScientific` path (a `Rat` built with a gcd, then `Float64.ofRat`), so it is not
definitionally equal to it. The rounding laws of `Complex32` are in `Rounding/Instances.lean`
(`LawfulRoundingRCOps`) and `Rounding/Instances.lean`
(`LawfulRoundingComplexTensorRingOps`). -/
instance (priority := high) instOfScientificComplex32 : OfScientific Complex32 :=
  ⟨fun m s e => ⟨OfScientific.ofScientific m s e, 0⟩⟩

/-- `(re, im)`, the same format as `CLComplex32` of NumLeanOpenCL. -/
instance : ToString Complex32 := ⟨fun z => s!"({z.re}, {z.im})"⟩

instance : Repr Complex32 where
  reprPrec z _ := "⟨" ++ repr z.re ++ ", " ++ repr z.im ++ "⟩"

end NumLean
