module

public import Init.Data.Float.Model.Unpacked.Operations

/-!
# Rationals as unpacked floats

`Float.Model.UnpackedFloat.ofRat spec q` is the correctly rounded conversion of a rational to the IEEE
format `spec`, in core's logical float model; `Float64/Algebra.lean` and `Float32/Algebra.lean`
build `Float64.ofRat` and `Float32.ofRat` on it.
-/

@[expose] public section

namespace Float.Model.UnpackedFloat

/-- Correctly rounded conversion of a rational to the IEEE format `spec` (round to nearest, ties
to even), in core's logical float model.

`|q.num| / q.den` is one big-integer division of the model (`UnpackedFloat.div`, the same routine
core's `Float.ofScientific` uses for decimal literals with a negative exponent): the numerator is
shifted so that the quotient carries all mantissa bits, the remainder gives the round/sticky
information, and the rounding step handles subnormals. Edge cases: `0` gives `+0`; magnitudes
beyond the largest finite value give `±∞`; magnitudes below half the smallest subnormal give a
signed zero (`-0` for negative `q`). -/
def ofRat (spec : Format) (q : Rat) : UnpackedFloat :=
  if h : q.num = 0 then
    .zero .positive
  else
    UnpackedFloat.div spec
      (.finite (if q.num < 0 then .negative else .positive) q.num.natAbs 0 (Int.natAbs_pos.2 h))
      (.finite .positive q.den 0 q.den_pos)

end Float.Model.UnpackedFloat
