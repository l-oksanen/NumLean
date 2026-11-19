module

public import NumLean.Scalar.ToReal

/-!
# Lemmas of `ToReal`

The simp lemmas of the `ToReal` instances of `Scalar/ToReal.lean`: `toReal_rat`, `ToReal.ofReal_real`.
-/

@[expose] public section

namespace NumLean

@[simp] theorem toReal_rat (q : ℚ) : toReal q = (q : ℝ) := rfl

@[simp] theorem ToReal.ofReal_real (x : ℝ) : (ToReal.ofReal x : ℝ) = x := rfl

end NumLean
