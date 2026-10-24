module

public import NumLean.Interfaces.Algebra.RNorm
public import NumLean.Interfaces.Algebra.Axpy
public import NumLean.Interfaces.Algebra.RCLike.Lawful

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential


@[expose] public section

namespace NumLean

/-- Opt-in (non-instance) `RNorm` from Mathlib's `Norm`. It is not an instance because `RNorm` is
NumLean's computational Hilbert norm, decoupled from Mathlib's `Norm`. -/
@[instance_reducible]
def RNorm.ofNorm (K : Type u) [Norm K] : RNorm K Real :=
  ⟨fun x => ‖x‖⟩

noncomputable instance : RCOps Real Complex where
  le z w := z.re ≤ w.re ∧ z.im == w.im
  lt z w := z.re < w.re ∧ z.im == w.im
  decLe := inferInstance
  decLt := inferInstance
  smul r z := r • z
  algebraMap r := r
  make := Complex.mk
  re := Complex.re
  im := Complex.im
  I := Complex.I
  cexp := Complex.exp
  csin := Complex.sin
  ccos := Complex.cos
  cpow x y := x ^ y
  machinePrec := 0
  clog := Complex.log
  csqrt := complexSqrt
  ctan := Complex.tan
  csinh := Complex.sinh
  ccosh := Complex.cosh
  ctanh := Complex.tanh
  cabs z := ‖z‖
  carg := Complex.arg
  smul_eq_make r z := Complex.ext (Complex.smul_re r z) (Complex.smul_im r z)

instance : ComplexPairOps Real Complex where

instance : ComplexOf ℝ ℂ where

noncomputable instance : Axpy ℝ ℝ where
  axpy a x y := a * x + y

instance : LawfulAxpy ℝ ℝ where
  axpy_eq a x y := by simp [Axpy.axpy, smul_eq_mul]

noncomputable instance : Axpy ℂ ℂ where
  axpy a x y := a * x + y

instance : LawfulAxpy ℂ ℂ where
  axpy_eq a x y := by simp [Axpy.axpy, smul_eq_mul]

/-! Rational casts and decimal literals at `ℝ` through the NumLean hierarchy are Mathlib's
(generic `[ROps R]` code gets `OfScientific R` from Mathlib's `NNRatCast.toOfScientific`), so
specs stated with literals are unaffected by the choice of path. -/

theorem ratCast_fieldOps_real (q : ℚ) :
    @Rat.cast ℝ (Interfaces.Algebra.FieldOps.toRatCast (K := ℝ)) q = (q : ℝ) := rfl

theorem nnratCast_fieldOps_real (q : ℚ≥0) :
    @NNRat.cast ℝ (Interfaces.Algebra.FieldOps.toNNRatCast (K := ℝ)) q = (q : ℝ) := rfl

theorem ofScientific_fieldOps_real (m : ℕ) (s : Bool) (e : ℕ) :
    @OfScientific.ofScientific ℝ
        (@NNRatCast.toOfScientific ℝ (Interfaces.Algebra.FieldOps.toNNRatCast (K := ℝ))) m s e =
      (OfScientific.ofScientific m s e : ℝ) := rfl

end NumLean
