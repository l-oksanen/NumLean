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

instance [Norm K] : RNorm K Real where
  rnorm x := ‖x‖

noncomputable instance : RCOps Real Complex where
  le z w := z.re ≤ w.re ∧ z.im == w.im
  lt z w := z.re < w.re ∧ z.im == w.im
  decLe := inferInstance
  decLt := inferInstance
  smul r z := (r : Complex) * z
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

noncomputable instance : Axpy ℝ ℝ where
  axpy a x y := a * x + y

instance : LawfulAxpy ℝ ℝ where
  axpy_eq a x y := by simp [Axpy.axpy, smul_eq_mul]

end NumLean
