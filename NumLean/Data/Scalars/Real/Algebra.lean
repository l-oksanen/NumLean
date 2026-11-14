module

public import NumLean.Algebra.Normed
public import NumLean.Algebra.NormedLemmas
public import NumLean.Algebra.Module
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

noncomputable instance : RCOps Real Complex where
  le z w := z.re ≤ w.re ∧ z.im = w.im
  lt z w := z.re < w.re ∧ z.im = w.im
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
  clog := Complex.log
  csqrt := complexSqrt
  ctan := Complex.tan
  csinh := Complex.sinh
  ccosh := Complex.cosh
  ctanh := Complex.tanh
  cabs z := ‖z‖
  carg := Complex.arg

instance : ComplexPairOps Real Complex where

instance : ComplexOf ℝ ℂ where

noncomputable instance : Axpy ℝ ℝ := Axpy.ofSMulAdd ℝ ℝ

instance : LawfulAxpy ℝ ℝ := Axpy.lawfulAxpy_ofSMulAdd ℝ ℝ

noncomputable instance : Axpy ℂ ℂ := Axpy.ofSMulAdd ℂ ℂ

instance : LawfulAxpy ℂ ℂ := Axpy.lawfulAxpy_ofSMulAdd ℂ ℂ

end NumLean
