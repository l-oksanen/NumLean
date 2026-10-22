module

public import NumLean.Interfaces.Algebra.RCLike.Basic

@[expose] public section

namespace NumLean

noncomputable def complexToRCLike {K : Type v} [RCLike K] (z : ℂ) : K :=
  (algebraMap ℝ K) z.re + (algebraMap ℝ K) z.im * RCLike.I

noncomputable def rclikeToComplex {K : Type v} [RCLike K] (z : K) : ℂ where
  re := RCLike.re z
  im := RCLike.im z

@[hierarchy_graph]
noncomputable instance (priority := 50) instRCOpsOfRCLike {K : Type v} [inst : RCLike K] :
    RCOps ℝ K where
  beq x y := decide (x = y)
  le := RCLike.toPartialOrder.le
  lt := RCLike.toPartialOrder.lt
  decLe := Classical.decRel RCLike.toPartialOrder.le
  decLt := Classical.decRel RCLike.toPartialOrder.lt
  smul := inst.smul
  algebraMap := algebraMap ℝ K
  rnorm x := ‖x‖
  zsmul := inst.zsmul
  intCast := inst.intCast
  zpow := inst.zpow
  nnqsmul := inst.nnqsmul
  qsmul := inst.qsmul
  make re im := (algebraMap ℝ K) re + (algebraMap ℝ K) im * RCLike.I
  re z := RCLike.re z
  im z := RCLike.im z
  I := RCLike.I
  cexp z := complexToRCLike (Complex.exp (rclikeToComplex z))
  csin z := complexToRCLike (Complex.sin (rclikeToComplex z))
  ccos z := complexToRCLike (Complex.cos (rclikeToComplex z))
  cpow z w := complexToRCLike (Complex.cpow (rclikeToComplex z) (rclikeToComplex w))
  machinePrec := 0
  clog z := complexToRCLike (Complex.log (rclikeToComplex z))
  csqrt z := complexToRCLike (complexSqrt (rclikeToComplex z))
  ctan z := complexToRCLike (Complex.tan (rclikeToComplex z))
  csinh z := complexToRCLike (Complex.sinh (rclikeToComplex z))
  ccosh z := complexToRCLike (Complex.cosh (rclikeToComplex z))
  ctanh z := complexToRCLike (Complex.tanh (rclikeToComplex z))
  cabs z := ‖rclikeToComplex z‖
  carg z := Complex.arg (rclikeToComplex z)
  rnorm_eq_cabs z := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (norm_nonneg z), RCLike.norm_sq_eq_def]
    simp [rclikeToComplex, sq]
  smul_eq_make r z := by
    change r • z = (algebraMap ℝ K) (r * RCLike.re z) + (algebraMap ℝ K) (r * RCLike.im z) * RCLike.I
    rw [Algebra.smul_def, map_mul, map_mul, mul_assoc, ← mul_add]
    exact congrArg _ (RCLike.re_add_im_ax z).symm
  re_make a b := by simp
  make_re_im := RCLike.re_add_im_ax
  algebraMap_eq_make r := by
    change (algebraMap ℝ K) r = (algebraMap ℝ K) r + (algebraMap ℝ K) 0 * RCLike.I
    simp
  star_eq_make z := by
    change star z = (algebraMap ℝ K) (RCLike.re z) + (algebraMap ℝ K) (-RCLike.im z) * RCLike.I
    rw [map_neg, neg_mul, ← sub_eq_add_neg]
    exact RCLike.conj_eq_re_sub_im z
  re_zero := map_zero RCLike.re
  re_add := map_add RCLike.re
  re_sub := map_sub RCLike.re
  re_neg := map_neg RCLike.re
  re_star := RCLike.conj_re
  im_zero := map_zero RCLike.im
  im_add := map_add RCLike.im
  im_sub := map_sub RCLike.im

/-- On an `RCLike` type the NumLean norm is the Mathlib norm, definitionally. -/
theorem norm_eq_toReal_rnorm_of_rclike {K : Type v} [RCLike K] (x : K) :
    ‖x‖ = toReal (RNorm.rnorm (R := ℝ) x) :=
  rfl

/-- `RCOps.ofComplex` on an `RCLike` type is `complexToRCLike`: `ToReal.ofReal` is the identity
on `ℝ`. -/
theorem ofComplex_real_eq {K : Type v} [RCLike K] (z : ℂ) :
    RCOps.ofComplex (R := ℝ) (K := K) z = complexToRCLike z := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]
  rfl

@[hierarchy_graph]
noncomputable instance (priority := 50) instLawfulRCOpsOfRCLike {K : Type v}
    [inst : RCLike K] : LawfulRCOps K where
  le_refl := RCLike.toPartialOrder.le_refl
  le_trans := RCLike.toPartialOrder.le_trans
  lt_iff_le_not_ge := RCLike.toPartialOrder.lt_iff_le_not_ge
  le_antisymm := RCLike.toPartialOrder.le_antisymm
  re_zero := RCLike.re.map_zero
  re_add := RCLike.re.map_add
  im_zero := RCLike.im.map_zero
  im_add := RCLike.im.map_add
  lt_rnorm_lt := inst.lt_norm_lt
  complete u hu := by
    have hc : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact hN m hm n hn⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨a, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha ε hε
    exact ⟨N, fun n hn => by have h := hN n hn; rwa [dist_eq_norm] at h⟩
  I_re := inst.I_re_ax
  I_mul_I := inst.I_mul_I_ax
  re_add_im := inst.re_add_im_ax
  re_add_im_algebraMap := inst.re_add_im_ax
  ofReal_re := by
    intro r
    change RCLike.re ((algebraMap ℝ K) r + (algebraMap ℝ K) 0 * RCLike.I) = r
    simp [inst.ofReal_re_ax]
  ofReal_im := by
    intro r
    change RCLike.im ((algebraMap ℝ K) r + (algebraMap ℝ K) 0 * RCLike.I) = 0
    simp [inst.ofReal_im_ax]
  ofReal_re_algebraMap := inst.ofReal_re_ax
  ofReal_im_algebraMap := inst.ofReal_im_ax
  mul_re := inst.mul_re_ax
  mul_im := inst.mul_im_ax
  star_star := star_star
  star_mul := star_mul
  star_add := StarRing.star_add
  conj_re := inst.conj_re_ax
  conj_im := inst.conj_im_ax
  conj_I := inst.conj_I_ax
  rnorm_sq_eq_def := inst.norm_sq_eq_def_ax
  mul_im_I := inst.mul_im_I_ax
  le_iff_re_im := inst.le_iff_re_im
  cexp_eq_ofComplex _ := (ofComplex_real_eq _).symm
  csin_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ccos_eq_ofComplex _ := (ofComplex_real_eq _).symm
  cpow_eq_ofComplex _ _ := (ofComplex_real_eq _).symm
  machinePrec_nonneg := le_refl _
  clog_eq_ofComplex _ := (ofComplex_real_eq _).symm
  csqrt_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ctan_eq_ofComplex _ := (ofComplex_real_eq _).symm
  csinh_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ccosh_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ctanh_eq_ofComplex _ := (ofComplex_real_eq _).symm
  cabs_eq _ := rfl
  carg_eq _ := rfl

@[reducible]
def partialOrderOfRCOps {R : Type u} {K : Type v} [FieldOps R] [RCOps R K] [ToReal R]
    [LawfulRCOps (R := R) K] : PartialOrder K where
  le := RCOps.le (R := R)
  lt := RCOps.lt (R := R)
  le_refl := LawfulRCOps.le_refl (R := R)
  le_trans := LawfulRCOps.le_trans (R := R)
  lt_iff_le_not_ge := LawfulRCOps.lt_iff_le_not_ge (R := R)
  le_antisymm := LawfulRCOps.le_antisymm (R := R)

@[hierarchy_graph]
noncomputable instance (priority := 50) instLawfulRCLikeOpsOfRCLike {K : Type v}
    [RCLike K] : LawfulRCLikeOps K where

namespace Bridge

@[hierarchy_graph]
scoped instance (priority := 30) instStarRingOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulRCOps K] : StarRing K where
  star_involutive := LawfulRCOps.star_star
  star_mul := LawfulRCOps.star_mul
  star_add := LawfulRCOps.star_add

/-- `LawfulRCOps.complete` is completeness of the bridged metric
`dist x y = toReal (rnorm (x - y))`. -/
theorem completeSpace_of_lawfulRCOps {R : Type u} {K : Type v} [FieldOps R] [RCOps R K] [ToReal R]
    [LawfulRCOps (R := R) K] : CompleteSpace K := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨a, ha⟩ := LawfulRCOps.complete (R := R) u fun ε hε => Metric.cauchySeq_iff.1 hu ε hε
  exact ⟨a, Metric.tendsto_atTop.2 ha⟩

@[hierarchy_graph]
scoped instance (priority := 30) instCompleteSpaceOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulRCOps K] : CompleteSpace K :=
  completeSpace_of_lawfulRCOps (R := ℝ)

@[hierarchy_graph]
scoped instance (priority := 30) instDenselyNormedFieldOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulRCOps K] : DenselyNormedField K where
  lt_norm_lt := LawfulRCOps.lt_rnorm_lt

end Bridge

open scoped Bridge in
@[reducible]
noncomputable def rclikeOfRCOps (K : Type v) [RCOps ℝ K] [LawfulNormedAlgebraOps ℝ K]
    [LawfulRCLikeOps K] : RCLike K where
  algebraMap :=
    { toFun := NormedAlgebraOps.algebraMap (R := ℝ) (A := K)
      map_one' := LawfulNormedAlgebraOps.algebraMap_one
      map_mul' := LawfulNormedAlgebraOps.algebraMap_mul
      map_zero' := LawfulNormedAlgebraOps.algebraMap_zero
      map_add' := LawfulNormedAlgebraOps.algebraMap_add }
  commutes' := LawfulNormedAlgebraOps.smul_commutes
  smul_def' := LawfulNormedAlgebraOps.smul_def
  norm_smul_le r x := LawfulNormedAlgebraOps.rnorm_smul_le (R := ℝ) (A := K) r x
  re :=
    { toFun := fun z => toReal (RCOps.re (R := ℝ) z)
      map_zero' := LawfulRCOps.re_zero
      map_add' := LawfulRCOps.re_add }
  im :=
    { toFun := fun z => toReal (RCOps.im (R := ℝ) z)
      map_zero' := LawfulRCOps.im_zero
      map_add' := LawfulRCOps.im_add }
  I := RCOps.I (R := ℝ) (K := K)
  I_re_ax := LawfulRCOps.I_re (R := ℝ) (K := K)
  I_mul_I_ax := LawfulRCOps.I_mul_I
  re_add_im_ax := LawfulRCOps.re_add_im_algebraMap
  ofReal_re_ax := LawfulRCOps.ofReal_re_algebraMap
  ofReal_im_ax := LawfulRCOps.ofReal_im_algebraMap
  mul_re_ax z w := LawfulRCOps.mul_re (R := ℝ) (K := K) z w
  mul_im_ax z w := LawfulRCOps.mul_im (R := ℝ) (K := K) z w
  conj_re_ax z := LawfulRCOps.conj_re (R := ℝ) (K := K) z
  conj_im_ax z := LawfulRCOps.conj_im (R := ℝ) (K := K) z
  conj_I_ax := LawfulRCOps.conj_I
  norm_sq_eq_def_ax := LawfulRCOps.rnorm_sq_eq_def
  mul_im_I_ax z := LawfulRCOps.mul_im_I (R := ℝ) (K := K) z
  toPartialOrder := partialOrderOfRCOps (R := ℝ) (K := K)
  le_iff_re_im := LawfulRCOps.le_iff_re_im
  toDecidableEq := Classical.decEq K

-- Round trip: the metric is rebuilt from the norm (see `Bridge.instNormedAddCommGroupOfOps`), so
-- for an arbitrary `RCLike K` only the norm and the algebra come back definitionally; for `ℝ` the
-- whole structure does (below).
example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).toNorm = inst.toNorm :=
  rfl

example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).toField = inst.toField :=
  rfl

example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).re = inst.re :=
  rfl

/-! The complex functions of the `ℝ` instance are the real parts of Mathlib's complex functions on
the real line, which are the real functions (also for negative arguments: `Real.log x = log |x|`
and `Real.sqrt x = 0` are the real parts of the principal branches). The float instances use the
real functions directly, NaN where those are. -/

theorem complexToRCLike_real (z : ℂ) : complexToRCLike (K := ℝ) z = z.re := by
  simp [complexToRCLike, RCLike.I_to_real]

theorem rclikeToComplex_real (x : ℝ) : rclikeToComplex x = (x : ℂ) := by
  apply Complex.ext <;> simp [rclikeToComplex]

namespace RCOps
theorem cexp_real (x : ℝ) : RCOps.cexp (R := ℝ) x = Real.exp x := by
  change complexToRCLike (Complex.exp (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem csin_real (x : ℝ) : RCOps.csin (R := ℝ) x = Real.sin x := by
  change complexToRCLike (Complex.sin (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_sin, Complex.ofReal_re]

theorem ccos_real (x : ℝ) : RCOps.ccos (R := ℝ) x = Real.cos x := by
  change complexToRCLike (Complex.cos (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_cos, Complex.ofReal_re]

theorem cpow_real (x y : ℝ) : RCOps.cpow (R := ℝ) x y = x ^ y := by
  change complexToRCLike (Complex.cpow (rclikeToComplex x) (rclikeToComplex y)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, rclikeToComplex_real, Real.rpow_def]
  rfl

theorem clog_real (x : ℝ) : RCOps.clog (R := ℝ) x = Real.log x := by
  change complexToRCLike (Complex.log (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, Complex.log_ofReal_re]

theorem csqrt_real (x : ℝ) : RCOps.csqrt (R := ℝ) x = Real.sqrt x := by
  change complexToRCLike (complexSqrt (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, complexSqrt,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.cpow_ofReal_re]
  rcases lt_or_ge x 0 with hx | hx
  · rw [Complex.arg_ofReal_of_neg hx, Real.sqrt_eq_zero'.mpr hx.le]
    simp [show Real.pi * 2⁻¹ = Real.pi / 2 by ring]
  · rw [Complex.arg_ofReal_of_nonneg hx, Real.sqrt_eq_rpow]
    simp [abs_of_nonneg hx]

theorem ctan_real (x : ℝ) : RCOps.ctan (R := ℝ) x = Real.tan x := by
  change complexToRCLike (Complex.tan (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_tan, Complex.ofReal_re]

theorem csinh_real (x : ℝ) : RCOps.csinh (R := ℝ) x = Real.sinh x := by
  change complexToRCLike (Complex.sinh (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_sinh, Complex.ofReal_re]

theorem ccosh_real (x : ℝ) : RCOps.ccosh (R := ℝ) x = Real.cosh x := by
  change complexToRCLike (Complex.cosh (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_cosh, Complex.ofReal_re]

theorem ctanh_real (x : ℝ) : RCOps.ctanh (R := ℝ) x = Real.tanh x := by
  change complexToRCLike (Complex.tanh (rclikeToComplex x)) = _
  rw [complexToRCLike_real, rclikeToComplex_real, ← Complex.ofReal_tanh, Complex.ofReal_re]

theorem cabs_real (x : ℝ) : RCOps.cabs (R := ℝ) x = |x| := by
  change ‖rclikeToComplex x‖ = _
  rw [rclikeToComplex_real, Complex.norm_real, Real.norm_eq_abs]

theorem carg_real (x : ℝ) : RCOps.carg (R := ℝ) x = if x < 0 then Real.pi else 0 := by
  change Complex.arg (rclikeToComplex x) = _
  rw [rclikeToComplex_real]
  split_ifs with hx
  · exact Complex.arg_ofReal_of_neg hx
  · exact Complex.arg_ofReal_of_nonneg (not_lt.mp hx)
end RCOps

noncomputable instance (priority := 50) instROpsOfRCLikeReal : ROps ℝ where
  toRCOps := instRCOpsOfRCLike (K := ℝ)
  exp := Real.exp
  sin := Real.sin
  cos := Real.cos
  pow x y := x ^ y
  log := Real.log
  sqrt := Real.sqrt
  floor x := (⌊x⌋ : ℝ)
  ceil x := (⌈x⌉ : ℝ)
  round x := (realRound x : ℝ)
  floorInt := Int.floor
  cellIndex x n := ⟨(max 0 (min ⌊x⌋ (n : ℤ))).toNat, by omega⟩
  minSubnormal := 0
  acos := Real.arccos
  asin := Real.arcsin
  atan := Real.arctan
  atan2 := realAtan2
  pi := Real.pi
  tan := Real.tan
  sinh := Real.sinh
  cosh := Real.cosh
  tanh := Real.tanh
  asinh := Real.arsinh
  acosh := Real.arcosh
  atanh := Real.artanh
  exp2 x := (2 : ℝ) ^ x
  log2 := Real.logb 2
  log10 := Real.logb 10
  cbrt := realCbrt
  abs x := |x|
  max := Max.max
  min := Min.min
  isNaN _ := false
  isFinite _ := true
  isInf _ := false
  im_eq_zero _ := rfl
  make_eq x y := by
    change (algebraMap ℝ ℝ) x + (algebraMap ℝ ℝ) y * RCLike.I = x
    simp [RCLike.I_to_real]
  I_eq_zero := by
    change RCLike.I = 0
    exact RCLike.I_to_real
  algebraMap_eq _ := rfl
  smul_eq_mul _ _ := rfl
  star_eq _ := rfl
  cabs_eq_abs := RCOps.cabs_real
  cexp_eq_exp := RCOps.cexp_real
  csin_eq_sin := RCOps.csin_real
  ccos_eq_cos := RCOps.ccos_real
  cpow_eq_pow := RCOps.cpow_real
  clog_eq_log := RCOps.clog_real
  csqrt_eq_sqrt := RCOps.csqrt_real
  ctan_eq_tan := RCOps.ctan_real
  csinh_eq_sinh := RCOps.csinh_real
  ccosh_eq_cosh := RCOps.ccosh_real
  ctanh_eq_tanh := RCOps.ctanh_real

noncomputable instance (priority := 50) instLawfulROpsOfRCLikeReal :
    LawfulROps ℝ where
  toLawfulRCOps := instLawfulRCOpsOfRCLike (K := ℝ)
  toReal_bijective := Function.bijective_id
  rnorm_ofReal x := by rw [ToReal.ofReal_real]; rfl
  toReal_zero := rfl
  toReal_one := rfl
  toReal_add _ _ := rfl
  toReal_mul _ _ := rfl
  le_iff_toReal_le _ _ := Iff.rfl
  lt_iff_toReal_lt := by
    intro x y
    rfl
  exp_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  sin_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  cos_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  pow_eq_ofReal _ _ := by simp only [ToReal.ofReal_real]; rfl
  log_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  sqrt_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  toReal_floor _ := rfl
  toReal_ceil _ := rfl
  toReal_round _ := rfl
  floorInt_eq _ := rfl
  cellIndex_eq x n := by
    change (((max 0 (min ⌊x⌋ (n : ℤ))).toNat : ℕ) : ℤ) = max 0 (min ⌊x⌋ (n : ℤ))
    omega
  toReal_minSubnormal := rfl
  acos_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  asin_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  atan_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  atan2_eq_ofReal _ _ := by simp only [ToReal.ofReal_real]; rfl
  pi_eq_ofReal := by simp only [ToReal.ofReal_real]; rfl
  tan_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  sinh_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  cosh_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  tanh_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  asinh_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  acosh_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  atanh_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  exp2_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  log2_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  log10_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  cbrt_eq_ofReal _ := by simp only [ToReal.ofReal_real]; rfl
  toReal_abs _ := rfl
  toReal_max _ _ := rfl
  toReal_min _ _ := rfl
  isNaN_eq_false _ := rfl
  isFinite_eq_true _ := rfl
  isInf_eq_false _ := rfl

example : rclikeOfRCOps ℝ = (inferInstance : RCLike ℝ) := by
  with_reducible_and_instances rfl

noncomputable example [ROps ℝ] [LawfulROps ℝ] : RCLike ℝ := by
  infer_instance


open scoped Bridge in
/-- The `RCLike` structure of a lawful real scalar, built from its ops by the bridges. The
`ℝ`-action and `algebraMap` are `ToReal.ofReal`, the inverse of the bijection `toReal`. At `R := ℝ`
this is not Mathlib's `RCLike ℝ` at instance transparency, because `ToReal.ofReal` is
`Function.invFun toReal` there, not the identity; its norm, field and `re` parts are, see the
examples below. -/
@[reducible]
noncomputable def inferRCLike (R : Type u) [ROps R] [ToReal R] [LawfulROps R] : RCLike R :=
  { Bridge.instNormedFieldOfOps (R := R) with
    star_involutive := LawfulRCOps.star_star (R := R) (K := R)
    star_mul := LawfulRCOps.star_mul (R := R) (K := R)
    star_add := LawfulRCOps.star_add (R := R) (K := R)
    smul := fun r x => ToReal.ofReal r * x
    algebraMap :=
      { toFun := ToReal.ofReal
        map_one' := by
          apply LawfulROps.toReal_injective
          rw [LawfulROps.toReal_ofReal, LawfulROps.toReal_one]
        map_mul' := by
          intro x y
          apply LawfulROps.toReal_injective
          rw [LawfulROps.toReal_mul, LawfulROps.toReal_ofReal, LawfulROps.toReal_ofReal,
            LawfulROps.toReal_ofReal]
        map_zero' := by
          apply LawfulROps.toReal_injective
          rw [LawfulROps.toReal_ofReal, LawfulROps.toReal_zero]
        map_add' := by
          intro x y
          apply LawfulROps.toReal_injective
          rw [LawfulROps.toReal_add, LawfulROps.toReal_ofReal, LawfulROps.toReal_ofReal,
            LawfulROps.toReal_ofReal] }
    commutes' := by
      intro r x
      exact mul_comm _ _
    smul_def' := by
      intro r x
      rfl
    norm_smul_le := by
      intro r x
      calc
        ‖(ToReal.ofReal r : R) * x‖ ≤ ‖(ToReal.ofReal r : R)‖ * ‖x‖ :=
          norm_mul_le _ _
        _ = ‖r‖ * ‖x‖ := congrArg (· * ‖x‖) (LawfulROps.rnorm_ofReal r)
    complete := (Bridge.completeSpace_of_lawfulRCOps (R := R) (K := R)).complete
    lt_norm_lt := LawfulRCOps.lt_rnorm_lt
    re :=
      { toFun := fun z => toReal (RCOps.re (R := R) z)
        map_zero' := LawfulRCOps.re_zero
        map_add' := LawfulRCOps.re_add }
    im :=
      { toFun := fun z => toReal (RCOps.im (R := R) z)
        map_zero' := LawfulRCOps.im_zero
        map_add' := LawfulRCOps.im_add }
    I := RCOps.I (R := R) (K := R)
    I_re_ax := LawfulRCOps.I_re
    I_mul_I_ax := LawfulRCOps.I_mul_I
    re_add_im_ax := by
      intro z
      change (ToReal.ofReal (toReal (RCOps.re (R := R) z)) : R) +
          ToReal.ofReal (toReal (RCOps.im (R := R) z)) * RCOps.I (R := R) (K := R) = z
      have h0 : (ToReal.ofReal 0 : R) = 0 := by
        apply LawfulROps.toReal_injective
        rw [LawfulROps.toReal_ofReal, LawfulROps.toReal_zero]
      rw [LawfulROps.re_eq, LawfulROps.im_eq_zero,
        show RCOps.I (R := R) (K := R) = 0 from ROps.I_eq_zero,
        LawfulROps.ofReal_toReal, h0]
      simp
    ofReal_re_ax := by
      intro r
      change toReal (RCOps.re (R := R) (ToReal.ofReal r : R)) = r
      rw [LawfulROps.re_eq, LawfulROps.toReal_ofReal]
    ofReal_im_ax := by
      intro r
      change toReal (RCOps.im (R := R) (ToReal.ofReal r : R)) = 0
      rw [LawfulROps.im_eq_zero]
    mul_re_ax := LawfulRCOps.mul_re
    mul_im_ax := LawfulRCOps.mul_im
    conj_re_ax := LawfulRCOps.conj_re
    conj_im_ax := LawfulRCOps.conj_im
    conj_I_ax := LawfulRCOps.conj_I
    norm_sq_eq_def_ax := LawfulRCOps.rnorm_sq_eq_def
    mul_im_I_ax := LawfulRCOps.mul_im_I
    toPartialOrder := partialOrderOfRCOps (R := R) (K := R)
    le_iff_re_im := LawfulRCOps.le_iff_re_im
    toDecidableEq := Classical.decEq R }

noncomputable example {R : Type u} [ROps R] [ToReal R] [LawfulROps R] : RCLike R :=
  inferRCLike R

-- `inferRCLike ℝ` is not Mathlib's `RCLike ℝ` (its `ℝ`-action is `ToReal.ofReal`, which is
-- `Function.invFun`), but its norm, field and real part are.
example : (inferRCLike ℝ).toNorm = (inferInstance : RCLike ℝ).toNorm := by
  with_reducible_and_instances rfl

example : (inferRCLike ℝ).toField = (inferInstance : RCLike ℝ).toField := by
  with_reducible_and_instances rfl

example : (inferRCLike ℝ).re = (inferInstance : RCLike ℝ).re := by
  with_reducible_and_instances rfl

end NumLean
