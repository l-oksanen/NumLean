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

@[hierarchy_graph]
noncomputable instance (priority := 50) instLawfulDataRCOpsOfRCLike {K : Type v}
    [inst : RCLike K] : LawfulDataRCOps (R := ℝ) K where
  requiv := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
  decEq := inferInstance
  reHom z := RCLike.re z
  imHom z := RCLike.im z

/-- On an `RCLike` type the NumLean norm is the Mathlib norm, definitionally. -/
theorem norm_eq_requiv_rnorm_of_rclike {K : Type v} [RCLike K] (x : K) :
    ‖x‖ = LawfulDataRNorm.requiv (E := K) (RNorm.rnorm (R := ℝ) x) :=
  rfl

@[hierarchy_graph]
noncomputable instance (priority := 50) instLawfulRCOpsOfRCLike {K : Type v}
    [inst : RCLike K] : LawfulRCOps K where
  le_refl := RCLike.toPartialOrder.le_refl
  le_trans := RCLike.toPartialOrder.le_trans
  lt_iff_le_not_ge := RCLike.toPartialOrder.lt_iff_le_not_ge
  le_antisymm := RCLike.toPartialOrder.le_antisymm
  reHom_apply _ := rfl
  imHom_apply _ := rfl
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
  cexp_eq_ofComplex := by intro z; rfl
  csin_eq_ofComplex := by intro z; rfl
  ccos_eq_ofComplex := by intro z; rfl
  cpow_eq_ofComplex := by intro z w; rfl
  machinePrec_nonneg := le_refl _
  clog_eq_ofComplex _ := rfl
  csqrt_eq_ofComplex _ := rfl
  ctan_eq_ofComplex _ := rfl
  csinh_eq_ofComplex _ := rfl
  ccosh_eq_ofComplex _ := rfl
  ctanh_eq_ofComplex _ := rfl
  cabs_eq _ := rfl
  carg_eq _ := rfl

@[reducible]
def partialOrderOfRCOps {R : Type u} {K : Type v} [RCOps R K] [Zero R]
    [LawfulDataRCOps (R := R) K] [LawfulRCOps (R := R) K] : PartialOrder K where
  le := RCOps.le (R := R)
  lt := RCOps.lt (R := R)
  le_refl := LawfulRCOps.le_refl (R := R)
  le_trans := LawfulRCOps.le_trans (R := R)
  lt_iff_le_not_ge := LawfulRCOps.lt_iff_le_not_ge (R := R)
  le_antisymm := LawfulRCOps.le_antisymm (R := R)

@[hierarchy_graph]
noncomputable instance (priority := 50) instLawfulRCLikeOpsOfRCLike {K : Type v}
    [inst : RCLike K] : LawfulRCLikeOps K where
  re_apply _ := rfl
  im_apply _ := rfl
  re_add_im_algebraMap_real := inst.re_add_im_ax
  ofReal_re_algebraMap_real := inst.ofReal_re_ax
  ofReal_im_algebraMap_real := inst.ofReal_im_ax

namespace Bridge

@[hierarchy_graph]
scoped instance (priority := 30) instStarRingOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulDataRCOps (R := ℝ) K] [LawfulRCOps K] : StarRing K where
  star_involutive := LawfulRCOps.star_star
  star_mul := LawfulRCOps.star_mul
  star_add := LawfulRCOps.star_add

/-- `LawfulRCOps.complete` is completeness of the bridged metric
`dist x y = requiv (rnorm (x - y))`. -/
theorem completeSpace_of_lawfulRCOps {R : Type u} {K : Type v} [RCOps R K] [Zero R]
    [LawfulDataRCOps (R := R) K] [LawfulRCOps (R := R) K] : CompleteSpace K := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨a, ha⟩ := LawfulRCOps.complete (R := R) u fun ε hε => Metric.cauchySeq_iff.1 hu ε hε
  exact ⟨a, Metric.tendsto_atTop.2 ha⟩

@[hierarchy_graph]
scoped instance (priority := 30) instCompleteSpaceOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulDataRCOps (R := ℝ) K] [LawfulRCOps K] : CompleteSpace K :=
  completeSpace_of_lawfulRCOps (R := ℝ)

@[hierarchy_graph]
scoped instance (priority := 30) instDecidableEqOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulDataRCOps (R := ℝ) K] : DecidableEq K :=
  LawfulDataRCOps.decEq (R := ℝ) (K := K)

@[hierarchy_graph]
scoped instance (priority := 30) instDenselyNormedFieldOfRCOps {K : Type v} [RCOps ℝ K]
    [LawfulDataRCOps (R := ℝ) K] [LawfulRCOps K] : DenselyNormedField K where
  lt_norm_lt := LawfulRCOps.lt_rnorm_lt

end Bridge

open scoped Bridge in
@[reducible]
noncomputable def rclikeOfRCOps (K : Type v) [RCOps ℝ K]
    [LawfulDataRCOps (R := ℝ) K] [LawfulNormedAlgebraOps ℝ K]
    [LawfulRCLikeOps K] : RCLike K where
  algebraMap :=
    { toFun := NormedAlgebraOps.algebraMap (R := ℝ) (A := K)
      map_one' := LawfulNormedAlgebraOps.algebraMap_one
      map_mul' := LawfulNormedAlgebraOps.algebraMap_mul
      map_zero' := LawfulNormedAlgebraOps.algebraMap_zero
      map_add' := LawfulNormedAlgebraOps.algebraMap_add }
  commutes' := LawfulNormedAlgebraOps.smul_commutes
  smul_def' := LawfulNormedAlgebraOps.smul_def
  norm_smul_le := LawfulNormedAlgebraOps.rnorm_smul_le
  re :=
    { toFun := LawfulDataRCOps.reHom (R := ℝ)
      map_zero' := LawfulRCOps.re_zero
      map_add' := LawfulRCOps.re_add }
  im :=
    { toFun := LawfulDataRCOps.imHom (R := ℝ)
      map_zero' := LawfulRCOps.im_zero
      map_add' := LawfulRCOps.im_add }
  I := RCOps.I (R := ℝ) (K := K)
  I_re_ax := LawfulRCOps.I_re
  I_mul_I_ax := LawfulRCOps.I_mul_I
  re_add_im_ax := by
    intro z
    change NormedAlgebraOps.algebraMap (LawfulDataRCOps.reHom z) +
      NormedAlgebraOps.algebraMap (LawfulDataRCOps.imHom z) * RCOps.I = z
    exact LawfulRCLikeOps.re_add_im_algebraMap_real z
  ofReal_re_ax := by
    intro r
    change LawfulDataRCOps.reHom (NormedAlgebraOps.algebraMap r) = r
    exact LawfulRCLikeOps.ofReal_re_algebraMap_real r
  ofReal_im_ax := by
    intro r
    change LawfulDataRCOps.imHom (NormedAlgebraOps.algebraMap r) = 0
    exact LawfulRCLikeOps.ofReal_im_algebraMap_real r
  mul_re_ax := LawfulRCOps.mul_re
  mul_im_ax := LawfulRCOps.mul_im
  conj_re_ax := LawfulRCOps.conj_re
  conj_im_ax := LawfulRCOps.conj_im
  conj_I_ax := LawfulRCOps.conj_I
  norm_sq_eq_def_ax := LawfulRCOps.rnorm_sq_eq_def
  mul_im_I_ax := LawfulRCOps.mul_im_I
  toPartialOrder := partialOrderOfRCOps (R := ℝ) (K := K)
  le_iff_re_im := LawfulRCOps.le_iff_re_im
  toDecidableEq := inferInstance

-- Round trip: the metric is rebuilt from the norm (see `Bridge.instNormedAddCommGroupOfOps`), so
-- for an arbitrary `RCLike K` only the norm and the algebra come back definitionally; for `ℝ` the
-- whole structure does (below).
example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).toNorm = inst.toNorm :=
  rfl

example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).toField = inst.toField :=
  rfl

example {K : Type v} [inst : RCLike K] : (rclikeOfRCOps K).re = inst.re :=
  rfl

noncomputable instance (priority := 50) instROpsOfRCLikeReal : ROps ℝ where
  toRCOps := instRCOpsOfRCLike (K := ℝ)
  exp := Real.exp
  sin := Real.sin
  cos := Real.cos
  pow x y := x ^ y
  log := Real.log
  sqrt := Real.sqrt
  floor := Int.floor
  ceil := Int.ceil
  round := round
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

noncomputable instance (priority := 50) instLawfulDataROpsOfRCLikeReal :
    LawfulDataROps ℝ where
  toLawfulDataRCOps := instLawfulDataRCOpsOfRCLike (K := ℝ)

instance (priority := 50) instLawfulRCOpsOverOfRCLike {K : Type v} [RCLike K] :
    LawfulRCOpsOver ℝ K where
  requiv_eq _ := rfl

instance (priority := 50) instLawfulRNormOverOfNormedAddCommGroup {E : Type v}
    [NormedAddCommGroup E] : LawfulRNormOver ℝ E where
  requiv_eq _ := rfl

noncomputable instance (priority := 50) instLawfulROpsOfRCLikeReal :
    LawfulROps ℝ where
  toLawfulRCOps := instLawfulRCOpsOfRCLike (K := ℝ)
  algebraMap_eq_self _ := rfl
  rnorm_ofReal _ := rfl
  requiv_zero := rfl
  requiv_one := rfl
  requiv_add _ _ := rfl
  requiv_mul _ _ := rfl
  requiv_le _ _ := Iff.rfl
  re_eq _ := rfl
  im_eq_zero _ := rfl
  I_eq_zero := by
    change RCLike.I = 0
    exact RCLike.I_to_real
  make_eq_re := by
    intro x y
    change (algebraMap ℝ ℝ) x + (algebraMap ℝ ℝ) y * RCLike.I = x
    simp [RCLike.I_to_real]
  lt_iff_toReal_lt := by
    intro x y
    rfl
  exp_eq_ofReal _ := rfl
  sin_eq_ofReal _ := rfl
  cos_eq_ofReal _ := rfl
  pow_eq_ofReal _ _ := rfl
  log_eq_ofReal _ := rfl
  sqrt_eq_ofReal _ := rfl
  floor_eq_toReal _ := rfl
  ceil_eq_toReal _ := rfl
  round_eq_toReal _ := rfl
  acos_eq_ofReal _ := rfl
  asin_eq_ofReal _ := rfl
  atan_eq_ofReal _ := rfl
  atan2_eq_ofReal _ _ := rfl
  pi_eq_ofReal := rfl
  tan_eq_ofReal _ := rfl
  sinh_eq_ofReal _ := rfl
  cosh_eq_ofReal _ := rfl
  tanh_eq_ofReal _ := rfl
  asinh_eq_ofReal _ := rfl
  acosh_eq_ofReal _ := rfl
  atanh_eq_ofReal _ := rfl
  exp2_eq_ofReal _ := rfl
  log2_eq_ofReal _ := rfl
  log10_eq_ofReal _ := rfl
  cbrt_eq_ofReal _ := rfl
  toReal_abs _ := rfl
  toReal_max _ _ := rfl
  toReal_min _ _ := rfl
  isNaN_eq_false _ := rfl
  isFinite_eq_true _ := rfl
  isInf_eq_false _ := rfl

/-! The complex functions of the `ℝ` instance are the real parts of Mathlib's complex functions on
the real line, which are the real functions (also for negative arguments: `Real.log x = log |x|`
and `Real.sqrt x = 0` are the real parts of the principal branches). The float instances use the
real functions directly, NaN where those are. -/

theorem complexToRCLike_real (z : ℂ) : complexToRCLike (K := ℝ) z = z.re := by
  simp [complexToRCLike, RCLike.I_to_real]

theorem rclikeToComplex_real (x : ℝ) : rclikeToComplex x = (x : ℂ) := by
  apply Complex.ext <;> simp [rclikeToComplex]

namespace RCOps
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

example : rclikeOfRCOps ℝ = (inferInstance : RCLike ℝ) :=
  rfl

noncomputable example [ROps ℝ] [LawfulDataROps ℝ] [LawfulROps ℝ] : RCLike ℝ := by
  infer_instance


open scoped Bridge in
/-- The `RCLike` structure of a lawful real scalar, built from its ops by the bridges.

The `ℝ`-action is spelled `(requiv).invFun r * x` rather than `ROps.ofReal r * x`
(`= requiv.symm r * x`): `Equiv.symm` is not reducible, `Equiv.invFun` is a projection, so on `ℝ`
(literal `requiv := ⟨fun x => x, …⟩`) `inferRCLike ℝ` is Mathlib's `RCLike ℝ` at instance
transparency and instances stated over `inferRCLike R` apply at `ℝ`. -/
@[reducible]
noncomputable def inferRCLike (R : Type u) [ROps R] [LawfulDataROps R] [LawfulROps R] : RCLike R :=
  { Bridge.instNormedFieldOfOps (R := R) with
    star_involutive := LawfulRCOps.star_star (R := R) (K := R)
    star_mul := LawfulRCOps.star_mul (R := R) (K := R)
    star_add := LawfulRCOps.star_add (R := R) (K := R)
    smul := fun r x => (LawfulDataRNorm.requiv (E := R)).invFun r * x
    algebraMap :=
      { toFun := (LawfulDataRNorm.requiv (E := R)).invFun
        map_one' := by
          apply (LawfulDataRNorm.requiv (E := R)).injective
          simpa using (LawfulROps.requiv_one (R := R)).symm
        map_mul' := by
          intro x y
          apply (LawfulDataRNorm.requiv (E := R)).injective
          rw [LawfulROps.requiv_mul]
          simp
        map_zero' := by
          apply (LawfulDataRNorm.requiv (E := R)).injective
          simpa using (LawfulROps.requiv_zero (R := R)).symm
        map_add' := by
          intro x y
          apply (LawfulDataRNorm.requiv (E := R)).injective
          rw [LawfulROps.requiv_add]
          simp }
    commutes' := by
      intro r x
      exact mul_comm _ _
    smul_def' := by
      intro r x
      rfl
    norm_smul_le := by
      intro r x
      calc
        ‖ROps.ofReal (R := R) r * x‖ ≤ ‖ROps.ofReal (R := R) r‖ * ‖x‖ :=
          norm_mul_le _ _
        _ = ‖r‖ * ‖x‖ := congrArg (· * ‖x‖) (LawfulROps.rnorm_ofReal r)
    complete := (Bridge.completeSpace_of_lawfulRCOps (R := R) (K := R)).complete
    lt_norm_lt := LawfulRCOps.lt_rnorm_lt
    re :=
      { toFun := LawfulDataRCOps.reHom (R := R)
        map_zero' := LawfulRCOps.re_zero
        map_add' := LawfulRCOps.re_add }
    im :=
      { toFun := LawfulDataRCOps.imHom (R := R)
        map_zero' := LawfulRCOps.im_zero
        map_add' := LawfulRCOps.im_add }
    I := RCOps.I (R := R) (K := R)
    I_re_ax := LawfulRCOps.I_re
    I_mul_I_ax := LawfulRCOps.I_mul_I
    re_add_im_ax := by
      intro z
      change ROps.ofReal (LawfulDataRCOps.reHom (R := R) z) +
          ROps.ofReal (LawfulDataRCOps.imHom (R := R) z) * RCOps.I (R := R) (K := R) = z
      rw [LawfulROps.re_eq, LawfulROps.im_eq_zero, LawfulROps.I_eq_zero]
      simp [ROps.toReal, ROps.ofReal]
    ofReal_re_ax := by
      intro r
      change LawfulDataRCOps.reHom (R := R) (ROps.ofReal (R := R) r) = r
      rw [LawfulROps.re_eq]
      simp [ROps.toReal, ROps.ofReal]
    ofReal_im_ax := by
      intro r
      change LawfulDataRCOps.imHom (R := R) (ROps.ofReal (R := R) r) = 0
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
    toDecidableEq := LawfulDataRCOps.decEq (R := R) (K := R) }

noncomputable example {R : Type u} [ROps R] [LawfulDataROps R] [LawfulROps R] : RCLike R :=
  inferRCLike R

example : inferRCLike ℝ = (inferInstance : RCLike ℝ) := by
  with_reducible_and_instances rfl


end NumLean
