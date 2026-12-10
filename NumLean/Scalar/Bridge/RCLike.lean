/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Algebra.Bridge.Field
public import NumLean.Algebra.Bridge.Normed
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.RCOpsLemmas
public import NumLean.Scalar.ROps
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Scalar.ScalarOf

/-!
# Mathlib bridge for the scalar classes

Tier 2. Connects Mathlib's `RCLike` with `RCOps` and `LawfulRCOps` of `NumLean/Scalar/RCOps.lean`:
the priority-50 instances `instRCOpsOfRCLike` and `instLawfulRCOpsOfRCLike`, with the translations
`complexToRCLike` and `rclikeToComplex`. In the other direction the scoped
`Bridge.instStarRingOfRCOps`, `Bridge.instCompleteSpaceOfRCOps` and
`Bridge.instDenselyNormedFieldOfRCOps`, and `rclikeOfRCOps`, which builds `RCLike K` from the ops of
a lawful real scalar `R` and a lawful scalar `K` over it. `instLawfulAlgebraOpsOfLawfulROps` makes
a lawful real scalar a normed algebra over itself.

The instances of `ℝ` and `ℂ` are in `NumLean/Scalar/Real.lean`, the lemmas on them in
`NumLean/Scalar/RealLemmas.lean`.
-/

@[expose] public section

namespace NumLean

section RCLikeBridge

variable {K : Type v} [inst : RCLike K]

noncomputable def complexToRCLike (z : ℂ) : K :=
  (algebraMap ℝ K) z.re + (algebraMap ℝ K) z.im * RCLike.I

noncomputable def rclikeToComplex (z : K) : ℂ where
  re := RCLike.re z
  im := RCLike.im z

@[hierarchy_graph]
noncomputable instance (priority := 50) instRCOpsOfRCLike : RCOps ℝ K where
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
  clog z := complexToRCLike (Complex.log (rclikeToComplex z))
  csqrt z := complexToRCLike (complexSqrt (rclikeToComplex z))
  ctan z := complexToRCLike (Complex.tan (rclikeToComplex z))
  csinh z := complexToRCLike (Complex.sinh (rclikeToComplex z))
  ccosh z := complexToRCLike (Complex.cosh (rclikeToComplex z))
  ctanh z := complexToRCLike (Complex.tanh (rclikeToComplex z))
  cabs z := ‖rclikeToComplex z‖
  carg z := Complex.arg (rclikeToComplex z)
  re_make a b := by simp
  make_re_im := RCLike.re_add_im_ax

/-- `RCOps.ofComplex` on an `RCLike` type is `complexToRCLike`: `ToReal.ofReal` is the identity
on `ℝ`. -/
theorem ofComplex_real_eq (z : ℂ) :
    RCOps.ofComplex (R := ℝ) (K := K) z = complexToRCLike z :=
  rfl

@[hierarchy_graph]
noncomputable instance (priority := 50) instLawfulRCOpsOfRCLike : LawfulRCOps K where
  toReal_zero := rfl
  toReal_add _ _ := rfl
  toReal_neg _ := rfl
  le_refl := RCLike.toPartialOrder.le_refl
  le_trans := RCLike.toPartialOrder.le_trans
  lt_iff_le_not_ge := RCLike.toPartialOrder.lt_iff_le_not_ge
  le_antisymm := RCLike.toPartialOrder.le_antisymm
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
  re_add_im_algebraMap := inst.re_add_im_ax
  re_zero := map_zero RCLike.re
  re_add := map_add RCLike.re
  im_zero := map_zero RCLike.im
  im_add := map_add RCLike.im
  ofReal_re_algebraMap := inst.ofReal_re_ax
  ofReal_im_algebraMap := inst.ofReal_im_ax
  conj_re := RCLike.conj_re
  toComplex_mul z w := Complex.ext (by rw [Complex.mul_re]; exact inst.mul_re_ax z w)
    (by rw [Complex.mul_im]; exact inst.mul_im_ax z w)
  star_star := star_star
  star_mul := star_mul
  star_add := StarRing.star_add
  conj_im := inst.conj_im_ax
  conj_I := inst.conj_I_ax
  rnorm_sq_eq_def z := by
    have h := inst.norm_sq_eq_def_ax z
    rw [← sq, ← sq] at h
    exact h
  mul_im_I := inst.mul_im_I_ax
  le_iff_re_im := inst.le_iff_re_im
  cexp_eq_ofComplex _ := (ofComplex_real_eq _).symm
  csin_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ccos_eq_ofComplex _ := (ofComplex_real_eq _).symm
  cpow_eq_ofComplex _ _ := (ofComplex_real_eq _).symm
  clog_eq_ofComplex _ := (ofComplex_real_eq _).symm
  csqrt_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ctan_eq_ofComplex _ := (ofComplex_real_eq _).symm
  csinh_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ccosh_eq_ofComplex _ := (ofComplex_real_eq _).symm
  ctanh_eq_ofComplex _ := (ofComplex_real_eq _).symm
  cabs_eq _ := rfl
  carg_eq _ := rfl

end RCLikeBridge

@[reducible]
def partialOrderOfRCOps {R : Type u} {K : Type v} [FieldOps R] [RCOps R K] [ToReal R]
    [LawfulRCOps (R := R) K] : PartialOrder K where
  le := RCOps.le (R := R)
  lt := RCOps.lt (R := R)
  le_refl := LawfulRCOps.le_refl (R := R)
  le_trans := LawfulRCOps.le_trans (R := R)
  lt_iff_le_not_ge := LawfulRCOps.lt_iff_le_not_ge (R := R)
  le_antisymm := LawfulRCOps.le_antisymm (R := R)

namespace Bridge

/-- `LawfulRCOps.complete` is completeness of the bridged metric
`dist x y = toReal (rnorm (x - y))`. -/
theorem completeSpace_of_lawfulRCOps {R : Type u} {K : Type v} [FieldOps R] [RCOps R K] [ToReal R]
    [LawfulRCOps (R := R) K] : CompleteSpace K := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨a, ha⟩ := LawfulRCOps.complete (R := R) u fun ε hε => Metric.cauchySeq_iff.1 hu ε hε
  exact ⟨a, Metric.tendsto_atTop.2 ha⟩

section Instances

variable {K : Type v} [RCOps ℝ K] [LawfulRCOps K]

@[hierarchy_graph]
scoped instance (priority := 30) instStarRingOfRCOps : StarRing K where
  star_involutive := LawfulRCOps.star_star
  star_mul := LawfulRCOps.star_mul
  star_add := LawfulRCOps.star_add

@[hierarchy_graph]
scoped instance (priority := 30) instCompleteSpaceOfRCOps : CompleteSpace K :=
  completeSpace_of_lawfulRCOps (R := ℝ)

@[hierarchy_graph]
scoped instance (priority := 30) instDenselyNormedFieldOfRCOps : DenselyNormedField K where
  lt_norm_lt := LawfulRCOps.lt_rnorm_lt

end Instances

end Bridge

open scoped Bridge in
/-- A lawful real scalar is a normed algebra over itself: the action and `algebraMap` are `*` and
the identity (`LawfulROps.smul_eq_mul`, `LawfulROps.algebraMap_eq`), so the laws are the field and norm laws.
It gives `rclikeOfRCOps R` its algebra laws at `K := R`. -/
@[hierarchy_graph]
instance (priority := 50) instLawfulAlgebraOpsOfLawfulROps {R : Type u} [ROps R] [ToReal R]
    [LawfulROps R] : LawfulAlgebraOps R R where
  one_smul x := (LawfulROps.smul_eq_mul _ x).trans (one_mul x)
  mul_smul r s x := by
    change (AlgebraOps.toSMul (R := R) (A := R)).smul _ _ =
      (AlgebraOps.toSMul (R := R) (A := R)).smul _ ((AlgebraOps.toSMul (R := R) (A := R)).smul _ _)
    rw [LawfulROps.smul_eq_mul, LawfulROps.smul_eq_mul, LawfulROps.smul_eq_mul, mul_assoc]
  smul_zero r := (LawfulROps.smul_eq_mul r _).trans (mul_zero r)
  smul_add r x y := by
    change (AlgebraOps.toSMul (R := R) (A := R)).smul _ _ =
      (AlgebraOps.toSMul (R := R) (A := R)).smul _ _ +
        (AlgebraOps.toSMul (R := R) (A := R)).smul _ _
    rw [LawfulROps.smul_eq_mul, LawfulROps.smul_eq_mul, LawfulROps.smul_eq_mul, mul_add]
  add_smul r s x := by
    change (AlgebraOps.toSMul (R := R) (A := R)).smul _ _ =
      (AlgebraOps.toSMul (R := R) (A := R)).smul _ _ +
        (AlgebraOps.toSMul (R := R) (A := R)).smul _ _
    rw [LawfulROps.smul_eq_mul, LawfulROps.smul_eq_mul, LawfulROps.smul_eq_mul, add_mul]
  zero_smul x := (LawfulROps.smul_eq_mul _ x).trans (zero_mul x)
  algebraMap_zero := LawfulROps.algebraMap_eq 0
  algebraMap_one := LawfulROps.algebraMap_eq 1
  algebraMap_add r s := by rw [LawfulROps.algebraMap_eq, LawfulROps.algebraMap_eq, LawfulROps.algebraMap_eq]
  algebraMap_mul r s := by rw [LawfulROps.algebraMap_eq, LawfulROps.algebraMap_eq, LawfulROps.algebraMap_eq]
  smul_def r x := by
    change (AlgebraOps.toSMul (R := R) (A := R)).smul _ _ = _
    rw [LawfulROps.smul_eq_mul, LawfulROps.algebraMap_eq]
  smul_commutes r x := by rw [LawfulROps.algebraMap_eq, mul_comm]
  rnorm_smul_le r x := by
    change toReal (RNorm.rnorm ((AlgebraOps.toSMul (R := R) (A := R)).smul r x)) ≤ _
    rw [LawfulROps.smul_eq_mul, LawfulNormedFieldOps.rnorm_mul]

open scoped Bridge in
/-- The `RCLike` structure of a lawful real or complex scalar `K` over a lawful real scalar `R`,
built from its ops by the bridges (`Bridge.instNormedFieldOfOps` for the normed field). The
`ℝ`-action and `algebraMap ℝ K` go through `ToReal.ofReal : ℝ → R`, the inverse of the bijection
`toReal` (`LawfulROps.ofRealHom`), then `R`'s own: `r • x = (ToReal.ofReal r : R) • x`. At
`R := ℝ` `ToReal.ofReal` is the identity, so `rclikeOfRCOps ℝ` is Mathlib's `RCLike ℝ` at instance
transparency, and for a Mathlib `[RCLike K]` the norm, field and `re` come back (see
`Tests/Algebra/BridgeRoundTrip.lean`). `RCLike` has a `semiOutParam`, so this is not an instance.

It is `@[instance_reducible]`, not `@[reducible]`: patterns and matchers that unfold reducible
constants (Lean's `Sym` matcher) keep it folded, while instance transparency still unfolds it. -/
@[instance_reducible]
noncomputable def rclikeOfRCOps (K : Type v) {R : Type u} [ROps R] [ToReal R] [LawfulROps R]
    [RCOps R K] [LawfulRCOps K] [LawfulAlgebraOps R K] : RCLike K :=
  { Bridge.instNormedFieldOfOps (R := R) (K := K) with
    star_involutive := LawfulRCOps.star_star (R := R) (K := K)
    star_mul := LawfulRCOps.star_mul (R := R) (K := K)
    star_add := LawfulRCOps.star_add (R := R) (K := K)
    smul := fun r x => (AlgebraOps.toSMul (R := R) (A := K)).smul (ToReal.ofReal r) x
    algebraMap :=
      { toFun := fun r => AlgebraOps.algebraMap (R := R) (A := K) (ToReal.ofReal r)
        map_one' := by
          rw [show (ToReal.ofReal 1 : R) = 1 from map_one (LawfulROps.ofRealHom (R := R))]
          exact LawfulAlgebraOps.algebraMap_one
        map_mul' := fun r s => by
          rw [show (ToReal.ofReal (r * s) : R) = ToReal.ofReal r * ToReal.ofReal s from
            map_mul (LawfulROps.ofRealHom (R := R)) r s]
          exact LawfulAlgebraOps.algebraMap_mul _ _
        map_zero' := by
          rw [show (ToReal.ofReal 0 : R) = 0 from map_zero (LawfulROps.ofRealHom (R := R))]
          exact LawfulAlgebraOps.algebraMap_zero
        map_add' := fun r s => by
          rw [show (ToReal.ofReal (r + s) : R) = ToReal.ofReal r + ToReal.ofReal s from
            map_add (LawfulROps.ofRealHom (R := R)) r s]
          exact LawfulAlgebraOps.algebraMap_add _ _ }
    commutes' r x := LawfulAlgebraOps.smul_commutes (R := R) (A := K) (ToReal.ofReal r) x
    smul_def' r x := LawfulAlgebraOps.smul_def (R := R) (A := K) (ToReal.ofReal r) x
    norm_smul_le r x :=
      (LawfulAlgebraOps.rnorm_smul_le (RR := R) (RA := R) (ToReal.ofReal r) x).trans_eq
        (congrArg (· * toReal (RNorm.rnorm x)) (LawfulROps.rnorm_ofReal r))
    complete := (Bridge.completeSpace_of_lawfulRCOps (R := R) (K := K)).complete
    lt_norm_lt := LawfulRCOps.lt_rnorm_lt
    re :=
      { toFun := fun z => toReal (RCOps.re (R := R) z)
        map_zero' := LawfulRCOps.re_zero
        map_add' := LawfulRCOps.re_add }
    im :=
      { toFun := fun z => toReal (RCOps.im (R := R) z)
        map_zero' := LawfulRCOps.im_zero
        map_add' := LawfulRCOps.im_add }
    I := RCOps.I (R := R) (K := K)
    I_re_ax := LawfulRCOps.I_re (R := R) (K := K)
    I_mul_I_ax := LawfulRCOps.I_mul_I
    re_add_im_ax z := by
      change AlgebraOps.algebraMap (ToReal.ofReal (toReal (RCOps.re (R := R) z))) +
          AlgebraOps.algebraMap (ToReal.ofReal (toReal (RCOps.im (R := R) z))) *
            RCOps.I (R := R) = z
      rw [LawfulROps.ofReal_toReal, LawfulROps.ofReal_toReal]
      exact LawfulRCOps.re_add_im_algebraMap z
    ofReal_re_ax r := by
      change toReal (RCOps.re (AlgebraOps.algebraMap (ToReal.ofReal r : R) : K)) = r
      rw [LawfulRCOps.ofReal_re_algebraMap, LawfulROps.toReal_ofReal]
    ofReal_im_ax r := LawfulRCOps.ofReal_im_algebraMap (K := K) (ToReal.ofReal r : R)
    mul_re_ax z w := LawfulRCOps.mul_re (R := R) (K := K) z w
    mul_im_ax z w := LawfulRCOps.mul_im (R := R) (K := K) z w
    conj_re_ax z := LawfulRCOps.conj_re (R := R) (K := K) z
    conj_im_ax z := LawfulRCOps.conj_im (R := R) (K := K) z
    conj_I_ax := LawfulRCOps.conj_I
    norm_sq_eq_def_ax z := by
      have h := LawfulRCOps.rnorm_sq_eq_def (R := R) (K := K) z
      rw [sq (toReal (RCOps.re z)), sq (toReal (RCOps.im z))] at h
      exact h
    mul_im_I_ax z := LawfulRCOps.mul_im_I (R := R) (K := K) z
    toPartialOrder := partialOrderOfRCOps (R := R) (K := K)
    le_iff_re_im := LawfulRCOps.le_iff_re_im
    toDecidableEq := Classical.decEq K }

end NumLean
