/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Scalar
public import NumLean.Mathlib.Analysis.SpecialFunctions.Sqrt
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Scalar.RCOpsLemmas

@[expose] public section

/-!
# Lemmas on the rounding laws of scalars

The lemmas derived from the laws of `NumLean/Rounding/Scalar.lean`: nonnegativity of `unitRoundoff`,
`underflowBound`, `γ`, the gemv underflow term and the complex constants; the bounds of `x ^ 2` and `x ^ 3`
(`npow_two_error_le`, `npow_three_error_le`, and the parts of a complex `z ^ 2`); the floor, cell-index and
square-root consequences of the rounding family; adding a zero is exact where every addition is
(`AddZeroExact.of_unitRoundoff_eq_zero`); the exact model (`LawfulROps`) has `u = η = 0`
(`LawfulROps.unitRoundoff_eq_zero`, …); the instance `LawfulROps.toLawfulRoundingROps`; and the
componentwise loops and conjugation of complex values (`LawfulRoundingRCOps.re_foldl_add`, …).
-/

namespace NumLean

universe u v

namespace LawfulRoundingROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulRoundingROps R]

theorem unitRoundoff_nonneg : 0 ≤ unitRoundoff R := isRoundingModel.u_nonneg

theorem underflowBound_nonneg : 0 ≤ underflowBound R := isRoundingModel.η_nonneg

/-- `γ_n` is nonnegative once `n u < 1`. -/
theorem gamma_nonneg {n : ℕ} (hn : Rounding.GammaValid (unitRoundoff R) n) :
    0 ≤ Rounding.gamma (unitRoundoff R) n :=
  Rounding.gamma_nonneg unitRoundoff_nonneg hn

/-- The underflow term of one `gemv`/`gemm` entry at `α = 1` over `N` terms is nonnegative once
`n u < 1` for an `n` with `N ≤ n + 1`. -/
theorem gemvUnderflow_nonneg {N n : ℕ} (hn : Rounding.GammaValid (unitRoundoff R) n)
    (hNn : N - 1 ≤ n) :
    0 ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1 :=
  Rounding.gemvUnderflow_nonneg unitRoundoff_nonneg underflowBound_nonneg zero_le_one
    (Rounding.GammaValid.mono unitRoundoff_nonneg hNn hn)

omit [LawfulRoundingROps R] in
theorem toReal_machinePrec :
    toReal (ROps.machinePrec (R := R)) = 2 * unitRoundoff R := by
  unfold unitRoundoff
  ring

theorem toReal_floor_le {x : R} (hx : ROps.IsFinite x) :
    toReal (ROps.floor x) ≤ toReal x := by
  rw [toReal_floor hx]
  exact Int.floor_le _

theorem toReal_lt_toReal_floor_add_one {x : R} (hx : ROps.IsFinite x) :
    toReal x < toReal (ROps.floor x) + 1 := by
  rw [toReal_floor hx]
  exact Int.lt_floor_add_one _

theorem toReal_sub_floor_nonneg {x : R} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    0 ≤ toReal (x - ROps.floor x) := by
  rw [toReal_sub_floor hx h0]
  linarith [Int.floor_le (toReal x)]

theorem toReal_sub_floor_lt_one {x : R} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    toReal (x - ROps.floor x) < 1 := by
  rw [toReal_sub_floor hx h0]
  linarith [Int.lt_floor_add_one (toReal x)]

/-- For finite `x` the computed cell index is the real one: the clamped `⌊toReal x⌋₊`. -/
theorem cellIndex_eq_clamp_floor {x : R} {n : ℕ} (hx : ROps.IsFinite x) :
    ROps.cellIndex x n = Fin.clamp ⌊toReal x⌋₊ n := by
  apply Fin.ext
  have h := cellIndex_eq (n := n) hx
  rw [Fin.val_clamp, ← Int.floor_toNat]
  omega

/-! ### Powers -/

/-- A finite square has a finite base. -/
theorem isFinite_npow_two {x : R} (h : ROps.IsFinite (x ^ 2)) : ROps.IsFinite x := by
  rw [npow_two] at h
  exact (isFinite_mul h).1

/-- A finite cube has a finite square (its first product) and a finite base. -/
theorem isFinite_npow_three {x : R} (h : ROps.IsFinite (x ^ 3)) : ROps.IsFinite (x ^ 2) ∧ ROps.IsFinite x := by
  rw [npow_three, ← npow_two] at h
  exact isFinite_mul h

/-- **Error of the square**: one rounding, `|fl(x ^ 2) - x ^ 2| ≤ u x ^ 2 + η`. -/
theorem npow_two_error_le {x : R} (h : ROps.IsFinite (x ^ 2)) :
    |toReal (x ^ 2) - toReal x ^ 2| ≤ unitRoundoff R * toReal x ^ 2 + underflowBound R := by
  rw [npow_two] at h ⊢
  simpa only [← pow_two, abs_sq] using mul_error_le h

/-- **Error of the cube**: two roundings, `|fl(x ^ 3) - x ^ 3| ≤ γ 2 |x| ^ 3 + ((1 + u) |x| + 1) η`. The underflow of
the square is multiplied by `x`. -/
theorem npow_three_error_le {x : R} (h : ROps.IsFinite (x ^ 3)) (hu2 : Rounding.GammaValid (unitRoundoff R) 2) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (x ^ 3) - toReal x ^ 3| ≤ Rounding.gamma u 2 * |toReal x| ^ 3 + ((1 + u) * |toReal x| + 1) * η := by
  intro u η
  have hu : 0 ≤ u := unitRoundoff_nonneg
  have h2 := npow_two_error_le (isFinite_npow_three h).1
  rw [npow_three, ← npow_two] at h ⊢
  have h3 := mul_error_le h
  have hγ := Rounding.one_add_pow_sub_one_le_gamma hu hu2
  set a := toReal x
  set p := toReal (x ^ 2)
  have ha : 0 ≤ |a| := abs_nonneg a
  have hp : |p| ≤ (1 + u) * a ^ 2 + η := by
    have := abs_le.mp h2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg a], by linarith⟩
  have e : |p * a - a ^ 3| ≤ (u * a ^ 2 + η) * |a| := by
    rw [show p * a - a ^ 3 = (p - a ^ 2) * a by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right h2 ha
  rw [abs_mul] at h3
  have h4 : u * (|p| * |a|) ≤ u * (((1 + u) * a ^ 2 + η) * |a|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp ha) hu
  have h5 : ((1 + u) ^ 2 - 1) * |a| ^ 3 ≤ Rounding.gamma u 2 * |a| ^ 3 :=
    mul_le_mul_of_nonneg_right hγ (by positivity)
  have h6 : |a| ^ 3 = a ^ 2 * |a| := by rw [pow_succ, sq_abs]
  calc |toReal (x ^ 2 * x) - a ^ 3| ≤ |toReal (x ^ 2 * x) - p * a| + |p * a - a ^ 3| := abs_sub_le _ _ _
    _ ≤ ((1 + u) ^ 2 - 1) * |a| ^ 3 + ((1 + u) * |a| + 1) * η := by rw [h6]; linarith
    _ ≤ _ := by linarith

/-- **Square root of a perturbed sum.** If the correctly rounded `√s` is finite and
`|s̃ - s₀| ≤ γ s₀ + D` (`s̃ = toReal s`), then
`|√̃s - √s₀| ≤ ((1 + u)(1 + 2 γ) - 1) √s₀ + (1 + u) √(2 D) + η`. It is the shared tail of the
bounds of `rnorm`, where `s` is the computed sum of squares and `s₀` the exact one. -/
theorem toReal_sqrt_sub_sqrt_le {s : R} {s₀ γ D : ℝ} (hs₀ : 0 ≤ s₀) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (hfin : ROps.IsFinite (ROps.sqrt s)) (h : |toReal s - s₀| ≤ γ * s₀ + D) :
    let u := unitRoundoff R
    let η := underflowBound R
    |toReal (ROps.sqrt s) - Real.sqrt s₀| ≤
      ((1 + u) * (1 + 2 * γ) - 1) * Real.sqrt s₀ + (1 + u) * Real.sqrt (2 * D) + η := by
  intro u η
  have hu : 0 ≤ u := unitRoundoff_nonneg
  have hsq := sqrt_error_le hfin
  have hp := Real.abs_sqrt_sub_sqrt_le_of_perturb _ s₀ _ _ hs₀ hγ hD h
  set E := 2 * γ * Real.sqrt s₀ + Real.sqrt (2 * D)
  set t := toReal s
  have hss : Real.sqrt t ≤ Real.sqrt s₀ + E := by
    have := (abs_le.mp hp).2; linarith
  have htri : |toReal (ROps.sqrt s) - Real.sqrt s₀|
      ≤ |toReal (ROps.sqrt s) - Real.sqrt t| + |Real.sqrt t - Real.sqrt s₀| :=
    abs_sub_le _ _ _
  have : u * Real.sqrt t ≤ u * (Real.sqrt s₀ + E) := mul_le_mul_of_nonneg_left hss hu
  nlinarith

end LawfulRoundingROps

/-- **Adding a zero is exact where every addition is**: a scalar with unit roundoff `0` (the exact
models). -/
theorem AddZeroExact.of_unitRoundoff_eq_zero {R : Type u} [ROps R] [ToReal R] [LawfulRoundingROps R]
    (hu : unitRoundoff R = 0) : AddZeroExact R := by
  intro a b h
  have e := LawfulRoundingROps.add_error_le h
  rw [hu, zero_mul] at e
  have e' : toReal (a + b) = toReal a + toReal b := by
    have := abs_nonpos_iff.mp e
    linarith
  exact ⟨fun h0 => by rw [e', h0, zero_add], fun h0 => by rw [e', h0, add_zero]⟩

namespace LawfulROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulROps R]

theorem unitRoundoff_eq_zero : unitRoundoff R = 0 := by
  rw [unitRoundoff, toReal_machinePrec, zero_div]

theorem underflowBound_eq_zero : underflowBound R = 0 := by
  rw [underflowBound, toReal_minSubnormal, zero_div]

open scoped Bridge in
/-- Decimal literals are exact in the exact model. -/
theorem toReal_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    toReal (OfScientific.ofScientific m s e : R) = scientificValue m s e := by
  rw [← ofScientific_eq_scientificValue, LawfulFieldOps.ofScientific_def]
  exact map_nnratCast (toRealHom (R := R)) _

/-- `Nat.cast` is exact in the exact model. -/
theorem toReal_natCast (n : ℕ) : toReal (n : R) = n := by
  induction n with
  | zero => rw [LawfulSemiringOps.natCast_zero (K := R), LawfulRCOps.toReal_zero (K := R)]; simp
  | succ n ih =>
    rw [LawfulSemiringOps.natCast_succ (K := R), LawfulRCOps.toReal_add (K := R), toReal_one_eq, ih]
    simp


/-- The order of `R` is the order of `ℝ` through `toReal`: from the componentwise order of
`LawfulRCOps` (`le_iff_re_im`) with `re x = x` and `im x = 0`. -/
private theorem order_iff_toReal_order (x y : R) :
    (x ≤ y ↔ toReal x ≤ toReal y) ∧ (x < y ↔ toReal x < toReal y) := by
  have hle : ∀ a b : R, a ≤ b ↔ toReal a ≤ toReal b := fun a b => by
    change RCOps.le a b ↔ _
    rw [LawfulRCOps.le_iff_re_im, re_eq, re_eq, im_eq_zero, im_eq_zero]
    simp
  refine ⟨hle x y, ?_⟩
  change RCOps.lt x y ↔ _
  rw [LawfulRCOps.lt_iff_le_not_ge]
  exact (and_congr (hle x y) (not_congr (hle y x))).trans lt_iff_le_not_ge.symm

end LawfulROps

/-- The exact model is a rounding model with `u = η = 0`: every law of `LawfulRoundingROps` is the
corresponding exact law of `LawfulROps`, every value is finite. -/
instance (priority := low) LawfulROps.toLawfulRoundingROps {R : Type u} [ROps R] [ToReal R]
    [LawfulROps R] : LawfulRoundingROps R where
  npow_two x := LawfulROps.toReal_injective (by rw [LawfulROps.toReal_mul, ← pow_two]; exact LawfulROps.toReal_pow x 2)
  npow_three x := LawfulROps.toReal_injective (by
    rw [LawfulROps.toReal_mul, LawfulROps.toReal_mul, ← pow_three']; exact LawfulROps.toReal_pow x 3)
  isRoundingModel :=
    { u_nonneg := LawfulROps.unitRoundoff_eq_zero.ge
      η_nonneg := LawfulROps.underflowBound_eq_zero.ge
      isFinite_add _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩
      isFinite_sub _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩
      isFinite_mul _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩
      add_error_le _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulRCOps.toReal_add (K := R)]
      sub_error_le _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.toReal_sub]
      mul_error_le _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
          LawfulROps.toReal_mul]
      div_error_le _ _ _ := by
        simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
          LawfulROps.toReal_div]
      toReal_zero := LawfulRCOps.toReal_zero (K := R)
      toReal_zero_add _ := by
        simp [LawfulRCOps.toReal_add (K := R), LawfulRCOps.toReal_zero (K := R)] }
  isFinite_sqrt _ := LawfulROps.isFinite _
  sqrt_error_le _ := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
      LawfulROps.toReal_sqrt]
  isFinite_fma _ := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _, LawfulROps.isFinite _⟩
  fma_error_le _ := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
      LawfulROps.toReal_fma]
  toReal_one := LawfulROps.toReal_one_eq
  isFinite_neg := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_neg _ := LawfulRCOps.toReal_neg (K := R) _
  star_eq := LawfulROps.star_eq
  isFinite_abs := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_abs _ := LawfulROps.toReal_abs _
  le_iff_toReal_le _ _ := (LawfulROps.order_iff_toReal_order _ _).1
  lt_iff_toReal_lt _ _ := (LawfulROps.order_iff_toReal_order _ _).2
  isFinite_max _ _ := LawfulROps.isFinite _
  toReal_max _ _ := LawfulROps.toReal_max _ _
  isFinite_min _ _ := LawfulROps.isFinite _
  toReal_min _ _ := LawfulROps.toReal_min _ _
  isFinite_floor := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_floor _ := LawfulROps.toReal_floor _
  isFinite_ceil := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_ceil _ := LawfulROps.toReal_ceil _
  isFinite_round := iff_of_true (LawfulROps.isFinite _) (LawfulROps.isFinite _)
  toReal_round _ := LawfulROps.toReal_round _
  toReal_sub_floor _ _ := by rw [LawfulROps.toReal_sub, LawfulROps.toReal_floor]
  floorInt_eq _ := LawfulROps.floorInt_eq _
  cellIndex_eq _ := LawfulROps.cellIndex_eq _ _
  cellIndex_of_isNaN h := by simp [LawfulROps.isNaN_eq_false] at h
  ofScientific_error_le _ := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero,
      LawfulROps.toReal_ofScientific]
  natCast_error_le _ := by
    rw [LawfulROps.toReal_natCast, LawfulROps.unitRoundoff_eq_zero,
      LawfulROps.underflowBound_eq_zero]
    simp
  isFinite_pi := LawfulROps.isFinite _
  pi_error_le := by
    simp [LawfulROps.unitRoundoff_eq_zero, LawfulROps.pi_eq_ofReal, LawfulROps.toReal_ofReal]

section Constants

variable {R : Type u} [ROps R] [ToReal R] [LawfulRoundingROps R]

theorem cmulRelErr_nonneg (hu2 : Rounding.GammaValid (unitRoundoff R) 2) : 0 ≤ cmulRelErr R :=
  mul_nonneg (Real.sqrt_nonneg _)
    (LawfulRoundingROps.gamma_nonneg hu2)

theorem cmulAbsErr_nonneg : 0 ≤ cmulAbsErr R := by
  have := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have := LawfulRoundingROps.underflowBound_nonneg (R := R)
  unfold cmulAbsErr
  positivity

theorem cdotAbsErr_nonneg {N : ℕ} (hn : Rounding.GammaValid (unitRoundoff R) (N - 1)) :
    0 ≤ cdotAbsErr R N := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have := LawfulRoundingROps.underflowBound_nonneg (R := R)
  exact mul_nonneg (Real.sqrt_nonneg _) (Rounding.loopUnderflow_nonneg hu (by positivity) hn)

end Constants

namespace LawfulRoundingRCOps

variable {R : Type u} {K : Type v} [ROps R] [ToReal R] [RCOps R K] [LawfulRoundingRCOps K]

/-- The real part of a loop from `0` is the loop of the real parts. -/
theorem re_foldl_add {α : Type*} (l : List α) (t : α → K) :
    RCOps.re (l.foldl (fun acc a => acc + t a) 0) =
      l.foldl (fun acc a => acc + RCOps.re (t a)) 0 := by
  have h := List.foldl_hom (RCOps.re : K → R) (g₁ := fun acc a => acc + t a)
    (g₂ := fun acc a => acc + RCOps.re (t a)) (l := l) (init := 0) fun x y => (re_add x (t y)).symm
  rw [re_zero] at h
  exact h.symm

/-- The imaginary part of a loop from `0` is the loop of the imaginary parts. -/
theorem im_foldl_add {α : Type*} (l : List α) (t : α → K) :
    RCOps.im (l.foldl (fun acc a => acc + t a) 0) =
      l.foldl (fun acc a => acc + RCOps.im (t a)) 0 := by
  have h := List.foldl_hom (RCOps.im : K → R) (g₁ := fun acc a => acc + t a)
    (g₂ := fun acc a => acc + RCOps.im (t a)) (l := l) (init := 0) fun x y => (im_add x (t y)).symm
  rw [im_zero] at h
  exact h.symm

/-- **Error of the real part of a square** `z ^ 2`, `z = a + b i`, against `a ^ 2 - b ^ 2`. -/
theorem re_npow_two_error_le (z : K) (h : ROps.IsFinite (RCOps.re (z ^ 2))) :
    let a := toReal (RCOps.re z)
    let b := toReal (RCOps.im z)
    let u := unitRoundoff R
    |toReal (RCOps.re (z ^ 2)) - (a ^ 2 - b ^ 2)| ≤
      Rounding.gamma u 2 * (a ^ 2 + b ^ 2) + 2 * (1 + u) * underflowBound R := by
  rw [npow_two] at h ⊢
  simpa only [← pow_two, abs_sq] using re_mul_error_le z z h

/-- **Error of the imaginary part of a square** `z ^ 2`, `z = a + b i`, against `2 a b`. -/
theorem im_npow_two_error_le (z : K) (h : ROps.IsFinite (RCOps.im (z ^ 2))) :
    let a := toReal (RCOps.re z)
    let b := toReal (RCOps.im z)
    let u := unitRoundoff R
    |toReal (RCOps.im (z ^ 2)) - 2 * a * b| ≤
      Rounding.gamma u 2 * (2 * |a * b|) + 2 * (1 + u) * underflowBound R := by
  intro a b u
  rw [npow_two] at h ⊢
  have e := im_mul_error_le z z h
  rw [mul_comm (toReal (RCOps.im z)) (toReal (RCOps.re z)), ← two_mul, ← two_mul] at e
  rw [mul_assoc]
  exact e

variable [LawfulRoundingROps R]

/-- A value with finite imaginary part represents its conjugate after `star`:
`(star z)~ = conj z̃` (`re_star`, `im_star`, exact negation). -/
theorem toComplex_star (z : K) (h : ROps.IsFinite (RCOps.im z)) :
    RCOps.toComplex (star z) = (starRingEnd ℂ) (RCOps.toComplex z) := by
  apply Complex.ext
  · simp [re_star]
  · simp [im_star, LawfulRoundingROps.toReal_neg h]

/-- A value with finite imaginary part represents its conditional conjugate: the operand of a
GEMM with conjugation flag `c` represents `starIf c z̃` (on `ℂ`, `star` is `conj`). -/
theorem toComplex_starIf (c : Bool) (z : K) (h : ROps.IsFinite (RCOps.im z)) :
    RCOps.toComplex (starIf c z) = starIf c (RCOps.toComplex z) := by
  cases c
  · rfl
  · simp only [starIf_true, toComplex_star z h, starRingEnd_apply]

end LawfulRoundingRCOps

end NumLean
