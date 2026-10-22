module

public import NumLean.Interfaces.Rounding.RCOpsNorm
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Complex loop sums from `0` (norm form)

The accumulation loops of the complex reference kernels, `l.foldl (fun acc a => acc + t a) 0` over
a complex scalar `K` (`RCOps R K`), act on the real and imaginary parts separately (`re_add`,
`im_add`), so each part is a real loop and the bounds of `NumLean/Mathlib/Rounding/Loop.lean` apply;
the norm bounds follow by Minkowski and Cauchy–Schwarz. Notation as in
`LawfulRoundingComplexTensorRingOps`: `z̃ := RCOps.toComplex z`, `u := unitRoundoff R`,
`η := underflowBound R`, `γ k := Rounding.gamma u k`, `μ := √2 * γ 2`,
`κ := √2 * (2 * (1 + u) * η)`, `N := l.length`.

* `re_foldl_add`, `im_foldl_add` (from any start: `re_foldl_add_init`, `im_foldl_add_init`): the
  parts of a loop are the loops of the parts;
* `toComplex_star`: `(star z)~ = conj z̃` when `im z` is finite;
* `norm_foldl_zero_add_error_le`: complex sum, `γ(N-1) Σ ‖t̃ₐ‖`;
* `norm_foldl_zero_add_mul_error_le` (prototype `Cx.cdot_err` without conjugation): product sum,
  `√2 γ(N+1) Σ ‖p̃ₐ‖ ‖q̃ₐ‖ + √2 (1 + γ(N-1)) N (2 (1 + u) η)`;
* `norm_foldl_zero_add_star_mul_error_le`: the same for `star xₐ * yₐ` against `Σ conj x̃ₐ ỹₐ`;
* `norm_affine_foldl_mul_error_le`: the `gemv`/`gemm` entry `α * (Σ pₐ qₐ) + β * y`.
-/

namespace NumLean.LawfulRoundingRCOps

open Rounding

universe u v w

variable {R : Type u} {K : Type v} [ROps R] [ToReal R] [RCOps R K] [LawfulRoundingROps R]
  [LawfulRoundingRCOps K] {α : Type w}

omit [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem toComplex_re (z : K) : (RCOps.toComplex z).re = toReal (RCOps.re z) := rfl
omit [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem toComplex_im (z : K) : (RCOps.toComplex z).im = toReal (RCOps.im z) := rfl

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
theorem re_foldl_add_init (l : List α) (t : α → K) (init : K) :
    RCOps.re (l.foldl (fun acc a => acc + t a) init) =
      l.foldl (fun acc a => acc + RCOps.re (t a)) (RCOps.re init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [ih, RCOps.re_add]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
theorem im_foldl_add_init (l : List α) (t : α → K) (init : K) :
    RCOps.im (l.foldl (fun acc a => acc + t a) init) =
      l.foldl (fun acc a => acc + RCOps.im (t a)) (RCOps.im init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [ih, RCOps.im_add]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The real part of a loop from `0` is the loop of the real parts. -/
theorem re_foldl_add (l : List α) (t : α → K) :
    RCOps.re (l.foldl (fun acc a => acc + t a) 0) = l.foldl (fun acc a => acc + RCOps.re (t a)) 0 := by
  rw [re_foldl_add_init, RCOps.re_zero]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The imaginary part of a loop from `0` is the loop of the imaginary parts. -/
theorem im_foldl_add (l : List α) (t : α → K) :
    RCOps.im (l.foldl (fun acc a => acc + t a) 0) = l.foldl (fun acc a => acc + RCOps.im (t a)) 0 := by
  rw [im_foldl_add_init, RCOps.im_zero]

omit [LawfulRoundingRCOps K] in
/-- **Complex loop sum**: `‖fl(Σ tₐ) - Σ t̃ₐ‖ ≤ γ(N-1) Σ ‖t̃ₐ‖` when the result is finite. -/
theorem norm_foldl_zero_add_error_le (l : List α) (t : α → K)
    (hre : ROps.IsFinite (RCOps.re (l.foldl (fun acc a => acc + t a) 0)))
    (him : ROps.IsFinite (RCOps.im (l.foldl (fun acc a => acc + t a) 0)))
    (hn : GammaValid (unitRoundoff R) (l.length - 1)) :
    ‖RCOps.toComplex (l.foldl (fun acc a => acc + t a) 0) -
        (l.map fun a => RCOps.toComplex (t a)).sum‖ ≤
      gamma (unitRoundoff R) (l.length - 1) * (l.map fun a => ‖RCOps.toComplex (t a)‖).sum := by
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hγ := gamma_nonneg hR.u_nonneg hn
  rw [re_foldl_add] at hre
  rw [im_foldl_add] at him
  have e1 := foldl_zero_add_error_le hR l (fun a => RCOps.re (t a)) hre hn
  have e2 := foldl_zero_add_error_le hR l (fun a => RCOps.im (t a)) him hn
  rw [← re_foldl_add] at e1
  rw [← im_foldl_add] at e2
  have hsre (f : α → ℂ) : (l.map f).sum.re = (l.map fun a => (f a).re).sum := by
    simpa [List.map_map, Function.comp_def] using map_list_sum Complex.reAddGroupHom (l.map f)
  have hsim (f : α → ℂ) : (l.map f).sum.im = (l.map fun a => (f a).im).sum := by
    simpa [List.map_map, Function.comp_def] using map_list_sum Complex.imAddGroupHom (l.map f)
  refine norm_le_mul_list_sum_norm_of_abs_le _ hγ l _ ?_ ?_
  · simpa [hsre, toComplex_re] using e1
  · simpa [hsim, toComplex_im] using e2

omit [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem sqrt_sq_add_sq_le {γ A B T : ℝ} (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAT : A ≤ T) (hBT : B ≤ T) :
    Real.sqrt ((γ * A) ^ 2 + (γ * B) ^ 2) ≤ Real.sqrt 2 * γ * T := by
  have hT : 0 ≤ T := hA.trans hAT
  have : (γ * A) ^ 2 + (γ * B) ^ 2 ≤ (Real.sqrt 2 * γ * T) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have := pow_le_pow_left₀ hA hAT 2
    have := pow_le_pow_left₀ hB hBT 2
    nlinarith [sq_nonneg γ]
  calc Real.sqrt _ ≤ Real.sqrt ((Real.sqrt 2 * γ * T) ^ 2) := Real.sqrt_le_sqrt this
    _ = _ := Real.sqrt_sq (by positivity)

/-- **Complex loop product sum** (prototype `Cx.cdot_err` without conjugation): for the terms
`p a * q a` and `(N + 2) u < 1`,
`‖fl(Σ pₐ qₐ) - Σ p̃ₐ q̃ₐ‖ ≤ √2 γ(N+1) Σ ‖p̃ₐ‖ ‖q̃ₐ‖ + √2 ((1 + γ(N-1)) N (2 (1 + u) η))`
when the result is finite. -/
theorem norm_foldl_zero_add_mul_error_le (l : List α) (p q : α → K)
    (hre : ROps.IsFinite (RCOps.re (l.foldl (fun acc a => acc + p a * q a) 0)))
    (him : ROps.IsFinite (RCOps.im (l.foldl (fun acc a => acc + p a * q a) 0)))
    (hn : GammaValid (unitRoundoff R) (l.length + 2)) :
    ‖RCOps.toComplex (l.foldl (fun acc a => acc + p a * q a) 0) -
        (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) (l.length + 1) *
          (l.map fun a => ‖RCOps.toComplex (p a)‖ * ‖RCOps.toComplex (q a)‖).sum +
        Real.sqrt 2 * ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
          (2 * (1 + unitRoundoff R) * underflowBound R)) := by
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hn1 : GammaValid (unitRoundoff R) (l.length + 1) :=
    GammaValid.mono hu (by omega) hn
  have hn0 : GammaValid (unitRoundoff R) (l.length - 1) :=
    GammaValid.mono hu (by omega) hn
  have hK : 0 ≤ 2 * (1 + unitRoundoff R) * underflowBound R := by positivity
  set a := fun i => toReal (RCOps.re (p i)) with ha
  set b := fun i => toReal (RCOps.im (p i)) with hb
  set c := fun i => toReal (RCOps.re (q i)) with hc
  set d := fun i => toReal (RCOps.im (q i)) with hd
  rw [re_foldl_add] at hre
  rw [im_foldl_add] at him
  -- real part
  have e1 := foldl_zero_add_error_le_of_gamma_two hR l (fun i => RCOps.re (p i * q i))
    (fun i => a i * c i - b i * d i) (fun i => |a i * c i| + |b i * d i|) _ hK
    (fun i _ => abs_sub _ _) (fun i _ hi => re_mul_error_le (p i) (q i) hi) hre hn
  -- imaginary part
  have e2 := foldl_zero_add_error_le_of_gamma_two hR l (fun i => RCOps.im (p i * q i))
    (fun i => a i * d i + b i * c i) (fun i => |a i * d i| + |b i * c i|) _ hK
    (fun i _ => abs_add_le _ _) (fun i _ hi => im_mul_error_le (p i) (q i) hi) him hn
  rw [← re_foldl_add] at e1
  rw [← im_foldl_add] at e2
  set T := (l.map fun i => ‖RCOps.toComplex (p i)‖ * ‖RCOps.toComplex (q i)‖).sum
  have hnorm : ∀ z : K, ‖RCOps.toComplex z‖ =
      Real.sqrt (toReal (RCOps.re z) ^ 2 + toReal (RCOps.im z) ^ 2) := fun z => by
    rw [Complex.norm_def, Complex.normSq_apply, toComplex_re, toComplex_im]; congr 1; ring
  have hT1 : (l.map fun i => |a i * c i| + |b i * d i|).sum ≤ T :=
    List.sum_le_sum fun i _ => by
      rw [hnorm, hnorm]; exact abs_add_abs_le_cnorm (a i) (b i) (c i) (d i)
  have hT2 : (l.map fun i => |a i * d i| + |b i * c i|).sum ≤ T :=
    List.sum_le_sum fun i _ => by
      rw [hnorm, hnorm, add_comm (toReal (RCOps.re (q i)) ^ 2)]
      exact abs_add_abs_le_cnorm (a i) (b i) (d i) (c i)
  have hγ := gamma_nonneg hu hn1
  have hP0 : 0 ≤ (l.map fun i => |a i * c i| + |b i * d i|).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      positivity
  have hQ0 : 0 ≤ (l.map fun i => |a i * d i| + |b i * c i|).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      positivity
  have hsre (f : α → ℂ) : (l.map f).sum.re = (l.map fun a => (f a).re).sum := by
    simpa [List.map_map, Function.comp_def] using map_list_sum Complex.reAddGroupHom (l.map f)
  have hsim (f : α → ℂ) : (l.map f).sum.im = (l.map fun a => (f a).im).sum := by
    simpa [List.map_map, Function.comp_def] using map_list_sum Complex.imAddGroupHom (l.map f)
  have hcn := cnorm_le (RCOps.toComplex (l.foldl (fun acc a => acc + p a * q a) 0) -
      (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum)
    (gamma (unitRoundoff R) (l.length + 1) * (l.map fun i => |a i * c i| + |b i * d i|).sum)
    (gamma (unitRoundoff R) (l.length + 1) * (l.map fun i => |a i * d i| + |b i * c i|).sum)
    ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
      (2 * (1 + unitRoundoff R) * underflowBound R))
    (by positivity) (by positivity) (by have := gamma_nonneg hu hn0; positivity)
    (by simpa [hsre, Complex.mul_re, toComplex_re, toComplex_im, loopUnderflow] using e1)
    (by simpa [hsim, Complex.mul_im, toComplex_re, toComplex_im, loopUnderflow] using e2)
  refine hcn.trans ?_
  gcongr
  exact sqrt_sq_add_sq_le hγ hP0 hQ0 hT1 hT2

omit [LawfulRoundingRCOps K] in
/-- A value with finite imaginary part represents its conjugate after `star`:
`(star z)~ = conj z̃` (`re_star`, `im_star`, exact negation). -/
theorem toComplex_star [ComplexPairOps R K] (z : K) (h : ROps.IsFinite (RCOps.im z)) :
    RCOps.toComplex (star z) = (starRingEnd ℂ) (RCOps.toComplex z) := by
  apply Complex.ext
  · simp [toComplex_re, RCOps.re_star]
  · simp [toComplex_im, ComplexPairOps.im_star, LawfulRoundingROps.neg_exact h]

/-- A term `star x * y` with a finite real or imaginary part has `im x` finite. -/
private theorem isFinite_im_of_star_mul [ComplexPairOps R K] (x y : K)
    (h : ROps.IsFinite (RCOps.re (star x * y)) ∨
      ROps.IsFinite (RCOps.im (star x * y))) :
    ROps.IsFinite (RCOps.im x) := by
  have h' : ROps.IsFinite (RCOps.im (star x)) := by
    rcases h with h | h
    · exact (isFinite_of_isFinite_re_mul _ _ h).1.2
    · exact (isFinite_of_isFinite_im_mul _ _ h).1.2
  rwa [ComplexPairOps.im_star, LawfulRoundingROps.isFinite_neg] at h'

/-- **Complex loop dot product** (prototype `Cx.cdot_err`): for the terms `star xₐ * yₐ` and
`(N + 2) u < 1`,
`‖fl(Σ conj xₐ yₐ) - Σ conj x̃ₐ ỹₐ‖ ≤ √2 γ(N+1) Σ ‖x̃ₐ‖ ‖ỹₐ‖ + √2 ((1 + γ(N-1)) N (2 (1 + u) η))`
when the result is finite. -/
theorem norm_foldl_zero_add_star_mul_error_le [ComplexPairOps R K] (l : List α) (x y : α → K)
    (hre : ROps.IsFinite (RCOps.re (l.foldl (fun acc a => acc + star (x a) * y a) 0)))
    (him : ROps.IsFinite (RCOps.im (l.foldl (fun acc a => acc + star (x a) * y a) 0)))
    (hn : GammaValid (unitRoundoff R) (l.length + 2)) :
    ‖RCOps.toComplex (l.foldl (fun acc a => acc + star (x a) * y a) 0) -
        (l.map fun a => (starRingEnd ℂ) (RCOps.toComplex (x a)) * RCOps.toComplex (y a)).sum‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) (l.length + 1) *
          (l.map fun a => ‖RCOps.toComplex (x a)‖ * ‖RCOps.toComplex (y a)‖).sum +
        Real.sqrt 2 * ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
          (2 * (1 + unitRoundoff R) * underflowBound R)) := by
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hfin : ∀ a ∈ l, ROps.IsFinite (RCOps.im (x a)) := by
    rw [re_foldl_add] at hre
    intro a ha
    exact isFinite_im_of_star_mul _ _
      (.inl ((hR.isFinite_of_isFinite_foldl_add l _ 0 hre).2 a ha))
  have h := norm_foldl_zero_add_mul_error_le l (fun a => star (x a)) y hre him hn
  have e1 : (l.map fun a => RCOps.toComplex (star (x a)) * RCOps.toComplex (y a)).sum =
      (l.map fun a => (starRingEnd ℂ) (RCOps.toComplex (x a)) * RCOps.toComplex (y a)).sum :=
    congrArg List.sum (List.map_congr_left fun a ha => by rw [toComplex_star _ (hfin a ha)])
  have e2 : (l.map fun a => ‖RCOps.toComplex (star (x a))‖ * ‖RCOps.toComplex (y a)‖).sum =
      (l.map fun a => ‖RCOps.toComplex (x a)‖ * ‖RCOps.toComplex (y a)‖).sum :=
    congrArg List.sum (List.map_congr_left fun a ha => by
      rw [toComplex_star _ (hfin a ha), Complex.norm_conj])
  rwa [e1, e2] at h

/-- **`gemv`/`gemm` entry**: `α * (Σ pₐ qₐ) + β * y`, the sum a left-to-right loop from `0`, with
`(N + 2) u < 1`, when the result is finite:
`‖fl(…) - (α̃ Σ p̃ₐ q̃ₐ + β̃ ỹ)‖ ≤ ((1 + u)(1 + μ)(1 + √2 γ(N+1)) - 1) ‖α̃‖ Σ ‖p̃ₐ‖ ‖q̃ₐ‖
+ ((1 + u)(1 + μ) - 1) ‖β̃‖ ‖ỹ‖ + (1 + u)((1 + μ) ‖α̃‖ (√2 (1 + γ(N-1)) N (2 (1 + u) η)) + 2 κ)`. -/
theorem norm_affine_foldl_mul_error_le (l : List α) (p q : α → K) (al be y : K)
    (hre : ROps.IsFinite (RCOps.re (al * l.foldl (fun acc a => acc + p a * q a) 0 + be * y)))
    (him : ROps.IsFinite (RCOps.im (al * l.foldl (fun acc a => acc + p a * q a) 0 + be * y)))
    (hn : GammaValid (unitRoundoff R) (l.length + 2)) :
    ‖RCOps.toComplex (al * l.foldl (fun acc a => acc + p a * q a) 0 + be * y) -
        (RCOps.toComplex al * (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum +
          RCOps.toComplex be * RCOps.toComplex y)‖ ≤
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * gamma (unitRoundoff R) 2) *
            (1 + Real.sqrt 2 * gamma (unitRoundoff R) (l.length + 1)) - 1) *
          ‖RCOps.toComplex al‖ *
          (l.map fun a => ‖RCOps.toComplex (p a)‖ * ‖RCOps.toComplex (q a)‖).sum +
        ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * gamma (unitRoundoff R) 2) - 1) *
          ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ +
        (1 + unitRoundoff R) *
          ((1 + Real.sqrt 2 * gamma (unitRoundoff R) 2) * ‖RCOps.toComplex al‖ *
              (Real.sqrt 2 * ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
                (2 * (1 + unitRoundoff R) * underflowBound R))) +
            2 * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R))) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hu2 : GammaValid (unitRoundoff R) 2 := by
    have := GammaValid.mono hu (m := 2) (by omega) hn; simpa using this
  have hγ2 := gamma_nonneg hu (n := 2) (by simpa using hu2)
  set loop := l.foldl (fun acc a => acc + p a * q a) 0
  rw [RCOps.re_add] at hre
  rw [RCOps.im_add] at him
  have ⟨hre1, hre2⟩ := LawfulRoundingROps.isFinite_add hre
  have ⟨him1, him2⟩ := LawfulRoundingROps.isFinite_add him
  rw [← RCOps.re_add] at hre
  rw [← RCOps.im_add] at him
  have hloop := isFinite_of_isFinite_re_mul al loop hre1
  set S := (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum
  set T := (l.map fun a => ‖RCOps.toComplex (p a)‖ * ‖RCOps.toComplex (q a)‖).sum
  set μ := Real.sqrt 2 * gamma (unitRoundoff R) 2
  set κ := Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)
  set κN := Real.sqrt 2 * ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
    (2 * (1 + unitRoundoff R) * underflowBound R))
  set γ' := Real.sqrt 2 * gamma (unitRoundoff R) (l.length + 1)
  set E := γ' * T + κN
  have hST : ‖S‖ ≤ T := by
    have h := List.le_sum_of_subadditive (norm : ℂ → ℝ) norm_zero.le norm_add_le
      (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a))
    rw [List.map_map] at h
    refine h.trans (le_of_eq ?_)
    exact congrArg List.sum (List.map_congr_left fun a _ => norm_mul _ _)
  -- the loop
  have hD : ‖RCOps.toComplex loop - S‖ ≤ E :=
    norm_foldl_zero_add_mul_error_le l p q hloop.2.1 hloop.2.2 hn
  -- the two products
  have h1 := norm_mul_error_le_of_approx_right loop al S hD hre1 him1 hu2
  have h2 := norm_mul_error_le be y hre2 him2 hu2
  -- the addition
  have h3 := norm_add_error_le_of_approx (al * loop) (be * y)
    (RCOps.toComplex al * S) (RCOps.toComplex be * RCOps.toComplex y) hre him
  have h4 : ‖RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y‖ ≤
      ‖RCOps.toComplex al‖ * T + ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  refine h3.trans ?_
  have hμ : 0 ≤ μ := by positivity
  have hA := norm_nonneg (RCOps.toComplex al)
  have hB := norm_nonneg (RCOps.toComplex be)
  have hY := norm_nonneg (RCOps.toComplex y)
  have hT : 0 ≤ T := (norm_nonneg _).trans hST
  have hm1 : μ * ‖RCOps.toComplex al‖ * (‖S‖ + E) ≤ μ * ‖RCOps.toComplex al‖ * (T + E) := by
    gcongr
  have hm2 : unitRoundoff R * ‖RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y‖ ≤
      unitRoundoff R * (‖RCOps.toComplex al‖ * T + ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖) :=
    mul_le_mul_of_nonneg_left h4 hu
  have hm3 : (1 + unitRoundoff R) *
        (‖RCOps.toComplex (al * loop) - RCOps.toComplex al * S‖ +
          ‖RCOps.toComplex (be * y) - RCOps.toComplex be * RCOps.toComplex y‖) ≤
      (1 + unitRoundoff R) * (μ * ‖RCOps.toComplex al‖ * (T + E) + κ + ‖RCOps.toComplex al‖ * E +
        (μ * ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ + κ)) := by
    gcongr
    linarith
  refine (add_le_add hm3 hm2).trans (le_of_eq ?_)
  simp only [E]
  ring

end NumLean.LawfulRoundingRCOps
