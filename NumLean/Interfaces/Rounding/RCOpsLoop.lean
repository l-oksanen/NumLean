module

public import NumLean.Interfaces.Rounding.RCOpsNorm
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Complex loop sums from `0` (norm form)

The accumulation loops of the complex reference kernels, `l.foldl (fun acc a => acc + t a) 0` over
a complex scalar `K` (`RCOps R K`), act on the real and imaginary parts separately
(`RCOps.re_foldl_add`, `RCOps.im_foldl_add`), so each part is a real loop and the bounds of
`NumLean/Mathlib/Rounding/Loop.lean` apply; the norm bounds follow by Minkowski and Cauchy–Schwarz.
Notation as in `LawfulRoundingComplexTensorRingOps`: `z̃ := RCOps.toComplex z`,
`u := unitRoundoff R`, `γ := Rounding.gamma u`, `μ := cmulRelErr R`, `κ := cmulAbsErr R`,
`N := l.length`; the loop of products is `Rounding.dotLoop l p q`.

* `norm_foldl_zero_add_error_le`: complex sum, `γ(N-1) Σ ‖t̃ₐ‖`;
* `norm_foldl_zero_add_mul_error_le` (prototype `Cx.cdot_err` without conjugation): product loop,
  `√2 γ(N+1) Σ ‖p̃ₐ‖ ‖q̃ₐ‖ + cdotAbsErr R N`;
* `norm_foldl_zero_add_star_mul_error_le`: the same for `star xₐ * yₐ` against `Σ conj x̃ₐ ỹₐ`;
* `norm_affine_foldl_mul_error_le`: the `gemv`/`gemm` entry `α * (Σ pₐ qₐ) + β * y`.
-/

namespace NumLean.LawfulRoundingRCOps

open Rounding

universe u v w

variable {R : Type u} {K : Type v} [ROps R] [ToReal R] [RCOps R K] [LawfulRoundingROps R]
  [LawfulRoundingRCOps K] {α : Type w}

omit [LawfulRoundingRCOps K] in
/-- **Complex loop sum**: `‖fl(Σ tₐ) - Σ t̃ₐ‖ ≤ γ(N-1) Σ ‖t̃ₐ‖` when the result is finite. -/
theorem norm_foldl_zero_add_error_le (l : List α) (t : α → K)
    (hfin : RCOps.IsFinite (l.foldl (fun acc a => acc + t a) 0))
    (hn : GammaValid (unitRoundoff R) (l.length - 1)) :
    let N := l.length
    let γ := gamma (unitRoundoff R)
    ‖RCOps.toComplex (l.foldl (fun acc a => acc + t a) 0) -
        (l.map fun a => RCOps.toComplex (t a)).sum‖ ≤
      γ (N - 1) * (l.map fun a => ‖RCOps.toComplex (t a)‖).sum := by
  intro N γ
  obtain ⟨hre, him⟩ := hfin
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hγ := gamma_nonneg hR.u_nonneg hn
  rw [RCOps.re_foldl_add] at hre
  rw [RCOps.im_foldl_add] at him
  have e1 := foldl_zero_add_error_le hR l (fun a => RCOps.re (t a)) hre hn
  have e2 := foldl_zero_add_error_le hR l (fun a => RCOps.im (t a)) him hn
  rw [← RCOps.re_foldl_add] at e1
  rw [← RCOps.im_foldl_add] at e2
  have hsre (f : α → ℂ) : (l.map f).sum.re = (l.map fun a => (f a).re).sum := by
    simpa [List.map_map, Function.comp_def] using map_list_sum Complex.reAddGroupHom (l.map f)
  have hsim (f : α → ℂ) : (l.map f).sum.im = (l.map fun a => (f a).im).sum := by
    simpa [List.map_map, Function.comp_def] using map_list_sum Complex.imAddGroupHom (l.map f)
  refine Complex.norm_le_mul_list_sum_norm_of_abs_le _ hγ l _ ?_ ?_
  · simpa [hsre] using e1
  · simpa [hsim] using e2

/-- **Complex loop product sum** (prototype `Cx.cdot_err` without conjugation): for the terms
`p a * q a` and `(N + 2) u < 1`, `‖fl(Σ pₐ qₐ) - Σ p̃ₐ q̃ₐ‖ ≤ √2 γ(N+1) Σ ‖p̃ₐ‖ ‖q̃ₐ‖ + cdotAbsErr R N`
when the result is finite. -/
theorem norm_foldl_zero_add_mul_error_le (l : List α) (p q : α → K)
    (hfin : RCOps.IsFinite (dotLoop l p q)) (hn : GammaValid (unitRoundoff R) (l.length + 2)) :
    let N := l.length
    let γ := gamma (unitRoundoff R)
    let S := (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum
    let T := (l.map fun a => ‖RCOps.toComplex (p a)‖ * ‖RCOps.toComplex (q a)‖).sum
    ‖RCOps.toComplex (dotLoop l p q) - S‖ ≤ Real.sqrt 2 * γ (N + 1) * T + cdotAbsErr R N := by
  dsimp only
  unfold cdotAbsErr
  obtain ⟨hre, him⟩ := hfin
  dsimp only [dotLoop] at hre him ⊢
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
  rw [RCOps.re_foldl_add] at hre
  rw [RCOps.im_foldl_add] at him
  -- real part
  have e1 := foldl_zero_add_error_le_of_gamma_two hR l (fun i => RCOps.re (p i * q i))
    (fun i => a i * c i - b i * d i) (fun i => |a i * c i| + |b i * d i|) _ hK
    (fun i _ => abs_sub _ _) (fun i _ hi => re_mul_error_le (p i) (q i) hi) hre hn
  -- imaginary part
  have e2 := foldl_zero_add_error_le_of_gamma_two hR l (fun i => RCOps.im (p i * q i))
    (fun i => a i * d i + b i * c i) (fun i => |a i * d i| + |b i * c i|) _ hK
    (fun i _ => abs_add_le _ _) (fun i _ hi => im_mul_error_le (p i) (q i) hi) him hn
  rw [← RCOps.re_foldl_add] at e1
  rw [← RCOps.im_foldl_add] at e2
  set T := (l.map fun i => ‖RCOps.toComplex (p i)‖ * ‖RCOps.toComplex (q i)‖).sum
  have hT1 : (l.map fun i => |a i * c i| + |b i * d i|).sum ≤ T :=
    List.sum_le_sum fun i _ => Complex.abs_mul_add_abs_mul_le_norm_mul_norm (a i) (b i) (c i) (d i)
  have hT2 : (l.map fun i => |a i * d i| + |b i * c i|).sum ≤ T :=
    List.sum_le_sum fun i _ => by
      have hswap : ‖(⟨d i, c i⟩ : ℂ)‖ = ‖RCOps.toComplex (q i)‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, add_comm]
        rfl
      rw [← hswap]
      exact Complex.abs_mul_add_abs_mul_le_norm_mul_norm (a i) (b i) (d i) (c i)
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
  have hK0 : 0 ≤ (1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
      (2 * (1 + unitRoundoff R) * underflowBound R) := by
    have := gamma_nonneg hu hn0; positivity
  have hcn := Complex.norm_le_norm_add_norm_of_abs_le (RCOps.toComplex (l.foldl (fun acc a => acc + p a * q a) 0) -
      (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum)
    (gamma (unitRoundoff R) (l.length + 1) * (l.map fun i => |a i * c i| + |b i * d i|).sum)
    (gamma (unitRoundoff R) (l.length + 1) * (l.map fun i => |a i * d i| + |b i * c i|).sum)
    ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
      (2 * (1 + unitRoundoff R) * underflowBound R))
    ((1 + gamma (unitRoundoff R) (l.length - 1)) * l.length *
      (2 * (1 + unitRoundoff R) * underflowBound R))
    (by positivity) (by positivity) hK0 hK0
    (by simpa [hsre, Complex.mul_re, loopUnderflow] using e1)
    (by simpa [hsim, Complex.mul_im, loopUnderflow] using e2)
  refine hcn.trans ?_
  rw [Complex.norm_mk_self hK0, loopUnderflow]
  gcongr
  exact Complex.norm_mk_mul_le_sqrt_two_mul hγ hP0 hQ0 hT1 hT2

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
`(N + 2) u < 1`, `‖fl(Σ conj xₐ yₐ) - Σ conj x̃ₐ ỹₐ‖ ≤ √2 γ(N+1) Σ ‖x̃ₐ‖ ‖ỹₐ‖ + cdotAbsErr R N`
when the result is finite. -/
theorem norm_foldl_zero_add_star_mul_error_le [ComplexPairOps R K] (l : List α) (x y : α → K)
    (hfin : RCOps.IsFinite (dotLoop l (fun a => star (x a)) y))
    (hn : GammaValid (unitRoundoff R) (l.length + 2)) :
    let N := l.length
    let γ := gamma (unitRoundoff R)
    let S := (l.map fun a => (starRingEnd ℂ) (RCOps.toComplex (x a)) * RCOps.toComplex (y a)).sum
    let T := (l.map fun a => ‖RCOps.toComplex (x a)‖ * ‖RCOps.toComplex (y a)‖).sum
    ‖RCOps.toComplex (dotLoop l (fun a => star (x a)) y) - S‖ ≤
      Real.sqrt 2 * γ (N + 1) * T + cdotAbsErr R N := by
  intro N γ S T
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hfin_x : ∀ a ∈ l, ROps.IsFinite (RCOps.im (x a)) := by
    have hre := hfin.1
    dsimp only [dotLoop] at hre
    rw [RCOps.re_foldl_add] at hre
    intro a ha
    exact isFinite_im_of_star_mul _ _
      (.inl ((hR.isFinite_of_isFinite_foldl_add l _ 0 hre).2 a ha))
  have h := norm_foldl_zero_add_mul_error_le l (fun a => star (x a)) y hfin hn
  dsimp only at h
  have e1 : (l.map fun a => RCOps.toComplex (star (x a)) * RCOps.toComplex (y a)).sum = S :=
    congrArg List.sum (List.map_congr_left fun a ha => by rw [toComplex_star _ (hfin_x a ha)])
  have e2 : (l.map fun a => ‖RCOps.toComplex (star (x a))‖ * ‖RCOps.toComplex (y a)‖).sum = T :=
    congrArg List.sum (List.map_congr_left fun a ha => by
      rw [toComplex_star _ (hfin_x a ha), Complex.norm_conj])
  rwa [e1, e2] at h

/-- **`gemv`/`gemm` entry**: `α * (Σ pₐ qₐ) + β * y`, the sum the loop `dotLoop l p q`, with
`(N + 2) u < 1`, when the result is finite. The relative errors compose: `(1 + u)` for the final
addition, `(1 + μ)` for the products with `α`, `β`, and `1 + √2 γ(N+1)` for the loop. -/
theorem norm_affine_foldl_mul_error_le (l : List α) (p q : α → K) (al be y : K)
    (hfin : RCOps.IsFinite (al * dotLoop l p q + be * y))
    (hn : GammaValid (unitRoundoff R) (l.length + 2)) :
    let N := l.length
    let u := unitRoundoff R
    let γ := gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let S := (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a)).sum
    let T := (l.map fun a => ‖RCOps.toComplex (p a)‖ * ‖RCOps.toComplex (q a)‖).sum
    ‖RCOps.toComplex (al * dotLoop l p q + be * y) -
        (RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y)‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖RCOps.toComplex al‖ * T +
        ((1 + u) * (1 + μ) - 1) * ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ +
        (1 + u) * ((1 + μ) * ‖RCOps.toComplex al‖ * cdotAbsErr R N + 2 * κ) := by
  intro N u γ μ κ S T
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg
  have hu2 : GammaValid u 2 := GammaValid.mono hu (by omega) hn
  have hμ : 0 ≤ μ := cmulRelErr_nonneg hu2
  set loop := dotLoop l p q
  have hfin' := hfin
  obtain ⟨hre, him⟩ := hfin'
  rw [RCOps.re_add] at hre
  rw [RCOps.im_add] at him
  have ⟨hre1, hre2⟩ := LawfulRoundingROps.isFinite_add hre
  have ⟨him1, him2⟩ := LawfulRoundingROps.isFinite_add him
  have hloop := isFinite_of_isFinite_re_mul al loop hre1
  set E := Real.sqrt 2 * γ (N + 1) * T + cdotAbsErr R N
  have hST : ‖S‖ ≤ T := by
    have h := List.le_sum_of_subadditive (norm : ℂ → ℝ) norm_zero.le norm_add_le
      (l.map fun a => RCOps.toComplex (p a) * RCOps.toComplex (q a))
    rw [List.map_map] at h
    refine h.trans (le_of_eq ?_)
    exact congrArg List.sum (List.map_congr_left fun a _ => norm_mul _ _)
  -- the loop
  have hD : ‖RCOps.toComplex loop - S‖ ≤ E := norm_foldl_zero_add_mul_error_le l p q hloop.2 hn
  -- the two products
  have h1 : ‖RCOps.toComplex (al * loop) - RCOps.toComplex al * S‖ ≤
      μ * ‖RCOps.toComplex al‖ * (‖S‖ + E) + κ + ‖RCOps.toComplex al‖ * E :=
    norm_mul_error_le_of_approx_right loop al S hD ⟨hre1, him1⟩ hu2
  have h2 : ‖RCOps.toComplex (be * y) - RCOps.toComplex be * RCOps.toComplex y‖ ≤
      μ * ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ + κ :=
    norm_mul_error_le be y ⟨hre2, him2⟩ hu2
  -- the addition
  have h3 : ‖RCOps.toComplex (al * loop + be * y) -
        (RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y)‖ ≤
      (1 + u) * (‖RCOps.toComplex (al * loop) - RCOps.toComplex al * S‖ +
          ‖RCOps.toComplex (be * y) - RCOps.toComplex be * RCOps.toComplex y‖) +
        u * ‖RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y‖ :=
    norm_add_error_le_of_approx (al * loop) (be * y)
      (RCOps.toComplex al * S) (RCOps.toComplex be * RCOps.toComplex y) hfin
  have h4 : ‖RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y‖ ≤
      ‖RCOps.toComplex al‖ * T + ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  refine h3.trans ?_
  have hA := norm_nonneg (RCOps.toComplex al)
  have hm1 : μ * ‖RCOps.toComplex al‖ * (‖S‖ + E) ≤ μ * ‖RCOps.toComplex al‖ * (T + E) := by
    gcongr
  have hm2 : u * ‖RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y‖ ≤
      u * (‖RCOps.toComplex al‖ * T + ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖) :=
    mul_le_mul_of_nonneg_left h4 hu
  have hm3 : (1 + u) *
        (‖RCOps.toComplex (al * loop) - RCOps.toComplex al * S‖ +
          ‖RCOps.toComplex (be * y) - RCOps.toComplex be * RCOps.toComplex y‖) ≤
      (1 + u) * (μ * ‖RCOps.toComplex al‖ * (T + E) + κ + ‖RCOps.toComplex al‖ * E +
        (μ * ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ + κ)) := by
    gcongr
    linarith
  refine (add_le_add hm3 hm2).trans (le_of_eq ?_)
  simp only [E]
  ring

end NumLean.LawfulRoundingRCOps
