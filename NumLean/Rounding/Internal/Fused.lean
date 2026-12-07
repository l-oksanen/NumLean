/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.Kernels

@[expose] public section

/-!
# The real analysis of the fused folds

The steps of the bounds of `NumLean/Rounding/FusedLemmas.lean` as statements about real numbers: no
scalar type, only the errors of the operations as hypotheses.

* `fma_step_error_le`: one more fused term. If the accumulator `s` is within
  `γₙ (|c| + T) + loopUnderflow u η n` of `c + S` and `r` is `x + s` with one rounding, then `r` is
  within `γₙ₊₁ (|c| + T + |x|) + loopUnderflow u η (n + 1)` of `c + S + x`.
* `fma_affine_error_le`: the entry `α s + w` of `gemv`/`gemm` computed by one fused multiply-add from an
  accumulator `s` with the bound of a fused fold and a `w` with the error of one product.
* `mul_fused_error_le`: the entry `α s` computed by one product.
* `fma_scaled_error_le`: the entry `α s + β c` computed by the product `α s` and one fused multiply-add
  `fma β c (α s)`.
* `fma_mul_error_le`: the `ger` entry `fma (α x) y A`.
-/

namespace NumLean.Internal.Rounding

open NumLean.Rounding

variable {u η : ℝ}

/-- The underflow term of a fused fold grows by one term: `(1 + u) Lₙ + η ≤ Lₙ₊₁` with
`Lₙ = loopUnderflow u η n = (1 + γₙ₋₁) n η`. -/
theorem loopUnderflow_succ (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn : GammaValid u n) :
    (1 + u) * loopUnderflow u η n + η ≤ loopUnderflow u η (n + 1) := by
  unfold loopUnderflow
  rcases n with _ | m
  · simp
  · have hm : GammaValid u m := hn.mono hu (Nat.le_succ m)
    have hs := gamma_succ hu hn
    have hg := gamma_nonneg hu hn
    have hg' := gamma_nonneg hu hm
    simp only [Nat.add_sub_cancel]
    push_cast
    have hmη : (0 : ℝ) ≤ ((m : ℝ) + 1) * η := by positivity
    have h1 : ((1 + gamma u m) * (1 + u)) * (((m : ℝ) + 1) * η)
        ≤ (1 + gamma u (m + 1)) * (((m : ℝ) + 1) * η) :=
      mul_le_mul_of_nonneg_right (by linarith) hmη
    have h2 : 0 ≤ gamma u (m + 1) * η := mul_nonneg hg hη
    linarith

/-- **One more fused term.** `s` is the accumulator, within `γₙ (|c| + T) + Lₙ` of `c + S` (`c` the
initial value, `S` the exact sum of `n` terms, `|S| ≤ T`); `r` is `x + s` with one rounding and the
underflow error `η`. Then `r` is within `γₙ₊₁ (|c| + T + |x|) + Lₙ₊₁` of `c + S + x`, with
`Lₙ = loopUnderflow u η n`. -/
theorem fma_step_error_le (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn : GammaValid u (n + 1))
    {r s x c S T : ℝ} (hST : |S| ≤ T)
    (h1 : |r - (x + s)| ≤ u * |x + s| + η)
    (ih : |s - (c + S)| ≤ gamma u n * (|c| + T) + loopUnderflow u η n) :
    |r - (c + (S + x))| ≤ gamma u (n + 1) * (|c| + (T + |x|)) + loopUnderflow u η (n + 1) := by
  have hn0 : GammaValid u n := hn.mono hu (Nat.le_succ n)
  have hγ := gamma_nonneg hu hn0
  have hs := gamma_succ hu hn
  have hL := loopUnderflow_succ hu hη hn0
  set E := |s - (c + S)| with hE
  set B := |c| + (T + |x|) with hB
  have hB0 : 0 ≤ B := by
    have := abs_nonneg c; have := abs_nonneg x; have := abs_nonneg S
    linarith
  have hxs : |x + s| ≤ E + B := by
    have e : x + s = (s - (c + S)) + (c + (S + x)) := by ring
    have a1 := abs_add_le (s - (c + S)) (c + (S + x))
    have a2 := abs_add_le c (S + x)
    have a3 := abs_add_le S x
    rw [e]
    linarith
  have hr : |r - (c + (S + x))| ≤ |r - (x + s)| + E := by
    have := abs_sub_le r (x + s) (c + (S + x))
    have e : x + s - (c + (S + x)) = s - (c + S) := by ring
    rwa [e] at this
  have f1 : u * |x + s| ≤ u * (E + B) := mul_le_mul_of_nonneg_left hxs hu
  have f2 : (1 + u) * E ≤ (1 + u) * (gamma u n * (|c| + T) + loopUnderflow u η n) :=
    mul_le_mul_of_nonneg_left ih (by linarith)
  have f3 : (1 + u) * (gamma u n * (|c| + T)) ≤ (1 + u) * (gamma u n * B) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by have := abs_nonneg x; linarith) hγ) (by linarith)
  have f4 : ((1 + gamma u n) * (1 + u) - 1) * B ≤ gamma u (n + 1) * B :=
    mul_le_mul_of_nonneg_right hs hB0
  linarith

/-- **The `gemv`/`gemm` entry by one fused multiply-add.** `s` is the accumulator of a fused fold
of `N` terms, within `γ_N T + L_N` of `S` (`|S| ≤ T`, `L_N = loopUnderflow u η N`); `w` is `B` up to
the error `u |B| + η` of one product; `r` is `a s + w` with one rounding and the underflow error
`η`. Then `r` is within `γ_{N+2} (|a| T + |B|) + gemvUnderflow u η N |a|` of `a S + B`. -/
theorem fma_affine_error_le (hu : 0 ≤ u) (hη : 0 ≤ η) {N : ℕ} (hn : GammaValid u (N + 2))
    {r a s w S T B : ℝ} (hST : |S| ≤ T)
    (h1 : |r - (a * s + w)| ≤ u * |a * s + w| + η)
    (hw : |w - B| ≤ u * |B| + η)
    (hs : |s - S| ≤ gamma u N * T + loopUnderflow u η N) :
    |r - (a * S + B)| ≤ gamma u (N + 2) * (|a| * T + |B|) + gemvUnderflow u η N |a| := by
  have hn1 : GammaValid u (N + 1) := hn.mono hu (by omega)
  have hn0 : GammaValid u N := hn.mono hu (by omega)
  have hnp : GammaValid u (N - 1) := hn.mono hu (by omega)
  have hγ0 := gamma_nonneg hu hn0
  have hγp := gamma_nonneg hu hnp
  have hg1 := gamma_succ hu hn1
  have hg2 := gamma_add_two (k := N) hu hn
  have hmono : gamma u (N + 1) ≤ gamma u (N + 2) := gamma_mono hu (by omega) hn
  have hT : 0 ≤ T := (abs_nonneg S).trans hST
  set c := |a| with hc
  have hc0 : 0 ≤ c := abs_nonneg a
  have hB0 : 0 ≤ |B| := abs_nonneg B
  unfold gemvUnderflow
  unfold loopUnderflow at hs
  set g := gamma u (N - 1) with hg
  set L := (1 + g) * (N : ℝ) * η with hLdef
  have hL0 : 0 ≤ L := by positivity
  -- the error of the exact `a s + w`
  set D := c * |s - S| + |w - B| with hD
  have hin : |a * s + w - (a * S + B)| ≤ D := by
    have e : a * s + w - (a * S + B) = a * (s - S) + (w - B) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by rw [abs_mul])
  have hr : |r - (a * S + B)| ≤ |r - (a * s + w)| + D :=
    (abs_sub_le r (a * s + w) (a * S + B)).trans (by linarith)
  have hasw : |a * s + w| ≤ D + (c * T + |B|) := by
    have e : a * s + w = (a * s + w - (a * S + B)) + (a * S + B) := by ring
    have a1 := abs_add_le (a * s + w - (a * S + B)) (a * S + B)
    have a2 := abs_add_le (a * S) B
    have a3 : |a * S| ≤ c * T := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hST hc0
    rw [← e] at a1
    linarith
  have hDle : D ≤ c * (gamma u N * T + L) + (u * |B| + η) := by
    have := mul_le_mul_of_nonneg_left hs hc0
    linarith
  have f1 : u * |a * s + w| ≤ u * (D + (c * T + |B|)) := mul_le_mul_of_nonneg_left hasw hu
  have f2 : (1 + u) * D ≤ (1 + u) * (c * (gamma u N * T + L) + (u * |B| + η)) :=
    mul_le_mul_of_nonneg_left hDle (by linarith)
  -- the coefficient of `|a| T`
  have k1 : ((1 + gamma u N) * (1 + u) - 1) * (c * T) ≤ gamma u (N + 2) * (c * T) :=
    mul_le_mul_of_nonneg_right (hg1.trans hmono) (mul_nonneg hc0 hT)
  -- the coefficient of `|B|`
  have k2 : ((1 + u) ^ 2 - 1) * |B| ≤ gamma u (N + 2) * |B| := by
    refine mul_le_mul_of_nonneg_right ?_ hB0
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2) hγ0]
  -- the underflow term
  have k3 : (1 + u) * (c * L) + (2 + u) * η
      ≤ ((1 + u) ^ 2 * (1 + g) * c * N + 2 * (1 + u)) * η := by
    have e : (1 + u) ^ 2 * (1 + g) * c * N * η = (1 + u) ^ 2 * (c * L) := by rw [hLdef]; ring
    have : (1 + u) * (c * L) ≤ (1 + u) ^ 2 * (c * L) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc0 hL0)
      nlinarith
    nlinarith [mul_nonneg hu hη]
  linarith

/-- **The `gemv`/`gemm` entry without `β`, by one product.** `s` is the accumulator of a fused fold
of `N` terms, within `γ_N T + L_N` of `S` (`|S| ≤ T`); `r` is `a s` with the error of one product.
Then `r` is within `γ_{N+2} (|a| T) + gemvUnderflow u η N |a|` of `a S`. -/
theorem mul_fused_error_le (hu : 0 ≤ u) (hη : 0 ≤ η) {N : ℕ} (hn : GammaValid u (N + 2))
    {r a s S T : ℝ} (hST : |S| ≤ T)
    (h1 : |r - a * s| ≤ u * |a * s| + η)
    (hs : |s - S| ≤ gamma u N * T + loopUnderflow u η N) :
    |r - a * S| ≤ gamma u (N + 2) * (|a| * T) + gemvUnderflow u η N |a| := by
  have h := fma_affine_error_le (r := r) (a := a) (s := s) (w := 0) (B := 0) hu hη hn hST
    (by simpa using h1) (by simpa using hη) hs
  simpa using h

/-- **The `gemv`/`gemm` entry by a product and a fused multiply-add into the destination.** `s` is
the accumulator of a fused fold of `N` terms, within `γ_N T + L_N` of `S` (`|S| ≤ T`); `m` is `a s`
with the error of one product; `r` is `B + m` with one rounding and the underflow error `η` (`B` is
the exact `β c` inside `fma β c m`). Then `r` is within
`γ_{N+2} (|a| T + |B|) + gemvUnderflow u η N |a|` of `a S + B`. -/
theorem fma_scaled_error_le (hu : 0 ≤ u) (hη : 0 ≤ η) {N : ℕ} (hn : GammaValid u (N + 2))
    {r a s m S T B : ℝ} (hST : |S| ≤ T)
    (h1 : |r - (B + m)| ≤ u * |B + m| + η)
    (hm : |m - a * s| ≤ u * |a * s| + η)
    (hs : |s - S| ≤ gamma u N * T + loopUnderflow u η N) :
    |r - (a * S + B)| ≤ gamma u (N + 2) * (|a| * T + |B|) + gemvUnderflow u η N |a| := by
  have hn0 : GammaValid u N := hn.mono hu (by omega)
  have hnp : GammaValid u (N - 1) := hn.mono hu (by omega)
  have hγp := gamma_nonneg hu hnp
  have hg2 := gamma_add_two (k := N) hu hn
  have hle : u ≤ gamma u (N + 2) := le_gamma hu (by omega) hn
  have hT : 0 ≤ T := (abs_nonneg S).trans hST
  set c := |a| with hc
  have hc0 : 0 ≤ c := abs_nonneg a
  have hB0 : 0 ≤ |B| := abs_nonneg B
  unfold gemvUnderflow
  unfold loopUnderflow at hs
  set g := gamma u (N - 1) with hg
  set L := (1 + g) * (N : ℝ) * η with hLdef
  set E := |s - S| with hE
  -- the product `a s` and its error
  have has : |a * s| ≤ c * (E + T) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have := abs_add_le (s - S) S
    rw [sub_add_cancel] at this
    linarith
  set D := |m - a * S| with hD
  have hDle : D ≤ (1 + u) * (c * E) + u * (c * T) + η := by
    have a1 := abs_sub_le m (a * s) (a * S)
    have a2 : |a * s - a * S| = c * E := by rw [← mul_sub, abs_mul]
    have a3 := mul_le_mul_of_nonneg_left has hu
    rw [a2] at a1
    linarith
  have hr : |r - (a * S + B)| ≤ |r - (B + m)| + D := by
    have := abs_sub_le r (B + m) (a * S + B)
    have e : B + m - (a * S + B) = m - a * S := by ring
    rwa [e] at this
  have hBm : |B + m| ≤ |B| + (D + c * T) := by
    have e : B + m = B + ((m - a * S) + a * S) := by ring
    have a1 := abs_add_le B ((m - a * S) + a * S)
    have a2 := abs_add_le (m - a * S) (a * S)
    have a3 : |a * S| ≤ c * T := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hST hc0
    rw [← e] at a1
    linarith
  have f1 : u * |B + m| ≤ u * (|B| + (D + c * T)) := mul_le_mul_of_nonneg_left hBm hu
  have f2 : (1 + u) * D ≤ (1 + u) * ((1 + u) * (c * E) + u * (c * T) + η) :=
    mul_le_mul_of_nonneg_left hDle (by linarith)
  have f3 : (1 + u) ^ 2 * (c * E) ≤ (1 + u) ^ 2 * (c * (gamma u N * T + L)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hc0) (by positivity)
  have k1 : ((1 + u) ^ 2 * (1 + gamma u N) - 1) * (c * T) ≤ gamma u (N + 2) * (c * T) :=
    mul_le_mul_of_nonneg_right hg2 (mul_nonneg hc0 hT)
  have k2 : u * |B| ≤ gamma u (N + 2) * |B| := mul_le_mul_of_nonneg_right hle hB0
  have e : (1 + u) ^ 2 * (1 + g) * c * N * η = (1 + u) ^ 2 * (c * L) := by rw [hLdef]; ring
  have k3 : 0 ≤ u * η := mul_nonneg hu hη
  linarith

/-- **The `ger` entry by a product and a fused multiply-add.** `m` is `X` with the error of one
product (`X = α x`); `r` is `m Y + Z` with one rounding and the underflow error `η`. Then `r` is
within `γ₃ (|X Y| + |Z|) + (1 + u) ((1 + u) |Y| + 1) η` of `Z + X Y`, the bound of the unfused
`Z + α * x * y` (`IsRoundingModel.add_mul_mul_error_le`); two roundings give the sharper `γ₂`. -/
theorem fma_mul_error_le (hu : 0 ≤ u) (hη : 0 ≤ η) (hu3 : GammaValid u 3)
    {r m X Y Z : ℝ}
    (h1 : |r - (m * Y + Z)| ≤ u * |m * Y + Z| + η)
    (hm : |m - X| ≤ u * |X| + η) :
    |r - (Z + X * Y)| ≤ gamma u 3 * (|X * Y| + |Z|) + (1 + u) * ((1 + u) * |Y| + 1) * η := by
  have hc3 : (1 + u) ^ 3 - 1 ≤ gamma u 3 := one_add_pow_sub_one_le_gamma hu hu3
  have hu3' : u ≤ gamma u 3 := le_gamma hu (by norm_num) hu3
  set P := |X * Y| with hP
  have hP0 : 0 ≤ P := abs_nonneg _
  have hY0 : 0 ≤ |Y| := abs_nonneg Y
  have hZ0 : 0 ≤ |Z| := abs_nonneg Z
  set D := |m * Y - X * Y| with hD
  have hDle : D ≤ u * P + |Y| * η := by
    have e : m * Y - X * Y = (m - X) * Y := by ring
    have := mul_le_mul_of_nonneg_right hm hY0
    rw [hD, e, abs_mul, hP, abs_mul]
    linarith
  have hr : |r - (Z + X * Y)| ≤ |r - (m * Y + Z)| + D := by
    have := abs_sub_le r (m * Y + Z) (Z + X * Y)
    have e : m * Y + Z - (Z + X * Y) = m * Y - X * Y := by ring
    rwa [e] at this
  have hmY : |m * Y + Z| ≤ D + (P + |Z|) := by
    have e : m * Y + Z = (m * Y - X * Y) + (X * Y + Z) := by ring
    have a1 := abs_add_le (m * Y - X * Y) (X * Y + Z)
    have a2 := abs_add_le (X * Y) Z
    rw [← e] at a1
    linarith
  have f1 : u * |m * Y + Z| ≤ u * (D + (P + |Z|)) := mul_le_mul_of_nonneg_left hmY hu
  have f2 : (1 + u) * D ≤ (1 + u) * (u * P + |Y| * η) :=
    mul_le_mul_of_nonneg_left hDle (by linarith)
  have k1 : ((1 + u) ^ 2 - 1) * P ≤ gamma u 3 * P := by
    refine mul_le_mul_of_nonneg_right ?_ hP0
    nlinarith [mul_nonneg hu (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2)]
  have k2 : u * |Z| ≤ gamma u 3 * |Z| := mul_le_mul_of_nonneg_right hu3' hZ0
  have k3 : 0 ≤ u * (((1 + u) * |Y| + 1) * η) := by positivity
  linarith

end NumLean.Internal.Rounding
