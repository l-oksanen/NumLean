/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.LanesBound
public import NumLean.Kernel.Complex.Lib.GemmFused
public import NumLean.Rounding.FusedLemmas

/-!
# The error of the complex sum of products by four fused sums

`Cx.fusedDot a b n` (`Complex/Lib/GemmFused.lean`) is `(P - Q, S + T)` with `P`, `Q`, `S`, `T` the sums of the
products of the parts of `a k` and `b k`, each a chain of fused multiply-adds (`Rounding.fmaSum`). Every chain
errs by `γ n Σ |products| + loopUnderflow u η n` (`Rounding.Lemmas.fmaSum_zero_error_le`), the last addition by
`u` of its exact value, so a part errs by `γ (n + 1)` times the sum of the absolute values of the products of the
part, plus `2 (1 + u)` times the underflow of one chain (`fused_part_error_le`): the bound of a part of a sum of
`n` unfused complex products, from which the bound of the norm is `norm_of_prod_parts`.

* `fusedDot_error_le`: **`‖fl(Σ aₖ bₖ) - Σ aₖ bₖ‖ ≤ √2 γ (n + 1) Σ ‖aₖ‖ ‖bₖ‖ + cdotAbsErr R n`** for the fused
  sums, the bound of `LawfulRoundingComplexTensorRingOps.tensorDot_error_le`;
* `isFinite_terms_of_fusedDot`: a finite fused sum has finite parts of its first `n` terms.

A single fused chain per part (`acc = fma(a_re, b_re, fma(-a_im, b_im, acc))`, `2 n` roundings per part) does not
satisfy that bound: its first-order error is `2 n u Σ (|a_re b_re| + |a_im b_im|)` per part.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx.Internal

open NumLean.Tensor NumLean.Rounding NumLean.LawfulRoundingROps

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable [ToReal R] [LawfulRoundingROps R]

/-- **A part of the fused sum**: `fl(x ± y)` for `x`, `y` within `γ n T + L` of `Sx`, `Sy` (with `|Sx| ≤ Tx`,
`|Sy| ≤ Ty`) is within `γ (n + 1) (Tx + Ty) + 2 (1 + u) L` of `Sx ± Sy`. -/
theorem fused_part_error_le {s x y : R} {sv Sx Sy Tx Ty L : ℝ} (n : ℕ)
    (hn : GammaValid (unitRoundoff R) (n + 1))
    (hx : |toReal x - Sx| ≤ gamma (unitRoundoff R) n * Tx + L)
    (hy : |toReal y - Sy| ≤ gamma (unitRoundoff R) n * Ty + L)
    (hSx : |Sx| ≤ Tx) (hSy : |Sy| ≤ Ty) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1)
    (hs : |toReal s - (toReal x + sg * toReal y)| ≤ unitRoundoff R * |toReal x + sg * toReal y|)
    (hsv : sv = Sx + sg * Sy) :
    |toReal s - sv| ≤ gamma (unitRoundoff R) (n + 1) * (Tx + Ty) + 2 * (1 + unitRoundoff R) * L := by
  have hu := unitRoundoff_nonneg (R := R)
  have hn0 : GammaValid (unitRoundoff R) n := hn.mono hu (Nat.le_succ n)
  have hγ := gamma_nonneg hu hn0
  have hstep := gamma_succ hu hn
  have hTx : 0 ≤ Tx := (abs_nonneg _).trans hSx
  have hTy : 0 ≤ Ty := (abs_nonneg _).trans hSy
  subst hsv
  -- the error of the exact combination of the two chains
  have hE : |(toReal x + sg * toReal y) - (Sx + sg * Sy)|
      ≤ gamma (unitRoundoff R) n * (Tx + Ty) + 2 * L := by
    have e : (toReal x + sg * toReal y) - (Sx + sg * Sy) = (toReal x - Sx) + sg * (toReal y - Sy) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
    rw [this, one_mul]
    nlinarith
  have hS : |Sx + sg * Sy| ≤ Tx + Ty := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
    rw [this, one_mul]
    linarith
  have hv : |toReal x + sg * toReal y| ≤ Tx + Ty + (gamma (unitRoundoff R) n * (Tx + Ty) + 2 * L) := by
    have := abs_sub_abs_le_abs_sub (toReal x + sg * toReal y) (Sx + sg * Sy)
    linarith
  have h1 : |toReal s - (Sx + sg * Sy)|
      ≤ |toReal s - (toReal x + sg * toReal y)| + |(toReal x + sg * toReal y) - (Sx + sg * Sy)| := by
    have := abs_sub_le (toReal s) (toReal x + sg * toReal y) (Sx + sg * Sy)
    linarith
  have h2 : unitRoundoff R * |toReal x + sg * toReal y|
      ≤ unitRoundoff R * (Tx + Ty + (gamma (unitRoundoff R) n * (Tx + Ty) + 2 * L)) :=
    mul_le_mul_of_nonneg_left hv hu
  -- `(1 + u) γ n + u ≤ γ (n + 1)`
  have h3 : (gamma (unitRoundoff R) n + unitRoundoff R + unitRoundoff R * gamma (unitRoundoff R) n) * (Tx + Ty)
      ≤ gamma (unitRoundoff R) (n + 1) * (Tx + Ty) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    nlinarith
  nlinarith

omit [LawfulRoundingROps R] in
/-- The underflow of `n` products added in two chains and combined: `2 (1 + u)` times the one of a chain. -/
theorem two_loopUnderflow (n : ℕ) :
    2 * (1 + unitRoundoff R) * loopUnderflow (unitRoundoff R) (underflowBound R) n
      = loopUnderflow (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) n := by
  unfold loopUnderflow
  ring

/-- A fused chain of the products of two sequences of reals, against the sum of the products of their values. -/
theorem fmaSum_part (f g : ℕ → R) (n : ℕ) (hfin : ROps.IsFinite (fmaSum f g 0 n))
    (hn : GammaValid (unitRoundoff R) n) :
    |toReal (fmaSum f g 0 n) - ∑ k ∈ Finset.range n, toReal (f k) * toReal (g k)|
      ≤ gamma (unitRoundoff R) n * ∑ k ∈ Finset.range n, |toReal (f k) * toReal (g k)|
        + loopUnderflow (unitRoundoff R) (underflowBound R) n :=
  Rounding.Lemmas.fmaSum_zero_error_le f g n hfin hn

/-- **The complex sum of `n` products by four fused sums**:
`‖fl(Σ aₖ bₖ) - Σ aₖ bₖ‖ ≤ √2 γ (n + 1) Σ ‖aₖ‖ ‖bₖ‖ + cdotAbsErr R n`, when it is finite. -/
theorem fusedDot_error_le (a b : ℕ → SmallTensor R h(2)) (n : ℕ) (hfin : Finite (fusedDot a b n))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    ‖toC (fusedDot a b n) - ∑ k ∈ Finset.range n, toC (a k) * toC (b k)‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (n + 1) * ∑ k ∈ Finset.range n, ‖toC (a k)‖ * ‖toC (b k)‖
        + cdotAbsErr R n := by
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  have hn1 : GammaValid (unitRoundoff R) (n + 1) := hn.mono hu (by omega)
  have hn0 : GammaValid (unitRoundoff R) n := hn.mono hu (by omega)
  have hn00 : GammaValid (unitRoundoff R) (n - 1) := hn.mono hu (by omega)
  obtain ⟨hre, him⟩ := hfin
  simp only [fusedDot, Lemmas.re_mk, Lemmas.im_mk] at hre him
  obtain ⟨hP, hQ⟩ := isFinite_sub hre
  obtain ⟨hS, hT⟩ := isFinite_add him
  have eP := fmaSum_part (fun k => re (a k)) (fun k => re (b k)) n hP hn0
  have eQ := fmaSum_part (fun k => im (a k)) (fun k => im (b k)) n hQ hn0
  have eS := fmaSum_part (fun k => re (a k)) (fun k => im (b k)) n hS hn0
  have eT := fmaSum_part (fun k => im (a k)) (fun k => re (b k)) n hT hn0
  have key := norm_of_prod_parts n false (fun e => a e.toNat) (fun e => b e.toNat) (toC (fusedDot a b n)) hn
    ?_ ?_
  · simpa only [Int.toNat_natCast, starIf_false] using key
  · simp only [Int.toNat_natCast, starIf_false, Complex.mul_re, toC_re, toC_im]
    rw [← two_loopUnderflow]
    simp only [fusedDot, Lemmas.re_mk]
    rw [Finset.sum_add_distrib]
    refine fused_part_error_le n hn1 eP eQ (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      (-1) (Or.inr rfl) ?_ ?_
    · have := sub_error_le hre
      simpa [sub_eq_add_neg] using this
    · rw [Finset.sum_sub_distrib]; ring
  · simp only [Int.toNat_natCast, starIf_false, Complex.mul_im, toC_re, toC_im]
    rw [← two_loopUnderflow]
    simp only [fusedDot, Lemmas.im_mk]
    rw [Finset.sum_add_distrib (f := fun i => |_|)]
    refine fused_part_error_le n hn1 eS eT (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      1 (Or.inl rfl) ?_ ?_
    · have := add_error_le him
      simpa using this
    · rw [one_mul, ← Finset.sum_add_distrib]

/-- **A finite fused sum has finite parts of its first `n` terms.** -/
theorem isFinite_terms_of_fusedDot (a b : ℕ → SmallTensor R h(2)) (n : ℕ) (hfin : Finite (fusedDot a b n)) :
    ∀ k < n, Finite (a k) ∧ Finite (b k) := by
  obtain ⟨hre, him⟩ := hfin
  simp only [fusedDot, Lemmas.re_mk, Lemmas.im_mk] at hre him
  obtain ⟨hP, hQ⟩ := isFinite_sub hre
  obtain ⟨_, hP⟩ := Rounding.Lemmas.isFinite_of_isFinite_fmaSum _ _ _ _ hP
  obtain ⟨_, hQ⟩ := Rounding.Lemmas.isFinite_of_isFinite_fmaSum _ _ _ _ hQ
  intro k hk
  exact ⟨⟨(hP k hk).1, (hQ k hk).1⟩, ⟨(hP k hk).2, (hQ k hk).2⟩⟩

end NumLean.KernelLang.Cx.Internal
