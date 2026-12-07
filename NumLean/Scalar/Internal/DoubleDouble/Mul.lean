/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Internal.DoubleDouble.Add

/-!
# Proofs for double-double multiplication

`NumLean.Internal.DoubleDouble.mulF_spec` and `NumLean.Internal.DoubleDouble.mul_spec`, the proofs
behind `DoubleDouble.Lemmas.mulF_spec` and `DoubleDouble.Lemmas.mul_spec` of `NumLean/Scalar/DoubleDouble/Spec.lean`,
with the same statements. The ℝ bookkeeping is `Rounding.dwTimesFP3_bound_t` and `_e` for `mulF`,
and `Rounding.dwTimesDW3_bound_tl0`, `_tl1`, `_cl2`, `_cl3`, `_final` for `mul`, in
`NumLean/Mathlib/Rounding/DoubleWord.lean`.

The hypotheses are explicit and on the exact values:

* `hover : 2 |a y| ≤ maxFinite F`: the product, and the intermediate values up to the final sum
  `ch + cl3 ≈ a y (1 + O(u))`, cannot overflow;
* `hunder : a y = 0 ∨ productBound F ≤ |a y|`, where `productBound F = 2^(emin + 3 p - 1)` is the
  threshold from which the absolute underflow error `η` of the low-order FMA is at most
  `u³ |a y|`, and which implies that `twoProd` is exact (`exactProductBound F ≤ productBound F`).

The proof of `mulF_spec` needs no condition on the precision beyond `2 ≤ p`.
-/

@[expose] public section


open NumLean.DoubleDouble.Lemmas
namespace NumLean

open IEEEBinary

namespace Internal.DoubleDouble

open NumLean.DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The proof of `DoubleDouble.Lemmas.mulF_spec`. -/
theorem mulF_spec {x : DoubleDouble F} {y : F} (hx : x.IsNormalized) (hy : ROps.IsFinite y)
    (hover : 2 * |toReal x.hi * toReal y| ≤ maxFinite F)
    (hunder : toReal x.hi * toReal y = 0 ∨ productBound F ≤ |toReal x.hi * toReal y|) :
    let z := x.mulF y
    let u := unitRoundoff F
    z.IsNormalized ∧ |z.eval - x.eval * toReal y| ≤ 2 * u ^ 2 / (1 - u) ^ 2 * |x.eval * toReal y| := by
  dsimp only
  have hp2 := two_le_precision F
  have hu0 : 0 < unitRoundoff F := unitRoundoff_pos
  have hu4 : unitRoundoff F ≤ 1 / 4 :=
    unitRoundoff_le_one_div_four
  have hmax := maxFinite_nonneg (F := F)
  have hPmax : |toReal x.hi * toReal y| ≤ maxFinite F := by
    have := abs_nonneg (toReal x.hi * toReal y); linarith
  have hlo := hx.abs_lo_le
  have h3 : |toReal x.lo * toReal y| ≤ unitRoundoff F * |toReal x.hi * toReal y| := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlo (abs_nonneg _)
  obtain ⟨hchf, hcl1f, hsum, hcl1⟩ := twoProd_spec hx.1 hy hPmax
    (hunder.imp_right fun h => exactProductBound_le_productBound.trans h)
  unfold DoubleDouble.mulF
  dsimp only
  generalize (twoProd x.hi y).1 = ch at *
  generalize (twoProd x.hi y).2 = cl1 at *
  have hxy : x.eval * toReal y =
      toReal x.hi * toReal y + toReal x.lo * toReal y := by
    show (toReal x.hi + toReal x.lo) * toReal y = _
    ring
  -- the second FMA
  have hηle : underflowBound F ≤ unitRoundoff F ^ 3 * |toReal x.hi * toReal y| ∨
      toReal x.hi * toReal y = 0 := by
    rcases hunder with h0 | h1
    · exact Or.inr h0
    · left
      rw [underflowBound_eq_productBound]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rcases hunder with h0 | h1
  · -- everything is zero
    have hQ : |toReal x.hi * toReal y| = 0 := by rw [h0, abs_zero]
    have hch : toReal ch = 0 := by
      have h1 : |toReal cl1| = |toReal ch| := by
        have : toReal cl1 = -toReal ch := by linarith
        rw [this, abs_neg]
      have h2 : (1 - unitRoundoff F) * |toReal ch| ≤ 0 := by nlinarith [abs_nonneg (toReal ch)]
      have h3 : |toReal ch| ≤ 0 := by
        by_contra hc
        have hc := not_le.1 hc
        nlinarith
      exact abs_nonpos_iff.1 h3
    have hcl1z : toReal cl1 = 0 := by linarith
    have hαy : toReal x.lo * toReal y = 0 := by
      rw [hQ] at h3
      exact abs_nonpos_iff.1 (by simpa using h3)
    obtain ⟨hcl3f, hcl3v⟩ := toReal_fma_of_isBinaryFloat hx.2.1 hy hcl1f
      (by rw [hαy, hcl1z, add_zero]; exact Rounding.isBinaryFloat_zero)
      (by rw [hαy, hcl1z, add_zero, abs_zero]; exact hmax)
    rw [hαy, hcl1z, add_zero] at hcl3v
    obtain ⟨hn, hv⟩ := normalize_spec (x := ⟨ch, ROps.fma x.lo y cl1⟩) hchf hcl3f
      (by show |toReal (ROps.fma x.lo y cl1)| ≤ |toReal ch|; rw [hcl3v, hch]) 
      (by show |toReal ch + toReal (ROps.fma x.lo y cl1)| ≤ maxFinite F
          rw [hcl3v, hch, add_zero, abs_zero]; exact hmax)
    refine ⟨hn, ?_⟩
    rw [hv, hxy, h0, hαy]
    show |toReal ch + toReal (ROps.fma x.lo y cl1) - (0 + 0)| ≤ _
    rw [hcl3v, hch]
    simp
  · have hPpos : 0 < |toReal x.hi * toReal y| := lt_of_lt_of_le productBound_pos h1
    have hη : underflowBound F ≤ unitRoundoff F ^ 3 * |toReal x.hi * toReal y| := by
      rcases hηle with h | h
      · exact h
      · rw [h, abs_zero] at hPpos; exact absurd hPpos (lt_irrefl _)
    obtain ⟨ht, -, -⟩ := Rounding.dwTimesFP3_bound_t hu0 hu4 hsum hcl1 h3
    have htP : |toReal x.lo * toReal y + toReal cl1| ≤ |toReal x.hi * toReal y| := by
      have hu1 : 0 < 1 - unitRoundoff F := by linarith
      have : (1 - unitRoundoff F) * |toReal x.lo * toReal y + toReal cl1| ≤
          (1 - unitRoundoff F) * |toReal x.hi * toReal y| := by
        nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - 3 * unitRoundoff F + unitRoundoff F ^ 2)
          hPpos.le]
      exact le_of_mul_le_mul_left this hu1
    have hfin : ROps.IsFinite (ROps.fma x.lo y cl1) :=
      isFinite_fma_of_abs_le hx.2.1 hy hcl1f (by linarith)
    have he := fma_error_le hfin
    obtain ⟨hord, hE, hsumb⟩ := Rounding.dwTimesFP3_bound_e hu0 hu4 hsum hcl1 h3 hη he
    obtain ⟨hn, hv⟩ := normalize_spec (x := ⟨ch, ROps.fma x.lo y cl1⟩) hchf hfin hord
      (by show |toReal ch + toReal (ROps.fma x.lo y cl1)| ≤ maxFinite F
          linarith)
    refine ⟨hn, ?_⟩
    have hz : (normalize (⟨ch, ROps.fma x.lo y cl1⟩ : DoubleDouble F)).eval - x.eval * toReal y =
        toReal (ROps.fma x.lo y cl1) - (toReal x.lo * toReal y + toReal cl1) := by
      rw [hv, hxy]
      show toReal ch + toReal (ROps.fma x.lo y cl1) - _ = _
      linarith
    rw [hz]
    have hxyP : (1 - unitRoundoff F) * |toReal x.hi * toReal y| ≤ |x.eval * toReal y| := by
      rw [hxy]
      have := abs_sub (toReal x.hi * toReal y + toReal x.lo * toReal y)
        (toReal x.lo * toReal y)
      rw [add_sub_cancel_right] at this
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hxyP (by positivity : (0 : ℝ) ≤ 2 * unitRoundoff F ^ 2)]

/-- The proof of `DoubleDouble.Lemmas.mul_spec`. -/
theorem mul_spec (hp : 3 ≤ precision F) {x y : DoubleDouble F} (hx : x.IsNormalized)
    (hy : y.IsNormalized) (hover : 2 * |toReal x.hi * toReal y.hi| ≤ maxFinite F)
    (hunder : toReal x.hi * toReal y.hi = 0 ∨ productBound F ≤ |toReal x.hi * toReal y.hi|) :
    let z := x.mul y
    let u := unitRoundoff F
    z.IsNormalized ∧ |z.eval - x.eval * y.eval| ≤ 6 * u ^ 2 / (1 - 4 * u) * |x.eval * y.eval| := by
  dsimp only
  have hu0 : 0 < unitRoundoff F := unitRoundoff_pos
  have hu8 : unitRoundoff F ≤ 1 / 8 :=
    unitRoundoff_le_one_div_eight (by omega)
  have hmax := maxFinite_nonneg (F := F)
  set a := x.hi with ha_def
  set α := x.lo with hα_def
  set b := y.hi with hb_def
  set β := y.lo with hβ_def
  have hPmax : |toReal a * toReal b| ≤ maxFinite F := by
    have := abs_nonneg (toReal a * toReal b); linarith
  have hlo1 := hx.abs_lo_le
  have hlo2 := hy.abs_lo_le
  -- the sizes of the products
  have hαβ : |toReal α * toReal β| ≤ unitRoundoff F ^ 2 * |toReal a * toReal b| := by
    simp only [abs_mul]
    calc |toReal α| * |toReal β| ≤ (unitRoundoff F * |toReal a|) * (unitRoundoff F * |toReal b|) :=
          mul_le_mul hlo1 hlo2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have haβ : |toReal a * toReal β| ≤ unitRoundoff F * |toReal a * toReal b| := by
    simp only [abs_mul]
    calc |toReal a| * |toReal β| ≤ |toReal a| * (unitRoundoff F * |toReal b|) :=
          mul_le_mul_of_nonneg_left hlo2 (abs_nonneg _)
      _ = _ := by ring
  have hαb : |toReal α * toReal b| ≤ unitRoundoff F * |toReal a * toReal b| := by
    simp only [abs_mul]
    calc |toReal α| * |toReal b| ≤ (unitRoundoff F * |toReal a|) * |toReal b| :=
          mul_le_mul_of_nonneg_right hlo1 (abs_nonneg _)
      _ = _ := by ring
  have hxy : x.eval * y.eval =
      toReal a * toReal b + toReal a * toReal β + toReal α * toReal b + toReal α * toReal β := by
    show (toReal a + toReal α) * (toReal b + toReal β) = _
    ring
  obtain ⟨hchf, hcl1f, hsum, hcl1⟩ := twoProd_spec hx.1 hy.1 hPmax
    (hunder.imp_right fun h => exactProductBound_le_productBound.trans h)
  have hchP : |toReal (twoProd a b).1 - toReal a * toReal b| ≤
      unitRoundoff F * |toReal a * toReal b| + underflowBound F :=
    mul_error_le (a := a) (b := b) hchf
  unfold DoubleDouble.mul
  dsimp only
  set ch := (twoProd a b).1 with hch_def
  set cl1 := (twoProd a b).2 with hcl1_def
  rcases hunder with h0 | h1
  · -- everything is zero
    have hQ : |toReal a * toReal b| = 0 := by rw [h0, abs_zero]
    have hz : ∀ t : ℝ, |t| ≤ unitRoundoff F * |toReal a * toReal b| → t = 0 := fun t ht => by
      rw [hQ, mul_zero] at ht; exact abs_nonpos_iff.1 ht
    have hαβ0 : toReal α * toReal β = 0 := hz _ (hαβ.trans (by rw [hQ]; simp))
    have haβ0 : toReal a * toReal β = 0 := hz _ haβ
    have hαb0 : toReal α * toReal b = 0 := hz _ hαb
    have hch : toReal ch = 0 := by
      have h1 : |toReal cl1| = |toReal ch| := by
        have : toReal cl1 = -toReal ch := by linarith
        rw [this, abs_neg]
      have h2 : (1 - unitRoundoff F) * |toReal ch| ≤ 0 := by nlinarith [abs_nonneg (toReal ch)]
      have h3 : |toReal ch| ≤ 0 := by
        by_contra hc
        have hc := not_le.1 hc
        nlinarith
      exact abs_nonpos_iff.1 h3
    have hcl1z : toReal cl1 = 0 := by linarith
    obtain ⟨ht0f, ht0v⟩ := toReal_mul_of_isBinaryFloat hx.2.1 hy.2.1
      (by rw [hαβ0]; exact Rounding.isBinaryFloat_zero) (by rw [hαβ0, abs_zero]; exact hmax)
    rw [hαβ0] at ht0v
    obtain ⟨ht1f, ht1v⟩ := toReal_fma_of_isBinaryFloat hx.1 hy.2.1 ht0f
      (by rw [haβ0, ht0v, add_zero]; exact Rounding.isBinaryFloat_zero)
      (by rw [haβ0, ht0v, add_zero, abs_zero]; exact hmax)
    rw [haβ0, ht0v, add_zero] at ht1v
    obtain ⟨hc2f, hc2v⟩ := toReal_fma_of_isBinaryFloat hx.2.1 hy.1 ht1f
      (by rw [hαb0, ht1v, add_zero]; exact Rounding.isBinaryFloat_zero)
      (by rw [hαb0, ht1v, add_zero, abs_zero]; exact hmax)
    rw [hαb0, ht1v, add_zero] at hc2v
    obtain ⟨hc3f, hc3v⟩ := toReal_add_of_isBinaryFloat hcl1f hc2f
      (by rw [hcl1z, hc2v, add_zero]; exact Rounding.isBinaryFloat_zero)
      (by rw [hcl1z, hc2v, add_zero, abs_zero]; exact hmax)
    rw [hcl1z, hc2v, add_zero] at hc3v
    obtain ⟨hn, hv⟩ := normalize_spec
      (x := ⟨ch, cl1 + ROps.fma α y.hi (ROps.fma a β (α * β))⟩) hchf hc3f
      (by show |toReal (cl1 + _)| ≤ |toReal ch|; rw [hc3v, hch])
      (by show |toReal ch + toReal (cl1 + _)| ≤ maxFinite F
          rw [hc3v, hch, add_zero, abs_zero]; exact hmax)
    refine ⟨hn, ?_⟩
    rw [hv, hxy, h0, haβ0, hαb0, hαβ0]
    show |toReal ch + toReal (cl1 + _) - (0 + 0 + 0 + 0)| ≤ _
    rw [hc3v, hch]
    simp
  · have hPpos : 0 < |toReal a * toReal b| := lt_of_lt_of_le productBound_pos h1
    have hη : underflowBound F ≤ unitRoundoff F ^ 3 * |toReal a * toReal b| := by
      rw [underflowBound_eq_productBound]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hM0 := hPpos.le
    -- `tl0 = α β`
    have ht0f : ROps.IsFinite (α * β) := isFinite_mul_of_abs_le hx.2.1 hy.2.1 (by
      have : unitRoundoff F ^ 2 * |toReal a * toReal b| ≤ |toReal a * toReal b| :=
        mul_le_of_le_one_left hM0 (by nlinarith)
      linarith)
    obtain ⟨b0, hA, hA1⟩ := Rounding.dwTimesDW3_bound_tl0 hu0 hu8 hM0 hη hαβ haβ (mul_error_le ht0f)
    -- `tl1 = ROps.fma a β tl0`
    have ht1f : ROps.IsFinite (ROps.fma a β (α * β)) :=
      isFinite_fma_of_abs_le hx.1 hy.2.1 ht0f (hA1.trans hPmax)
    obtain ⟨b1, hB, hB1⟩ := Rounding.dwTimesDW3_bound_tl1 hu0 hu8 hM0 hη hαb hA (fma_error_le ht1f)
    -- `cl2 = ROps.fma α b tl1`
    have hc2f : ROps.IsFinite (ROps.fma α b (ROps.fma a β (α * β))) :=
      isFinite_fma_of_abs_le hx.2.1 hy.1 ht1f (hB1.trans hPmax)
    have hcl1b : |toReal cl1| ≤ unitRoundoff F * |toReal a * toReal b| + underflowBound F := by
      have : toReal cl1 = -(toReal ch - toReal a * toReal b) := by linarith
      rw [this, abs_neg]; exact hchP
    obtain ⟨b2, hC, hC1⟩ := Rounding.dwTimesDW3_bound_cl2 hu0 hu8 hM0 hη (hcl1b.trans (by linarith)) hB
      (fma_error_le hc2f)
    -- `cl3 = cl1 + cl2`
    have hc3f : ROps.IsFinite (cl1 + ROps.fma α b (ROps.fma a β (α * β))) :=
      isFinite_add_of_abs_le hcl1f hc2f (hC1.trans hPmax)
    obtain ⟨hE, hord, hsumb⟩ := Rounding.dwTimesDW3_bound_cl3 (P := toReal a * toReal b) hu0 hu8 rfl hη
      (hchP.trans (by linarith)) b0 b1 b2 hC (add_error_le hc3f)
    obtain ⟨hn, hv⟩ := normalize_spec
      (x := ⟨ch, cl1 + ROps.fma α b (ROps.fma a β (α * β))⟩) hchf hc3f hord
      (by show |toReal ch + toReal (cl1 + _)| ≤ maxFinite F
          linarith)
    refine ⟨hn, ?_⟩
    have hz : (normalize (⟨ch, cl1 + ROps.fma α b (ROps.fma a β (α * β))⟩ : DoubleDouble F)).eval -
        x.eval * y.eval = (toReal (α * β) - toReal α * toReal β) +
          (toReal (ROps.fma a β (α * β)) - (toReal a * toReal β + toReal (α * β))) +
          (toReal (ROps.fma α b (ROps.fma a β (α * β))) -
            (toReal α * toReal b + toReal (ROps.fma a β (α * β)))) +
          (toReal (cl1 + ROps.fma α b (ROps.fma a β (α * β))) -
            (toReal cl1 + toReal (ROps.fma α b (ROps.fma a β (α * β))))) := by
      rw [hv, hxy]
      show toReal ch + toReal (cl1 + _) - _ = _
      linarith
    rw [hz]
    have hxyP : (1 - unitRoundoff F) ^ 2 * |toReal a * toReal b| ≤ |x.eval * y.eval| := by
      have hx1 : (1 - unitRoundoff F) * |toReal a| ≤ |toReal a + toReal α| := by
        have : |toReal a| ≤ |toReal a + toReal α| + |toReal α| := by
          calc |toReal a| = |(toReal a + toReal α) - toReal α| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
      have hy1 : (1 - unitRoundoff F) * |toReal b| ≤ |toReal b + toReal β| := by
        have : |toReal b| ≤ |toReal b + toReal β| + |toReal β| := by
          calc |toReal b| = |(toReal b + toReal β) - toReal β| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
      have hu1 : 0 ≤ 1 - unitRoundoff F := by linarith
      show _ ≤ |(toReal a + toReal α) * (toReal b + toReal β)|
      rw [abs_mul, abs_mul]
      calc (1 - unitRoundoff F) ^ 2 * (|toReal a| * |toReal b|)
          = ((1 - unitRoundoff F) * |toReal a|) * ((1 - unitRoundoff F) * |toReal b|) := by ring
        _ ≤ _ := mul_le_mul hx1 hy1 (by positivity) (abs_nonneg _)
    exact Rounding.dwTimesDW3_bound_final hu0 hu8 hM0 hE hxyP

end Internal.DoubleDouble

end NumLean
