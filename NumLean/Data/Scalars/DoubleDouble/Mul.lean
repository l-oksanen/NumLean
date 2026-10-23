module

public import NumLean.Data.Scalars.DoubleDouble.Basic
@[expose] public section

/-!
# Double-double times float

`DoubleDouble.mulF x y` is `DWTimesFP3` of Joldes–Muller–Popescu 2017 (Algorithm 9): with
`x = ⟨a, α⟩`,

* `(ch, cl1) = twoProd a y` (the product `a y` and its rounding error, one FMA),
* `cl3 = fma α y cl1` (one FMA),
* the result is `normalize ⟨ch, cl3⟩` (Fast2Sum).

**Bound** (`mulF_spec`). For a normalized `x` and finite `y`, with `u = unitRoundoff F`,
the result is normalized and
`|z - x y| ≤ 2 u² / (1 - u)² · |x y|`.
The constant `≈ 2u²` is the one the plan states for Algorithm 9 of Joldes–Muller–Popescu (not
re-derived from their text; no gap between it and the proof below). The proof here needs no condition on the precision beyond `2 ≤ p`, and the hypotheses
are explicit and on the exact values, where JMP only assume that no underflow or overflow occurs:

* `hover : 2 |a y| ≤ maxFinite F`: the product, and the intermediate values up to the final
  sum `ch + cl3 ≈ a y (1 + O(u))`, cannot overflow;
* `hunder : a y = 0 ∨ productBound F ≤ |a y|`, where `productBound F = 2^(emin + 3 p - 1)`
  (`2⁻⁹¹⁶` for `Float`, `2⁻⁷⁸` for `Float32`) is the threshold from which the absolute underflow
  error `η` of the low-order FMA is at most `u³ |a y|`, and which implies that `twoProd` is exact
  (`exactProductBound F ≤ productBound F`).
-/

namespace NumLean

open IEEEBinary

namespace DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The no-underflow threshold of `mulF`: `2^(emin + 3 p - 1)`, which is `2⁻⁹¹⁶` for `Float` and
`2⁻⁷⁸` for `Float32`. It equals `η / u³` (`underflowBound_eq_productBound`): for `|a y|` at least
this, the absolute underflow error `η` of the low-order rounding is at most `u³ |a y|`. -/
noncomputable abbrev productBound (F : Type) [ROps F] [IEEEBinary F] : ℝ :=
  2 ^ (emin F + 3 * (precision F : ℤ) - 1)

theorem underflowBound_eq_productBound :
    underflowBound F = unitRoundoff F ^ 3 * productBound F := by
  rw [underflowBound_eq, unitRoundoff_eq_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
  show (2 : ℝ) ^ (emin F) / 2 = _
  have : -(precision F : ℤ) * (3 : ℕ) + (emin F + 3 * (precision F : ℤ) - 1) = emin F - 1 := by
    push_cast; ring
  rw [this, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]

theorem exactProductBound_le_productBound : exactProductBound F ≤ productBound F := by
  have := one_le_precision F
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem productBound_pos : 0 < productBound F := by positivity

/-- Double-double times float (JMP 2017, Algorithm 9). -/
@[inline] def mulF (x : DoubleDouble F) (y : F) : DoubleDouble F :=
  let p := twoProd x.hi y
  normalize ⟨p.1, fma x.lo y p.2⟩

theorem two_le_precision (F : Type) [ROps F] [IEEEBinary F] : 2 ≤ precision F :=
  Float.Model.Format.two_le_mantissaBits (format F)

/-- The error `e` of the low-order FMA is small: with `P = a y`, `t = α y + cl1`. -/
private theorem mulF_aux_t {u P αy ch cl1 : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4)
    (hsum : ch + cl1 = P) (h1 : |cl1| ≤ u * |ch|) (h3 : |αy| ≤ u * |P|) :
    (1 - u) * |αy + cl1| ≤ u * (2 - u) * |P| ∧ (1 - u) * |ch| ≤ |P| ∧ |P| ≤ (1 + u) * |ch| := by
  have hch1 : (1 - u) * |ch| ≤ |P| := by
    have : |ch| ≤ |P| + |cl1| := by
      calc |ch| = |P - cl1| := by rw [← hsum]; ring_nf
        _ ≤ |P| + |cl1| := abs_sub _ _
    nlinarith [abs_nonneg ch]
  have hch2 : |P| ≤ (1 + u) * |ch| := by
    rw [← hsum]
    calc |ch + cl1| ≤ |ch| + |cl1| := abs_add_le _ _
      _ ≤ (1 + u) * |ch| := by linarith
  refine ⟨?_, hch1, hch2⟩
  have hcl : (1 - u) * |cl1| ≤ u * |P| := by
    nlinarith [abs_nonneg ch, abs_nonneg cl1]
  have := abs_add_le αy cl1
  nlinarith [abs_nonneg P, abs_nonneg cl1, abs_nonneg αy]

private theorem mulF_aux_e {u P αy ch cl1 cl3 η : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4)
    (hsum : ch + cl1 = P) (h1 : |cl1| ≤ u * |ch|) (h3 : |αy| ≤ u * |P|)
    (hη : η ≤ u ^ 3 * |P|) (he : |cl3 - (αy + cl1)| ≤ u * |αy + cl1| + η) :
    |cl3| ≤ |ch| ∧ (1 - u) ^ 2 * |cl3 - (αy + cl1)| ≤ 2 * u ^ 2 * (1 - u) * |P| ∧
      |ch + cl3| ≤ 2 * |P| := by
  obtain ⟨ht, hch1, hch2⟩ := mulF_aux_t hu0 hu4 hsum h1 h3
  have hP := abs_nonneg P
  have hu1 : 0 < 1 - u := by linarith
  have hu2 : u ^ 2 ≤ u / 4 := by nlinarith
  have hu3 : u ^ 3 ≤ u ^ 2 / 4 := by nlinarith [sq_nonneg u]
  -- `(1 - u) |e| ≤ u² (2 - u²) |P|`
  have hE : (1 - u) * |cl3 - (αy + cl1)| ≤ 2 * u ^ 2 * |P| := by
    have h2 : (1 - u) * |cl3 - (αy + cl1)| ≤ (1 - u) * (u * |αy + cl1| + η) :=
      mul_le_mul_of_nonneg_left he hu1.le
    have h4 : (1 - u) * η ≤ (1 - u) * (u ^ 3 * |P|) := mul_le_mul_of_nonneg_left hη hu1.le
    nlinarith [mul_le_mul_of_nonneg_left ht hu0.le, mul_nonneg (pow_nonneg hu0.le 4) hP, h4]
  have hE' : (1 - u) ^ 2 * |cl3 - (αy + cl1)| ≤ 2 * u ^ 2 * (1 - u) * |P| := by
    nlinarith [mul_le_mul_of_nonneg_left hE hu1.le]
  have hcl3 : (1 - u) * |cl3| ≤ (1 - u) * |αy + cl1| + 2 * u ^ 2 * |P| := by
    have : |cl3| ≤ |αy + cl1| + |cl3 - (αy + cl1)| := by
      calc |cl3| = |(αy + cl1) + (cl3 - (αy + cl1))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith
  have hcl3' : (1 - u) * |cl3| ≤ 9 / 16 * |P| := by nlinarith
  have hcl3'' : |cl3| ≤ 3 / 4 * |P| := by nlinarith [abs_nonneg cl3]
  have hche : 4 / 5 * |P| ≤ |ch| := by nlinarith [abs_nonneg ch]
  refine ⟨by linarith, hE', ?_⟩
  have hE6 : |cl3 - (αy + cl1)| ≤ 1 / 6 * |P| := by
    nlinarith [abs_nonneg (cl3 - (αy + cl1)), mul_nonneg hu0.le hP]
  have : ch + cl3 = P + αy + (cl3 - (αy + cl1)) := by rw [← hsum]; ring
  rw [this]
  calc |P + αy + (cl3 - (αy + cl1))| ≤ |P + αy| + |cl3 - (αy + cl1)| := abs_add_le _ _
    _ ≤ |P| + |αy| + |cl3 - (αy + cl1)| := by linarith [abs_add_le P αy]
    _ ≤ 2 * |P| := by nlinarith

/-- **`mulF` is accurate to `2 u² / (1 - u)²`.** For a normalized `x = ⟨a, α⟩` and a finite `y`
with no overflow (`2 |a y| ≤ maxFinite F`) and no underflow of the product (`a y = 0` or
`productBound F ≤ |a y|`), `z = x.mulF y` is normalized and
`|z - x y| ≤ 2 u² / (1 - u)² · |x y|`, for the unit roundoff `u = unitRoundoff F`. -/
theorem mulF_spec {x : DoubleDouble F} {y : F} (hx : x.IsNormalized) (hy : ROps.IsFinite y)
    (hover : 2 * |toReal x.hi * toReal y| ≤ maxFinite F)
    (hunder : toReal x.hi * toReal y = 0 ∨ productBound F ≤ |toReal x.hi * toReal y|) :
    let z := x.mulF y
    let u := unitRoundoff F
    z.IsNormalized ∧ |z.toReal - x.toReal * toReal y| ≤ 2 * u ^ 2 / (1 - u) ^ 2 * |x.toReal * toReal y| := by
  dsimp only
  have hp2 := two_le_precision F
  have hu0 : 0 < unitRoundoff F := by rw [unitRoundoff_eq_zpow]; positivity
  have hu4 : unitRoundoff F ≤ 1 / 4 := by
    rw [unitRoundoff_eq_zpow]
    calc (2 : ℝ) ^ (-(precision F : ℤ)) ≤ 2 ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hmax := maxFinite_nonneg (F := F)
  have hPmax : |toReal x.hi * toReal y| ≤ maxFinite F := by
    have := abs_nonneg (toReal x.hi * toReal y); linarith
  have hlo := hx.abs_lo_le
  have h3 : |toReal x.lo * toReal y| ≤ unitRoundoff F * |toReal x.hi * toReal y| := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlo (abs_nonneg _)
  obtain ⟨hchf, hcl1f, hsum, hcl1⟩ := twoProd_spec hx.1 hy hPmax
    (hunder.imp_right fun h => exactProductBound_le_productBound.trans h)
  unfold mulF
  dsimp only
  generalize (twoProd x.hi y).1 = ch at *
  generalize (twoProd x.hi y).2 = cl1 at *
  have hxy : x.toReal * toReal y =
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
    obtain ⟨hn, hv⟩ := normalize_spec (x := ⟨ch, fma x.lo y cl1⟩) hchf hcl3f
      (by show |toReal (fma x.lo y cl1)| ≤ |toReal ch|; rw [hcl3v, hch]) 
      (by show |toReal ch + toReal (fma x.lo y cl1)| ≤ maxFinite F
          rw [hcl3v, hch, add_zero, abs_zero]; exact hmax)
    refine ⟨hn, ?_⟩
    rw [hv, hxy, h0, hαy]
    show |toReal ch + toReal (fma x.lo y cl1) - (0 + 0)| ≤ _
    rw [hcl3v, hch]
    simp
  · have hPpos : 0 < |toReal x.hi * toReal y| := lt_of_lt_of_le productBound_pos h1
    have hη : underflowBound F ≤ unitRoundoff F ^ 3 * |toReal x.hi * toReal y| := by
      rcases hηle with h | h
      · exact h
      · rw [h, abs_zero] at hPpos; exact absurd hPpos (lt_irrefl _)
    obtain ⟨ht, -, -⟩ := mulF_aux_t hu0 hu4 hsum hcl1 h3
    have htP : |toReal x.lo * toReal y + toReal cl1| ≤ |toReal x.hi * toReal y| := by
      have hu1 : 0 < 1 - unitRoundoff F := by linarith
      have : (1 - unitRoundoff F) * |toReal x.lo * toReal y + toReal cl1| ≤
          (1 - unitRoundoff F) * |toReal x.hi * toReal y| := by
        nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - 3 * unitRoundoff F + unitRoundoff F ^ 2)
          hPpos.le]
      exact le_of_mul_le_mul_left this hu1
    have hfin : ROps.IsFinite (fma x.lo y cl1) :=
      isFinite_fma_of_abs_le hx.2.1 hy hcl1f (by linarith)
    have he := fma_error_le hfin
    obtain ⟨hord, hE, hsumb⟩ := mulF_aux_e hu0 hu4 hsum hcl1 h3 hη he
    obtain ⟨hn, hv⟩ := normalize_spec (x := ⟨ch, fma x.lo y cl1⟩) hchf hfin hord
      (by show |toReal ch + toReal (fma x.lo y cl1)| ≤ maxFinite F
          linarith)
    refine ⟨hn, ?_⟩
    have hz : (normalize (⟨ch, fma x.lo y cl1⟩ : DoubleDouble F)).toReal - x.toReal * toReal y =
        toReal (fma x.lo y cl1) - (toReal x.lo * toReal y + toReal cl1) := by
      rw [hv, hxy]
      show toReal ch + toReal (fma x.lo y cl1) - _ = _
      linarith
    rw [hz]
    have hxyP : (1 - unitRoundoff F) * |toReal x.hi * toReal y| ≤ |x.toReal * toReal y| := by
      rw [hxy]
      have := abs_sub (toReal x.hi * toReal y + toReal x.lo * toReal y)
        (toReal x.lo * toReal y)
      rw [add_sub_cancel_right] at this
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hxyP (by positivity : (0 : ℝ) ≤ 2 * unitRoundoff F ^ 2)]

end DoubleDouble

end NumLean
