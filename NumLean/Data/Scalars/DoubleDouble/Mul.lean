module

public import NumLean.Data.Scalars.DoubleDouble.Basic
@[expose] public section

/-!
# Double-double times float, and times double-double

`DoubleDouble.mulF x y` is `DWTimesFP3` of Joldes–Muller–Popescu 2017 (Algorithm 9): with
`x = ⟨a, α⟩`,

* `(ch, cl1) = twoProd a y` (the product `a y` and its rounding error, one FMA),
* `cl3 = fma α y cl1` (one FMA),
* the result is `normalize ⟨ch, cl3⟩` (Fast2Sum).

**Bound** (`mulF_spec`). For a normalized `x` and finite `y`, with `u = unitRoundoff F`,
the result is normalized and
`|z - x y| ≤ 2 u² / (1 - u)² · |x y|`.
The constant `≈ 2u²` is the one cited for Algorithm 9 of Joldes–Muller–Popescu (from library
documentation, not re-derived from their text); the only gap to it is the factor `(1-u)⁻²`
(plan note, "Phase 2 record: error constants"). The proof here needs no condition on the precision
beyond `2 ≤ p`, and the hypotheses are explicit and on the exact values, where JMP only assume that no underflow or overflow occurs:

* `hover : 2 |a y| ≤ maxFinite F`: the product, and the intermediate values up to the final
  sum `ch + cl3 ≈ a y (1 + O(u))`, cannot overflow;
* `hunder : a y = 0 ∨ productBound F ≤ |a y|`, where `productBound F = 2^(emin + 3 p - 1)`
  (`2⁻⁹¹⁶` for `Float64`, `2⁻⁷⁸` for `Float32`) is the threshold from which the absolute underflow
  error `η` of the low-order FMA is at most `u³ |a y|`, and which implies that `twoProd` is exact
  (`exactProductBound F ≤ productBound F`).

`DoubleDouble.mul x y` is `DWTimesDW3` (Algorithm 12): `twoProd` of the high parts, the cross terms
`α β`, `a β`, `α b` through one multiplication and two FMAs, then `cl1 + cl2` and `normalize`.
`mul_spec` (hypotheses `3 ≤ p`, `hover`, `hunder` on the product of the high parts, as above) gives
`|z - x y| ≤ 6 u² / (1 - 4 u) |x y|`. JMP 2017 state `5 u²` for it (Muller–Rideau 2022 improve
it); the bookkeeping here (the `mul_aux_*` lemmas, which add up the rounding errors in ℝ) gives
`6 u² / (1 - 4 u)`, so the constant is about one `u²` above JMP and about two above Muller–Rideau
(plan note, "Phase 2 record: error constants").
-/

namespace NumLean

open IEEEBinary

namespace DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The no-underflow threshold of `mulF`: `2^(emin + 3 p - 1)`, which is `2⁻⁹¹⁶` for `Float64` and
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

/-- Double-double times double-double (JMP 2017, Algorithm 12, `DWTimesDW3`). With `x = ⟨a, α⟩`,
`y = ⟨b, β⟩`: `(ch, cl1) = twoProd a b`, `tl0 = α β`, `tl1 = fma a β tl0`,
`cl2 = fma α b tl1`, `cl3 = cl1 + cl2`, and the result is `normalize ⟨ch, cl3⟩`. -/
@[inline] def mul (x y : DoubleDouble F) : DoubleDouble F :=
  let p := twoProd x.hi y.hi
  let tl0 := x.lo * y.lo
  let tl1 := fma x.hi y.lo tl0
  let cl2 := fma x.lo y.hi tl1
  let cl3 := p.2 + cl2
  normalize ⟨p.1, cl3⟩

/-! ### The error bookkeeping of `mul`, in ℝ

`M = |a b|`, `η ≤ u³ M`, `u ≤ 1/8`. With `αβ = α β`, `aβ = a β`, `αb = α b` the exact products
and `e0 = tl0 - αβ`, `e1 = tl1 - (aβ + tl0)`, `e2 = cl2 - (αb + tl1)`, `e3 = cl3 - (cl1 + cl2)` the
rounding errors, the lemmas bound them one after the other (each bound is needed to know that the
next operation does not overflow). -/

private theorem u_pow_le {u : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) :
    u ^ 2 ≤ 1 / 64 ∧ u ^ 3 ≤ 1 / 512 ∧ u ^ 4 ≤ 1 / 4096 ∧ u ^ 5 ≤ 1 / 32768 ∧
      u ^ 6 ≤ 1 / 262144 := by
  have h2 := pow_le_pow_left₀ hu0.le hu8 2
  have h3 := pow_le_pow_left₀ hu0.le hu8 3
  have h4 := pow_le_pow_left₀ hu0.le hu8 4
  have h5 := pow_le_pow_left₀ hu0.le hu8 5
  have h6 := pow_le_pow_left₀ hu0.le hu8 6
  norm_num at h2 h3 h4 h5 h6
  exact ⟨h2, h3, h4, h5, h6⟩

private theorem mul_aux_0 {u M η αβ aβ tl0 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
    (hη : η ≤ u ^ 3 * M) (hαβ : |αβ| ≤ u ^ 2 * M) (haβ : |aβ| ≤ u * M)
    (he0 : |tl0 - αβ| ≤ u * |αβ| + η) :
    |tl0 - αβ| ≤ 2 * u ^ 3 * M ∧ |aβ + tl0| ≤ (u + u ^ 2 + 2 * u ^ 3) * M ∧ |aβ + tl0| ≤ M := by
  obtain ⟨h2, h3, -⟩ := u_pow_le hu0 hu8
  have e0 : |tl0 - αβ| ≤ 2 * u ^ 3 * M := by
    nlinarith [mul_le_mul_of_nonneg_left hαβ hu0.le]
  have hb : |aβ + tl0| ≤ (u + u ^ 2 + 2 * u ^ 3) * M := by
    have h1 : |tl0| ≤ |αβ| + |tl0 - αβ| := by
      calc |tl0| = |αβ + (tl0 - αβ)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have := abs_add_le aβ tl0
    nlinarith
  refine ⟨e0, hb, hb.trans ?_⟩
  exact mul_le_of_le_one_left hM (by linarith)

private theorem mul_aux_1 {u M η aβ αb tl0 tl1 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
    (hη : η ≤ u ^ 3 * M) (hαb : |αb| ≤ u * M)
    (h0 : |aβ + tl0| ≤ (u + u ^ 2 + 2 * u ^ 3) * M)
    (he1 : |tl1 - (aβ + tl0)| ≤ u * |aβ + tl0| + η) :
    |tl1 - (aβ + tl0)| ≤ (u ^ 2 + 2 * u ^ 3 + 2 * u ^ 4) * M ∧
      |αb + tl1| ≤ (2 * u + 2 * u ^ 2 + 4 * u ^ 3 + 2 * u ^ 4) * M ∧ |αb + tl1| ≤ M := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := u_pow_le hu0 hu8
  have e1 : |tl1 - (aβ + tl0)| ≤ (u ^ 2 + 2 * u ^ 3 + 2 * u ^ 4) * M := by
    nlinarith [mul_le_mul_of_nonneg_left h0 hu0.le]
  have hb : |αb + tl1| ≤ (2 * u + 2 * u ^ 2 + 4 * u ^ 3 + 2 * u ^ 4) * M := by
    have h1 : |tl1| ≤ |aβ + tl0| + |tl1 - (aβ + tl0)| := by
      calc |tl1| = |(aβ + tl0) + (tl1 - (aβ + tl0))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have := abs_add_le αb tl1
    nlinarith
  refine ⟨e1, hb, hb.trans ?_⟩
  exact mul_le_of_le_one_left hM (by linarith)

private theorem mul_aux_2 {u M η αb tl1 cl1 cl2 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
    (hη : η ≤ u ^ 3 * M) (hcl1 : |cl1| ≤ u * M + η)
    (h1 : |αb + tl1| ≤ (2 * u + 2 * u ^ 2 + 4 * u ^ 3 + 2 * u ^ 4) * M)
    (he2 : |cl2 - (αb + tl1)| ≤ u * |αb + tl1| + η) :
    |cl2 - (αb + tl1)| ≤ (2 * u ^ 2 + 3 * u ^ 3 + 4 * u ^ 4 + 2 * u ^ 5) * M ∧
      |cl1 + cl2| ≤ (3 * u + 4 * u ^ 2 + 8 * u ^ 3 + 6 * u ^ 4 + 2 * u ^ 5) * M ∧
      |cl1 + cl2| ≤ M := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := u_pow_le hu0 hu8
  have e2 : |cl2 - (αb + tl1)| ≤ (2 * u ^ 2 + 3 * u ^ 3 + 4 * u ^ 4 + 2 * u ^ 5) * M := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hu0.le]
  have hb : |cl1 + cl2| ≤ (3 * u + 4 * u ^ 2 + 8 * u ^ 3 + 6 * u ^ 4 + 2 * u ^ 5) * M := by
    have h1 : |cl2| ≤ |αb + tl1| + |cl2 - (αb + tl1)| := by
      calc |cl2| = |(αb + tl1) + (cl2 - (αb + tl1))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have := abs_add_le cl1 cl2
    nlinarith
  refine ⟨e2, hb, hb.trans ?_⟩
  exact mul_le_of_le_one_left hM (by linarith)

/-- The last step: the errors add up to `u² (6 + 11 u + 14 u² + 8 u³ + 2 u⁴) M`, and `cl3` is
smaller than `ch`, with `|ch + cl3| ≤ 2 M`. -/
private theorem mul_aux_3 {u M η ch cl1 cl2 cl3 P e0 e1 e2 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8)
    (hM : M = |P|) (hη : η ≤ u ^ 3 * M) (hchP : |ch - P| ≤ u * M + η)
    (b0 : |e0| ≤ 2 * u ^ 3 * M) (b1 : |e1| ≤ (u ^ 2 + 2 * u ^ 3 + 2 * u ^ 4) * M)
    (b2 : |e2| ≤ (2 * u ^ 2 + 3 * u ^ 3 + 4 * u ^ 4 + 2 * u ^ 5) * M)
    (h12 : |cl1 + cl2| ≤ (3 * u + 4 * u ^ 2 + 8 * u ^ 3 + 6 * u ^ 4 + 2 * u ^ 5) * M)
    (he3 : |cl3 - (cl1 + cl2)| ≤ u * |cl1 + cl2|) :
    |e0 + e1 + e2 + (cl3 - (cl1 + cl2))| ≤ u ^ 2 * (6 + 11 * u + 14 * u ^ 2 + 8 * u ^ 3 + 2 * u ^ 4) * M ∧
      |cl3| ≤ |ch| ∧ |ch + cl3| ≤ 2 * M := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := u_pow_le hu0 hu8
  have hM0 : 0 ≤ M := hM ▸ abs_nonneg P
  have e3 : |cl3 - (cl1 + cl2)| ≤ (3 * u ^ 2 + 4 * u ^ 3 + 8 * u ^ 4 + 6 * u ^ 5 + 2 * u ^ 6) * M := by
    nlinarith [mul_le_mul_of_nonneg_left h12 hu0.le]
  refine ⟨?_, ?_⟩
  · have := abs_add_le (e0 + e1 + e2) (cl3 - (cl1 + cl2))
    have := abs_add_le (e0 + e1) e2
    have := abs_add_le e0 e1
    nlinarith
  have hq1 : 3 * u + 4 * u ^ 2 + 8 * u ^ 3 + 6 * u ^ 4 + 2 * u ^ 5 ≤ 1 / 2 := by linarith
  have hq2 : 3 * u ^ 2 + 4 * u ^ 3 + 8 * u ^ 4 + 6 * u ^ 5 + 2 * u ^ 6 ≤ 1 / 16 := by linarith
  have hcl3 : |cl3| ≤ 9 / 16 * M := by
    have h1 : |cl3| ≤ |cl1 + cl2| + |cl3 - (cl1 + cl2)| := by
      calc |cl3| = |(cl1 + cl2) + (cl3 - (cl1 + cl2))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hq1 hM0, mul_le_mul_of_nonneg_right hq2 hM0]
  have hch : |ch| ≤ (1 + u + u ^ 3) * M ∧ (1 - u - u ^ 3) * M ≤ |ch| := by
    have := abs_sub_abs_le_abs_sub ch P
    have := abs_sub_abs_le_abs_sub P ch
    rw [abs_sub_comm] at this
    constructor <;> nlinarith
  have hq3 : 0 ≤ (1 - u - u ^ 3 - 9 / 16) * M := mul_nonneg (by linarith) hM0
  refine ⟨by nlinarith, ?_⟩
  calc |ch + cl3| ≤ |ch| + |cl3| := abs_add_le _ _
    _ ≤ 2 * M := by nlinarith [mul_nonneg hM0 (by positivity : (0 : ℝ) ≤ u ^ 3)]

private theorem mul_aux_final {u M E xy : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
    (hE : |E| ≤ u ^ 2 * (6 + 11 * u + 14 * u ^ 2 + 8 * u ^ 3 + 2 * u ^ 4) * M)
    (hxy : (1 - u) ^ 2 * M ≤ |xy|) : |E| ≤ 6 * u ^ 2 / (1 - 4 * u) * |xy| := by
  have h4 : 0 < 1 - 4 * u := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h4]
  have hpos : 0 ≤ u ^ 2 * M * (u + 36 * u ^ 2 + 48 * u ^ 3 + 30 * u ^ 4 + 8 * u ^ 5) := by positivity
  calc |E| * (1 - 4 * u) ≤ u ^ 2 * (6 + 11 * u + 14 * u ^ 2 + 8 * u ^ 3 + 2 * u ^ 4) * M * (1 - 4 * u) :=
        mul_le_mul_of_nonneg_right hE h4.le
    _ ≤ 6 * u ^ 2 * ((1 - u) ^ 2 * M) := by nlinarith
    _ ≤ 6 * u ^ 2 * |xy| := mul_le_mul_of_nonneg_left hxy (by positivity)

/-- **`mul` is accurate to `6 u² / (1 - 4 u)`.** For normalized `x = ⟨a, α⟩`, `y = ⟨b, β⟩` with
no overflow (`2 |a b| ≤ maxFinite F`) and no underflow of the high product (`a b = 0` or
`productBound F ≤ |a b|`), `z = x.mul y` is normalized and
`|z - x y| ≤ 6 u² / (1 - 4 u) · |x y|`, for the unit roundoff `u = unitRoundoff F`; `3 ≤ p` makes
`1 - 4 u` positive and `|cl3| ≤ |ch|`.

JMP 2017 state `5 u²` for this algorithm (Muller–Rideau 2022 improve it); the constant here
(`≈ 6 u²`) is what the standard-model bookkeeping of `mul_aux_0`–`mul_aux_3` gives, about one `u²`
above theirs (not re-derived from their text). -/
theorem mul_spec (hp : 3 ≤ precision F) {x y : DoubleDouble F} (hx : x.IsNormalized)
    (hy : y.IsNormalized) (hover : 2 * |toReal x.hi * toReal y.hi| ≤ maxFinite F)
    (hunder : toReal x.hi * toReal y.hi = 0 ∨ productBound F ≤ |toReal x.hi * toReal y.hi|) :
    let z := x.mul y
    let u := unitRoundoff F
    z.IsNormalized ∧ |z.toReal - x.toReal * y.toReal| ≤ 6 * u ^ 2 / (1 - 4 * u) * |x.toReal * y.toReal| := by
  dsimp only
  have hu0 : 0 < unitRoundoff F := by rw [unitRoundoff_eq_zpow]; positivity
  have hu8 : unitRoundoff F ≤ 1 / 8 := by
    rw [unitRoundoff_eq_zpow]
    calc (2 : ℝ) ^ (-(precision F : ℤ)) ≤ 2 ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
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
  have hxy : x.toReal * y.toReal =
      toReal a * toReal b + toReal a * toReal β + toReal α * toReal b + toReal α * toReal β := by
    show (toReal a + toReal α) * (toReal b + toReal β) = _
    ring
  obtain ⟨hchf, hcl1f, hsum, hcl1⟩ := twoProd_spec hx.1 hy.1 hPmax
    (hunder.imp_right fun h => exactProductBound_le_productBound.trans h)
  have hchP : |toReal (twoProd a b).1 - toReal a * toReal b| ≤
      unitRoundoff F * |toReal a * toReal b| + underflowBound F :=
    mul_error_le (a := a) (b := b) hchf
  unfold mul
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
      (x := ⟨ch, cl1 + fma α y.hi (fma a β (α * β))⟩) hchf hc3f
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
    obtain ⟨b0, hA, hA1⟩ := mul_aux_0 hu0 hu8 hM0 hη hαβ haβ (mul_error_le ht0f)
    -- `tl1 = fma a β tl0`
    have ht1f : ROps.IsFinite (fma a β (α * β)) :=
      isFinite_fma_of_abs_le hx.1 hy.2.1 ht0f (hA1.trans hPmax)
    obtain ⟨b1, hB, hB1⟩ := mul_aux_1 hu0 hu8 hM0 hη hαb hA (fma_error_le ht1f)
    -- `cl2 = fma α b tl1`
    have hc2f : ROps.IsFinite (fma α b (fma a β (α * β))) :=
      isFinite_fma_of_abs_le hx.2.1 hy.1 ht1f (hB1.trans hPmax)
    have hcl1b : |toReal cl1| ≤ unitRoundoff F * |toReal a * toReal b| + underflowBound F := by
      have : toReal cl1 = -(toReal ch - toReal a * toReal b) := by linarith
      rw [this, abs_neg]; exact hchP
    obtain ⟨b2, hC, hC1⟩ := mul_aux_2 hu0 hu8 hM0 hη (hcl1b.trans (by linarith)) hB
      (fma_error_le hc2f)
    -- `cl3 = cl1 + cl2`
    have hc3f : ROps.IsFinite (cl1 + fma α b (fma a β (α * β))) :=
      isFinite_add_of_abs_le hcl1f hc2f (hC1.trans hPmax)
    obtain ⟨hE, hord, hsumb⟩ := mul_aux_3 (P := toReal a * toReal b) hu0 hu8 rfl hη
      (hchP.trans (by linarith)) b0 b1 b2 hC (add_error_le hc3f)
    obtain ⟨hn, hv⟩ := normalize_spec
      (x := ⟨ch, cl1 + fma α b (fma a β (α * β))⟩) hchf hc3f hord
      (by show |toReal ch + toReal (cl1 + _)| ≤ maxFinite F
          linarith)
    refine ⟨hn, ?_⟩
    have hz : (normalize (⟨ch, cl1 + fma α b (fma a β (α * β))⟩ : DoubleDouble F)).toReal -
        x.toReal * y.toReal = (toReal (α * β) - toReal α * toReal β) +
          (toReal (fma a β (α * β)) - (toReal a * toReal β + toReal (α * β))) +
          (toReal (fma α b (fma a β (α * β))) -
            (toReal α * toReal b + toReal (fma a β (α * β)))) +
          (toReal (cl1 + fma α b (fma a β (α * β))) -
            (toReal cl1 + toReal (fma α b (fma a β (α * β))))) := by
      rw [hv, hxy]
      show toReal ch + toReal (cl1 + _) - _ = _
      linarith
    rw [hz]
    have hxyP : (1 - unitRoundoff F) ^ 2 * |toReal a * toReal b| ≤ |x.toReal * y.toReal| := by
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
    exact mul_aux_final hu0 hu8 hM0 hE hxyP

end DoubleDouble

end NumLean
