module

public import NumLean.Mathlib.Rounding.BinaryFormat
@[expose] public section

/-!
# The error analysis of double-word addition, over `ℝ`

Pure real analysis for `DoubleDouble.add` (`Data/Scalars/DoubleDouble/Add.lean`), the accurate
double-word addition `AccurateDWPlusDW` of Joldes–Muller–Popescu 2017 (Algorithm 6). For
`x = a + α` and `y = b + β`:

* `(sh, sl) = TwoSum(a, b)`, `(th, tl) = TwoSum(α, β)`, `c = RN(sl + th)`,
* `(vh, vl) = Fast2Sum(sh, c)`, `w = RN(tl + vl)`, the result is `Fast2Sum(vh, w)`.

* `IsBinaryFloat.abs_add_abs_le_of_not_isBinaryFloat_add`: if `a + b` is not a float, then
  `|a| + |b| ≤ 3 |a + b|` (Sterbenz excludes the cancellation of opposite signs with
  `|b| / 2 ≤ |a| ≤ 2 |b|`).
* `accurateDWPlusDW_bound_c`, `accurateDWPlusDW_bound_v`, `accurateDWPlusDW_bound_tl_vl`,
  `accurateDWPlusDW_bound_w`: the bounds on the intermediate values, one rounding after the other
  (each one is needed to know that the next operation does not overflow), the preconditions
  `|c| ≤ |sh|` and `|w| ≤ |vh|` of the two Fast2Sums, and the final bound `5 u² / (1 - 4 u)`.

The rounding hypotheses are the standard model `|RN(t) - t| ≤ u |t|` of an addition, which holds
with subnormals too, and the exact identities of TwoSum and Fast2Sum.
-/

namespace NumLean.Rounding

variable {p : ℕ} {emin : ℤ}

/-- If the sum of two floats is not a float, then `|a| + |b| ≤ 3 |a + b|`: for opposite signs,
Sterbenz makes `a + b = a - (-b)` a float when `|b| / 2 ≤ |a| ≤ 2 |b|`. -/
theorem IsBinaryFloat.abs_add_abs_le_of_not_isBinaryFloat_add {a b : ℝ}
    (ha : IsBinaryFloat p emin a) (hb : IsBinaryFloat p emin b)
    (hab : ¬ IsBinaryFloat p emin (a + b)) : |a| + |b| ≤ 3 * |a + b| := by
  by_contra h
  rw [not_le] at h
  have h1 := le_abs_self (a + b)
  have h2 := neg_abs_le (a + b)
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · rw [abs_of_nonneg ha0, abs_of_nonneg hb0] at h; linarith
  · rw [abs_of_nonneg ha0, abs_of_neg hb0] at h
    refine hab ?_
    have := ha.sub_of_sterbenz hb.neg (by linarith) (by linarith)
    rwa [sub_neg_eq_add] at this
  · rw [abs_of_neg ha0, abs_of_nonneg hb0] at h
    refine hab ?_
    have := hb.sub_of_sterbenz ha.neg (by linarith) (by linarith)
    rwa [sub_neg_eq_add, add_comm] at this
  · rw [abs_of_neg ha0, abs_of_neg hb0] at h; linarith

/-! ### The error bookkeeping of `AccurateDWPlusDW`

`A = |a + b|`, `B = |a| + |b| ≤ 3 A`, `u ≤ 1/8`. The hypotheses are the standard model of each
rounded addition and the exact identities of TwoSum and Fast2Sum. -/

private theorem u_pow_le {u : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) :
    u ^ 2 ≤ 1 / 64 ∧ u ^ 3 ≤ 1 / 512 ∧ u ^ 4 ≤ 1 / 4096 := by
  have h2 := pow_le_pow_left₀ hu0.le hu8 2
  have h3 := pow_le_pow_left₀ hu0.le hu8 3
  have h4 := pow_le_pow_left₀ hu0.le hu8 4
  norm_num at h2 h3 h4
  exact ⟨h2, h3, h4⟩

/-- The sum of the low-order terms: `|sl + th| ≤ u (4 + 3 u) A`, so `c = RN(sl + th)` cannot
overflow (`|sl + th| ≤ |a| + |b|`). -/
theorem accurateDWPlusDW_bound_c {u a b α β sl th tl : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8)
    (hab : |a| + |b| ≤ 3 * |a + b|) (hα : |α| ≤ u * |a|) (hβ : |β| ≤ u * |b|)
    (hsl : |sl| ≤ u * |a + b|) (ht : th + tl = α + β) (htl : |tl| ≤ u * |α + β|) :
    |α + β| ≤ 3 * u * |a + b| ∧ |tl| ≤ 3 * u ^ 2 * |a + b| ∧
      |sl + th| ≤ u * (4 + 3 * u) * |a + b| ∧ |sl + th| ≤ |a| + |b| := by
  have hA := abs_nonneg (a + b)
  have hαβ : |α + β| ≤ 3 * u * |a + b| := by
    have := abs_add_le α β
    nlinarith
  have htl' : |tl| ≤ 3 * u ^ 2 * |a + b| := by
    nlinarith [mul_le_mul_of_nonneg_left hαβ hu0.le]
  have hth : |th| ≤ |α + β| + |tl| := by
    calc |th| = |(α + β) - tl| := by rw [← ht]; ring_nf
      _ ≤ _ := abs_sub _ _
  have hc : |sl + th| ≤ u * (4 + 3 * u) * |a + b| := by
    have := abs_add_le sl th
    nlinarith
  refine ⟨hαβ, htl', hc, hc.trans ?_⟩
  have h1 : u * (4 + 3 * u) ≤ 1 := by nlinarith
  calc u * (4 + 3 * u) * |a + b| ≤ |a + b| := mul_le_of_le_one_left hA h1
    _ ≤ |a| + |b| := abs_add_le a b

/-- `sh + c = S - tl + ε₁` with `S = a + b + α + β` and `ε₁ = c - (sl + th)`. -/
private theorem accurateDWPlusDW_eq {a b α β sh sl th tl c : ℝ} (hs : sh + sl = a + b)
    (ht : th + tl = α + β) : sh + c = (a + b) + (α + β) - tl + (c - (sl + th)) := by
  linarith

private theorem abs_add_add_le (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| := by
  have := abs_add_le (x + y) z
  have := abs_add_le x y
  linarith

/-- The first Fast2Sum: with `ε₁ = c - (sl + th)`, `|c| ≤ |sh|` (its precondition) and
`sh + c = S - tl + ε₁`, where `S = a + b + α + β`, so `|sh + c| ≤ 2 (|a| + |b|)`. -/
theorem accurateDWPlusDW_bound_v {u a b α β sh sl th tl c : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8)
    (hab : |a| + |b| ≤ 3 * |a + b|) (hα : |α| ≤ u * |a|) (hβ : |β| ≤ u * |b|)
    (hs : sh + sl = a + b) (hsl : |sl| ≤ u * |a + b|) (ht : th + tl = α + β)
    (htl : |tl| ≤ u * |α + β|) (hc : |c - (sl + th)| ≤ u * |sl + th|) :
    |c - (sl + th)| ≤ u ^ 2 * (4 + 3 * u) * |a + b| ∧ |c| ≤ |sh| ∧
      |sh + c| ≤ (1 + 3 * u + u ^ 2 * (7 + 3 * u)) * |a + b| ∧
      |sh + c| ≤ 2 * (|a| + |b|) := by
  obtain ⟨hαβ, htl', hlow, -⟩ := accurateDWPlusDW_bound_c hu0 hu8 hab hα hβ hsl ht htl
  obtain ⟨h2, h3, -⟩ := u_pow_le hu0 hu8
  have hA := abs_nonneg (a + b)
  have he1 : |c - (sl + th)| ≤ u ^ 2 * (4 + 3 * u) * |a + b| := by
    nlinarith [mul_le_mul_of_nonneg_left hlow hu0.le]
  have hshc : |sh + c| ≤ (1 + 3 * u + u ^ 2 * (7 + 3 * u)) * |a + b| := by
    have := abs_sub ((a + b) + (α + β)) tl
    have := abs_add_le ((a + b) + (α + β) - tl) (c - (sl + th))
    have := abs_add_le (a + b) (α + β)
    rw [accurateDWPlusDW_eq hs ht]
    nlinarith
  refine ⟨he1, ?_, hshc, ?_⟩
  · have hc1 : |c| ≤ |sl + th| + |c - (sl + th)| := by
      calc |c| = |(sl + th) + (c - (sl + th))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hsh : |a + b| ≤ |sh| + |sl| := by
      calc |a + b| = |sh + sl| := by rw [hs]
        _ ≤ _ := abs_add_le _ _
    -- `|c| ≤ (4 u + 7 u² + 7 u³ + 3 u⁴) A ≤ (1 - u) A ≤ |sh|`
    have hk : u * (4 + 3 * u) + u ^ 2 * (4 + 3 * u) ≤ 1 - u := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hk hA]
  · have hk : 1 + 3 * u + u ^ 2 * (7 + 3 * u) ≤ 2 := by nlinarith
    have := abs_add_le a b
    nlinarith [mul_le_mul_of_nonneg_right hk hA]

/-- The second rounding: `|tl + vl| ≤ |a| + |b|`, so `w = RN(tl + vl)` cannot overflow. -/
theorem accurateDWPlusDW_bound_tl_vl {u a b α β sh sl th tl c vl : ℝ} (hu0 : 0 < u)
    (hu8 : u ≤ 1 / 8) (hab : |a| + |b| ≤ 3 * |a + b|) (hα : |α| ≤ u * |a|) (hβ : |β| ≤ u * |b|)
    (hs : sh + sl = a + b) (hsl : |sl| ≤ u * |a + b|) (ht : th + tl = α + β)
    (htl : |tl| ≤ u * |α + β|) (hc : |c - (sl + th)| ≤ u * |sl + th|)
    (hvl : |vl| ≤ u * |sh + c|) : |tl + vl| ≤ |a| + |b| := by
  obtain ⟨-, htl', -, -⟩ := accurateDWPlusDW_bound_c hu0 hu8 hab hα hβ hsl ht htl
  obtain ⟨-, -, hshc, -⟩ := accurateDWPlusDW_bound_v hu0 hu8 hab hα hβ hs hsl ht htl hc
  obtain ⟨h2, h3, h4⟩ := u_pow_le hu0 hu8
  have hA := abs_nonneg (a + b)
  have hvl' := hvl.trans (mul_le_mul_of_nonneg_left hshc hu0.le)
  have hk : 3 * u ^ 2 + u * (1 + 3 * u + u ^ 2 * (7 + 3 * u)) ≤ 1 := by nlinarith
  have := abs_add_le tl vl
  have := abs_add_le a b
  nlinarith [mul_le_mul_of_nonneg_right hk hA]

/-- The last arithmetic step: `5 u² / (1 - 4 u)` from the sum of the two errors. -/
private theorem accurateDWPlusDW_final {u A S E : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8)
    (hS : (1 - 3 * u) * A ≤ |S|)
    (hE : E ≤ u ^ 2 * |S| + u ^ 2 * (4 + 6 * u + 7 * u ^ 2 + 3 * u ^ 3) * A) :
    E ≤ 5 * u ^ 2 / (1 - 4 * u) * |S| := by
  have h4 : 0 < 1 - 4 * u := by linarith
  have h3 : 0 < 1 - 3 * u := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h4]
  set K := u ^ 2 * (4 + 6 * u + 7 * u ^ 2 + 3 * u ^ 3) with hK_def
  have hK : 0 ≤ K := by positivity
  -- `(1 - 3 u) E ≤ (1 - 3 u) u² |S| + K |S|`
  have hE3 : (1 - 3 * u) * E ≤ (1 - 3 * u) * (u ^ 2 * |S|) + K * |S| := by
    have := mul_le_mul_of_nonneg_left hE h3.le
    have := mul_le_mul_of_nonneg_left hS hK
    nlinarith
  -- `((1 - 3 u) u² + K) (1 - 4 u) ≤ 5 u² (1 - 3 u)`
  have hpoly : ((1 - 3 * u) * u ^ 2 + K) * (1 - 4 * u) ≤ 5 * u ^ 2 * (1 - 3 * u) := by
    rw [hK_def]
    have : 0 ≤ u ^ 3 * (2 + 5 * u + 25 * u ^ 2 + 12 * u ^ 3) := by positivity
    nlinarith
  have hSn := abs_nonneg S
  have h5 : (1 - 3 * u) * (E * (1 - 4 * u)) ≤ (1 - 3 * u) * (5 * u ^ 2 * |S|) := by
    have := mul_le_mul_of_nonneg_right hE3 h4.le
    have := mul_le_mul_of_nonneg_right hpoly hSn
    nlinarith
  exact le_of_mul_le_mul_left h5 h3

private theorem u_pow_le_u {u : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) :
    u ^ 2 ≤ u / 8 ∧ u ^ 3 ≤ u / 64 ∧ u ^ 4 ≤ u / 512 := by
  have h2 : u ^ 2 ≤ u / 8 := by nlinarith
  have h3 : u ^ 3 ≤ u / 64 := by
    have := mul_le_mul_of_nonneg_left h2 hu0.le
    nlinarith
  have h4 : u ^ 4 ≤ u / 512 := by
    have := mul_le_mul_of_nonneg_left h3 hu0.le
    nlinarith
  exact ⟨h2, h3, h4⟩

/-- The bounds in terms of `S`, `A = |a + b|` and `D = u² (7 + 3 u) A`, which bounds `|tl| + |ε₁|`:
`(1 - 3 u) A ≤ |S| ≤ (1 + 3 u) A`, `|S| - D ≤ |sh + c| ≤ |S| + D`, the bound on `|tl + vl|` and
the total error. -/
private theorem accurateDWPlusDW_core {u a b α β sh sl th tl c vh vl w S : ℝ} (hu0 : 0 < u)
    (hu8 : u ≤ 1 / 8) (hab : |a| + |b| ≤ 3 * |a + b|) (hα : |α| ≤ u * |a|) (hβ : |β| ≤ u * |b|)
    (hs : sh + sl = a + b) (hsl : |sl| ≤ u * |a + b|) (ht : th + tl = α + β)
    (htl : |tl| ≤ u * |α + β|) (hc : |c - (sl + th)| ≤ u * |sl + th|)
    (hv : vh + vl = sh + c) (hvl : |vl| ≤ u * |sh + c|)
    (hw : |w - (tl + vl)| ≤ u * |tl + vl|) (hSdef : S = (a + b) + (α + β)) :
    (1 - 3 * u) * |a + b| ≤ |S| ∧ |S| ≤ (1 + 3 * u) * |a + b| ∧
      |S| - u ^ 2 * (7 + 3 * u) * |a + b| ≤ |sh + c| ∧
      |tl + vl| ≤ u * |S| + u ^ 2 * (3 + 7 * u + 3 * u ^ 2) * |a + b| ∧
      |vh + w - S| ≤ u ^ 2 * |S| + u ^ 2 * (4 + 6 * u + 7 * u ^ 2 + 3 * u ^ 3) * |a + b| := by
  obtain ⟨hαβ, htl', -, -⟩ := accurateDWPlusDW_bound_c hu0 hu8 hab hα hβ hsl ht htl
  obtain ⟨he1, -, -, -⟩ := accurateDWPlusDW_bound_v hu0 hu8 hab hα hβ hs hsl ht htl hc
  have hSA : (1 - 3 * u) * |a + b| ≤ |S| := by
    have : |a + b| ≤ |S| + |α + β| := by
      calc |a + b| = |S - (α + β)| := by rw [hSdef]; ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  have hSA' : |S| ≤ (1 + 3 * u) * |a + b| := by
    have := abs_add_le (a + b) (α + β)
    rw [hSdef]; linarith
  have heq : sh + c = S - tl + (c - (sl + th)) := by
    rw [hSdef]; exact accurateDWPlusDW_eq hs ht
  have hd : |tl| + |c - (sl + th)| ≤ u ^ 2 * (7 + 3 * u) * |a + b| := by linarith
  have hshc : |sh + c| ≤ |S| + u ^ 2 * (7 + 3 * u) * |a + b| := by
    have := abs_sub S tl
    have := abs_add_le (S - tl) (c - (sl + th))
    rw [heq]; linarith
  have hshc' : |S| - u ^ 2 * (7 + 3 * u) * |a + b| ≤ |sh + c| := by
    have hS' : S = (sh + c) + tl - (c - (sl + th)) := by rw [heq]; ring
    have h1 := abs_sub ((sh + c) + tl) (c - (sl + th))
    have h2 := abs_add_le (sh + c) tl
    rw [← hS'] at h1
    linarith
  have hvl' := hvl.trans (mul_le_mul_of_nonneg_left hshc hu0.le)
  have htv : |tl + vl| ≤ u * |S| + u ^ 2 * (3 + 7 * u + 3 * u ^ 2) * |a + b| := by
    have := abs_add_le tl vl
    linarith
  have he2 := hw.trans (mul_le_mul_of_nonneg_left htv hu0.le)
  have hres : vh + w - S = (c - (sl + th)) + (w - (tl + vl)) := by
    have : vh = sh + c - vl := by linarith
    rw [this, heq]; ring
  refine ⟨hSA, hSA', hshc', htv, ?_⟩
  rw [hres]
  have := abs_add_le (c - (sl + th)) (w - (tl + vl))
  linarith

/-- The final rounding and the bound. With `ε₂ = w - (tl + vl)` and `vh + vl = sh + c`, the result
`vh + w` is `S + ε₁ + ε₂`; it is accurate to `5 u² / (1 - 4 u)`, `|w| ≤ |vh|` (the precondition of
the final Fast2Sum) and `|vh + w| ≤ 2 (|a| + |b|)` (no overflow). -/
theorem accurateDWPlusDW_bound_w {u a b α β sh sl th tl c vh vl w : ℝ} (hu0 : 0 < u)
    (hu8 : u ≤ 1 / 8) (hab : |a| + |b| ≤ 3 * |a + b|) (hα : |α| ≤ u * |a|) (hβ : |β| ≤ u * |b|)
    (hs : sh + sl = a + b) (hsl : |sl| ≤ u * |a + b|) (ht : th + tl = α + β)
    (htl : |tl| ≤ u * |α + β|) (hc : |c - (sl + th)| ≤ u * |sl + th|)
    (hv : vh + vl = sh + c) (hvl : |vl| ≤ u * |sh + c|)
    (hw : |w - (tl + vl)| ≤ u * |tl + vl|) :
    let S := a + b + α + β
    |w| ≤ |vh| ∧ |vh + w| ≤ 2 * (|a| + |b|) ∧ |vh + w - S| ≤ 5 * u ^ 2 / (1 - 4 * u) * |S| := by
  intro S
  have hSdef : S = (a + b) + (α + β) := by simp only [S]; ring
  clear_value S
  obtain ⟨hSA, hSA', hshc', htv, hE⟩ :=
    accurateDWPlusDW_core hu0 hu8 hab hα hβ hs hsl ht htl hc hv hvl hw hSdef
  obtain ⟨h2, h3, h4⟩ := u_pow_le_u hu0 hu8
  have hA := abs_nonneg (a + b)
  have hS0 := abs_nonneg S
  refine ⟨?_, ?_, accurateDWPlusDW_final hu0 hu8 hSA hE⟩
  · -- `|w| ≤ 9/8 · 9/40 |S|` and `|vh| ≥ 7/8 · 4/5 |S|`
    have hAS : |a + b| ≤ 8 / 5 * |S| := by
      have := mul_le_mul_of_nonneg_right hu8 hA
      linarith
    have hk1 : u ^ 2 * (3 + 7 * u + 3 * u ^ 2) ≤ u / 2 := by linarith
    have htv' : |tl + vl| ≤ 9 / 40 * |S| := by
      have h1 := mul_le_mul_of_nonneg_right hk1 hA
      have h2 := mul_le_mul_of_nonneg_left hAS (by linarith : (0 : ℝ) ≤ u / 2)
      have h3 := mul_le_mul_of_nonneg_right hu8 hS0
      linarith
    have hw1 : |w| ≤ 81 / 320 * |S| := by
      have : |w| ≤ |tl + vl| + |w - (tl + vl)| := by
        calc |w| = |(tl + vl) + (w - (tl + vl))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h1 := hw.trans (mul_le_mul_of_nonneg_left htv' hu0.le)
      have h2 := mul_le_mul_of_nonneg_right hu8 hS0
      linarith
    have hshc2 : 4 / 5 * |S| ≤ |sh + c| := by
      have hk2 : u ^ 2 * (7 + 3 * u) ≤ 1 / 8 := by linarith
      have h1 := mul_le_mul_of_nonneg_right hk2 hA
      linarith
    have hvh : |sh + c| ≤ |vh| + |vl| := by
      calc |sh + c| = |vh + vl| := by rw [hv]
        _ ≤ _ := abs_add_le _ _
    have h1 := mul_le_mul_of_nonneg_left hshc2 (by linarith : (0 : ℝ) ≤ 1 - u)
    have h2 := mul_le_mul_of_nonneg_left hshc2 hu0.le
    have h3 := mul_le_mul_of_nonneg_right hu8 (abs_nonneg (sh + c))
    linarith
  · have h1 : |vh + w| ≤ |S| + |vh + w - S| := by
      calc |vh + w| = |S + (vh + w - S)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 := abs_add_le a b
    have hk : 1 + 3 * u + u ^ 2 * (1 + 3 * u) + u ^ 2 * (4 + 6 * u + 7 * u ^ 2 + 3 * u ^ 3) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h4 hu0.le
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right hk hA
    have h4 := mul_le_mul_of_nonneg_left hSA' (by positivity : (0 : ℝ) ≤ u ^ 2)
    linarith

end NumLean.Rounding
