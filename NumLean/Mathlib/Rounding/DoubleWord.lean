/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.ErrorFreeGrid
@[expose] public section

/-!
# The error analysis of double-word addition and multiplication, over `ℝ`

Pure real analysis for `DoubleDouble.add` (`Scalar/Internal/DoubleDouble/Add.lean`), the accurate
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
  This is the case where `a + b` is not a float.
* The case where `a + b` is a float (then `sh = a + b`, `sl = 0`, `c = th`):
  `accurateDWPlusDW_bound_exact` (no cancellation in `sh + th`: one rounding, `2 u² / (1 - u)`),
  `accurateDWPlusDW_lattice` (with cancellation, `|sh| < 2 |th|`, `sh` lies on a lattice `2^t ℤ`
  with `|th| < 2^(t+1)`) and `accurateDWPlusDW_exact_of_lattice` (then `sh + th` is a float and the
  last Fast2Sum satisfies the exponent condition, so the result is exact).

The error bookkeeping of the double-word products `DoubleDouble.mulF` (`DWTimesFP3`, Algorithm 9) and
`DoubleDouble.mul` (`DWTimesDW3`, Algorithm 12) of `Scalar/Internal/DoubleDouble/Mul.lean` is at the end
of the file: `dwTimesFP3_bound_t`, `dwTimesFP3_bound_e` (the two roundings of `mulF`) and
`dwTimesDW3_bound_tl0`, `_tl1`, `_cl2`, `_cl3` (the four roundings of `mul`, one after the other) and
`dwTimesDW3_bound_final` (the arithmetic of the last step).

The rounding hypotheses are the standard model `|RN(t) - t| ≤ u |t|` of an addition, which holds
with subnormals too, the exact identities of TwoSum and Fast2Sum, and, in the exact case, the grid
facts of `ErrorFreeGrid.lean` (the half spacing of a low part, lattices of floats).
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
    u ^ 2 ≤ 1 / 64 ∧ u ^ 3 ≤ 1 / 512 ∧ u ^ 4 ≤ 1 / 4096 ∧ u ^ 5 ≤ 1 / 32768 ∧
      u ^ 6 ≤ 1 / 262144 := by
  have h2 := pow_le_pow_left₀ hu0.le hu8 2
  have h3 := pow_le_pow_left₀ hu0.le hu8 3
  have h4 := pow_le_pow_left₀ hu0.le hu8 4
  have h5 := pow_le_pow_left₀ hu0.le hu8 5
  have h6 := pow_le_pow_left₀ hu0.le hu8 6
  norm_num at h2 h3 h4 h5 h6
  exact ⟨h2, h3, h4, h5, h6⟩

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
  obtain ⟨h2, h3, h4, -⟩ := u_pow_le hu0 hu8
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

/-! ### The exact case: `a + b` is a float

Then `sh = a + b`, `sl = 0` and `c = th` exactly, and `S = sh + th + tl`. If there is no
cancellation in `sh + th` (`|th| ≤ |sh + th|`), the only error is the rounding of `w`
(`accurateDWPlusDW_bound_exact`). Otherwise `|sh| < 2 |th|`, which forces `a` and `b` into one
binade up to a factor 2 (`accurateDWPlusDW_lattice`); then `sh` lies on a lattice coarse enough for
both Fast2Sums to be exact and for `sh + th` to be a float (`accurateDWPlusDW_exact_of_lattice`), and
the result is exact. -/

/-- `|b| ≤ |a| ≤ 2 |b|`: the lows are at most `2^(E+1-p)` and `2^(E-p)` for `2^E ≤ |b| < 2^(E+1)`,
so `th` is below `2^(E+2-p)`, and `a + b` lies on the lattice `2^max(E+1-p, emin)`. -/
private theorem accurateDWPlusDW_lattice_aux (hp : 1 ≤ p) {a b α β th : ℝ}
    (ha : IsBinaryFloat p emin a) (hb : IsBinaryFloat p emin b)
    (hα : IsBinaryFloat p emin α) (hβ : IsBinaryFloat p emin β)
    (hna : IsNearestFloat p emin (a + α) a) (hnb : IsNearestFloat p emin (b + β) b)
    (hba : |b| ≤ |a|) (hab : |a| ≤ 2 * |b|) (hb0 : b ≠ 0) (hth : 7 / 8 * |th| ≤ |α + β|) :
    ∃ t : ℤ, emin ≤ t ∧ OnGrid t (a + b) ∧ |th| < 2 ^ (t + 1) := by
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (abs_pos.2 hb0) (by norm_num : (1 : ℝ) < 2)
  have hq : (0 : ℝ) < 2 ^ (E - (p : ℤ)) := zpow_pos (by norm_num) _
  have h2E : (2 : ℝ) ^ (E + 1 + 1) = 2 * 2 ^ (E + 1) := by
    rw [zpow_add_one₀ two_ne_zero (E + 1)]; ring
  have haE : |a| < 2 ^ (E + 1 + 1) := by rw [h2E]; linarith
  have hαE := hna.abs_le_two_zpow_of_abs_lt hp hα haE
  have hβE := hnb.abs_le_two_zpow_of_abs_lt hp hβ hE2
  have h1 : (2 : ℝ) ^ (E + 1 - (p : ℤ)) = 2 * 2 ^ (E - (p : ℤ)) := by
    rw [show E + 1 - (p : ℤ) = (E - p) + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
  have h2 : (2 : ℝ) ^ (E + 1 - (p : ℤ) + 1) = 4 * 2 ^ (E - (p : ℤ)) := by
    rw [zpow_add_one₀ two_ne_zero, h1]; ring
  refine ⟨max (E + 1 - p) emin, le_max_right _ _, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := ha.exists_eq_int_mul_max (E := E) (hE1.trans hba)
    obtain ⟨L, hL⟩ := hb.exists_eq_int_mul_max hE1
    exact ⟨K + L, by rw [hK, hL]; push_cast; ring⟩
  · have hs : |α + β| ≤ 3 * 2 ^ (E - (p : ℤ)) := by
      have := abs_add_le α β
      rw [h1] at hαE
      linarith
    have : |th| < 2 ^ (E + 1 - (p : ℤ) + 1) := by rw [h2]; linarith
    exact this.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- **The lattice of the cancelling case.** For high parts `a`, `b` (nearest floats of `a + α`,
`b + β`, with `|α| ≤ 2^(-p) |a|`, `|β| ≤ 2^(-p) |b|`, `p ≥ 3`) and `th` with
`7/8 |th| ≤ |α + β|`, if `|a + b| < 2 |th|` then `a + b` lies on a lattice `2^t ℤ`, `t ≥ emin`, with
`|th| < 2^(t+1)`. -/
theorem accurateDWPlusDW_lattice (hp : 3 ≤ p) {a b α β th : ℝ}
    (ha : IsBinaryFloat p emin a) (hb : IsBinaryFloat p emin b)
    (hα : IsBinaryFloat p emin α) (hβ : IsBinaryFloat p emin β)
    (hna : IsNearestFloat p emin (a + α) a) (hnb : IsNearestFloat p emin (b + β) b)
    (hαa : |α| ≤ 2 ^ (-(p : ℤ)) * |a|) (hβb : |β| ≤ 2 ^ (-(p : ℤ)) * |b|)
    (hth : 7 / 8 * |th| ≤ |α + β|) (hsh : |a + b| < 2 * |th|) :
    ∃ t : ℤ, emin ≤ t ∧ OnGrid t (a + b) ∧ |th| < 2 ^ (t + 1) := by
  have hu8 : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 / 8 := by
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ 2 ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hu0 : (0 : ℝ) < 2 ^ (-(p : ℤ)) := zpow_pos (by norm_num) _
  have hαa' : |α| ≤ 1 / 8 * |a| := hαa.trans (mul_le_mul_of_nonneg_right hu8 (abs_nonneg a))
  have hβb' : |β| ≤ 1 / 8 * |b| := hβb.trans (mul_le_mul_of_nonneg_right hu8 (abs_nonneg b))
  have hαβ := abs_add_le α β
  -- `|a + b| < 2/7 (|a| + |b|)`
  have hsum : |a + b| < 2 / 7 * (|a| + |b|) := by linarith
  have h1 : |a| - |b| ≤ |a + b| := by
    have := abs_sub_abs_le_abs_sub a (-b); rwa [abs_neg, sub_neg_eq_add] at this
  have h2 : |b| - |a| ≤ |a + b| := by
    have := abs_sub_abs_le_abs_sub b (-a); rwa [abs_neg, sub_neg_eq_add, add_comm] at this
  have hab : |a| ≤ 2 * |b| := by linarith
  have hba : |b| ≤ 2 * |a| := by linarith
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hab
    have : a = 0 := abs_nonpos_iff.1 (by linarith)
    rw [this, h0] at hsum; simp at hsum
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hba
    exact hb0 (abs_nonpos_iff.1 (by linarith))
  rcases le_total |b| |a| with h | h
  · exact accurateDWPlusDW_lattice_aux (by omega) ha hb hα hβ hna hnb h hab hb0 hth
  · rw [add_comm a b]
    exact accurateDWPlusDW_lattice_aux (by omega) hb ha hβ hα hnb hna h hba ha0
      (by rwa [add_comm β α])

/-- **The cancelling case is exact.** If `s` lies on the lattice `2^t ℤ`, `t ≥ emin`, `th` is a
float with `|th| < 2^(t+1)` and `|s + th| < |th|`, then `s + th` is a float; and if
`|tl| ≤ 2^(-p) |th|`, the pair `(s + th, tl)` satisfies the exponent condition of Fast2Sum. -/
theorem accurateDWPlusDW_exact_of_lattice (hp : 1 ≤ p) {s th tl : ℝ} {t : ℤ} (ht : emin ≤ t)
    (hs : OnGrid t s) (hth : IsBinaryFloat p emin th) (htht : |th| < 2 ^ (t + 1))
    (hlt : |s + th| < |th|) (htl : |tl| ≤ 2 ^ (-(p : ℤ)) * |th|) :
    IsBinaryFloat p emin (s + th) ∧
      (s + th = 0 ∨ ∃ E : ℤ, (2 : ℝ) ^ E ≤ |s + th| ∧ |tl| < 2 ^ (E + 1)) := by
  have hth0 : th ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlt; exact absurd hlt (not_lt.2 (abs_nonneg _))
  obtain ⟨Et, hEt1, hEt2⟩ := exists_mem_Ico_zpow (abs_pos.2 hth0) (by norm_num : (1 : ℝ) < 2)
  have hEtt : Et ≤ t := by
    by_contra h
    have : (2 : ℝ) ^ (t + 1) ≤ 2 ^ Et := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  set t' := max (Et + 1 - (p : ℤ)) emin with ht'
  have ht't : t' ≤ t := max_le (by omega) ht
  obtain ⟨M, hM⟩ := hth.exists_eq_int_mul_max hEt1
  obtain ⟨K, rfl⟩ := hs
  have hsum : (K : ℝ) * 2 ^ t + th = ((K * 2 ^ (t - t').toNat + M : ℤ) : ℝ) * 2 ^ t' := by
    rw [hM, int_mul_two_zpow_eq_of_le K ht't]; push_cast; ring
  have hlat : |(K : ℝ) * 2 ^ t + th| < 2 ^ ((p : ℤ) + t') :=
    (hlt.trans hEt2).trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [hsum] at hlat ⊢
  refine ⟨isBinaryFloat_int_mul_two_zpow (abs_int_lt_of_abs_mul_lt hlat) (le_max_right _ _), ?_⟩
  rcases eq_zero_or_two_zpow_le_abs_of_lattice ⟨_, rfl⟩ with h0 | hle
  · exact Or.inl h0
  · refine Or.inr ⟨t', hle, ?_⟩
    have h1 : (2 : ℝ) ^ (-(p : ℤ)) * |th| < 2 ^ (-(p : ℤ)) * 2 ^ (Et + 1) :=
      mul_lt_mul_of_pos_left hEt2 (zpow_pos (by norm_num) _)
    rw [← zpow_add₀ two_ne_zero] at h1
    calc |tl| < 2 ^ (-(p : ℤ) + (Et + 1)) := htl.trans_lt h1
      _ ≤ 2 ^ (t' + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **No cancellation: one rounding.** If `vh + vl = sh + th` exactly (Fast2Sum), `|tl| ≤ u |th|`,
`|vl| ≤ u |sh + th|` and `w` is `tl + vl` rounded, and `|th| ≤ |sh + th|`, then the result
`vh + w` is accurate to `2 u² / (1 - u) ≤ 5 u² / (1 - 4 u)` against `S = sh + th + tl`,
`|w| ≤ |vh|` (the precondition of the final Fast2Sum), and `|vh + w| ≤ 3/2 |sh + th|`. -/
theorem accurateDWPlusDW_bound_exact {u sh th tl vh vl w : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8)
    (htl : |tl| ≤ u * |th|) (hv : vh + vl = sh + th) (hvl : |vl| ≤ u * |sh + th|)
    (hw : |w - (tl + vl)| ≤ u * |tl + vl|) (hnc : |th| ≤ |sh + th|) :
    let S := sh + th + tl
    |tl + vl| ≤ 2 * u * |sh + th| ∧ |w| ≤ |vh| ∧ |vh + w| ≤ 3 / 2 * |sh + th| ∧
      |vh + w - S| ≤ 5 * u ^ 2 / (1 - 4 * u) * |S| := by
  intro S
  have hSdef : S = sh + th + tl := rfl
  clear_value S
  set A := |sh + th| with hA_def
  have hA : 0 ≤ A := abs_nonneg _
  have htl' : |tl| ≤ u * A := htl.trans (mul_le_mul_of_nonneg_left hnc hu0.le)
  have htv : |tl + vl| ≤ 2 * u * A := by
    have := abs_add_le tl vl; linarith
  have he2 := hw.trans (mul_le_mul_of_nonneg_left htv hu0.le)
  have hres : vh + w - S = w - (tl + vl) := by rw [hSdef]; linarith
  have hS : (1 - u) * A ≤ |S| := by
    have : A ≤ |S| + |tl| := by
      calc A = |S - tl| := by rw [hSdef, hA_def]; ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  have hw1 : |w| ≤ |tl + vl| + |w - (tl + vl)| := by
    calc |w| = |(tl + vl) + (w - (tl + vl))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hvh : A ≤ |vh| + |vl| := by
    calc A = |vh + vl| := by rw [hv]
      _ ≤ _ := abs_add_le _ _
  have hu2 : u * (2 * u * A) ≤ 1 / 8 * (2 * u * A) :=
    mul_le_mul_of_nonneg_right hu8 (by positivity)
  have huA : u * A ≤ 1 / 8 * A := mul_le_mul_of_nonneg_right hu8 hA
  refine ⟨htv, by linarith, ?_, ?_⟩
  · have : |vh + w| ≤ |vh| + |w| := abs_add_le _ _
    have : |vh| ≤ A + |vl| := by
      calc |vh| = |(sh + th) - vl| := by rw [← hv]; ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  · rw [hres]
    have h4 : 0 < 1 - 4 * u := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h4]
    have h5 : 2 * u ^ 2 * A * (1 - 4 * u) ≤ 5 * u ^ 2 * ((1 - u) * A) := by
      have : 0 ≤ u ^ 2 * A * (3 + 3 * u) := by positivity
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 5 * u ^ 2)
    have h7 : |w - (tl + vl)| * (1 - 4 * u) ≤ 2 * u ^ 2 * A * (1 - 4 * u) := by
      have : |w - (tl + vl)| ≤ 2 * u ^ 2 * A := by nlinarith
      exact mul_le_mul_of_nonneg_right this h4.le
    linarith

/-! ### The error bookkeeping of `DWTimesFP3` and `DWTimesDW3`

The double-word products `DoubleDouble.mulF` (JMP 2017, Algorithm 9, `DWTimesFP3`) and
`DoubleDouble.mul` (Algorithm 12, `DWTimesDW3`) of `Scalar/Internal/DoubleDouble/Mul.lean`, in ℝ.
`P = a y` (resp. `M = |a b|`) is the exact product of the high parts, `η ≤ u³ M` the absolute
underflow error of an FMA, `u ≤ 1/8`. With `αβ = α β`, `aβ = a β`, `αb = α b` the exact products
and `e0 = tl0 - αβ`, `e1 = tl1 - (aβ + tl0)`, `e2 = cl2 - (αb + tl1)`, `e3 = cl3 - (cl1 + cl2)` the
rounding errors, the lemmas bound them one after the other (each bound is needed to know that the
next operation does not overflow). `dwTimesFP3_bound_t`, `dwTimesFP3_bound_e` are for `mulF`;
`dwTimesDW3_bound_tl0`, `_tl1`, `_cl2`, `_cl3` and `_final` for `mul`. -/


/-- The first step of `DWTimesFP3`: with `P = a y`, `(ch, cl1) = twoProd a y` (`ch + cl1 = P`,
`|cl1| ≤ u |ch|`) and `|α y| ≤ u |P|`, the sum `t = α y + cl1` of the low-order FMA is small,
`(1 - u) |t| ≤ u (2 - u) |P|`, and `ch` is within `1 ± u` of `P`. -/
theorem dwTimesFP3_bound_t {u P αy ch cl1 : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4)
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

/-- The second step of `DWTimesFP3`: with `t = α y + cl1` and `cl3` the FMA `α y + cl1` rounded,
`|cl3 - t| ≤ u |t| + η` and `η ≤ u³ |P|`, the error `cl3 - t` is at most `2 u² |P| / (1 - u)`
(as `(1 - u)² |cl3 - t| ≤ 2 u² (1 - u) |P|`), `|cl3| ≤ |ch|` (the precondition of the final
Fast2Sum) and `|ch + cl3| ≤ 2 |P|` (no overflow). -/
theorem dwTimesFP3_bound_e {u P αy ch cl1 cl3 η : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4)
    (hsum : ch + cl1 = P) (h1 : |cl1| ≤ u * |ch|) (h3 : |αy| ≤ u * |P|)
    (hη : η ≤ u ^ 3 * |P|) (he : |cl3 - (αy + cl1)| ≤ u * |αy + cl1| + η) :
    |cl3| ≤ |ch| ∧ (1 - u) ^ 2 * |cl3 - (αy + cl1)| ≤ 2 * u ^ 2 * (1 - u) * |P| ∧
      |ch + cl3| ≤ 2 * |P| := by
  obtain ⟨ht, hch1, hch2⟩ := dwTimesFP3_bound_t hu0 hu4 hsum h1 h3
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

/-- The first rounding of `DWTimesDW3`, `tl0 = RN(α β)`: its error `e0` is at most `2 u³ M`, and
`|a β + tl0| ≤ (u + u² + 2 u³) M ≤ M` (no overflow of the next FMA). -/
theorem dwTimesDW3_bound_tl0 {u M η αβ aβ tl0 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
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

/-- The second rounding of `DWTimesDW3`, `tl1 = ROps.fma a β tl0`: its error `e1` is at most
`(u² + 2 u³ + 2 u⁴) M`, and `|α b + tl1| ≤ (2 u + 2 u² + 4 u³ + 2 u⁴) M ≤ M`. -/
theorem dwTimesDW3_bound_tl1 {u M η aβ αb tl0 tl1 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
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

/-- The third rounding of `DWTimesDW3`, `cl2 = ROps.fma α b tl1`, with `|cl1| ≤ u M + η` from the
`twoProd`: its error `e2` is at most `(2 u² + 3 u³ + 4 u⁴ + 2 u⁵) M`, and
`|cl1 + cl2| ≤ (3 u + 4 u² + 8 u³ + 6 u⁴ + 2 u⁵) M ≤ M`. -/
theorem dwTimesDW3_bound_cl2 {u M η αb tl1 cl1 cl2 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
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
theorem dwTimesDW3_bound_cl3 {u M η ch cl1 cl2 cl3 P e0 e1 e2 : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8)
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

/-- The arithmetic of the last step of `mul_spec`: `u² (6 + 11 u + 14 u² + 8 u³ + 2 u⁴) M` is at
most `6 u² / (1 - 4 u)` times `|xy|`, for `(1 - u)² M ≤ |xy|` and `u ≤ 1/8`. -/
theorem dwTimesDW3_bound_final {u M E xy : ℝ} (hu0 : 0 < u) (hu8 : u ≤ 1 / 8) (hM : 0 ≤ M)
    (hE : |E| ≤ u ^ 2 * (6 + 11 * u + 14 * u ^ 2 + 8 * u ^ 3 + 2 * u ^ 4) * M)
    (hxy : (1 - u) ^ 2 * M ≤ |xy|) : |E| ≤ 6 * u ^ 2 / (1 - 4 * u) * |xy| := by
  have h4 : 0 < 1 - 4 * u := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h4]
  have hpos : 0 ≤ u ^ 2 * M * (u + 36 * u ^ 2 + 48 * u ^ 3 + 30 * u ^ 4 + 8 * u ^ 5) := by positivity
  calc |E| * (1 - 4 * u) ≤ u ^ 2 * (6 + 11 * u + 14 * u ^ 2 + 8 * u ^ 3 + 2 * u ^ 4) * M * (1 - 4 * u) :=
        mul_le_mul_of_nonneg_right hE h4.le
    _ ≤ 6 * u ^ 2 * ((1 - u) ^ 2 * M) := by nlinarith
    _ ≤ 6 * u ^ 2 * |xy| := mul_le_mul_of_nonneg_left hxy (by positivity)

end NumLean.Rounding
