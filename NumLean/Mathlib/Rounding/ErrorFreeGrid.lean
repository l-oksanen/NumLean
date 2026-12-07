/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.BinaryFormat
@[expose] public section

/-!
# Error-free transformations on the binary grid, over `ℝ`

Pure real analysis, in the vocabulary of `BinaryFormat.lean` (`IsBinaryFloat`, `IsNearestFloat`,
ties in any way, no upper exponent bound). Every statement is about reals `x y` of the grid and a
nearest float `r` of an exact result; `Rounding/Internal/IEEE/ErrorFree.lean` transports them to the
algorithms Fast2Sum, TwoSum and TwoProduct of `Rounding/ErrorFree.lean`.

* `IsNearestFloat.isBinaryFloat_sub_add`: the rounding error `(x + y) - r` of a sum is a float.
* `IsNearestFloat.abs_sub_le_of_normal`: `|r - v| ≤ 2^(-p) |r|` when `r` is a normal number.
* `IsNearestFloat.isBinaryFloat_sub_of_abs_le`: Fast2Sum, `r - x` is a float if `|y| ≤ |x|`.
* `IsNearestFloat.isBinaryFloat_sub_of_exponent_le`: Fast2Sum under the exponent condition
  (`2^E ≤ |x|`, `|y| < 2^(E+1)`), so also for `|y| > |x|` in one binade.
* `IsNearestFloat.abs_le_two_zpow_of_abs_lt`: if `r` is a nearest float of `r + e` and `e` is a
  float, then `e` is at most half the spacing at `r` (`|r| < 2^(E+1)` gives `|e| ≤ 2^(E-p)`).
* `IsNearestFloat.isBinaryFloat_sub_sub` and `isBinaryFloat_sub_sub_sub`: the two exactness facts
  of Knuth's TwoSum (`s - a'` and `a - a'`).
* `IsNearestFloat.isBinaryFloat_mul_sub`: the rounding error of a product is a float if the
  product is not too small (`2^(emin + 2p - 1) ≤ |x y|`).

None of them needs `x + y` to be a float, and none assumes the exponents of `x` and `y` are in
any relation. They hold with subnormals.
-/

namespace NumLean.Rounding

variable {p : ℕ} {emin : ℤ}

/-! ### Integers on a lattice -/

theorem abs_int_lt_of_abs_mul_lt {K t : ℤ} (h : |(K : ℝ) * 2 ^ t| < 2 ^ ((p : ℤ) + t)) :
    |K| < 2 ^ p := by
  have h2 : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) _
  rw [abs_mul, abs_of_pos h2, zpow_add₀ two_ne_zero, zpow_natCast] at h
  have := lt_of_mul_lt_mul_right h h2.le
  exact_mod_cast this

theorem abs_int_le_of_abs_mul_le {K t : ℤ} (h : |(K : ℝ) * 2 ^ t| ≤ 2 ^ ((p : ℤ) + t)) :
    |K| ≤ 2 ^ p := by
  have h2 : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) _
  rw [abs_mul, abs_of_pos h2, zpow_add₀ two_ne_zero, zpow_natCast] at h
  have := le_of_mul_le_mul_right h h2
  exact_mod_cast this

/-- `K · 2^t` is a float for `|K| ≤ 2^p` and `t ≥ emin` (`K = ±2^p` is `±2^(p-1) · 2^(t+1)`). -/
theorem isBinaryFloat_int_mul_two_zpow_of_abs_le (hp : 1 ≤ p) {K t : ℤ} (hK : |K| ≤ 2 ^ p)
    (ht : emin ≤ t) : IsBinaryFloat p emin (K * 2 ^ t) := by
  rcases lt_or_eq_of_le hK with h | h
  · exact isBinaryFloat_int_mul_two_zpow h ht
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hq : (0 : ℤ) < 2 ^ q := by positivity
    have hK2 : K = 2 ^ (q + 1) ∨ K = -2 ^ (q + 1) := abs_eq (by positivity) |>.1 h
    have hlt : |(2 : ℤ) ^ q| < 2 ^ (q + 1) := by
      rw [abs_of_pos hq, pow_succ]; omega
    rcases hK2 with rfl | rfl
    · refine ⟨2 ^ q, t + 1, by omega, hlt, ?_⟩
      push_cast
      rw [zpow_add₀ two_ne_zero, zpow_one]; ring
    · refine ⟨-2 ^ q, t + 1, by omega, by simpa using hlt, ?_⟩
      push_cast
      rw [zpow_add₀ two_ne_zero, zpow_one]; ring

/-- A real on the lattice `2^emin ℤ` of magnitude below `2^(p + emin)` is a float. -/
theorem isBinaryFloat_of_lattice_emin {v : ℝ} (hk : OnGrid emin v)
    (hv : |v| < 2 ^ ((p : ℤ) + emin)) : IsBinaryFloat p emin v := by
  obtain ⟨K, rfl⟩ := hk
  exact isBinaryFloat_int_mul_two_zpow (abs_int_lt_of_abs_mul_lt hv) le_rfl

/-- The sum of two floats of magnitude below `2^(p + emin)` is a float. -/
theorem IsBinaryFloat.add_of_abs_lt {x y : ℝ} (hx : IsBinaryFloat p emin x)
    (hy : IsBinaryFloat p emin y) (h : |x + y| < 2 ^ ((p : ℤ) + emin)) :
    IsBinaryFloat p emin (x + y) := by
  obtain ⟨K, rfl⟩ := hx.exists_eq_int_mul_two_zpow_emin
  obtain ⟨L, rfl⟩ := hy.exists_eq_int_mul_two_zpow_emin
  refine isBinaryFloat_of_lattice_emin ⟨K + L, by push_cast; ring⟩ h

/-- If `x` is a float and `x / 2` is not, then `x` is a multiple of `2^emin` below `2^(p + emin)`. -/
theorem IsBinaryFloat.abs_lt_of_not_half {x : ℝ} (hx : IsBinaryFloat p emin x)
    (h : ¬ IsBinaryFloat p emin (x / 2)) : |x| < 2 ^ ((p : ℤ) + emin) := by
  obtain ⟨M, e, he, hM, rfl⟩ := hx
  by_cases hee : emin + 1 ≤ e
  · exact absurd ⟨M, e - 1, by omega, hM, by
      rw [zpow_sub₀ two_ne_zero, zpow_one]; ring⟩ h
  · have : e = emin := by omega
    subst this
    have hM' : |(M : ℝ)| < 2 ^ p := by exact_mod_cast hM
    have h2 : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos h2, zpow_add₀ two_ne_zero, zpow_natCast]
    exact mul_lt_mul_of_pos_right hM' h2

/-! ### The rounding error of a sum is a float -/

/-- A float of magnitude at least `2^(p + g)` lies on the lattice `2^g ℤ`. -/
theorem IsBinaryFloat.exists_eq_int_mul_of_two_zpow_le {r : ℝ} {g : ℤ}
    (hr : IsBinaryFloat p emin r) (h : (2 : ℝ) ^ ((p : ℤ) + g) ≤ |r|) :
    OnGrid g r := by
  obtain ⟨K, hK⟩ := hr.exists_eq_int_mul_of_le_abs h
  refine ⟨2 * K, ?_⟩
  rw [hK]
  have : (p : ℤ) + g + 1 - p = g + 1 := by ring
  rw [this, zpow_add₀ two_ne_zero, zpow_one]
  push_cast; ring

/-- The core of `isBinaryFloat_add_sub`: the exponent of `x` is the smaller one. -/
theorem isBinaryFloat_add_sub_core (hp : 1 ≤ p) {x y r : ℝ} {Mx My ex ey : ℤ}
    (hex : emin ≤ ex) (hMx : |Mx| < 2 ^ p) (hx : x = Mx * 2 ^ ex)
    (hy : y = My * 2 ^ ey) (hle : ex ≤ ey)
    (h : IsNearestFloat p emin (x + y) r) (hmin : |r - (x + y)| ≤ |x|) :
    IsBinaryFloat p emin (x + y - r) := by
  have hsum : x + y = ((Mx + My * 2 ^ (ey - ex).toNat : ℤ) : ℝ) * 2 ^ ex := by
    rw [hx, hy, int_mul_two_zpow_eq_of_le My hle]; push_cast; ring
  by_cases hv : |x + y| < 2 ^ ((p : ℤ) + ex)
  · have hvF : IsBinaryFloat p emin (x + y) := by
      rw [hsum] at hv ⊢
      exact isBinaryFloat_int_mul_two_zpow (abs_int_lt_of_abs_mul_lt hv) hex
    rw [h.eq_of_isBinaryFloat hvF, sub_self]
    exact isBinaryFloat_zero
  · replace hv := not_lt.1 hv
    have hf : IsBinaryFloat p emin ((2 : ℝ) ^ ((p : ℤ) + ex)) :=
      isBinaryFloat_two_zpow hp (by omega)
    have hr_ge : (2 : ℝ) ^ ((p : ℤ) + ex) ≤ |r| := by
      have := h.le_abs_of_le_abs hf (by rwa [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)])
      rwa [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at this
    obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_two_zpow_le hr_ge
    have hu : x + y - r = ((Mx + My * 2 ^ (ey - ex).toNat - K : ℤ) : ℝ) * 2 ^ ex := by
      rw [hsum, hK]; push_cast; ring
    have hbd : |x + y - r| ≤ |Mx| * 2 ^ ex := by
      rw [abs_sub_comm]
      refine hmin.trans ?_
      rw [hx, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      simp
    rw [hu, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at hbd
    have h3 := le_of_mul_le_mul_right hbd (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
    have h4 : |Mx + My * 2 ^ (ey - ex).toNat - K| ≤ |Mx| := by exact_mod_cast h3
    rw [hu]
    exact isBinaryFloat_int_mul_two_zpow (lt_of_le_of_lt h4 hMx) hex

/-- **The rounding error of a sum is a float.** If `x`, `y` are floats and `r` is a nearest float
of `x + y` (ties in any way), then `(x + y) - r` is a float. It holds with subnormals (additions
there are exact) and needs no hypothesis on the exponents of `x`, `y`. -/
theorem IsNearestFloat.isBinaryFloat_add_sub (hp : 1 ≤ p) {x y r : ℝ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y)
    (h : IsNearestFloat p emin (x + y) r) : IsBinaryFloat p emin (x + y - r) := by
  have hmin := h.abs_sub_add_le_min hx hy
  obtain ⟨Mx, ex, hex, hMx, hxe⟩ := hx
  obtain ⟨My, ey, hey, hMy, hye⟩ := hy
  rcases le_total ex ey with hle | hle
  · exact isBinaryFloat_add_sub_core hp hex hMx hxe hye hle h (hmin.trans (min_le_left _ _))
  · have h' : IsNearestFloat p emin (y + x) r := by rwa [add_comm]
    have := isBinaryFloat_add_sub_core hp hey hMy hye hxe hle h'
      (by rw [add_comm]; exact hmin.trans (min_le_right _ _))
    rwa [add_comm]

/-! ### The relative error of a nearest float -/

/-- The core of `abs_sub_le_of_normal` for a positive `r`. -/
theorem abs_sub_le_of_normal_pos (hp : 1 ≤ p) {v r : ℝ} (h : IsNearestFloat p emin v r)
    (hr : (2 : ℝ) ^ (emin + p - 1) ≤ r) : |r - v| ≤ 2 ^ (-(p : ℤ)) * r := by
  have hrpos : 0 < r := lt_of_lt_of_le (zpow_pos (by norm_num) _) hr
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow hrpos (by norm_num : (1 : ℝ) < 2)
  have hE : emin + p - 1 ≤ E := by
    by_contra hlt
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (emin + p - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_le_abs (E := E)
    (by rwa [abs_of_pos hrpos])
  set hh : ℝ := 2 ^ (E + 1 - (p : ℤ)) with hhdef
  have hhpos : 0 < hh := zpow_pos (by norm_num) _
  have hEp : (2 : ℝ) ^ (E + 1) = 2 ^ p * hh := by
    rw [hhdef, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hKpos : (0 : ℝ) < K := by
    by_contra hle; replace hle := not_lt.1 hle
    nlinarith
  have hKlt : (K : ℝ) < 2 ^ p := by
    by_contra hge; replace hge := not_lt.1 hge
    nlinarith
  have hKpos' : 0 < K := by exact_mod_cast hKpos
  have hKlt' : K < 2 ^ p := by exact_mod_cast hKlt
  have hmem : ∀ J : ℤ, |J| ≤ 2 ^ p → IsBinaryFloat p emin (J * hh) := fun J hJ =>
    isBinaryFloat_int_mul_two_zpow_of_abs_le hp hJ (by omega)
  have hhalf : |r - v| ≤ hh / 2 := by
    rcases le_total 0 (v - r) with hd | hd
    · have hr1 : IsBinaryFloat p emin (((K + 1 : ℤ) : ℝ) * hh) := hmem _ (by
        rw [abs_of_pos (by omega)]; omega)
      have := h.2 _ hr1
      have e1 : ((K + 1 : ℤ) : ℝ) * hh - v = hh - (v - r) := by rw [hK]; push_cast; ring
      rw [e1] at this
      rw [abs_sub_comm, abs_of_nonneg hd] at *
      rcases le_total (v - r) hh with hle | hle
      · rw [abs_of_nonneg (by linarith)] at this; linarith
      · rw [abs_of_nonpos (by linarith)] at this; linarith
    · have hr1 : IsBinaryFloat p emin (((K - 1 : ℤ) : ℝ) * hh) := hmem _ (by
        rw [abs_of_nonneg (by omega)]; omega)
      have := h.2 _ hr1
      have e1 : ((K - 1 : ℤ) : ℝ) * hh - v = -hh - (v - r) := by rw [hK]; push_cast; ring
      rw [e1] at this
      rw [abs_sub_comm, abs_of_nonpos hd] at *
      rcases le_total (v - r) (-hh) with hle | hle
      · rw [abs_of_nonneg (by linarith)] at this; linarith
      · rw [abs_of_nonpos (by linarith)] at this; linarith
  calc |r - v| ≤ hh / 2 := hhalf
    _ = 2 ^ (-(p : ℤ)) * 2 ^ E := by
        rw [hhdef, ← zpow_add₀ two_ne_zero, show E + 1 - (p : ℤ) = (-(p : ℤ) + E) + 1 by ring,
          zpow_add_one₀ two_ne_zero]
        ring
    _ ≤ 2 ^ (-(p : ℤ)) * r :=
        mul_le_mul_of_nonneg_left hE1 (zpow_pos (by norm_num) _).le

/-- **The relative error of a nearest float.** For a normal `r`
(`2^(emin + p - 1) ≤ |r|`), the distance to the exact value is at most `2^(-p) |r|`. -/
theorem IsNearestFloat.abs_sub_le_of_normal (hp : 1 ≤ p) {v r : ℝ}
    (h : IsNearestFloat p emin v r) (hr : (2 : ℝ) ^ (emin + p - 1) ≤ |r|) :
    |r - v| ≤ 2 ^ (-(p : ℤ)) * |r| := by
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at hr ⊢
    exact abs_sub_le_of_normal_pos hp h hr
  · rw [abs_of_nonpos h0] at hr ⊢
    have := abs_sub_le_of_normal_pos hp h.neg hr
    rwa [show -r - -v = -(r - v) by ring, abs_neg] at this

/-- **The relative error of a sum of two floats** is at most `2^(-p) |r|`, also when the sum is
small or subnormal (there it is exact). -/
theorem IsNearestFloat.abs_sub_add_le (hp : 1 ≤ p) {x y r : ℝ} (hx : IsBinaryFloat p emin x)
    (hy : IsBinaryFloat p emin y) (h : IsNearestFloat p emin (x + y) r) :
    |r - (x + y)| ≤ 2 ^ (-(p : ℤ)) * |r| := by
  by_cases hv : |x + y| < 2 ^ ((p : ℤ) + emin)
  · rw [h.eq_of_isBinaryFloat (hx.add_of_abs_lt hy hv), sub_self, abs_zero]
    positivity
  · replace hv := not_lt.1 hv
    have hf : IsBinaryFloat p emin ((2 : ℝ) ^ ((p : ℤ) + emin)) :=
      isBinaryFloat_two_zpow hp (by omega)
    have hr_ge : (2 : ℝ) ^ ((p : ℤ) + emin) ≤ |r| := by
      have := h.le_abs_of_le_abs hf (by rwa [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)])
      rwa [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at this
    exact h.abs_sub_le_of_normal hp
      (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hr_ge)

/-! ### Fast2Sum -/

/-- The core of `isBinaryFloat_sub_of_abs_le` for `x > 0`: also `r` lies in `[0, 2 x]`. -/
theorem isBinaryFloat_sub_of_abs_le_pos {x y r : ℝ} (hx : IsBinaryFloat p emin x)
    (hy : IsBinaryFloat p emin y) (hxpos : 0 < x) (hyx : |y| ≤ x)
    (h : IsNearestFloat p emin (x + y) r) :
    IsBinaryFloat p emin (r - x) ∧ 0 ≤ r ∧ r ≤ 2 * x := by
  have hyl := (abs_le.1 hyx).1
  have hyu := (abs_le.1 hyx).2
  have hx2 : IsBinaryFloat p emin (2 * x) := by
    have := hx.mul_two_zpow (k := 1) (by norm_num)
    simpa [mul_comm] using this
  have hr0 : 0 ≤ r := h.ge_of_le isBinaryFloat_zero (by linarith)
  have hr2 : r ≤ 2 * x := h.le_of_le hx2 (by linarith)
  have hr := h.isBinaryFloat
  refine ⟨?_, hr0, hr2⟩
  rcases le_total 0 y with hy0 | hy0
  · have hrx : x ≤ r := h.ge_of_le hx (by linarith)
    exact hr.sub_of_sterbenz hx (by linarith) hr2
  · by_cases hb1 : x / 2 ≤ -y
    · have hs := hx.sub_of_sterbenz hy.neg (by linarith) (by linarith)
      have hv : IsBinaryFloat p emin (x + y) := by simpa [sub_eq_add_neg] using hs
      rw [h.eq_of_isBinaryFloat hv]
      simpa using hy
    · replace hb1 := not_le.1 hb1
      by_cases hxh : IsBinaryFloat p emin (x / 2)
      · have hrl : x / 2 ≤ r := h.ge_of_le hxh (by linarith)
        have hru : r ≤ x := h.le_of_le hx (by linarith)
        exact hr.sub_of_sterbenz hx hrl (by linarith)
      · have hlt := hx.abs_lt_of_not_half hxh
        rw [abs_of_pos hxpos] at hlt
        have hv : IsBinaryFloat p emin (x + y) := by
          refine hx.add_of_abs_lt hy ?_
          rw [abs_of_pos (by linarith)]
          linarith
        rw [h.eq_of_isBinaryFloat hv]
        simpa using hy

/-- **Fast2Sum.** If `x`, `y` are floats with `|y| ≤ |x|` and `r` is a nearest float of `x + y`,
then `r - x` is a float (so the second operation of Fast2Sum is exact), and `|r - x| ≤ |x|`. -/
theorem IsNearestFloat.isBinaryFloat_sub_of_abs_le {x y r : ℝ} (hx : IsBinaryFloat p emin x)
    (hy : IsBinaryFloat p emin y) (hyx : |y| ≤ |x|) (h : IsNearestFloat p emin (x + y) r) :
    IsBinaryFloat p emin (r - x) ∧ |r - x| ≤ |x| := by
  rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
  · have h' : IsNearestFloat p emin (-x + -y) (-r) := by
      have := h.neg; rwa [show -(x + y) = -x + -y by ring] at this
    rw [abs_of_neg hx0] at hyx ⊢
    obtain ⟨h1, h2, h3⟩ := isBinaryFloat_sub_of_abs_le_pos hx.neg hy.neg (by linarith)
      (by rwa [abs_neg]) h'
    refine ⟨by have := h1.neg; rwa [show -(-r - -x) = r - x by ring] at this, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · subst hx0
    have hy0 : y = 0 := by simpa using hyx
    subst hy0
    rw [add_zero] at h
    have := h.eq_of_isBinaryFloat isBinaryFloat_zero
    subst this
    simp [isBinaryFloat_zero]
  · rw [abs_of_pos hx0] at hyx ⊢
    obtain ⟨h1, h2, h3⟩ := isBinaryFloat_sub_of_abs_le_pos hx hy hx0 hyx h
    exact ⟨h1, by rw [abs_le]; constructor <;> linarith⟩

/-! ### The exponent condition

Fast2Sum is also exact when `|y| > |x|` as long as `x` and `y` are in one binade (more precisely,
`2^E ≤ |x|` and `|y| < 2^(E+1)`): the classical exponent condition `e_x ≥ e_y`. -/

/-- If `|e| ≤ |c - e|` and `|e| ≤ |c + e|` for `c > 0`, then `|e| ≤ c / 2`. -/
theorem abs_le_half_of_abs_le_abs_sub {c e : ℝ} (hc : 0 < c) (h1 : |e| ≤ |c - e|)
    (h2 : |e| ≤ |c + e|) : |e| ≤ c / 2 := by
  rcases abs_cases e with ⟨h, h0⟩ | ⟨h, h0⟩ <;> rcases abs_cases (c - e) with ⟨h', h0'⟩ | ⟨h', h0'⟩ <;>
    rcases abs_cases (c + e) with ⟨h'', h0''⟩ | ⟨h'', h0''⟩ <;> linarith

/-- If `r = K · 2^t` (`|K| < 2^p`, `t ≥ emin`) is a nearest float of `r + e` and `e` is a float, then
`|e| ≤ 2^t / 2`: the neighbours `(K ± 1) · 2^t` are floats. -/
theorem IsNearestFloat.abs_le_half_of_lattice (hp : 1 ≤ p) {r e : ℝ} {t K : ℤ} (ht : emin ≤ t)
    (h : IsNearestFloat p emin (r + e) r) (hr : r = K * 2 ^ t) (hK : |K| < 2 ^ p) :
    |e| ≤ 2 ^ t / 2 := by
  have h2t : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) _
  obtain ⟨hK1, hK2⟩ := abs_lt.1 hK
  have f1 : IsBinaryFloat p emin (r + 2 ^ t) := by
    have := isBinaryFloat_int_mul_two_zpow_of_abs_le (p := p) (emin := emin) hp
      (K := K + 1) (abs_le.2 ⟨by omega, by omega⟩) ht
    convert this using 1
    rw [hr]; push_cast; ring
  have f2 : IsBinaryFloat p emin (r - 2 ^ t) := by
    have := isBinaryFloat_int_mul_two_zpow_of_abs_le (p := p) (emin := emin) hp
      (K := K - 1) (abs_le.2 ⟨by omega, by omega⟩) ht
    convert this using 1
    rw [hr]; push_cast; ring
  refine abs_le_half_of_abs_le_abs_sub h2t ?_ ?_
  · have := h.2 _ f1
    calc |e| = |r - (r + e)| := by rw [show r - (r + e) = -e by ring, abs_neg]
      _ ≤ |r + 2 ^ t - (r + e)| := this
      _ = |2 ^ t - e| := by rw [show r + 2 ^ t - (r + e) = 2 ^ t - e by ring]
  · have := h.2 _ f2
    calc |e| = |r - (r + e)| := by rw [show r - (r + e) = -e by ring, abs_neg]
      _ ≤ |r - 2 ^ t - (r + e)| := this
      _ = |2 ^ t + e| := by
          rw [show r - 2 ^ t - (r + e) = -(2 ^ t + e) by ring, abs_neg]

/-- **Half the spacing.** If `r` is a nearest float of `r + e` and `e` is a float, then `e` is at
most half the spacing of the floats at `r`: `|r| < 2^(E+1)` gives `|e| ≤ 2^(E-p)`. In the subnormal
range the spacing is `2^emin` and `e = 0`. -/
theorem IsNearestFloat.abs_le_two_zpow_of_abs_lt (hp : 1 ≤ p) {r e : ℝ} {E : ℤ}
    (he : IsBinaryFloat p emin e) (h : IsNearestFloat p emin (r + e) r)
    (hr : |r| < 2 ^ (E + 1)) : |e| ≤ 2 ^ (E - p) := by
  have hpos : (0 : ℝ) < 2 ^ (E - (p : ℤ)) := zpow_pos (by norm_num) _
  by_cases hr0 : r = 0
  · subst hr0
    have h0 := h.eq_of_isBinaryFloat (by simpa using he)
    have : e = 0 := by simpa using h0.symm
    rw [this, abs_zero]; exact hpos.le
  have hrpos : 0 < |r| := abs_pos.2 hr0
  obtain ⟨E', hE1, hE2⟩ := exists_mem_Ico_zpow hrpos (by norm_num : (1 : ℝ) < 2)
  have hEE : E' ≤ E := by
    by_contra hlt
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ E' := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  by_cases hcase : emin ≤ E' + 1 - p
  · obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_le_abs hE1
    have hKb : |K| < 2 ^ p := by
      refine abs_int_lt_of_abs_mul_lt (t := E' + 1 - p) ?_
      rw [← hK]
      calc |r| < 2 ^ (E' + 1) := hE2
        _ = 2 ^ ((p : ℤ) + (E' + 1 - p)) := by congr 1; ring
    have := h.abs_le_half_of_lattice hp hcase hK hKb
    calc |e| ≤ 2 ^ (E' + 1 - (p : ℤ)) / 2 := this
      _ = 2 ^ (E' - (p : ℤ)) := by
          rw [show E' + 1 - (p : ℤ) = (E' - p) + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
      _ ≤ 2 ^ (E - (p : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  · replace hcase : E' + 1 ≤ (p : ℤ) + emin := by omega
    obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_two_zpow_emin
    have hKb : |K| < 2 ^ p := by
      refine abs_int_lt_of_abs_mul_lt (t := emin) ?_
      rw [← hK]
      exact hE2.trans_le (zpow_le_zpow_right₀ (by norm_num) hcase)
    have hhalf := h.abs_le_half_of_lattice hp le_rfl hK hKb
    obtain ⟨K', hK'⟩ := he.exists_eq_int_mul_two_zpow_emin
    have h2t : (0 : ℝ) < 2 ^ emin := zpow_pos (by norm_num) _
    have : |(K' : ℝ)| < 1 := by
      rw [hK', abs_mul, abs_of_pos h2t] at hhalf
      by_contra hge
      have := not_lt.1 hge
      nlinarith
    have hK0 : K' = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hK', hK0]; simp only [Int.cast_zero, zero_mul, abs_zero]; exact hpos.le

/-- A float of magnitude `≥ 2^E` lies on the lattice `2^max(E+1-p, emin) ℤ`. -/
theorem IsBinaryFloat.exists_eq_int_mul_max {x : ℝ} {E : ℤ} (hx : IsBinaryFloat p emin x)
    (hE : (2 : ℝ) ^ E ≤ |x|) : OnGrid (max (E + 1 - (p : ℤ)) emin) x := by
  rcases le_total emin (E + 1 - (p : ℤ)) with h | h
  · rw [max_eq_left h]; exact hx.exists_eq_int_mul_of_le_abs hE
  · rw [max_eq_right h]; exact hx.exists_eq_int_mul_two_zpow_emin

/-- The case `|x| < |y|` of `isBinaryFloat_sub_of_exponent_le`. -/
theorem isBinaryFloat_sub_of_exponent_le_aux (hp : 1 ≤ p) {x y r : ℝ} {E : ℤ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y) (hE : (2 : ℝ) ^ E ≤ |x|)
    (hxy : |x| < |y|) (hyE : |y| < 2 ^ (E + 1)) (h : IsNearestFloat p emin (x + y) r) :
    IsBinaryFloat p emin (r - x) ∧ |r - x| ≤ max |r| |y| := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = max (E + 1 - (p : ℤ)) emin := ⟨_, rfl⟩
  have htE : E + 1 - (p : ℤ) ≤ t := ht ▸ le_max_left _ _
  have htm : emin ≤ t := ht ▸ le_max_right _ _
  have h2t : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) _
  have hEy : (2 : ℝ) ^ E ≤ |y| := hE.trans hxy.le
  obtain ⟨Kx, hKx⟩ := hx.exists_eq_int_mul_max hE
  obtain ⟨Ky, hKy⟩ := hy.exists_eq_int_mul_max hEy
  rw [← ht] at hKx hKy
  have hp2t : (2 : ℝ) ^ (E + 1) ≤ 2 ^ ((p : ℤ) + t) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hKxb : |Kx| < 2 ^ p :=
    abs_int_lt_of_abs_mul_lt (by rw [← hKx]; exact (hxy.trans hyE).trans_le hp2t)
  have hKyb : |Ky| < 2 ^ p := abs_int_lt_of_abs_mul_lt (by rw [← hKy]; exact hyE.trans_le hp2t)
  obtain ⟨hKx1, hKx2⟩ := abs_lt.1 hKxb
  obtain ⟨hKy1, hKy2⟩ := abs_lt.1 hKyb
  have hv : x + y = ((Kx + Ky : ℤ) : ℝ) * 2 ^ t := by rw [hKx, hKy]; push_cast; ring
  -- `r` is within `2^t` of `x + y`: the even multiple of `2^t` next to `x + y` is a float
  have hrv : |r - (x + y)| ≤ 2 ^ t := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (Kx + Ky + 1) / 2 := ⟨_, rfl⟩
    have hmb : |m| ≤ 2 ^ p := abs_le.2 ⟨by omega, by omega⟩
    have hz := isBinaryFloat_int_mul_two_zpow_of_abs_le (p := p) (emin := emin) hp
      (K := m) hmb (t := t + 1) (by omega)
    have h1 := h.2 _ hz
    have hzv : (m : ℝ) * 2 ^ (t + 1) - (x + y) = ((2 * m - (Kx + Ky) : ℤ) : ℝ) * 2 ^ t := by
      rw [hv, zpow_add_one₀ two_ne_zero]; push_cast; ring
    have hδ : |((2 * m - (Kx + Ky) : ℤ) : ℝ)| ≤ 1 := by
      have : |2 * m - (Kx + Ky)| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast this
    calc |r - (x + y)| ≤ |(m : ℝ) * 2 ^ (t + 1) - (x + y)| := by
          rw [abs_sub_comm] at h1 ⊢; exact h1
      _ = |((2 * m - (Kx + Ky) : ℤ) : ℝ)| * 2 ^ t := by
          rw [hzv, abs_mul, abs_of_pos h2t]
      _ ≤ 2 ^ t := by nlinarith
  by_cases hs : |x + y| < 2 ^ ((p : ℤ) + t)
  · have hvF : IsBinaryFloat p emin (x + y) := by
      rw [hv] at hs ⊢
      exact isBinaryFloat_int_mul_two_zpow (abs_int_lt_of_abs_mul_lt hs) htm
    rw [h.eq_of_isBinaryFloat hvF, add_sub_cancel_left]
    exact ⟨hy, le_max_right _ _⟩
  · replace hs := not_lt.1 hs
    have hr_ge : (2 : ℝ) ^ ((p : ℤ) + t) ≤ |r| := by
      have hf : IsBinaryFloat p emin ((2 : ℝ) ^ ((p : ℤ) + t)) :=
        isBinaryFloat_two_zpow hp (by omega)
      have := h.le_abs_of_le_abs hf (by rwa [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)])
      rwa [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at this
    obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_two_zpow_le hr_ge
    have hrx : r - x = ((K - Kx : ℤ) : ℝ) * 2 ^ t := by rw [hK, hKx]; push_cast; ring
    have hyb : |y| ≤ (2 ^ p - 1) * 2 ^ t := by
      rw [hKy, abs_mul, abs_of_pos h2t]
      refine mul_le_mul_of_nonneg_right ?_ h2t.le
      have : |Ky| ≤ 2 ^ p - 1 := abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast this
    have hbd : |r - x| ≤ 2 ^ ((p : ℤ) + t) := by
      calc |r - x| = |(r - (x + y)) + y| := by ring_nf
        _ ≤ |r - (x + y)| + |y| := abs_add_le _ _
        _ ≤ 2 ^ t + (2 ^ p - 1) * 2 ^ t := add_le_add hrv hyb
        _ = 2 ^ ((p : ℤ) + t) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]; ring
    have hflt : IsBinaryFloat p emin (r - x) := by
      rw [hrx]
      refine isBinaryFloat_int_mul_two_zpow_of_abs_le hp ?_ htm
      refine abs_int_le_of_abs_mul_le (t := t) ?_
      rw [← hrx]; exact hbd
    refine ⟨hflt, ?_⟩
    have hyl : |y| < |x + y| := by
      have := hyE.trans_le hp2t
      linarith
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hE
      exact absurd hE (not_le.2 (zpow_pos (by norm_num) _))
    rcases lt_or_gt_of_ne hx0 with hx0 | hx0
    · -- `x < 0`, so `y ≤ 0` and `x + y ≤ x`
      have hy0 : y ≤ 0 := by
        by_contra hc
        have hc := not_le.1 hc
        rcases abs_cases (x + y) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
          rcases abs_cases x with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> linarith
      have hrx0 : r ≤ x := h.le_of_le hx (by linarith)
      refine le_max_of_le_left ?_
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
      linarith
    · have hy0 : 0 ≤ y := by
        by_contra hc
        have hc := not_le.1 hc
        rcases abs_cases (x + y) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
          rcases abs_cases x with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> linarith
      have hrx0 : x ≤ r := h.ge_of_le hx (by linarith)
      refine le_max_of_le_left ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- **Fast2Sum under the exponent condition.** If `x`, `y` are floats with `2^E ≤ |x|` and
`|y| < 2^(E+1)` (`y` is not above the binade of `x`, so `|y| > |x|` is allowed) and `r` is a nearest
float of `x + y`, then `r - x` is a float, so the second operation of Fast2Sum is exact, and
`|r - x| ≤ max |x| |y| |r|` (a bound by finite floats). -/
theorem IsNearestFloat.isBinaryFloat_sub_of_exponent_le (hp : 1 ≤ p) {x y r : ℝ} {E : ℤ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y) (hE : (2 : ℝ) ^ E ≤ |x|)
    (hyE : |y| < 2 ^ (E + 1)) (h : IsNearestFloat p emin (x + y) r) :
    IsBinaryFloat p emin (r - x) ∧ |r - x| ≤ max (max |x| |y|) |r| := by
  rcases le_or_gt |y| |x| with hyx | hxy
  · obtain ⟨h1, h2⟩ := h.isBinaryFloat_sub_of_abs_le hx hy hyx
    exact ⟨h1, h2.trans (le_max_of_le_left (le_max_left _ _))⟩
  · obtain ⟨h1, h2⟩ := isBinaryFloat_sub_of_exponent_le_aux hp hx hy hE hxy hyE h
    exact ⟨h1, h2.trans (max_le (le_max_right _ _) (le_max_of_le_left (le_max_right _ _)))⟩

/-! ### TwoSum -/

/-- Knuth's TwoSum, third step: `a - a'` is a float, where `s = RN(a + b)` and
`a' = RN(s - b)` (Fast2Sum of `a` and `-e`, `e` the error of `s`). -/
theorem IsNearestFloat.isBinaryFloat_sub_sub_sub (hp : 1 ≤ p) {x y r a' : ℝ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y)
    (h : IsNearestFloat p emin (x + y) r) (h2 : IsNearestFloat p emin (r - y) a') :
    IsBinaryFloat p emin (x - a') := by
  have he := h.isBinaryFloat_add_sub hp hx hy
  have hmin := (h.abs_sub_add_le_min hx hy).trans (min_le_left _ _)
  rw [abs_sub_comm] at hmin
  have h2' : IsNearestFloat p emin (x + -(x + y - r)) a' := by
    rwa [show x + -(x + y - r) = r - y by ring]
  have := (h2'.isBinaryFloat_sub_of_abs_le hx he.neg (by rwa [abs_neg])).1
  have := this.neg
  rwa [show -(a' - x) = x - a' by ring] at this

/-- Knuth's TwoSum, the case `y > 0` of `isBinaryFloat_sub_sub`. -/
theorem isBinaryFloat_sub_sub_pos {x y r a' : ℝ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y) (hy0 : 0 < y)
    (h : IsNearestFloat p emin (x + y) r) (h2 : IsNearestFloat p emin (r - y) a')
    (hlt : |r| < y) : IsBinaryFloat p emin (r - a') := by
  by_cases he : r = x + y
  · have : IsBinaryFloat p emin (r - y) := by rw [he]; simpa using hx
    rw [h2.eq_of_isBinaryFloat this, he]
    simpa using hy
  -- the sum was rounded: `x` is negative and smaller than `y / 2` in magnitude
  have hr := h.isBinaryFloat
  have hx0 : x < 0 := by
    by_contra hge; replace hge := not_lt.1 hge
    have := h.ge_of_le hy (by linarith)
    have := le_abs_self r
    linarith
  have hxy : -x < y / 2 := by
    by_contra hge; replace hge := not_lt.1 hge
    by_cases hle : -x ≤ 2 * y
    · have hs := hy.sub_of_sterbenz hx.neg (by linarith) (by linarith)
      have hv : IsBinaryFloat p emin (x + y) := by
        have := hs; rwa [show y - -x = x + y by ring] at this
      exact absurd (h.eq_of_isBinaryFloat hv) he
    · replace hle := not_le.1 hle
      have hf : y ≤ |x + y| := by rw [abs_of_neg (by linarith)]; linarith
      have := h.le_abs_of_le_abs hy (by rwa [abs_of_pos hy0])
      rw [abs_of_pos hy0] at this
      linarith
  have hru : r ≤ y := h.le_of_le hy (by linarith)
  have hrl : y / 2 ≤ r := by
    by_cases hyh : IsBinaryFloat p emin (y / 2)
    · exact h.ge_of_le hyh (by linarith)
    · have hlt' := hy.abs_lt_of_not_half hyh
      rw [abs_of_pos hy0] at hlt'
      have hv : IsBinaryFloat p emin (x + y) := by
        refine hx.add_of_abs_lt hy ?_
        rw [abs_of_pos (by linarith)]; linarith
      exact absurd (h.eq_of_isBinaryFloat hv) he
  have hs := hr.sub_of_sterbenz hy hrl (by linarith)
  have : IsBinaryFloat p emin (r - y) := hs
  rw [h2.eq_of_isBinaryFloat this]
  simpa using hy

/-- Knuth's TwoSum, second step: `s - a'` is a float, where `s = RN(a + b)` and `a' = RN(s - b)`.
(When `|s| ≥ |b|` it is Fast2Sum of `s` and `-b`; otherwise `s - b` is itself exact.) -/
theorem IsNearestFloat.isBinaryFloat_sub_sub {x y r a' : ℝ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y)
    (h : IsNearestFloat p emin (x + y) r) (h2 : IsNearestFloat p emin (r - y) a') :
    IsBinaryFloat p emin (r - a') := by
  by_cases hS : |y| ≤ |r|
  · have h2' : IsNearestFloat p emin (r + -y) a' := by rwa [← sub_eq_add_neg]
    have := (h2'.isBinaryFloat_sub_of_abs_le h.isBinaryFloat hy.neg (by rwa [abs_neg])).1
    have := this.neg
    rwa [show -(a' - r) = r - a' by ring] at this
  · replace hS := not_le.1 hS
    rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
    · have h' : IsNearestFloat p emin (-x + -y) (-r) := by
        have := h.neg; rwa [show -(x + y) = -x + -y by ring] at this
      have h2' : IsNearestFloat p emin (-r - -y) (-a') := by
        have := h2.neg; rwa [show -(r - y) = -r - -y by ring] at this
      have := isBinaryFloat_sub_sub_pos hx.neg hy.neg (by linarith) h' h2'
        (by rw [abs_neg]; rwa [abs_of_neg hy0] at hS)
      have := this.neg
      rwa [show -(-r - -a') = r - a' by ring] at this
    · subst hy0; exact absurd hS (by simp)
    · exact isBinaryFloat_sub_sub_pos hx hy hy0 h h2 (by rwa [abs_of_pos hy0] at hS)

/-! ### TwoProduct -/

/-- **The rounding error of a product is a float** (the error `x y - r` is what TwoProduct
computes with one FMA). If `x`, `y` are floats, `r` is a nearest float of `x y` and the product is
not too small, `2^(emin + 2 p - 1) ≤ |x y|` (which forces the exponents of `x`, `y` to add up to at
least `emin`), then `x y - r` is a float, and `|r - x y| ≤ 2^(-p) |r|`.

The hypothesis is needed: for a product below it the error can fall off the grid (it is not a
multiple of `2^emin`), and `underflowBound ≤ |x y|` is not enough. -/
theorem IsNearestFloat.isBinaryFloat_mul_sub (hp : 1 ≤ p) {x y r : ℝ}
    (hx : IsBinaryFloat p emin x) (hy : IsBinaryFloat p emin y)
    (h : IsNearestFloat p emin (x * y) r) (hxy : (2 : ℝ) ^ (emin + 2 * (p : ℤ) - 1) ≤ |x * y|) :
    IsBinaryFloat p emin (x * y - r) ∧ |r - x * y| ≤ 2 ^ (-(p : ℤ)) * |r| := by
  obtain ⟨Mx, ex, hex, hMx, hxe⟩ := hx
  obtain ⟨My, ey, hey, hMy, hye⟩ := hy
  have h2pos : ∀ k : ℤ, (0 : ℝ) < 2 ^ k := fun k => zpow_pos (by norm_num) k
  have hMx' : |(Mx : ℝ)| < 2 ^ p := by exact_mod_cast hMx
  have hMy' : |(My : ℝ)| < 2 ^ p := by exact_mod_cast hMy
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = ex + ey := ⟨_, rfl⟩
  have hprod : x * y = ((Mx * My : ℤ) : ℝ) * 2 ^ g := by
    rw [hxe, hye, hg, zpow_add₀ two_ne_zero]; push_cast; ring
  have hbound : |x * y| < 2 ^ (2 * (p : ℤ) + g) := by
    have h5 : (2 : ℝ) ^ (2 * (p : ℤ) + g) = 2 ^ p * 2 ^ p * 2 ^ g := by
      rw [zpow_add₀ two_ne_zero, two_mul, zpow_add₀ two_ne_zero, zpow_natCast]
    rw [hprod, abs_mul, abs_of_pos (h2pos g), h5]
    push_cast
    rw [abs_mul]
    exact mul_lt_mul_of_pos_right (mul_lt_mul'' hMx' hMy' (abs_nonneg _) (abs_nonneg _))
      (h2pos g)
  have hgmin : emin ≤ g := by
    have : (2 : ℝ) ^ (emin + 2 * (p : ℤ) - 1) < 2 ^ (2 * (p : ℤ) + g) := lt_of_le_of_lt hxy hbound
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hxF : IsBinaryFloat p emin (x * y) ∨ (2 : ℝ) ^ ((p : ℤ) + g) ≤ |x * y| := by
    by_cases hv : |x * y| < 2 ^ ((p : ℤ) + g)
    · left
      rw [hprod] at hv ⊢
      exact isBinaryFloat_int_mul_two_zpow (abs_int_lt_of_abs_mul_lt hv) hgmin
    · right; exact not_lt.1 hv
  rcases hxF with hvF | hv
  · rw [h.eq_of_isBinaryFloat hvF, sub_self, abs_zero]
    exact ⟨isBinaryFloat_zero, by positivity⟩
  · have hf : IsBinaryFloat p emin ((2 : ℝ) ^ ((p : ℤ) + g)) :=
      isBinaryFloat_two_zpow hp (by omega)
    have hr_ge : (2 : ℝ) ^ ((p : ℤ) + g) ≤ |r| := by
      have := h.le_abs_of_le_abs hf (by rwa [abs_of_pos (h2pos _)])
      rwa [abs_of_pos (h2pos _)] at this
    obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_two_zpow_le hr_ge
    have hnormal : (2 : ℝ) ^ (emin + p - 1) ≤ |r| :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hr_ge
    have hrel := h.abs_sub_le_of_normal hp hnormal
    refine ⟨?_, hrel⟩
    have hf2 : IsBinaryFloat p emin ((2 : ℝ) ^ (2 * (p : ℤ) + g)) :=
      isBinaryFloat_two_zpow hp (by omega)
    have hr_le : |r| ≤ 2 ^ (2 * (p : ℤ) + g) := by
      have := h.abs_le_of_abs_le hf2 (by rw [abs_of_pos (h2pos _)]; exact hbound.le)
      rwa [abs_of_pos (h2pos _)] at this
    have hu : x * y - r = ((Mx * My - K : ℤ) : ℝ) * 2 ^ g := by
      rw [hprod, hK]; push_cast; ring
    have hub : |(Mx * My - K : ℤ) * (2 : ℝ) ^ g| ≤ 2 ^ ((p : ℤ) + g) := by
      rw [← hu, abs_sub_comm]
      refine hrel.trans ?_
      calc (2 : ℝ) ^ (-(p : ℤ)) * |r| ≤ 2 ^ (-(p : ℤ)) * 2 ^ (2 * (p : ℤ) + g) :=
            mul_le_mul_of_nonneg_left hr_le (h2pos _).le
        _ = 2 ^ ((p : ℤ) + g) := by
            rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    rw [hu]
    exact isBinaryFloat_int_mul_two_zpow_of_abs_le hp (abs_int_le_of_abs_mul_le hub) hgmin

/-! ### The magic number `1.5 · 2^(p-1)` -/

/-- **Rounding to an integer with the magic number.** With `p = k + 2` significand bits and
`c = 3 · 2^k = 1.5 · 2^(p-1)`: if `|x| ≤ 2^k = 2^(p-2)` and `r` is a nearest float of `x + c`, then
`x + c` lies in `[2^(p-1), 2^p]`, where the floats are exactly the integers, so `r` is an integer
and `n = r - c` is **a nearest integer to `x`** (ties in any way), with `|n| ≤ 2^k`; also
`2^(p-1) ≤ r ≤ 2^p`, so `r - c` is a Sterbenz subtraction. The range is sharp: for `x = 2^k + 1`
the sum `2^(k+2) + 1` is a tie between multiples of 2, not an integer rounding. -/
theorem IsNearestFloat.magic_round {k : ℕ} (hemin : emin ≤ 0) {x r : ℝ} (hx : |x| ≤ 2 ^ k)
    (h : IsNearestFloat (k + 2) emin (x + 3 * 2 ^ k) r) :
    ∃ n : ℤ, r - 3 * 2 ^ k = n ∧ |(n : ℝ)| ≤ 2 ^ k ∧ 2 ^ (k + 1) ≤ r ∧ r ≤ 2 ^ (k + 2) ∧
      ∀ m : ℤ, |(n : ℝ) - x| ≤ |(m : ℝ) - x| := by
  have hq : (0 : ℝ) < 2 ^ k := by positivity
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have h4 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have h2z : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have h4z : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have hxl := (abs_le.1 hx).1
  have hxu := (abs_le.1 hx).2
  set v : ℝ := x + 3 * 2 ^ k with hv
  have hvl : 2 * 2 ^ k ≤ v := by linarith
  have hvu : v ≤ 4 * 2 ^ k := by linarith
  -- integers in `[2^(k+1), 2^(k+2)]` are floats
  have hfl : ∀ J : ℤ, (2 : ℤ) ^ (k + 1) ≤ J → J ≤ 2 ^ (k + 2) →
      IsBinaryFloat (k + 2) emin (J : ℝ) := by
    intro J h1 h2'
    have h0 : (0 : ℤ) < 2 ^ (k + 1) := by positivity
    have hJ : |J| ≤ 2 ^ (k + 2) := by
      rw [abs_of_nonneg (by omega)]
      exact h2'
    have := isBinaryFloat_int_mul_two_zpow_of_abs_le (p := k + 2) (emin := emin) (by omega) hJ
      hemin
    simpa using this
  set f : ℤ := ⌊v⌋ with hf
  set g : ℤ := ⌈v⌉ with hg
  have hk1 : (2 : ℤ) ^ (k + 1) ≤ f := by
    rw [hf, Int.le_floor]; push_cast; linarith
  have hk2 : g ≤ (2 : ℤ) ^ (k + 2) := by
    rw [hg, Int.ceil_le]; push_cast; linarith
  have hfv : (f : ℝ) ≤ v := Int.floor_le v
  have hvg : v ≤ g := Int.le_ceil v
  have hgf : (g : ℝ) - f ≤ 1 := by
    have h' : g ≤ f + 1 := Int.ceil_le_floor_add_one v
    have : (g : ℝ) ≤ f + 1 := by exact_mod_cast h'
    linarith
  have hfF : IsBinaryFloat (k + 2) emin (f : ℝ) := by
    refine hfl f hk1 ?_
    have : (f : ℝ) ≤ 4 * 2 ^ k := hfv.trans hvu
    have : f ≤ (4 : ℤ) * 2 ^ k := by exact_mod_cast this
    omega
  have hgF : IsBinaryFloat (k + 2) emin (g : ℝ) := by
    refine hfl g ?_ hk2
    have : (2 : ℝ) * 2 ^ k ≤ g := hvl.trans hvg
    have : (2 : ℤ) * 2 ^ k ≤ g := by exact_mod_cast this
    omega
  -- `r` is between `⌊v⌋` and `⌈v⌉`
  have hrf : (f : ℝ) ≤ r := h.ge_of_le hfF hfv
  have hrg : r ≤ g := h.le_of_le hgF hvg
  have hr1 : (2 : ℝ) ^ (k + 1) ≤ r := by
    have : (((2 : ℤ) ^ (k + 1) : ℤ) : ℝ) ≤ f := by exact_mod_cast hk1
    push_cast at this
    linarith
  have hr2 : r ≤ (2 : ℝ) ^ (k + 2) := by
    have : (g : ℝ) ≤ (((2 : ℤ) ^ (k + 2) : ℤ) : ℝ) := by exact_mod_cast hk2
    push_cast at this
    linarith
  -- `r` is an integer: the floats of `[2^(p-1), 2^p]` have spacing `1`
  have hE : (2 : ℝ) ^ ((k : ℤ) + 1) ≤ |r| := by
    rw [abs_of_pos (by linarith), show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    exact hr1
  obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_le_abs hE
  have hKr : r = (K : ℝ) := by
    rw [hK]
    have : ((k : ℤ) + 1 + 1 - ((k + 2 : ℕ) : ℤ)) = 0 := by push_cast; ring
    rw [this]; simp
  -- within `1/2` of `v`
  have hhalf : |r - v| ≤ 1 / 2 := by
    have a1 := h.2 _ hfF
    have a2 := h.2 _ hgF
    have e1 : |(f : ℝ) - v| = v - f := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have e2 : |(g : ℝ) - v| = g - v := abs_of_nonneg (by linarith)
    rw [e1] at a1
    rw [e2] at a2
    linarith
  refine ⟨K - 3 * 2 ^ k, by rw [hKr]; push_cast; ring, ?_, hr1, hr2, ?_⟩
  · rw [abs_le]; push_cast; rw [← hKr]; constructor <;> linarith
  · intro m
    have hn : |((K - 3 * 2 ^ k : ℤ) : ℝ) - x| = |r - v| := by
      congr 1; rw [hv, hKr]; push_cast; ring
    rw [hn]
    by_cases hm : |m| ≤ 2 ^ k
    · have hm' := abs_le.1 hm
      have hmF : IsBinaryFloat (k + 2) emin (((m + 3 * 2 ^ k : ℤ)) : ℝ) :=
        hfl _ (by omega) (by omega)
      have := h.2 _ hmF
      have e1 : (((m + 3 * 2 ^ k : ℤ)) : ℝ) - v = (m : ℝ) - x := by rw [hv]; push_cast; ring
      rwa [e1] at this
    · replace hm := not_le.1 hm
      have hm' : (2 : ℝ) ^ k + 1 ≤ |(m : ℝ)| := by
        have : (2 : ℤ) ^ k + 1 ≤ |m| := by omega
        exact_mod_cast this
      have : |(m : ℝ)| - |x| ≤ |(m : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
      linarith

end NumLean.Rounding
