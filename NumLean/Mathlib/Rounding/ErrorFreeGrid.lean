module

public import NumLean.Mathlib.Rounding.BinaryFormat
@[expose] public section

/-!
# Error-free transformations on the binary grid, over `ℝ`

Pure real analysis, in the vocabulary of `BinaryFormat.lean` (`IsBinaryFloat`, `IsNearestFloat`,
ties in any way, no upper exponent bound). Every statement is about reals `x y` of the grid and a
nearest float `r` of an exact result; `Data/Scalars/IEEE/ErrorFree.lean` transports them to the
algorithms Fast2Sum, TwoSum and TwoProduct.

* `IsNearestFloat.isBinaryFloat_sub_add`: the rounding error `(x + y) - r` of a sum is a float.
* `IsNearestFloat.abs_sub_le_of_normal`: `|r - v| ≤ 2^(-p) |r|` when `r` is a normal number.
* `IsNearestFloat.isBinaryFloat_sub_of_abs_le`: Fast2Sum, `r - x` is a float if `|y| ≤ |x|`.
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
theorem isBinaryFloat_of_lattice_emin {v : ℝ} (hk : ∃ K : ℤ, v = K * 2 ^ emin)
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
    ∃ K : ℤ, r = K * 2 ^ g := by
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

end NumLean.Rounding
