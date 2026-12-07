/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# The binary grid and nearest-float rounding, over `ℝ`

Pure real analysis: no float type appears here. Every exactness proof of the error-free
transformations (Sterbenz, Fast2Sum, TwoSum, TwoProduct, magic-number rounding) is stated in this
vocabulary and transported to a float type by its `toReal`.
The transport to the IEEE binary types is `NumLean.IEEEBinary.isBinaryFloat_toReal` and
`NumLean.IEEEBinary.isNearestFloat_add` (`sub`, `mul`) in `Rounding/Internal/IEEE/Grid.lean`.

* `IsBinaryFloat p emin x`: `x = M · 2^e` with an integer significand `|M| < 2^p` and an integer
  exponent `e ≥ emin`. This is a binary format with `p`-bit significands and smallest exponent
  `emin` (`p = 53`, `emin = -1074` for binary64) and **no upper exponent bound**: overflow is the
  finiteness hypothesis at the float level. The representation is not unique; `0` and every
  subnormal are included.
* `OnGrid k x`: `x` is an integer multiple of `2 ^ k` (`x = K * 2 ^ k` for an integer `K`), with
  its algebra (`OnGrid.zero`, `neg`, `add`, `sub`, `mul`, `mono`). It is the one vocabulary for "multiple of
  `2 ^ k`": the lattice lemmas below are stated with it, and `Nonoverlapping.lean` builds
  `BelowGrid` and the nonoverlapping lists on it.
* `IsNearestFloat p emin x r`: `r` is a float nearest to `x`, ties broken in any way. It covers
  round-to-nearest-even without stating the tie rule, and every statement proved for it holds for
  every tie-breaking rule.

Basic lemmas: closure under negation and scaling by `2^k` (`k ≥ 0`), the lattice `2^emin ℤ`
containing all floats (`OnGrid emin x`), the lattice `2^(E+1-p) ℤ` containing the floats of magnitude `≥ 2^E`,
rounding a float is the identity, monotonicity, and `isNearestFloat_of_lattice`, the criterion by
which later files recognise a rounded value: a float lying on a lattice `2^t ℤ`, within half a
step of `x`, where the lattice contains every float of magnitude below `|x|` (that is, `t = emin`
or `2^(t+p-1) ≤ |x|`), is a nearest float.

The lattice lemmas are `abs_sub_le_of_lattice` (a lattice point within half a step of `x` is at
least as close as every lattice point) and `eq_zero_or_two_zpow_le_abs_of_lattice` (a nonzero point
of the lattice `2^t ℤ` has magnitude at least `2^t`).

Monotonicity (`IsNearestFloat.mono`) is strict in the hypothesis: two nearest floats of the *same*
tie point may be the two neighbours in either order.
-/

namespace NumLean.Rounding

/-- `x` is a float of the binary format with `p`-bit significands and exponents `≥ emin`:
`x = M · 2^e` with `|M| < 2^p` and `emin ≤ e`. There is no upper exponent bound. -/
def IsBinaryFloat (p : ℕ) (emin : ℤ) (x : ℝ) : Prop :=
  ∃ M e : ℤ, emin ≤ e ∧ |M| < 2 ^ p ∧ x = M * 2 ^ e

/-- `r` is a float nearest to `x`: a float of the format at least as close to `x` as every float.
Ties are broken in any way, so this covers round-to-nearest-even without stating the tie rule. -/
def IsNearestFloat (p : ℕ) (emin : ℤ) (x r : ℝ) : Prop :=
  IsBinaryFloat p emin r ∧ ∀ y, IsBinaryFloat p emin y → |r - x| ≤ |y - x|

variable {p : ℕ} {emin : ℤ}

/-! ### Floats -/

theorem isBinaryFloat_zero : IsBinaryFloat p emin 0 :=
  ⟨0, emin, le_rfl, by simp, by simp⟩

theorem IsBinaryFloat.neg {x : ℝ} (h : IsBinaryFloat p emin x) : IsBinaryFloat p emin (-x) := by
  obtain ⟨M, e, he, hM, rfl⟩ := h
  exact ⟨-M, e, he, by simpa using hM, by push_cast; ring⟩

theorem isBinaryFloat_int_mul_two_zpow {M e : ℤ} (hM : |M| < 2 ^ p) (he : emin ≤ e) :
    IsBinaryFloat p emin (M * 2 ^ e) :=
  ⟨M, e, he, hM, rfl⟩

theorem isBinaryFloat_two_zpow {k : ℤ} (hp : 1 ≤ p) (hk : emin ≤ k) :
    IsBinaryFloat p emin (2 ^ k) := by
  have h : (1 : ℤ) < 2 ^ p := by
    calc (1 : ℤ) < 2 := by norm_num
      _ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  simpa using isBinaryFloat_int_mul_two_zpow (p := p) (M := 1) (e := k)
    (by simpa using h) hk

theorem IsBinaryFloat.mul_two_zpow {x : ℝ} {k : ℤ} (h : IsBinaryFloat p emin x) (hk : 0 ≤ k) :
    IsBinaryFloat p emin (x * 2 ^ k) := by
  obtain ⟨M, e, he, hM, rfl⟩ := h
  refine ⟨M, e + k, by omega, hM, ?_⟩
  rw [mul_assoc, ← zpow_add₀ (two_ne_zero)]

/-- Rewriting `M · 2^e` on a coarser lattice `2^t`, `t ≤ e`. -/
theorem int_mul_two_zpow_eq_of_le (M : ℤ) {e t : ℤ} (h : t ≤ e) :
    (M : ℝ) * 2 ^ e = ((M * 2 ^ (e - t).toNat : ℤ) : ℝ) * 2 ^ t := by
  push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
  congr 2
  ring

/-- `x` is an integer multiple of `2 ^ k`. -/
def OnGrid (k : ℤ) (x : ℝ) : Prop := ∃ K : ℤ, x = K * 2 ^ k

section OnGrid

variable {k k' : ℤ} {x y : ℝ}

theorem OnGrid.zero : OnGrid k 0 := ⟨0, by simp⟩

theorem OnGrid.neg (h : OnGrid k x) : OnGrid k (-x) := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨-K, by push_cast; ring⟩

theorem OnGrid.add (hx : OnGrid k x) (hy : OnGrid k y) : OnGrid k (x + y) := by
  obtain ⟨K, rfl⟩ := hx
  obtain ⟨L, rfl⟩ := hy
  exact ⟨K + L, by push_cast; ring⟩

theorem OnGrid.sub (hx : OnGrid k x) (hy : OnGrid k y) : OnGrid k (x - y) := by
  obtain ⟨K, rfl⟩ := hx
  obtain ⟨L, rfl⟩ := hy
  exact ⟨K - L, by push_cast; ring⟩

/-- The product of a multiple of `2 ^ k` and a multiple of `2 ^ k'` is a multiple of
`2 ^ (k + k')`. -/
theorem OnGrid.mul {k' : ℤ} (hx : OnGrid k x) (hy : OnGrid k' y) : OnGrid (k + k') (x * y) := by
  obtain ⟨K, rfl⟩ := hx
  obtain ⟨L, rfl⟩ := hy
  exact ⟨K * L, by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

theorem OnGrid.mono (h : k' ≤ k) (hx : OnGrid k x) : OnGrid k' x := by
  obtain ⟨K, rfl⟩ := hx
  exact ⟨_, int_mul_two_zpow_eq_of_le K h⟩

end OnGrid

/-- Every float lies on the lattice `2^emin ℤ`. -/
theorem IsBinaryFloat.exists_eq_int_mul_two_zpow_emin {x : ℝ} (h : IsBinaryFloat p emin x) :
    OnGrid emin x := by
  obtain ⟨M, e, he, -, rfl⟩ := h
  exact ⟨_, int_mul_two_zpow_eq_of_le M he⟩

/-- A float of magnitude `≥ 2^E` lies on the lattice `2^(E+1-p) ℤ`. -/
theorem IsBinaryFloat.exists_eq_int_mul_of_le_abs {x : ℝ} {E : ℤ} (h : IsBinaryFloat p emin x)
    (hE : (2 : ℝ) ^ E ≤ |x|) : OnGrid (E + 1 - p) x := by
  obtain ⟨M, e, he, hM, rfl⟩ := h
  have hM' : |(M : ℝ)| < 2 ^ p := by exact_mod_cast hM
  have h1 : (2 : ℝ) ^ E < 2 ^ ((p : ℤ) + e) := by
    calc (2 : ℝ) ^ E ≤ |(M : ℝ) * 2 ^ e| := hE
      _ = |(M : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) _)]
      _ < 2 ^ p * 2 ^ e :=
        mul_lt_mul_of_pos_right hM' (zpow_pos (by norm_num : (0:ℝ) < 2) _)
      _ = 2 ^ ((p : ℤ) + e) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
  have h2 : E < (p : ℤ) + e := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  exact ⟨_, int_mul_two_zpow_eq_of_le M (by omega)⟩

/-- Scaling a float by `2^k` stays on the grid when the result is at least `2^(emin + p - 1)` in
magnitude (the smallest normal): a smaller exponent would put a significand below `2^p` under that
bound. -/
theorem IsBinaryFloat.mul_two_zpow_of_le_abs {x : ℝ} {k : ℤ} (h : IsBinaryFloat p emin x)
    (hk : (2 : ℝ) ^ (emin + p - 1) ≤ |x * 2 ^ k|) : IsBinaryFloat p emin (x * 2 ^ k) := by
  obtain ⟨M, e, he, hM, rfl⟩ := h
  by_cases hek : emin ≤ e + k
  · exact ⟨M, e + k, hek, hM, by rw [mul_assoc, ← zpow_add₀ two_ne_zero]⟩
  · exfalso
    have hM' : |(M : ℝ)| < 2 ^ p := by exact_mod_cast hM
    have h2 : (0 : ℝ) < 2 ^ (e + k) := zpow_pos (by norm_num) _
    have h1 : |(M : ℝ) * 2 ^ e * 2 ^ k| < 2 ^ ((p : ℤ) + (e + k)) := by
      have h4 : (M : ℝ) * 2 ^ e * 2 ^ k = M * 2 ^ (e + k) := by
        rw [mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ)]
      have h5 : (2 : ℝ) ^ ((p : ℤ) + (e + k)) = 2 ^ p * 2 ^ (e + k) := by
        rw [zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
      rw [h4, abs_mul, abs_of_pos h2, h5]
      exact mul_lt_mul_of_pos_right hM' h2
    have h3 : (2 : ℝ) ^ ((p : ℤ) + (e + k)) ≤ 2 ^ (emin + p - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith

/-- **Sterbenz.** The difference of two floats `x`, `y` with `y / 2 ≤ x ≤ 2 y` is a float, with no
assumption on the exponents (so also in the subnormal range): `|x - y|` is at most `min x y`, and
`x - y` is an integer multiple of `2^min(ex, ey)`, whose integer is bounded by the significand of
the smaller operand. -/
theorem IsBinaryFloat.sub_of_sterbenz {x y : ℝ} (hx : IsBinaryFloat p emin x)
    (hy : IsBinaryFloat p emin y) (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) :
    IsBinaryFloat p emin (x - y) := by
  obtain ⟨M, e, he, hM, rfl⟩ := hx
  obtain ⟨N, f, hf, hN, rfl⟩ := hy
  have hy0 : 0 ≤ (N : ℝ) * 2 ^ f := by linarith
  have hx0 : 0 ≤ (M : ℝ) * 2 ^ e := by linarith
  have hd1 : |(M : ℝ) * 2 ^ e - N * 2 ^ f| ≤ (M : ℝ) * 2 ^ e := by
    rw [abs_le]; constructor <;> linarith
  have hd2 : |(M : ℝ) * 2 ^ e - N * 2 ^ f| ≤ (N : ℝ) * 2 ^ f := by
    rw [abs_le]; constructor <;> linarith
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have h2f : (0 : ℝ) < 2 ^ f := zpow_pos (by norm_num) _
  rcases le_total e f with hef | hef
  · have hK : (M : ℝ) * 2 ^ e - N * 2 ^ f = ((M - N * 2 ^ (f - e).toNat : ℤ) : ℝ) * 2 ^ e := by
      rw [int_mul_two_zpow_eq_of_le N hef]; push_cast; ring
    refine ⟨M - N * 2 ^ (f - e).toNat, e, he, ?_, hK⟩
    rw [hK, abs_mul, abs_of_pos h2e] at hd1
    have h3 : |((M - N * 2 ^ (f - e).toNat : ℤ) : ℝ)| ≤ |(M : ℝ)| := by
      refine le_of_mul_le_mul_right (hd1.trans ?_) h2e
      exact mul_le_mul_of_nonneg_right (le_abs_self _) h2e.le
    have h4 : |M - N * 2 ^ (f - e).toNat| ≤ |M| := by exact_mod_cast h3
    exact lt_of_le_of_lt h4 hM
  · have hK : (M : ℝ) * 2 ^ e - N * 2 ^ f = ((M * 2 ^ (e - f).toNat - N : ℤ) : ℝ) * 2 ^ f := by
      rw [int_mul_two_zpow_eq_of_le M hef]; push_cast; ring
    refine ⟨M * 2 ^ (e - f).toNat - N, f, hf, ?_, hK⟩
    rw [hK, abs_mul, abs_of_pos h2f] at hd2
    have h3 : |((M * 2 ^ (e - f).toNat - N : ℤ) : ℝ)| ≤ |(N : ℝ)| := by
      refine le_of_mul_le_mul_right (hd2.trans ?_) h2f
      exact mul_le_mul_of_nonneg_right (le_abs_self _) h2f.le
    have h4 : |M * 2 ^ (e - f).toNat - N| ≤ |N| := by exact_mod_cast h3
    exact lt_of_le_of_lt h4 hN

/-! ### Nearest floats -/

theorem IsNearestFloat.isBinaryFloat {x r : ℝ} (h : IsNearestFloat p emin x r) :
    IsBinaryFloat p emin r :=
  h.1

/-- A float rounds to itself. -/
theorem IsNearestFloat.eq_of_isBinaryFloat {x r : ℝ} (h : IsNearestFloat p emin x r)
    (hx : IsBinaryFloat p emin x) : r = x := by
  have := h.2 x hx
  simp only [sub_self, abs_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem isNearestFloat_self {x : ℝ} (hx : IsBinaryFloat p emin x) : IsNearestFloat p emin x x :=
  ⟨hx, fun y _ => by simp⟩

theorem IsNearestFloat.neg {x r : ℝ} (h : IsNearestFloat p emin x r) :
    IsNearestFloat p emin (-x) (-r) := by
  refine ⟨h.1.neg, fun y hy => ?_⟩
  have := h.2 (-y) hy.neg
  calc |-r - -x| = |r - x| := by rw [← abs_neg]; ring_nf
    _ ≤ |-y - x| := this
    _ = |y - -x| := by rw [← abs_neg]; ring_nf

/-- Rounding to nearest never rounds up past a float above `x`. -/
theorem IsNearestFloat.le_of_le {x y r : ℝ} (h : IsNearestFloat p emin x r)
    (hy : IsBinaryFloat p emin y) (hxy : x ≤ y) : r ≤ y := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have := h.2 y hy
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
  linarith

/-- Rounding to nearest never rounds down past a float below `x`. -/
theorem IsNearestFloat.ge_of_le {x y r : ℝ} (h : IsNearestFloat p emin x r)
    (hy : IsBinaryFloat p emin y) (hyx : y ≤ x) : y ≤ r := by
  have := h.neg.le_of_le hy.neg (by linarith)
  linarith

/-- Rounding to nearest is monotone on distinct points. (For `x = x'` two nearest floats of a tie
may come in either order, so the hypothesis is strict.) -/
theorem IsNearestFloat.mono {x x' r r' : ℝ} (h : IsNearestFloat p emin x r)
    (h' : IsNearestFloat p emin x' r') (hx : x < x') : r ≤ r' := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h1 := h.2 r' h'.1
  have h2 := h'.2 r h.1
  have h3 : (r - x) ^ 2 ≤ (r' - x) ^ 2 := sq_le_sq.2 h1
  have h4 : (r' - x') ^ 2 ≤ (r - x') ^ 2 := sq_le_sq.2 h2
  nlinarith

/-- A float of magnitude at most `|y|` rounds to a float of magnitude at most `|y|`. -/
theorem IsNearestFloat.abs_le_of_abs_le {x y r : ℝ} (h : IsNearestFloat p emin x r)
    (hy : IsBinaryFloat p emin y) (hxy : |x| ≤ |y|) : |r| ≤ |y| := by
  have hy' : IsBinaryFloat p emin |y| := by
    rcases abs_choice y with h' | h' <;> rw [h'] <;> [exact hy; exact hy.neg]
  have h1 := h.le_of_le hy' (le_trans (le_abs_self x) hxy)
  have h2 := h.ge_of_le hy'.neg (by linarith [neg_abs_le x])
  exact abs_le.2 ⟨h2, h1⟩

/-- Rounding to nearest does not decrease the magnitude below that of a float `y` with `|y| ≤ |x|`. -/
theorem IsNearestFloat.le_abs_of_le_abs {x y r : ℝ} (h : IsNearestFloat p emin x r)
    (hy : IsBinaryFloat p emin y) (hxy : |y| ≤ |x|) : |y| ≤ |r| := by
  have hy' : IsBinaryFloat p emin |y| := by
    rcases abs_choice y with h' | h' <;> rw [h'] <;> [exact hy; exact hy.neg]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hxy
    exact le_trans (h.ge_of_le hy' hxy) (le_abs_self r)
  · rw [abs_of_nonpos hx] at hxy
    have := h.le_of_le hy'.neg (by linarith)
    linarith [neg_abs_le r, neg_le_abs r]

/-- The rounding error of a sum of two floats is at most the smaller summand. -/
theorem IsNearestFloat.abs_sub_add_le_min {x y r : ℝ} (hx : IsBinaryFloat p emin x)
    (hy : IsBinaryFloat p emin y) (h : IsNearestFloat p emin (x + y) r) :
    |r - (x + y)| ≤ min |x| |y| := by
  refine le_min ?_ ?_
  · have := h.2 y hy
    calc |r - (x + y)| ≤ |y - (x + y)| := this
      _ = |x| := by rw [← abs_neg]; ring_nf
  · have := h.2 x hx
    calc |r - (x + y)| ≤ |x - (x + y)| := this
      _ = |y| := by rw [← abs_neg]; ring_nf

/-! ### The lattice criterion -/

/-- On the lattice `2^t ℤ`, a point within half a step of `x` is at least as close to `x` as every
lattice point. -/
theorem abs_sub_le_of_lattice {x r z : ℝ} {t : ℤ} (hk : OnGrid t r)
    (hz : OnGrid t z) (hd : |r - x| ≤ 2 ^ t / 2) : |r - x| ≤ |z - x| := by
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨k', rfl⟩ := hz
  have h2t : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) _
  by_cases hkk : k = k'
  · subst hkk; exact le_rfl
  · have hne : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
      have : (1 : ℤ) ≤ |k - k'| := Int.one_le_abs (sub_ne_zero.2 hkk)
      exact_mod_cast this
    have hstep : 2 ^ t ≤ |(k : ℝ) * 2 ^ t - k' * 2 ^ t| := by
      rw [← sub_mul, abs_mul, abs_of_pos h2t]
      nlinarith
    have := abs_sub_le ((k : ℝ) * 2 ^ t) x ((k' : ℝ) * 2 ^ t)
    rw [abs_sub_comm x] at this
    linarith [abs_sub_comm ((k : ℝ) * 2 ^ t) x]

/-- A nonzero multiple of `2^t` is at least `2^t` in magnitude. -/
theorem eq_zero_or_two_zpow_le_abs_of_lattice {s : ℝ} {t : ℤ} (hs : OnGrid t s) :
    s = 0 ∨ (2 : ℝ) ^ t ≤ |s| := by
  obtain ⟨K, rfl⟩ := hs
  by_cases hK : K = 0
  · left; simp [hK]
  · right
    have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) t)]
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) t]

/-- A float on the lattice `2^t ℤ`, within half a step of `x`, is a nearest float of `x` provided
the lattice contains every float below `|x|` in magnitude (`t = emin`, or `2^(t+p-1) ≤ |x|`). -/
theorem isNearestFloat_of_lattice {x r : ℝ} {t : ℤ} (hp : 1 ≤ p) (ht : emin ≤ t)
    (hx : t = emin ∨ 2 ^ (t + p - 1) ≤ |x|) (hr : IsBinaryFloat p emin r)
    (hk : OnGrid t r) (hd : |r - x| ≤ 2 ^ t / 2) : IsNearestFloat p emin x r := by
  refine ⟨hr, fun y hy => ?_⟩
  obtain ⟨M, e, he, hM, rfl⟩ := hy
  by_cases hte : t ≤ e
  · exact abs_sub_le_of_lattice hk ⟨_, int_mul_two_zpow_eq_of_le M hte⟩ hd
  · replace hte := not_le.1 hte
    have hx' : (2 : ℝ) ^ (t + p - 1) ≤ |x| := by
      rcases hx with rfl | hx
      · omega
      · exact hx
    have hM' : |(M : ℝ)| < 2 ^ p := by exact_mod_cast hM
    -- the float `y` is smaller than the lattice point `z` of the same sign as `x`
    have hy : |(M : ℝ) * 2 ^ e| ≤ 2 ^ (t + p - 1) := by
      calc |(M : ℝ) * 2 ^ e| = |(M : ℝ)| * 2 ^ e := by
            rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) _)]
        _ ≤ 2 ^ p * 2 ^ e :=
            mul_le_mul_of_nonneg_right hM'.le (zpow_pos (by norm_num : (0:ℝ) < 2) _).le
        _ = 2 ^ ((p : ℤ) + e) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
        _ ≤ 2 ^ (t + p - 1) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (t + p - 1) = ((2 ^ (p - 1) : ℤ) : ℝ) * 2 ^ t := by
      push_cast
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_comm]
      congr 1
      omega
    have hz : ∃ z : ℝ, OnGrid t z ∧ |z - x| = |x| - 2 ^ (t + p - 1) := by
      rcases le_total 0 x with hx0 | hx0
      · refine ⟨2 ^ (t + p - 1), ⟨2 ^ (p - 1), hpow⟩, ?_⟩
        rw [abs_of_nonneg hx0] at hx' ⊢
        rw [abs_of_nonpos (by linarith)]
        ring
      · refine ⟨-2 ^ (t + p - 1), ⟨-2 ^ (p - 1), by rw [Int.cast_neg, neg_mul, hpow]⟩, ?_⟩
        rw [abs_of_nonpos hx0] at hx' ⊢
        rw [abs_of_nonneg (by linarith)]
        ring
    obtain ⟨z, hz1, hz2⟩ := hz
    have h1 := abs_sub_le_of_lattice hk hz1 hd
    have h2 : |x| - |(M : ℝ) * 2 ^ e| ≤ |(M : ℝ) * 2 ^ e - x| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith

end NumLean.Rounding
