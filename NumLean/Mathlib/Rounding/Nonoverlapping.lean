module

public import NumLean.Mathlib.Rounding.ErrorFreeGrid
@[expose] public section

/-!
# Nonoverlapping component lists, over `ℝ`

The pure real vocabulary of Shewchuk's nonoverlapping sums (1997, §2.4): `OnGrid k x` (`x` is a
multiple of `2^k`), `BelowGrid x y` (`|x|` is below the last bit of `y`), `magSum` (the sum of the
magnitudes) and `Nonoverlapping` (a list of nonzero components in increasing magnitude, each
one on a grid above its predecessor).
-/

namespace NumLean.Rounding

variable {p : ℕ} {emin : ℤ} {k k' : ℤ} {x y z : ℝ}

/-- `x` is an integer multiple of `2 ^ k`. -/
def OnGrid (k : ℤ) (x : ℝ) : Prop := ∃ K : ℤ, x = K * 2 ^ k

/-- `x` lies below the last bit of `y`: `y` is a multiple of some `2 ^ k` with `|x| < 2 ^ k`. -/
def BelowGrid (x y : ℝ) : Prop := ∃ k : ℤ, OnGrid k y ∧ |x| < 2 ^ k

/-- The sum of the magnitudes of a list. -/
def magSum (l : List ℝ) : ℝ := (l.map (|·|)).sum

/-- Shewchuk's nonoverlapping property, in increasing magnitude with zeros eliminated: every
component is a multiple of some `2^k` with `|previous component| < 2^k` (`isChain`). `ne_zero`
belongs here because `0` is on every grid, so a zero component would break the chain's meaning. -/
structure Nonoverlapping (l : List ℝ) : Prop where
  ne_zero : ∀ x ∈ l, x ≠ 0
  isChain : l.IsChain BelowGrid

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

theorem OnGrid.mono (h : k' ≤ k) (hx : OnGrid k x) : OnGrid k' x := by
  obtain ⟨K, rfl⟩ := hx
  exact ⟨_, int_mul_two_zpow_eq_of_le K h⟩

theorem OnGrid.two_zpow_le_abs (hx : OnGrid k x) (h0 : x ≠ 0) : (2 : ℝ) ^ k ≤ |x| :=
  (eq_zero_or_two_zpow_le_abs_of_lattice hx).resolve_left h0

theorem IsBinaryFloat.onGrid_emin (h : IsBinaryFloat p emin x) : OnGrid emin x :=
  h.exists_eq_int_mul_two_zpow_emin

/-- `BelowGrid` gives increasing magnitude. -/
theorem BelowGrid.abs_lt_abs (h : BelowGrid x y) (hy : y ≠ 0) : |x| < |y| := by
  obtain ⟨k, hk, hx⟩ := h
  exact lt_of_lt_of_le hx (hk.two_zpow_le_abs hy)

@[simp] theorem magSum_nil : magSum [] = 0 := by simp [magSum]

theorem magSum_cons (x : ℝ) (l : List ℝ) : magSum (x :: l) = |x| + magSum l := by
  simp [magSum]

theorem magSum_append (l l' : List ℝ) : magSum (l ++ l') = magSum l + magSum l' := by
  simp [magSum]

theorem Nonoverlapping.nil : Nonoverlapping [] := ⟨by simp, List.isChain_nil⟩

theorem Nonoverlapping.singleton (h : x ≠ 0) : Nonoverlapping [x] :=
  ⟨by simpa using h, List.isChain_singleton x⟩

theorem Nonoverlapping.tail {l : List ℝ} (h : Nonoverlapping (x :: l)) : Nonoverlapping l :=
  ⟨fun y hy => h.ne_zero y (List.mem_cons_of_mem _ hy), h.isChain.tail⟩

theorem nonoverlapping_cons_cons_iff {l : List ℝ} :
    Nonoverlapping (x :: y :: l) ↔ x ≠ 0 ∧ BelowGrid x y ∧ Nonoverlapping (y :: l) := by
  constructor
  · intro h
    exact ⟨h.ne_zero x (by simp), (List.isChain_cons_cons.1 h.isChain).1, h.tail⟩
  · rintro ⟨hx, hb, hl⟩
    refine ⟨?_, List.isChain_cons_cons.2 ⟨hb, hl.isChain⟩⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact hl.ne_zero z hz

theorem Nonoverlapping.of_append_left {l l' : List ℝ} (h : Nonoverlapping (l ++ l')) :
    Nonoverlapping l :=
  ⟨fun x hx => h.ne_zero x (List.mem_append_left _ hx), h.isChain.left_of_append⟩

/-- Nearest-float rounding keeps a grid: a real on the grid `2^k` rounds to a real on the grid `2^k`.
No tie rule is used. -/
theorem IsNearestFloat.onGrid (hp : 1 ≤ p) {v r : ℝ} {k : ℤ} (h : IsNearestFloat p emin v r)
    (hv : OnGrid k v) : OnGrid k r := by
  by_cases hk : k < emin
  · exact (h.isBinaryFloat.onGrid_emin).mono hk.le
  replace hk : emin ≤ k := not_lt.1 hk
  obtain ⟨K, rfl⟩ := hv
  by_cases hs : |(K : ℝ) * 2 ^ k| ≤ 2 ^ ((p : ℤ) + k)
  · have hF := isBinaryFloat_int_mul_two_zpow_of_abs_le hp (abs_int_le_of_abs_mul_le hs) hk
    rw [h.eq_of_isBinaryFloat hF]
    exact ⟨K, rfl⟩
  · replace hs := not_le.1 hs
    have hf : IsBinaryFloat p emin ((2 : ℝ) ^ ((p : ℤ) + k)) :=
      isBinaryFloat_two_zpow hp (by omega)
    have h2 : (0 : ℝ) < 2 ^ ((p : ℤ) + k) := zpow_pos (by norm_num) _
    have hr : (2 : ℝ) ^ ((p : ℤ) + k) ≤ |r| := by
      have := h.le_abs_of_le_abs hf (by rw [abs_of_pos h2]; exact hs.le)
      rwa [abs_of_pos h2] at this
    obtain ⟨L, hL⟩ := h.isBinaryFloat.exists_eq_int_mul_of_le_abs hr
    refine OnGrid.mono (k := k + 1) (by omega) ⟨L, ?_⟩
    rw [hL]; congr 2; ring

/-- A nearest float `r` of `r + t`, for a float `t`, has `t` below the last bit of `r`. -/
theorem IsNearestFloat.belowGrid_of_add (hp : 1 ≤ p) {r t : ℝ} (ht : IsBinaryFloat p emin t)
    (h : IsNearestFloat p emin (r + t) r) : BelowGrid t r := by
  by_cases ht0 : t = 0
  · subst ht0
    exact ⟨emin, h.isBinaryFloat.onGrid_emin, by simpa using zpow_pos (by norm_num : (0 : ℝ) < 2) emin⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact ht0 (by simpa using (h.eq_of_isBinaryFloat (by simpa using ht)).symm)
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (abs_pos.2 hr0) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hK⟩ := h.isBinaryFloat.exists_eq_int_mul_of_le_abs hE1
  refine ⟨E + 1 - p, ⟨K, hK⟩, ?_⟩
  exact lt_of_le_of_lt (h.abs_le_two_zpow_of_abs_lt hp ht hE2)
    (zpow_lt_zpow_right₀ (by norm_num) (by omega))

end NumLean.Rounding
