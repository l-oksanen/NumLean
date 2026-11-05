module

public import NumLean.Mathlib.Rounding.ErrorFreeGrid
public import Mathlib.Data.Int.Log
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

/-- The product of a multiple of `2 ^ k` and a multiple of `2 ^ k'` is a multiple of
`2 ^ (k + k')`. -/
theorem OnGrid.mul {k' : ℤ} (hx : OnGrid k x) (hy : OnGrid k' y) : OnGrid (k + k') (x * y) := by
  obtain ⟨K, rfl⟩ := hx
  obtain ⟨L, rfl⟩ := hy
  exact ⟨K * L, by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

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

theorem magSum_nonneg (l : List ℝ) : 0 ≤ magSum l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [magSum_cons]; positivity

/-- Each element of a list is at most the magnitude sum. -/
theorem abs_le_magSum_of_mem {l : List ℝ} (hx : x ∈ l) : |x| ≤ magSum l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [magSum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith [magSum_nonneg l]
    · linarith [ih hx, abs_nonneg a]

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

/-- Adding a quantity below the last bit `2^k'` of a nonzero `z` with `|z| < 2^k` stays below `2^k`. -/
theorem abs_add_lt_two_zpow {z s : ℝ} {k' k : ℤ} (hz : OnGrid k' z) (h0 : z ≠ 0)
    (hzk : |z| < 2 ^ k) (hs : s < 2 ^ k') : |z| + s < 2 ^ k := by
  have h2 : (0 : ℝ) < 2 ^ k' := zpow_pos (by norm_num) _
  have hle := hz.two_zpow_le_abs h0
  have hkk : k' < k := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hle.trans_lt hzk)
  obtain ⟨N, rfl⟩ := hz
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = k' + d := ⟨(k - k').toNat, by omega⟩
  have hN : |(N : ℝ)| < 2 ^ d := by
    rw [abs_mul, abs_of_pos h2, hd, zpow_add₀ two_ne_zero, zpow_natCast] at hzk
    rw [mul_comm] at hzk
    exact lt_of_mul_lt_mul_left hzk h2.le
  have hN' : |N| + 1 ≤ 2 ^ d := by
    have : |N| < 2 ^ d := by exact_mod_cast hN
    omega
  have hN'' : |(N : ℝ)| + 1 ≤ 2 ^ d := by exact_mod_cast hN'
  calc |(N : ℝ) * 2 ^ k'| + s < |(N : ℝ) * 2 ^ k'| + 2 ^ k' := by linarith
    _ = (|(N : ℝ)| + 1) * 2 ^ k' := by rw [abs_mul, abs_of_pos h2]; ring
    _ ≤ 2 ^ d * 2 ^ k' := mul_le_mul_of_nonneg_right hN'' h2.le
    _ = 2 ^ k := by rw [hd, zpow_add₀ two_ne_zero, zpow_natCast]; ring

/-- The sum of magnitudes of all but the last component is below the last bit of the last one. -/
theorem Nonoverlapping.exists_magSum_lt {l : List ℝ} {z y : ℝ} (h : Nonoverlapping (l ++ [z, y])) :
    ∃ k, OnGrid k y ∧ magSum (l ++ [z]) < 2 ^ k := by
  induction l using List.reverseRecOn generalizing z y with
  | nil =>
    obtain ⟨k, hk, hz⟩ := (nonoverlapping_cons_cons_iff.1 (by simpa using h)).2.1
    exact ⟨k, hk, by simpa [magSum] using hz⟩
  | append_singleton l a ih =>
    have h' : Nonoverlapping (l ++ [a, z, y]) := by simpa using h
    have hz0 : z ≠ 0 := by
      refine h.ne_zero z ?_
      simp
    have hpre : Nonoverlapping (l ++ [a, z]) := by
      refine Nonoverlapping.of_append_left (l' := [y]) ?_
      simpa using h
    obtain ⟨k0, hk0, hm⟩ := ih hpre
    have hb : BelowGrid z y := by
      have htail : Nonoverlapping ([a, z, y]) := by
        refine ⟨fun x hx => h'.ne_zero x (by simp at hx ⊢; tauto), ?_⟩
        exact h'.isChain.right_of_append
      exact (nonoverlapping_cons_cons_iff.1 htail.tail).2.1
    obtain ⟨k, hk, hzk⟩ := hb
    refine ⟨k, hk, ?_⟩
    have := abs_add_lt_two_zpow hk0 hz0 hzk hm
    rw [magSum_append (l ++ [a]) [z]]
    have hz : magSum [z] = |z| := by simp [magSum]
    rw [hz]; linarith

theorem Nonoverlapping.magSum_lt_abs {l : List ℝ} {y : ℝ} (h : Nonoverlapping (l ++ [y])) :
    magSum l < |y| := by
  have hy : y ≠ 0 := h.ne_zero y (by simp)
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · simpa using abs_pos.2 hy
  · simp only [List.concat_eq_append] at h ⊢
    obtain ⟨k, hk, hm⟩ := Nonoverlapping.exists_magSum_lt (l := l') (z := z) (y := y)
      (by simpa using h)
    exact hm.trans_le (hk.two_zpow_le_abs hy)

theorem abs_list_sum_le_magSum (l : List ℝ) : |l.sum| ≤ magSum l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [magSum_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- The partial sum below a component is smaller than it. -/
theorem Nonoverlapping.abs_sum_lt_abs {l : List ℝ} {y : ℝ} (h : Nonoverlapping (l ++ [y])) :
    |l.sum| < |y| :=
  (abs_list_sum_le_magSum l).trans_lt h.magSum_lt_abs

/-- The sign of a nonoverlapping sum is the sign of its last component. -/
theorem Nonoverlapping.sign_sum_append {l : List ℝ} {y : ℝ} (h : Nonoverlapping (l ++ [y])) :
    SignType.sign (l ++ [y]).sum = SignType.sign y := by
  have hy : y ≠ 0 := h.ne_zero y (by simp)
  have hlt := h.abs_sum_lt_abs
  rw [List.sum_append, List.sum_singleton]
  rcases hy.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg] at hlt
    rw [sign_neg hneg, sign_neg]
    linarith [(abs_lt.1 hlt).2]
  · rw [abs_of_pos hpos] at hlt
    rw [sign_pos hpos, sign_pos]
    linarith [(abs_lt.1 hlt).1]

theorem Nonoverlapping.sum_eq_zero_iff {l : List ℝ} (h : Nonoverlapping l) :
    l.sum = 0 ↔ l = [] := by
  constructor
  · intro hs
    rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
    · rfl
    · simp only [List.concat_eq_append] at h hs
      have := h.sign_sum_append
      rw [hs, sign_zero] at this
      have hy : y ≠ 0 := h.ne_zero y (by simp)
      exact absurd (sign_eq_zero_iff.1 this.symm) hy
  · rintro rfl; rfl

/-- `OnGrid` of a rational is decidable: `y` is a multiple of `2 ^ k` iff `y / 2 ^ k` is an
integer. -/
theorem onGrid_cast_iff {y : ℚ} {k : ℤ} : OnGrid k (y : ℝ) ↔ (y / 2 ^ k).den = 1 := by
  have h2 : (0 : ℚ) < 2 ^ k := zpow_pos (by norm_num) _
  rw [Rat.den_eq_one_iff]
  constructor
  · rintro ⟨K, hK⟩
    have hJq : y = K * 2 ^ k := by
      refine Rat.cast_injective (α := ℝ) ?_
      push_cast
      exact hK
    have hdiv : y / 2 ^ k = (K : ℚ) := by
      rw [hJq]; field_simp
    rw [hdiv]
    simp
  · intro h
    refine ⟨(y / 2 ^ k).num, ?_⟩
    have : y = (y / 2 ^ k).num * 2 ^ k := by
      rw [h]; field_simp
    have h3 := congrArg (Rat.cast : ℚ → ℝ) this
    push_cast at h3
    exact h3

/-- `BelowGrid` of two rationals is decidable: `|x| < 2^k` forces `k ≥ Int.log 2 |x| + 1`, so `y`
is on the coarsest allowed grid iff `y / 2 ^ (Int.log 2 |x| + 1)` is an integer. -/
theorem belowGrid_cast_iff {x y : ℚ} (hx : x ≠ 0) :
    BelowGrid (x : ℝ) (y : ℝ) ↔ (y / 2 ^ (Int.log 2 |x| + 1)).den = 1 := by
  have hxa : 0 < |x| := abs_pos.2 hx
  have hlt : |x| < 2 ^ (Int.log 2 |x| + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  have hle : (2 : ℚ) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (r := |x|) (by norm_num) hxa
  rw [← onGrid_cast_iff]
  constructor
  · rintro ⟨k, hk, hlk⟩
    have hxk : (2 : ℝ) ^ Int.log 2 |x| < 2 ^ k := by
      have h' : (((2 : ℚ) ^ Int.log 2 |x| : ℚ) : ℝ) ≤ ((|x| : ℚ) : ℝ) := by exact_mod_cast hle
      push_cast at h'
      exact lt_of_le_of_lt h' hlk
    have hm : Int.log 2 |x| + 1 ≤ k := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hxk
      omega
    exact hk.mono hm
  · intro h
    refine ⟨Int.log 2 |x| + 1, h, ?_⟩
    have h' : (|x| : ℚ) < 2 ^ (Int.log 2 |x| + 1) := hlt
    have h'' : ((|x| : ℚ) : ℝ) < (((2 : ℚ) ^ (Int.log 2 |x| + 1) : ℚ) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    exact h''

/-- `Nonoverlapping` of a list of rationals, as a computable condition (`belowGrid_cast_iff`). -/
theorem nonoverlapping_map_cast_iff (l : List ℚ) :
    Nonoverlapping (l.map (fun q : ℚ => (q : ℝ))) ↔
      (∀ x ∈ l, x ≠ 0) ∧
        l.IsChain (fun x y => x ≠ 0 ∧ (y / 2 ^ (Int.log 2 |x| + 1)).den = 1) := by
  constructor
  · intro h
    have hne : ∀ x ∈ l, x ≠ 0 := fun x hx =>
      Rat.cast_ne_zero.1 (h.ne_zero _ (List.mem_map_of_mem hx))
    refine ⟨hne, ?_⟩
    have hc := (List.isChain_map (fun q : ℚ => (q : ℝ))).1 h.isChain
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc ⊢
    intro a b l₁ l₂ hl
    have ha : a ≠ 0 := hne a (by rw [hl]; simp)
    exact ⟨ha, (belowGrid_cast_iff ha).1 (hc hl)⟩
  · rintro ⟨hne, hc⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact Rat.cast_ne_zero.2 (hne q hq)
    · refine (List.isChain_map (fun q : ℚ => (q : ℝ))).2 ?_
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc ⊢
      intro a b l₁ l₂ hl
      exact (belowGrid_cast_iff (hc hl).1).2 (hc hl).2

theorem BelowGrid.neg_left (h : BelowGrid x y) : BelowGrid (-x) y := by
  simpa [BelowGrid] using h

theorem BelowGrid.neg_right (h : BelowGrid x y) : BelowGrid x (-y) := by
  obtain ⟨k, hk, hx⟩ := h
  exact ⟨k, hk.neg, hx⟩

/-- Negating every component keeps the list nonoverlapping. -/
theorem Nonoverlapping.map_neg {l : List ℝ} (h : Nonoverlapping l) :
    Nonoverlapping (l.map (fun x => -x)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simpa using h.ne_zero y hy
  · refine (List.isChain_map (fun x : ℝ => -x)).2 ?_
    exact h.isChain.imp fun a b hab => hab.neg_left.neg_right

/-- Negating every component keeps the magnitude sum. -/
theorem magSum_map_neg (l : List ℝ) : magSum (l.map (fun x => -x)) = magSum l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [magSum_cons, ih]

/-- **A nonoverlapping list on a grid with bounded magnitude sum is short**: if the first component
is on the grid `2 ^ g` and the magnitude sum is at most `2 ^ U`, there are at most `U - g + 1`
components. Each component is at least `2 ^ g`, and the next one is on a strictly coarser grid
(`2 ^ g ≤ |x| < 2 ^ k`). -/
theorem Nonoverlapping.length_le {l : List ℝ} {g U : ℤ} (hl : Nonoverlapping l)
    (hg : ∀ x ∈ l.head?, OnGrid g x) (hU : magSum l ≤ 2 ^ U) : l.length ≤ (U - g + 1).toNat := by
  induction l generalizing g with
  | nil => simp
  | cons x l ih =>
    have hx0 : x ≠ 0 := hl.ne_zero x (by simp)
    have hxg := (hg x (by simp)).two_zpow_le_abs hx0
    have hxU : |x| ≤ 2 ^ U := by
      rw [magSum_cons] at hU
      linarith [magSum_nonneg l]
    have hgU : g ≤ U :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hxg.trans hxU)
    cases l with
    | nil => simp; omega
    | cons y t =>
      obtain ⟨-, ⟨k, hk, hlt⟩, htail⟩ := nonoverlapping_cons_cons_iff.1 hl
      have hgk : g < k :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hxg.trans_lt hlt)
      have := ih (g := k) htail (by simpa using hk) (by
        rw [magSum_cons] at hU
        linarith [abs_nonneg x])
      simp only [List.length_cons] at this ⊢
      omega

end NumLean.Rounding
