/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.IndexType
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Stairs: the numberings behind the triangular index types

A *stair* is a sequence of lines whose lengths change by one from each line to the next. Its entries,
numbered line by line, have a flat index that is one quadratic formula, and this is all the
arithmetic of `NumLean/Index/Triangular.lean`:

* **shrinking**, lengths `s, s - 1, …, 1`: line `a` starts at `tri s a = a * (2 * s + 1 - a) / 2`;
  `rowTri` finds the line of a flat index by one `Nat.sqrt` (`rowTri_spec`);
* **growing**, lengths `c + 1, c + 2, …`: line `a` starts at `grow c a = a * (a + 2 * c + 1) / 2`;
  `lineGrow` finds the line (`lineGrow_spec`).

On them:

* the triangle `lo + k ≤ hi < n` (`lo`, `hi` the smaller and the larger coordinate of an entry), with
  `size n k = (n - k) * (n - k + 1) / 2` entries, numbered by its `lo` lines, which shrink
  (`shrinkFin`, `shrinkLo`, `shrinkHi`), or by its `hi` lines, which grow (`growFin`, `growLo`,
  `growHi`);
* the Hessenberg shape `i ≤ j + 1`, `j < n`, numbered by its columns `j`, which grow from two entries
  (`hessFin`, `hessRow`, `hessCol`).

`shrinkUSize`, `growUSize`, `hessUSize` and `sizeUSize`, `hessSizeUSize` are the same formulas in
machine words, branch-free. They are exact when the shape has fewer than `USize.size / 2` entries,
the hypothesis of `IndexType.toUSize_eq`: the product that is halved is twice an offset.
-/

@[expose] public section

namespace NumLean.Internal.Triangular

/-! ## Shrinking stairs -/

/-- `a * (2 * n + 1 - a) / 2`: the entries of the rows `0 … a - 1` when row `r` has `n - r`
(`a ≤ n`). -/
def tri (n a : Nat) : Nat := a * (2 * n + 1 - a) / 2

theorem two_mul_tri {n a : Nat} (h : a ≤ 2 * n + 1) : 2 * tri n a = a * (2 * n + 1 - a) := by
  unfold tri
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
  · exact Dvd.dvd.mul_right (Nat.dvd_mul_right 2 b) _
  · exact Dvd.dvd.mul_left ⟨n - b, by omega⟩ _

theorem tri_succ {n a : Nat} (h : a < n) : tri n (a + 1) = tri n a + (n - a) := by
  have h1 := two_mul_tri (n := n) (a := a) (by omega)
  have h2 := two_mul_tri (n := n) (a := a + 1) (by omega)
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + b := ⟨n - a - 1, by omega⟩
  rw [show 2 * (a + 1 + b) + 1 - a = a + 2 * b + 3 by omega] at h1
  rw [show 2 * (a + 1 + b) + 1 - (a + 1) = a + 2 * b + 2 by omega] at h2
  rw [show a + 1 + b - a = b + 1 by omega]
  nlinarith

theorem tri_mono {n a b : Nat} (hab : a ≤ b) (hb : b ≤ n) : tri n a ≤ tri n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => rw [tri_succ (by omega)]; have := ih (by omega); omega

theorem tri_self (n : Nat) : 2 * tri n n = n * (n + 1) := by
  rw [two_mul_tri (by omega), show 2 * n + 1 - n = n + 1 by omega]


/-- The row `a` of the flat index `g` : `tri n a ≤ g < tri n (a + 1)`
(`rowTri_spec`). -/
def rowTri (n g : Nat) : Nat := (2 * n - Nat.sqrt (4 * (n * (n + 1) - 2 * g))) / 2

theorem rowTri_spec {n g : Nat} (hg : g < tri n n) :
    rowTri n g < n ∧ tri n (rowTri n g) ≤ g ∧ g < tri n (rowTri n g + 1) := by
  have hn := tri_self n
  obtain ⟨y, hy⟩ : ∃ y, 2 * g + y = n * (n + 1) := ⟨n * (n + 1) - 2 * g, by omega⟩
  have hy1 : 2 ≤ y := by
    have := two_mul_tri (n := n) (a := n) (by omega)
    omega
  have hr1 := Nat.sqrt_le' (4 * y)
  have hr2 := Nat.lt_succ_sqrt' (4 * y)
  unfold rowTri
  rw [show n * (n + 1) - 2 * g = y by omega]
  generalize Nat.sqrt (4 * y) = r at *
  rw [Nat.succ_eq_add_one] at hr2
  have hr3 : r ≤ 2 * n := by
    by_contra h
    have : (2 * n + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hr4 : 2 ≤ r := by
    by_contra h
    have : r + 1 ≤ 2 := by omega
    have : (r + 1) ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  generalize ha : (2 * n - r) / 2 = a
  have hlo : 2 * a + r ≤ 2 * n := by omega
  have hhi : 2 * n ≤ 2 * a + 1 + r := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have h1 := two_mul_tri (n := n) (a := a) (by omega)
    obtain ⟨d, hd⟩ : ∃ d, 2 * n + 1 = 2 * a + d := ⟨2 * n + 1 - 2 * a, by omega⟩
    rw [show 2 * n + 1 - a = a + d by omega] at h1
    have : (r + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · have h2 := two_mul_tri (n := n) (a := a + 1) (by omega)
    obtain ⟨d, hd⟩ : ∃ d, 2 * n = 2 * a + 1 + d := ⟨2 * n - 2 * a - 1, by omega⟩
    rw [show 2 * n + 1 - (a + 1) = a + 1 + d by omega] at h2
    have : d ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

/-! ## Growing stairs -/

/-- `a * (a + 2 * c + 1) / 2`: the entries of the lines `0 … a - 1` when line `r` has `r + c + 1`. -/
def grow (c a : Nat) : Nat := a * (a + 2 * c + 1) / 2

theorem two_mul_grow (c a : Nat) : 2 * grow c a = a * (a + 2 * c + 1) := by
  unfold grow
  apply Nat.mul_div_cancel'
  have : a * (a + 2 * c + 1) = a * (a + 1) + 2 * (c * a) := by ring
  rw [this]
  exact Nat.dvd_add (Nat.even_mul_succ_self a).two_dvd (Nat.dvd_mul_right 2 _)

theorem grow_succ (c a : Nat) : grow c (a + 1) = grow c a + (a + c + 1) := by
  have h1 := two_mul_grow c a
  have h2 := two_mul_grow c (a + 1)
  linarith

theorem grow_mono (c : Nat) {a b : Nat} (h : a ≤ b) : grow c a ≤ grow c b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- The line `a` of the flat index `f`: `grow c a ≤ f < grow c (a + 1)`
(`lineGrow_spec`). -/
def lineGrow (c f : Nat) : Nat := (Nat.sqrt (8 * f + (2 * c + 1) ^ 2) - (2 * c + 1)) / 2

theorem lineGrow_spec (c f : Nat) : grow c (lineGrow c f) ≤ f ∧ f < grow c (lineGrow c f + 1) := by
  unfold lineGrow
  have hs1 := Nat.sqrt_le' (8 * f + (2 * c + 1) ^ 2)
  have hs2 := Nat.lt_succ_sqrt' (8 * f + (2 * c + 1) ^ 2)
  have hs0 : 2 * c + 1 ≤ Nat.sqrt (8 * f + (2 * c + 1) ^ 2) := Nat.le_sqrt'.2 (by omega)
  generalize Nat.sqrt (8 * f + (2 * c + 1) ^ 2) = s at *
  generalize hi : (s - (2 * c + 1)) / 2 = a
  have hlo : 2 * a + 2 * c + 1 ≤ s := by omega
  have hhi : s + 1 ≤ 2 * (a + 1) + 2 * c + 1 := by omega
  have h1 := two_mul_grow c a
  have h2 := two_mul_grow c (a + 1)
  have hl := Nat.pow_le_pow_left hlo 2
  have hh := Nat.pow_le_pow_left hhi 2
  rw [Nat.succ_eq_add_one] at hs2
  constructor <;> nlinarith

/-! ## The triangle `lo + k ≤ hi < n` -/

/-- The number of entries of the triangle. -/
def size (n k : Nat) : Nat := (n - k) * (n - k + 1) / 2

theorem two_mul_size (n k : Nat) : 2 * size n k = (n - k) * (n - k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self (n - k)).two_dvd

theorem size_eq_tri (n k : Nat) : size n k = tri (n - k) (n - k) := by
  have := tri_self (n - k); have := two_mul_size n k; omega

theorem size_eq_grow (n k : Nat) : size n k = grow 0 (n - k) := by
  simp [size, grow]

/-! ### By the `lo` lines: shrinking -/

/-- The flat index of `(lo, hi)`, line `lo` by line `lo`. -/
def shrinkFlat (n k lo hi : Nat) : Nat := tri (n - k) lo + (hi - lo - k)

theorem shrinkFlat_lt {n k lo hi : Nat} (h : lo + k ≤ hi) (hhi : hi < n) :
    shrinkFlat n k lo hi < size n k := by
  have := tri_succ (n := n - k) (a := lo) (by omega)
  have := tri_mono (n := n - k) (a := lo + 1) (b := n - k) (by omega) le_rfl
  rw [size_eq_tri]; unfold shrinkFlat; omega

theorem shrink_spec {n k f : Nat} (hf : f < size n k) :
    rowTri (n - k) f < n ∧ rowTri (n - k) f + k + (f - tri (n - k) (rowTri (n - k) f)) < n ∧
      shrinkFlat n k (rowTri (n - k) f)
        (rowTri (n - k) f + k + (f - tri (n - k) (rowTri (n - k) f))) = f := by
  rw [size_eq_tri] at hf
  have ⟨h1, h2, h3⟩ := rowTri_spec hf
  have := tri_succ h1
  unfold shrinkFlat
  refine ⟨by omega, by omega, by omega⟩

theorem rowTri_shrinkFlat {n k lo hi : Nat} (h : lo + k ≤ hi) (hhi : hi < n) :
    rowTri (n - k) (shrinkFlat n k lo hi) = lo := by
  have hf := shrinkFlat_lt h hhi
  rw [size_eq_tri] at hf
  have ⟨h1, h2, h3⟩ := rowTri_spec hf
  have hs := tri_succ (n := n - k) (a := lo) (by omega)
  generalize rowTri (n - k) (shrinkFlat n k lo hi) = r at *
  unfold shrinkFlat at h2 h3
  rcases Nat.lt_trichotomy r lo with hr | hr | hr
  · have := tri_mono (n := n - k) (a := r + 1) (b := lo) (by omega) (by omega); omega
  · exact hr
  · have := tri_mono (n := n - k) (a := lo + 1) (b := r) (by omega) (by omega); omega

variable {n k : Nat}

/-- The flat index of the entry `(lo, hi)`. -/
@[inline] def shrinkFin (lo hi : Fin n) (h : lo.1 + k ≤ hi.1) : Fin (size n k) :=
  ⟨shrinkFlat n k lo hi, shrinkFlat_lt h hi.2⟩

/-- The smaller coordinate of the entry at a flat index. -/
@[inline] def shrinkLo (f : Fin (size n k)) : Fin n := ⟨rowTri (n - k) f, (shrink_spec f.2).1⟩

/-- The larger coordinate of the entry at a flat index. -/
@[inline] def shrinkHi (f : Fin (size n k)) : Fin n :=
  ⟨rowTri (n - k) f + k + (f - tri (n - k) (rowTri (n - k) f)), (shrink_spec f.2).2.1⟩

theorem shrink_le (f : Fin (size n k)) : (shrinkLo f).1 + k ≤ (shrinkHi f).1 := by
  unfold shrinkLo shrinkHi; dsimp only; omega

@[simp] theorem shrinkFin_lo_hi (f : Fin (size n k)) :
    shrinkFin (shrinkLo f) (shrinkHi f) (shrink_le f) = f :=
  Fin.ext (shrink_spec f.2).2.2

@[simp] theorem shrinkLo_shrinkFin (lo hi : Fin n) (h : lo.1 + k ≤ hi.1) :
    shrinkLo (shrinkFin lo hi h) = lo :=
  Fin.ext (rowTri_shrinkFlat h hi.2)

@[simp] theorem shrinkHi_shrinkFin (lo hi : Fin n) (h : lo.1 + k ≤ hi.1) :
    shrinkHi (shrinkFin lo hi h) = hi := by
  apply Fin.ext
  show rowTri (n - k) (shrinkFlat n k lo hi) + k +
    (shrinkFlat n k lo hi - tri (n - k) (rowTri (n - k) (shrinkFlat n k lo hi))) = hi
  rw [rowTri_shrinkFlat h hi.2]; unfold shrinkFlat; omega

/-! ### Growing lines: the `hi` lines of the triangle, the columns of a Hessenberg matrix -/

/-- The flat index of the entry `q` of line `l`, when the lines start at `l = k` and line `l` has
`l - k + c + 1` entries. -/
def growFlat (c k q l : Nat) : Nat := grow c (l - k) + q

theorem growFlat_lt {c k q l P : Nat} (h : q + k ≤ l + c) (hk : k ≤ l) (hl : l < P) :
    growFlat c k q l < grow c (P - k) := by
  have := grow_succ c (l - k)
  have := grow_mono c (show l - k + 1 ≤ P - k by omega)
  unfold growFlat; omega

theorem grow_spec {c k f P : Nat} (hf : f < grow c (P - k)) :
    lineGrow c f + k < P ∧ f - grow c (lineGrow c f) ≤ lineGrow c f + c ∧
      growFlat c k (f - grow c (lineGrow c f)) (lineGrow c f + k) = f := by
  have ⟨h1, h2⟩ := lineGrow_spec c f
  have := grow_succ c (lineGrow c f)
  have hl : lineGrow c f < P - k := by
    by_contra h
    have := grow_mono c (show P - k ≤ lineGrow c f by omega); omega
  unfold growFlat
  refine ⟨by omega, by omega, ?_⟩
  rw [show lineGrow c f + k - k = lineGrow c f by omega]; omega

theorem lineGrow_growFlat {c k q l : Nat} (h : q + k ≤ l + c) (hk : k ≤ l) :
    lineGrow c (growFlat c k q l) = l - k := by
  have ⟨h1, h2⟩ := lineGrow_spec c (growFlat c k q l)
  have hs := grow_succ c (l - k)
  generalize lineGrow c (growFlat c k q l) = r at *
  unfold growFlat at h1 h2
  rcases Nat.lt_trichotomy r (l - k) with hr | hr | hr
  · have := grow_mono c (show r + 1 ≤ l - k by omega); omega
  · exact hr
  · have := grow_mono c (show l - k + 1 ≤ r by omega); omega

/-! ### The triangle by its `hi` lines -/

/-- The flat index of the entry `(lo, hi)`, line `hi` by line `hi`. -/
@[inline] def growFin (lo hi : Fin n) (h : lo.1 + k ≤ hi.1) : Fin (size n k) :=
  ⟨growFlat 0 k lo hi, by rw [size_eq_grow]; exact growFlat_lt (by omega) (by omega) hi.2⟩

theorem grow_spec' (f : Fin (size n k)) :
    lineGrow 0 f + k < n ∧ f - grow 0 (lineGrow 0 f) ≤ lineGrow 0 f ∧
      growFlat 0 k (f - grow 0 (lineGrow 0 f)) (lineGrow 0 f + k) = f := by
  have hf : f.1 < grow 0 (n - k) := Nat.lt_of_lt_of_eq f.2 (size_eq_grow n k)
  simpa using grow_spec hf

/-- The smaller coordinate of the entry at a flat index. -/
@[inline] def growLo (f : Fin (size n k)) : Fin n :=
  ⟨f - grow 0 (lineGrow 0 f), by have := grow_spec' f; omega⟩

/-- The larger coordinate of the entry at a flat index. -/
@[inline] def growHi (f : Fin (size n k)) : Fin n := ⟨lineGrow 0 f + k, (grow_spec' f).1⟩

theorem grow_le (f : Fin (size n k)) : (growLo f).1 + k ≤ (growHi f).1 := by
  have := grow_spec' f; unfold growLo growHi; dsimp only; omega

@[simp] theorem growFin_lo_hi (f : Fin (size n k)) : growFin (growLo f) (growHi f) (grow_le f) = f :=
  Fin.ext (grow_spec' f).2.2

@[simp] theorem growLo_growFin (lo hi : Fin n) (h : lo.1 + k ≤ hi.1) :
    growLo (growFin lo hi h) = lo := by
  apply Fin.ext
  show growFlat 0 k lo hi - grow 0 (lineGrow 0 (growFlat 0 k lo hi)) = lo
  rw [lineGrow_growFlat (by omega) (by omega)]; unfold growFlat; omega

@[simp] theorem growHi_growFin (lo hi : Fin n) (h : lo.1 + k ≤ hi.1) :
    growHi (growFin lo hi h) = hi := by
  apply Fin.ext
  show lineGrow 0 (growFlat 0 k lo hi) + k = hi
  rw [lineGrow_growFlat (by omega) (by omega)]; omega

/-! ## The Hessenberg shape `i ≤ j + 1`, `j < n` -/

/-- The number of entries: column `j` has `j + 2`. -/
def hessSize (n : Nat) : Nat := n * (n + 3) / 2

theorem hessSize_eq_grow (n : Nat) : hessSize n = grow 1 n := by simp [hessSize, grow]

/-- The flat index of the entry `(i, j)`, column by column. -/
@[inline] def hessFin (i : Fin (n + 1)) (j : Fin n) (h : i.1 ≤ j.1 + 1) : Fin (hessSize n) :=
  ⟨growFlat 1 0 i j, by
    rw [hessSize_eq_grow]; exact growFlat_lt (P := n) (by omega) (by omega) j.2⟩

theorem hess_spec (f : Fin (hessSize n)) :
    lineGrow 1 f < n ∧ f - grow 1 (lineGrow 1 f) ≤ lineGrow 1 f + 1 ∧
      growFlat 1 0 (f - grow 1 (lineGrow 1 f)) (lineGrow 1 f) = f := by
  have hf : f.1 < grow 1 (n - 0) := Nat.lt_of_lt_of_eq f.2 (hessSize_eq_grow n)
  simpa using grow_spec (k := 0) hf

/-- The row of the entry at a flat index. -/
@[inline] def hessRow (f : Fin (hessSize n)) : Fin (n + 1) :=
  ⟨f - grow 1 (lineGrow 1 f), by have := hess_spec f; omega⟩

/-- The column of the entry at a flat index. -/
@[inline] def hessCol (f : Fin (hessSize n)) : Fin n := ⟨lineGrow 1 f, (hess_spec f).1⟩

theorem hess_le (f : Fin (hessSize n)) : (hessRow f).1 ≤ (hessCol f).1 + 1 := (hess_spec f).2.1

@[simp] theorem hessFin_row_col (f : Fin (hessSize n)) :
    hessFin (hessRow f) (hessCol f) (hess_le f) = f :=
  Fin.ext (hess_spec f).2.2

@[simp] theorem hessRow_hessFin (i : Fin (n + 1)) (j : Fin n) (h : i.1 ≤ j.1 + 1) :
    hessRow (hessFin i j h) = i := by
  apply Fin.ext
  show growFlat 1 0 i j - grow 1 (lineGrow 1 (growFlat 1 0 i j)) = i
  rw [lineGrow_growFlat (by omega) (by omega)]; unfold growFlat; omega

@[simp] theorem hessCol_hessFin (i : Fin (n + 1)) (j : Fin n) (h : i.1 ≤ j.1 + 1) :
    hessCol (hessFin i j h) = j := by
  apply Fin.ext
  show lineGrow 1 (growFlat 1 0 i j) = j
  rw [lineGrow_growFlat (by omega) (by omega)]; omega

/-! ## Machine words -/

theorem two_lt_usize_size : 2 < USize.size := by
  rcases USize.size_eq with h | h <;> rw [h] <;> decide


/-- Half of a product in machine words, from the true values: exact when the product fits. -/
theorem ofNat_mul_div_two {a b : Nat} (h : a * b < USize.size) :
    USize.ofNat a * USize.ofNat b / 2 = USize.ofNat (a * b / 2) := by
  have h2 : 2 < 2 ^ System.Platform.numBits := two_lt_usize_size
  rw [USize.ofNat_div (a := a * b) h h2, USize.ofNat_mul]; rfl

/-- `tri n a` in machine words, from the true values: exact when `2 * tri n a` fits. -/
theorem ofNat_tri {n a : Nat} (ha : a ≤ n) (h : 2 * tri n a < USize.size) :
    USize.ofNat a * (2 * USize.ofNat n + 1 - USize.ofNat a) / 2 = USize.ofNat (tri n a) := by
  have h2 := two_mul_tri (n := n) (a := a) (by omega)
  have hx : a * (2 * n + 1 - a) < 2 ^ System.Platform.numBits := by
    rw [← h2]; exact h
  have h2' : 2 < 2 ^ System.Platform.numBits := two_lt_usize_size
  rw [show tri n a = a * (2 * n + 1 - a) / 2 by omega, USize.ofNat_div hx h2', USize.ofNat_mul,
    USize.ofNat_sub (by omega), USize.ofNat_add, USize.ofNat_mul]
  rfl


/-- The flat index `shrinkFlat n k lo hi` in machine words (`shrinkUSize_eq`). -/
@[inline] def shrinkUSize (n k lo hi : Nat) : USize :=
  let l := n.toUSize - k.toUSize
  let a := lo.toUSize
  a * (2 * l + 1 - a) / 2 + hi.toUSize - a - k.toUSize

theorem shrinkUSize_eq {n k lo hi : Nat} (h : lo + k ≤ hi) (hhi : hi < n)
    (hsize : size n k < USize.size / 2) :
    shrinkUSize n k lo hi = (shrinkFlat n k lo hi).toUSize := by
  have hf := shrinkFlat_lt h hhi
  have h2 : 2 * tri (n - k) lo < USize.size := by unfold shrinkFlat at hf; omega
  simp only [Nat.toUSize_eq, shrinkUSize, shrinkFlat]
  rw [← USize.ofNat_sub (by omega : k ≤ n), ofNat_tri (by omega) h2, ← USize.ofNat_add,
    ← USize.ofNat_sub (by omega), ← USize.ofNat_sub (by omega)]
  congr 1; omega

/-- The flat index `growFlat 0 k lo hi` in machine words (`growUSize_eq`). -/
@[inline] def growUSize (k lo hi : Nat) : USize :=
  let t := hi.toUSize - k.toUSize
  t * (t + 1) / 2 + lo.toUSize

theorem growUSize_eq {n k lo hi : Nat} (h : lo + k ≤ hi) (hhi : hi < n)
    (hsize : size n k < USize.size / 2) :
    growUSize k lo hi = (growFlat 0 k lo hi).toUSize := by
  have hf := growFlat_lt (c := 0) (P := n) (show lo + k ≤ hi + 0 by omega) (by omega) hhi
  rw [← size_eq_grow] at hf
  have h2 := two_mul_grow 0 (hi - k)
  have hx : (hi - k) * (hi - k + 1) < USize.size := by unfold growFlat at hf; simp at h2; omega
  simp only [Nat.toUSize_eq, growUSize, growFlat]
  rw [← USize.ofNat_sub (by omega : k ≤ hi), show (1 : USize) = USize.ofNat 1 from rfl,
    ← USize.ofNat_add, ofNat_mul_div_two hx, ← USize.ofNat_add]
  simp [grow]

/-- The flat index `growFlat 1 0 i j` of a Hessenberg entry in machine words (`hessUSize_eq`). -/
@[inline] def hessUSize (i j : Nat) : USize :=
  let t := j.toUSize
  t * (t + 3) / 2 + i.toUSize

theorem hessUSize_eq {n i j : Nat} (h : i ≤ j + 1) (hj : j < n)
    (hsize : hessSize n < USize.size / 2) :
    hessUSize i j = (growFlat 1 0 i j).toUSize := by
  have hf := growFlat_lt (c := 1) (k := 0) (P := n) (show i + 0 ≤ j + 1 by omega) (by omega) hj
  rw [Nat.sub_zero, ← hessSize_eq_grow] at hf
  have h2 : 2 * grow 1 j = j * (j + 3) := two_mul_grow 1 j
  have hx : j * (j + 3) < USize.size := by
    unfold growFlat at hf; rw [Nat.sub_zero] at hf; omega
  simp only [Nat.toUSize_eq, hessUSize, growFlat, Nat.sub_zero]
  rw [show (3 : USize) = USize.ofNat 3 from rfl, ← USize.ofNat_add, ofNat_mul_div_two hx,
    ← USize.ofNat_add]
  simp [grow]

/-- `size n k` in machine words (`sizeUSize_eq`): one `Nat` subtraction, which a literal `k` folds. -/
@[inline] def sizeUSize (n k : Nat) : USize :=
  let s := (n - k).toUSize
  s * (s + 1) / 2

theorem sizeUSize_eq {n k : Nat} (hsize : size n k < USize.size / 2) :
    sizeUSize n k = (size n k).toUSize := by
  have h2 := two_mul_size n k
  simp only [Nat.toUSize_eq, sizeUSize, size]
  rw [show (1 : USize) = USize.ofNat 1 from rfl, ← USize.ofNat_add,
    ofNat_mul_div_two (by omega)]

/-- `hessSize n` in machine words (`hessSizeUSize_eq`). -/
@[inline] def hessSizeUSize (n : Nat) : USize :=
  let s := n.toUSize
  s * (s + 3) / 2

theorem hessSizeUSize_eq {n : Nat} (hsize : hessSize n < USize.size / 2) :
    hessSizeUSize n = (hessSize n).toUSize := by
  have h2 : 2 * hessSize n = n * (n + 3) := by
    rw [hessSize_eq_grow, two_mul_grow]
  simp only [Nat.toUSize_eq, hessSizeUSize, hessSize]
  rw [show (3 : USize) = USize.ofNat 3 from rfl, ← USize.ofNat_add,
    ofNat_mul_div_two (by omega)]

end NumLean.Internal.Triangular
