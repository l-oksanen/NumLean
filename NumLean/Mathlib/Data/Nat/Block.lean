/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

/-!
# Block arithmetic on `Nat`

Facts about the flat index `i * w + j` of entry `j` of block `i` in a row-major grid of blocks of
width `w` (elements of `w` scalars, or of `w` bytes), used by the packed storage in `ArrayType`,
`Buffer` and `Tensor`.

* `Nat.mul_add_lt_mul_of_lt_of_lt_right`: the entry `a * w + c` of block `a < b` is below `b * w`.
* `Nat.mul_add_le_mul_of_lt`, `Nat.mul_add_le_of_lt_div`: block `i` ends within `m * n`, within `s`
  when `i < s / n`.
* `Nat.mul_add_le_or_mul_add_le_of_ne`: distinct blocks are disjoint.
* `Nat.add_mul_le_of_le_div`: `len` blocks from `off` end within `s`.
* `Nat.mul_add_div_of_lt`: the block of the flat index `a * b + c` with `c < b` is `a` (the `/` twin of
  core's `Nat.mul_add_mod_of_lt`).
* `Nat.div_lt_of_lt_mul_comm`, `Nat.mod_lt_of_lt_mul`: the block and the position of a flat index
  below `n * w`.
-/

namespace Nat

/-- Entry `c` of block `a < b` of an `b × w` grid has flat index below `b * w`. -/
theorem mul_add_lt_mul_of_lt_of_lt_right {a b c w : Nat} (hab : a < b) (hc : c < w) :
    a * w + c < b * w :=
  calc a * w + c < a * w + w := Nat.add_lt_add_left hc _
    _ = (a + 1) * w := (Nat.succ_mul ..).symm
    _ ≤ b * w := Nat.mul_le_mul_right _ hab

/-- Block `i < m` of width `n` ends within `m * n`. -/
theorem mul_add_le_mul_of_lt {i m : Nat} (n : Nat) (h : i < m) : i * n + n ≤ m * n := by
  have := Nat.mul_le_mul_right n h
  rwa [Nat.succ_mul] at this

/-- Block `i` of width `n` ends within `s` when `i < s / n`. -/
theorem mul_add_le_of_lt_div {i s n : Nat} (h : i < s / n) : i * n + n ≤ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · have := (Nat.le_div_iff_mul_le hn).mp h
    rwa [Nat.succ_mul] at this

/-- Distinct blocks of width `n` are disjoint. -/
theorem mul_add_le_or_mul_add_le_of_ne {i k : Nat} (n : Nat) (h : k ≠ i) :
    k * n + n ≤ i * n ∨ i * n + n ≤ k * n := by
  rcases Nat.lt_or_gt_of_ne h with hk | hk
  · exact Or.inl (mul_add_le_mul_of_lt n hk)
  · exact Or.inr (mul_add_le_mul_of_lt n hk)

/-- `len` blocks of width `n` starting at block `off` end within `s` when `off + len ≤ s / n`. -/
theorem add_mul_le_of_le_div {off len s : Nat} (n : Nat) (h : off + len ≤ s / n) :
    off * n + len * n ≤ s := by
  rw [← Nat.add_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right n h) (Nat.div_mul_le_self _ _)

/-- The `/` twin of core's `Nat.mul_add_mod_of_lt`: the block of the flat index `a * b + c`, `c < b`. -/
theorem mul_add_div_of_lt {a b c : Nat} (hc : c < b) : (a * b + c) / b = a := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

/-- The block of a flat index below `n * w` is below `n`. -/
theorem div_lt_of_lt_mul_comm {n w k : Nat} (h : k < n * w) : k / w < n :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)

/-- The position in its block of a flat index below `n * w` is below `w`. -/
theorem mod_lt_of_lt_mul {n w k : Nat} (h : k < n * w) : k % w < w :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun hw => by simp [hw] at h)

/-- An index of the native range `0...(k / d)` is below `k`. -/
theorem lt_of_mem_zero_div {i k d : Nat} (h : i ∈ (0...(k / d) : Std.Rco Nat)) : i < k := by
  rw [Std.Rco.mem_iff] at h
  change 0 ≤ i ∧ i < k / d at h
  have hdiv : k / d ≤ k := Nat.div_le_self k d
  omega

end Nat
