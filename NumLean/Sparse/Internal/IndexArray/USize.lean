module

public import Init.Data.UInt.Lemmas

/-!
# `USize` arithmetic without wrap-around

The kernels of `NumLean.Sparse` count and compute offsets with `USize`s, and justify the unchecked
reads and writes by sizes that were tested once outside the loop. These are the facts that turn such
a test into the absence of wrap-around: below `USize.size`, the `USize` sum, product and conversion
are the `Nat` ones.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

theorem toNat_add_of_lt (a b : USize) (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h

/-- Position `j < w` of a block of `w` entries at `a`, within `n < USize.size` entries, is in range: the
`USize` sum `a + j` does not wrap. -/
theorem toNat_add_lt_of_lt (a w j : USize) {n : Nat} (ha : a.toNat + w.toNat ≤ n) (hn : n < USize.size)
    (hj : j < w) : (a + j).toNat < n := by
  have := USize.lt_iff_toNat_lt.mp hj
  rw [toNat_add_of_lt _ _ (by omega)]; omega

theorem toNat_mul_of_lt (a b : USize) (h : a.toNat * b.toNat < USize.size) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [USize.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_succ_of_lt (k : USize) (h : k.toNat + 1 < USize.size) :
    (k + 1).toNat = k.toNat + 1 := by
  rw [USize.toNat_add]
  have : (1 : USize).toNat = 1 := by simp
  rw [this]; exact Nat.mod_eq_of_lt h

theorem toNat_toUSize_of_lt (n : Nat) (h : n < USize.size) : n.toUSize.toNat = n := by
  simp only [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- `USize.size` is at least `2 ^ 31`: a bound of the 32-bit storage is one of the `USize` arithmetic. -/
theorem pow31_le_usizeSize : 2 ^ 31 ≤ USize.size := by
  rcases USize.size_eq with e | e <;> omega

/-- The product of two truncated factors is exact when the product of the `Nat`s fits, whatever the
factors: if one of them is `0` the product is `0` after the truncation too, and otherwise each factor is
at most the product. -/
theorem toNat_toUSize_mul_toUSize (a b : Nat) (h : a * b < USize.size) :
    (a.toUSize * b.toUSize).toNat = a * b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right a hb
  have hba : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  rw [toNat_mul_of_lt _ _ (by rw [toNat_toUSize_of_lt a (by omega), toNat_toUSize_of_lt b (by omega)]; exact h),
    toNat_toUSize_of_lt a (by omega), toNat_toUSize_of_lt b (by omega)]

/-- The truncated affine map `o * so + x * si` is exact when the `Nat` value fits a `USize`, whatever the
truncation of the four `Nat`s: a factor that is cut is multiplied by `0` (`toNat_toUSize_mul_toUSize`). -/
theorem toNat_affine_toUSize (o x so si : Nat) (h : o * so + x * si < USize.size) :
    (o.toUSize * so.toUSize + x.toUSize * si.toUSize).toNat = o * so + x * si := by
  have h1 := toNat_toUSize_mul_toUSize o so (by omega)
  have h2 := toNat_toUSize_mul_toUSize x si (by omega)
  rw [toNat_add_of_lt _ _ (by rw [h1, h2]; exact h), h1, h2]

/-- The block of `w` entries at `a * w` of a store of `n * w` entries, `a < n`, is in range, and `a * w`
as a `USize` is the product of the `Nat`s. -/
theorem toNat_mul_block (a w : USize) (n : Nat) (ha : a.toNat < n) (hn : n * w.toNat < USize.size) :
    (a * w).toNat = a.toNat * w.toNat ∧ (a * w).toNat + w.toNat ≤ n * w.toNat := by
  have h := Nat.mul_le_mul_right w.toNat ha
  rw [Nat.succ_mul] at h
  exact ⟨toNat_mul_of_lt _ _ (by omega), by rw [toNat_mul_of_lt _ _ (by omega)]; exact h⟩

/-- `toNat_mul_block` with a `Nat` width: the block of `w` entries at `a * w.toUSize` of `n * w` entries,
`a < n`, is in range and exact (`w` fits a `USize` because `n * w` does and `n > a ≥ 0`). -/
theorem toNat_mul_toUSize_block (a : USize) (w n : Nat) (ha : a.toNat < n) (hn : n * w < USize.size) :
    (a * w.toUSize).toNat = a.toNat * w ∧ (a * w.toUSize).toNat + w ≤ n * w := by
  have hw : w.toUSize.toNat = w := toNat_toUSize_of_lt w (Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left w (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)) hn)
  have h := toNat_mul_block a w.toUSize n ha (by rw [hw]; exact hn)
  rw [hw] at h
  exact h

/-- The position `base + a` of a block at the `USize` offset `base`, as a `USize`, is the `Nat` sum when it
fits. -/
theorem toNat_add_toUSize (base : USize) (a : Nat) (h : base.toNat + a < USize.size) :
    (base + a.toUSize).toNat = base.toNat + a := by
  rw [toNat_add_of_lt _ _ (by rw [toNat_toUSize_of_lt a (by omega)]; exact h),
    toNat_toUSize_of_lt a (by omega)]

end IndexArray.Internal

end NumLean
