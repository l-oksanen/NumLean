module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `USize` and `UInt64` addition without wrap-around

* `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`: `i + 1` does not wrap when `i < upper`.
* `USize.toNat_add_of_lt_size`: `a + b` does not wrap when `a.toNat + b.toNat < USize.size`.
* `USize.toNat_add_lt_of_lt`, `toNat_mul_of_lt`, `toNat_succ_of_lt`, `toNat_toUSize_of_lt`, `pow31_le_size`,
  `toNat_toUSize_mul_toUSize`, `toNat_affine_toUSize`, `toNat_mul_block`, `toNat_mul_toUSize_block`,
  `toNat_add_toUSize`: the `USize` sum, product and conversion are the `Nat` ones below `USize.size`.
* `USize.toNat_mul_toUSize_le`, `USize.toNat_mul_toUSize_of_div_eq`: the product `k * n.toUSize` is at
  most the `Nat` product, and equals it when dividing it by `n.toUSize` gives `k` back (the overflow test).
* `USize.dvd_size_of_div_mul_eq`, `USize.toNat_toUSize_div_toUSize`: a divisor of `2 ^ 32` divides
  `USize.size`, and for such an `n` the quotient of two truncated `Nat`s is `a / n` modulo `USize.size / n`.
* `UInt64.toNat_foldl_ite_add_one`: a counting loop over `Fin n` adds the number of passing indices.
* `UInt64.toNat_mod_toUInt64_lt`, `UInt64.div_add_mod'`, `UInt64.mod_toUInt64_eq_self`: generic `UInt64` facts.
-/

theorem UInt64.toNat_add_one_of_lt {i upper : UInt64} (h : i < upper) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat]
  have hiu : i.toNat < upper.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hup : upper.toNat < 2 ^ 64 := UInt64.toNat_lt upper
  have hs : i.toNat + 1 < 2 ^ 64 := by omega
  have hone : 1 % 2 ^ 64 = 1 := by omega
  rw [hone]
  exact Nat.mod_eq_of_lt hs

theorem USize.toNat_add_one_of_lt {i upper : USize} (h : i < upper) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_ofNat]
  have hiu : i.toNat < upper.toNat := USize.lt_iff_toNat_lt.mp h
  have hup : upper.toNat < USize.size := USize.toNat_lt_size upper
  have hs : i.toNat + 1 < USize.size := by omega
  have hone : 1 % 2 ^ System.Platform.numBits = 1 := by
    have h1 : 1 < USize.size := by
      have hle : 2 ^ 32 ≤ USize.size := USize.le_size
      omega
    simp [Nat.mod_eq_of_lt h1]
  rw [hone]
  exact Nat.mod_eq_of_lt (by simpa [USize.size] using hs)

theorem USize.toNat_add_of_lt_size {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h

/-- A count in a `UInt64`: the fold of `c ↦ if Q t then c + 1 else c` over `t < n` from `c` adds the number
of `t` with `Q t`, if no sum reaches `2 ^ 64`. -/
theorem UInt64.toNat_foldl_ite_add_one {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] (c : UInt64)
    (hc : c.toNat + n < 2 ^ 64) :
    (Fin.foldl n (fun c t => if Q t then c + 1 else c) c).toNat =
      c.toNat + (Finset.univ.filter Q).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (Finset.univ.filter Q).card =
        (Finset.univ.filter fun t : Fin n => Q t.castSucc).card + if Q (Fin.last n) then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rw [Fin.foldl_succ_last, hsplit]
    have := ih (fun t => Q t.castSucc) (by omega)
    have hle : (Finset.univ.filter fun t : Fin n => Q t.castSucc).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    by_cases h : Q (Fin.last n)
    · simp only [h, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
      rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [h, ↓reduceIte]
      rw [this]
      omega

/-- Reducing a `UInt64` modulo a positive `Nat` always lands below that `Nat`. -/
theorem UInt64.toNat_mod_toUInt64_lt (x : UInt64) {k : Nat} (hk : 0 < k) :
    (x % k.toUInt64).toNat < k := by
  rw [UInt64.toNat_mod, show (k.toUInt64).toNat = k % 2 ^ 64 from UInt64.toNat_ofNat']
  rcases Nat.eq_zero_or_pos (k % 2 ^ 64) with h0 | hpos
  · rw [h0, Nat.mod_zero]
    exact Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by omega)
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.mod_le _ _)

/-- The exact `UInt64` Euclidean identity: `b * (x / b) + x % b = x` (no overflow occurs because
both summands are bounded by `x`). -/
theorem UInt64.div_add_mod' (x b : UInt64) : b * (x / b) + x % b = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod]
  have key := Nat.div_add_mod x.toNat b.toNat
  have hlt := UInt64.toNat_lt x
  rw [Nat.mod_eq_of_lt (by omega : b.toNat * (x.toNat / b.toNat) < 2 ^ 64), key,
      Nat.mod_eq_of_lt hlt]

/-- Reducing `x` modulo `k` is the identity when `x < k ≤ 2 ^ 64`. -/
theorem UInt64.mod_toUInt64_eq_self {x : UInt64} {k : Nat} (hk : k < 2 ^ 64) (hx : x.toNat < k) :
    x % k.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, show (k.toUInt64).toNat = k from UInt64.toNat_ofNat_of_lt' hk,
    Nat.mod_eq_of_lt hx]

namespace USize

/-- Position `j < w` of a block of `w` entries at `a`, within `n < USize.size` entries, is in range: the
`USize` sum `a + j` does not wrap. -/
theorem toNat_add_lt_of_lt (a w j : USize) {n : Nat} (ha : a.toNat + w.toNat ≤ n) (hn : n < USize.size)
    (hj : j < w) : (a + j).toNat < n := by
  have := USize.lt_iff_toNat_lt.mp hj
  rw [toNat_add_of_lt_size (by omega)]; omega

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
theorem pow31_le_size : 2 ^ 31 ≤ USize.size := by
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
  rw [toNat_add_of_lt_size (by rw [h1, h2]; exact h), h1, h2]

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
  rw [toNat_add_of_lt_size (by rw [toNat_toUSize_of_lt a (by omega)]; exact h),
    toNat_toUSize_of_lt a (by omega)]

/-- The truncated product `k * n.toUSize` is at most the `Nat` product. -/
theorem toNat_mul_toUSize_le (k : USize) (n : Nat) : (k * n.toUSize).toNat ≤ k.toNat * n := by
  rw [USize.toNat_mul, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_left _ (Nat.mod_le _ _))

/-- The overflow test of a product: if `k * n.toUSize / n.toUSize = k` (and `n` fits a `USize`), the
product did not wrap. -/
theorem toNat_mul_toUSize_of_div_eq {k : USize} {n : Nat} (hn : n.toUSize.toNat = n)
    (h : k * n.toUSize / n.toUSize = k) : (k * n.toUSize).toNat = k.toNat * n := by
  have h1 := congrArg USize.toNat h
  rw [USize.toNat_div, hn] at h1
  have h2 := toNat_mul_toUSize_le k n
  have h3 : k.toNat * n ≤ (k * n.toUSize).toNat := by
    have := Nat.div_mul_le_self (k * n.toUSize).toNat n
    rw [h1] at this; exact this
  omega

/-- An `n` with `2 ^ 32 / n * n = 2 ^ 32`, i.e. a divisor of `2 ^ 32`, divides `USize.size`. -/
theorem dvd_size_of_div_mul_eq {n : Nat} (h : 2 ^ 32 / n * n = 2 ^ 32) : n ∣ USize.size :=
  Nat.dvd_trans ⟨2 ^ 32 / n, by rw [Nat.mul_comm]; exact h.symm⟩ UInt32.size_dvd_usizeSize

/-- The quotient of truncated `Nat`s by an `n` that divides `USize.size`: `a / n` modulo `USize.size / n`.
Whole blocks of `n` fit `USize.size` exactly, so the truncation of `a` cuts whole blocks. -/
theorem toNat_toUSize_div_toUSize (a n : Nat) (hn : n ∣ USize.size) (hlt : n < USize.size) :
    (a.toUSize / n.toUSize).toNat = a / n % (USize.size / n) := by
  rw [USize.toNat_div, Nat.toUSize_eq, USize.toNat_ofNat', toNat_toUSize_of_lt n hlt]
  obtain ⟨c, hc⟩ := hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  change a % USize.size / n = _
  rw [hc, Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hpos]

end USize
