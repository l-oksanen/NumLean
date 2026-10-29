module

public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# `USize` and `UInt64` addition without wrap-around

* `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`: `i + 1` does not wrap when `i < upper`.
* `USize.toNat_add_of_lt_size`: `a + b` does not wrap when `a.toNat + b.toNat < USize.size`.
* `UInt64.equivFin`, `UInt64.toNat_mod_toUInt64_lt`, `UInt64.div_add_mod'`,
  `UInt64.mod_toUInt64_eq_self`: generic `UInt64` facts used by the `Idx` encodings.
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

/-- `UInt64` is in computable bijection with `Fin UInt64.size`. -/
def UInt64.equivFin : UInt64 ≃ Fin UInt64.size where
  toFun := UInt64.toFin
  invFun := UInt64.ofFin
  left_inv := UInt64.ofFin_toFin
  right_inv := UInt64.toFin_ofFin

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
