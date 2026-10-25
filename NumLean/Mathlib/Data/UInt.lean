module

@[expose] public section

/-!
# `USize` and `UInt64` addition without wrap-around

* `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`: `i + 1` does not wrap when `i < upper`.
* `USize.toNat_add_of_lt_size`: `a + b` does not wrap when `a.toNat + b.toNat < USize.size`.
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
