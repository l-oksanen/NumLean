/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ByteRepr

/-!
# Lemmas of `ByteRepr`

The theorems about the class `ByteRepr` of `NumLean/Storage/ByteRepr.lean`: the size of `uwrite`
(`ByteRepr.size_uwrite`), reads that depend only on the bytes they cover (`ByteRepr.read_congr`,
`ByteRepr.read_eq_of_offset_eq`, `ByteRepr.read_write_of_disjoint`), and the lemmas of `roundUp`
(`ByteRepr.roundUp_zero_right`, `ByteRepr.le_roundUp`, `ByteRepr.roundUp_lt`,
`ByteRepr.roundUp_le_add`, `ByteRepr.dvd_roundUp`, `ByteRepr.roundUp_of_dvd`).
-/

@[expose] public section

namespace NumLean

namespace ByteRepr

@[simp] theorem size_uwrite {X : Type} {n : Nat} [ByteRepr X n] {bs : ByteArray} {off : USize}
    {x : X} {h : off.toNat + n ≤ bs.size} : (uwrite bs off x h).size = bs.size := by
  rw [uwrite_eq, size_write]

section Laws

variable {X : Type} {n : Nat} [ByteRepr X n]

/-- A read depends only on its `n` bytes. -/
theorem read_congr {bs bs' : ByteArray} {off : Nat} {h : off + n ≤ bs.size}
    {h' : off + n ≤ bs'.size} (hj : ∀ j, off ≤ j → j < off + n → bs[j]? = bs'[j]?) :
    read (X := X) bs off h = read bs' off h' :=
  read_congr_offset fun j hj' => hj (off + j) (Nat.le_add_right _ _) (Nat.add_lt_add_left hj' _)

/-- Reading at equal offsets gives equal values. -/
theorem read_eq_of_offset_eq {bs : ByteArray} {off off' : Nat} (e : off = off')
    (h : off + n ≤ bs.size) (h' : off' + n ≤ bs.size) :
    read (X := X) bs off h = read bs off' h' := by
  subst e; rfl

/-- Reading outside the range written by `write` is unaffected by the write. The written value
may have a different type `W`, encoded in `m` bytes. -/
theorem read_write_of_disjoint {W : Type} {m : Nat} [ByteRepr W m] {bs : ByteArray}
    {off off' : Nat} {w : W}
    (h : off + m ≤ bs.size) (h' : off' + n ≤ bs.size)
    (hd : off' + n ≤ off ∨ off + m ≤ off') :
    read (X := X) (n := n) (write bs off w h) off' (by simpa using h') = read bs off' h' := by
  apply read_congr
  intro j hj₁ hj₂
  apply getElem?_write_of_disjoint
  omega

end Laws

@[simp] theorem roundUp_zero_right (a : Nat) : roundUp a 0 = a := by
  simp [roundUp]

theorem le_roundUp (a b : Nat) : a ≤ roundUp a b := by
  unfold roundUp; omega

theorem roundUp_lt (a : Nat) {b : Nat} (hb : 0 < b) : roundUp a b < a + b := by
  unfold roundUp
  have := Nat.mod_lt (b - a % b) hb
  omega

theorem roundUp_le_add (a b : Nat) : roundUp a b ≤ a + b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.le_of_lt (roundUp_lt a hb)

theorem dvd_roundUp (a : Nat) {b : Nat} (hb : 0 < b) : b ∣ roundUp a b := by
  have h₁ := Nat.div_add_mod a b
  have h₂ := Nat.mod_lt a hb
  by_cases hr : a % b = 0
  · unfold roundUp
    simp [hr]
    exact Nat.dvd_of_mod_eq_zero hr
  · refine ⟨a / b + 1, ?_⟩
    unfold roundUp
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_add, Nat.mul_one]
    omega

theorem roundUp_of_dvd {a b : Nat} (h : b ∣ a) : roundUp a b = a := by
  unfold roundUp
  rw [Nat.mod_eq_zero_of_dvd h]
  simp

end ByteRepr

end NumLean
