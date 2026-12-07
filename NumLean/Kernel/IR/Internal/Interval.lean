/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Interval

/-!
# Intervals contain the values: the long proofs

`Range.Internal.Itv.mem_mul`: a product lies between the least and the greatest product of the end points. The
statement with its docstring is `Range.Lemmas.Itv.mem_mul` in `IR/IntervalLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Range

/-- The proof of `Lemmas.Itv.mem_mul`. -/
theorem Internal.Itv.mem_mul {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) : Itv.Mem (x * y) (a.mul b) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [Itv.Mem, Itv.mul]
  -- `x * y` is between `x * b.lo` and `x * b.hi` (in some order), and each of those between two corner products
  constructor
  · rcases Int.le_total 0 x with h | h
    · have h1 : x * b.lo ≤ x * y := Int.mul_le_mul_of_nonneg_left hy1 h
      rcases Int.le_total 0 b.lo with hb | hb
      · have : a.lo * b.lo ≤ x * b.lo := Int.mul_le_mul_of_nonneg_right hx1 hb
        omega
      · have : a.hi * b.lo ≤ x * b.lo := Int.mul_le_mul_of_nonpos_right hx2 hb
        omega
    · have h1 : x * b.hi ≤ x * y := Int.mul_le_mul_of_nonpos_left h hy2
      rcases Int.le_total 0 b.hi with hb | hb
      · have : a.lo * b.hi ≤ x * b.hi := Int.mul_le_mul_of_nonneg_right hx1 hb
        omega
      · have : a.hi * b.hi ≤ x * b.hi := Int.mul_le_mul_of_nonpos_right hx2 hb
        omega
  · rcases Int.le_total 0 x with h | h
    · have h1 : x * y ≤ x * b.hi := Int.mul_le_mul_of_nonneg_left hy2 h
      rcases Int.le_total 0 b.hi with hb | hb
      · have : x * b.hi ≤ a.hi * b.hi := Int.mul_le_mul_of_nonneg_right hx2 hb
        omega
      · have : x * b.hi ≤ a.lo * b.hi := Int.mul_le_mul_of_nonpos_right hx1 hb
        omega
    · have h1 : x * y ≤ x * b.lo := Int.mul_le_mul_of_nonpos_left h hy1
      rcases Int.le_total 0 b.lo with hb | hb
      · have : x * b.lo ≤ a.hi * b.lo := Int.mul_le_mul_of_nonneg_right hx2 hb
        omega
      · have : x * b.lo ≤ a.lo * b.lo := Int.mul_le_mul_of_nonpos_right hx1 hb
        omega

end Range

end NumLean.KernelLang
