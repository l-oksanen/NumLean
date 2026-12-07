/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Triangular

/-!
# Lemmas about the triangular index types

The sizes as formulas (`TriangularIndex.Lemmas.size_eq`, `size_zero`, `size_one`,
`UpperHessenbergIndex.Lemmas.size_eq`) and the coordinates of the transpose (`i_transpose`, `j_transpose`,
simp). The types are in `NumLean/Index/Triangular.lean`.
-/

@[expose] public section

namespace NumLean

namespace TriangularIndex

theorem Lemmas.size_eq (n k : Nat) : size n k = (n - k) * (n - k + 1) / 2 := rfl

open NumLean.TriangularIndex.Lemmas

/-- With the diagonal: `n * (n + 1) / 2` entries. -/
theorem Lemmas.size_zero (n : Nat) : size n 0 = n * (n + 1) / 2 := rfl

/-- Without the diagonal: `n * (n - 1) / 2` entries. -/
theorem Lemmas.size_one (n : Nat) : size n 1 = n * (n - 1) / 2 := by
  rw [size_eq]
  rcases n with _ | n
  · rfl
  · simp [Nat.mul_comm]

variable {n k : Nat} {part : Part} {order : Order}

@[simp] theorem Lemmas.i_transpose (x : TriangularIndex n k part order) : x.transpose.i = x.j := rfl

@[simp] theorem Lemmas.j_transpose (x : TriangularIndex n k part order) : x.transpose.j = x.i := rfl

end TriangularIndex

theorem UpperHessenbergIndex.Lemmas.size_eq (n : Nat) : UpperHessenbergIndex.size n = n * (n + 3) / 2 := rfl

open NumLean.UpperHessenbergIndex.Lemmas

end NumLean
