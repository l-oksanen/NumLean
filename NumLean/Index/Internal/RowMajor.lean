/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Mathlib.Data.Nat.Block
public import NumLean.Index.HTuple.Range

/-!
# Bijection proofs of the row- and column-major index

For a shape `s` and `i <ₑ s` the index `rowMajorIndex i s` (`colMajorIndex`) is below `s.numel`, and
`rowMajorUnflatten` (`colMajorUnflatten`) is its inverse. It proves the statements about the
numbering defined in `NumLean/Index/HTuple/Range.lean`.
-/

@[expose] public section

open Lean Std PRange

namespace NumLean

namespace HTuple

/-- Row-major indices of bounded coordinates are bounded by the shape's cardinality. -/
theorem Lemmas.rowMajorIndex_lt_numel {p : Profile} {shape i : HTuple Nat p}
    (hi : i <ₑ shape) : i.rowMajorIndex shape < shape.numel := by
  induction p with
  | unit =>
      cases shape
      cases i
      simp [rowMajorIndex, numel]
  | leaf =>
      cases shape with | leaf shape =>
      cases i with | leaf i =>
      simpa [rowMajorIndex, numel] using hi
  | prod p q hp hq =>
      cases shape with | prod shape₀ shape₁ =>
      cases i with | prod i₀ i₁ =>
      have hidx₀ : i₀.rowMajorIndex shape₀ < shape₀.numel := hp hi.1
      have hidx₁ : i₁.rowMajorIndex shape₁ < shape₁.numel := hq hi.2
      simp [rowMajorIndex, numel]
      have h := Nat.mul_add_lt_mul_of_lt_of_lt_right hidx₀ hidx₁
      rw [Nat.add_comm, Nat.mul_comm shape₁.numel]
      exact h

open NumLean.HTuple.Lemmas

/-- Column-major indices of bounded coordinates are bounded by the shape's cardinality. -/
theorem Lemmas.colMajorIndex_lt_numel {p : Profile} {shape i : HTuple Nat p}
    (hi : i <ₑ shape) : i.colMajorIndex shape < shape.numel := by
  induction p with
  | unit =>
      cases shape
      cases i
      simp [colMajorIndex, numel]
  | leaf =>
      cases shape with | leaf shape =>
      cases i with | leaf i =>
      simpa [colMajorIndex, numel] using hi
  | prod p q hp hq =>
      cases shape with | prod shape₀ shape₁ =>
      cases i with | prod i₀ i₁ =>
      have hidx₀ : i₀.colMajorIndex shape₀ < shape₀.numel := hp hi.1
      have hidx₁ : i₁.colMajorIndex shape₁ < shape₁.numel := hq hi.2
      simp [colMajorIndex, numel]
      have h := Nat.mul_add_lt_mul_of_lt_of_lt_right hidx₁ hidx₀
      rw [Nat.add_comm, Nat.mul_comm shape₀.numel, Nat.mul_comm shape₀.numel]
      exact h

theorem Lemmas.rowMajorUnflatten_lt {p : Profile} (shape : HTuple Nat p) {i : Nat}
    (hi : i < shape.numel) : rowMajorUnflatten shape i <ₑ shape := by
  induction shape generalizing i with
  | unit => simp [rowMajorUnflatten]
  | leaf n =>
      change i < n
      simpa [HTuple.numel] using hi
  | prod l r hl hr =>
      have hi' : i < l.numel * r.numel := by simpa [HTuple.numel] using hi
      constructor
      · exact hl (Nat.div_lt_of_lt_mul_comm hi')
      · exact hr (Nat.mod_lt_of_lt_mul hi')

theorem Lemmas.colMajorUnflatten_lt {p : Profile} (shape : HTuple Nat p) {i : Nat}
    (hi : i < shape.numel) : colMajorUnflatten shape i <ₑ shape := by
  induction shape generalizing i with
  | unit => simp [colMajorUnflatten]
  | leaf n =>
      change i < n
      simpa [HTuple.numel] using hi
  | prod l r hl hr =>
      have hi' : i < l.numel * r.numel := by simpa [HTuple.numel] using hi
      constructor
      · exact hl (Nat.mod_lt_of_lt_mul (n := r.numel) (by rwa [Nat.mul_comm]))
      · exact hr (Nat.div_lt_of_lt_mul hi')

theorem Lemmas.rowMajorIndex_rowMajorUnflatten {p : Profile} (shape : HTuple Nat p) {i : Nat}
    (hi : i < shape.numel) : (rowMajorUnflatten shape i).rowMajorIndex shape = i := by
  induction shape generalizing i with
  | unit =>
      simp only [numel] at hi
      simp [rowMajorUnflatten, rowMajorIndex]
      omega
  | leaf n => simp [rowMajorUnflatten, rowMajorIndex]
  | prod l r hl hr =>
      have hi' : i < l.numel * r.numel := by simpa [HTuple.numel] using hi
      have hdiv : i / r.numel < l.numel := Nat.div_lt_of_lt_mul_comm hi'
      have hmod : i % r.numel < r.numel := Nat.mod_lt_of_lt_mul hi'
      simp [rowMajorUnflatten, rowMajorIndex, hl hdiv, hr hmod, Nat.mod_add_div]

theorem Lemmas.colMajorIndex_colMajorUnflatten {p : Profile} (shape : HTuple Nat p) {i : Nat}
    (hi : i < shape.numel) : (colMajorUnflatten shape i).colMajorIndex shape = i := by
  induction shape generalizing i with
  | unit =>
      simp only [numel] at hi
      simp [colMajorUnflatten, colMajorIndex]
      omega
  | leaf n => simp [colMajorUnflatten, colMajorIndex]
  | prod l r hl hr =>
      have hi' : i < l.numel * r.numel := by simpa [HTuple.numel] using hi
      have hmod : i % l.numel < l.numel :=
        Nat.mod_lt_of_lt_mul (n := r.numel) (by rwa [Nat.mul_comm])
      have hdiv : i / l.numel < r.numel := Nat.div_lt_of_lt_mul hi'
      simp [colMajorUnflatten, colMajorIndex, hl hmod, hr hdiv, Nat.mod_add_div]

theorem Lemmas.rowMajorUnflatten_rowMajorIndex {p : Profile} (shape i : HTuple Nat p)
    (hi : i <ₑ shape) : rowMajorUnflatten shape (i.rowMajorIndex shape) = i := by
  induction shape with
  | unit =>
      cases i
      rfl
  | leaf n =>
      cases i with | leaf i => simp [rowMajorUnflatten, rowMajorIndex]
  | prod l r hl hr =>
      cases i with | prod il ir =>
      have hir : ir.rowMajorIndex r < r.numel := rowMajorIndex_lt_numel hi.2
      have hdiv : (ir.rowMajorIndex r + r.numel * il.rowMajorIndex l) / r.numel =
          il.rowMajorIndex l := by
        rw [Nat.add_comm, Nat.mul_comm]
        exact Nat.mul_add_div_of_lt hir
      simp [rowMajorUnflatten, rowMajorIndex, hdiv, Nat.mod_eq_of_lt hir, hl il hi.1, hr ir hi.2]

theorem Lemmas.colMajorUnflatten_colMajorIndex {p : Profile} (shape i : HTuple Nat p)
    (hi : i <ₑ shape) : colMajorUnflatten shape (i.colMajorIndex shape) = i := by
  induction shape with
  | unit =>
      cases i
      rfl
  | leaf n =>
      cases i with | leaf i => simp [colMajorUnflatten, colMajorIndex]
  | prod l r hl hr =>
      cases i with | prod il ir =>
      have hil : il.colMajorIndex l < l.numel := colMajorIndex_lt_numel hi.1
      have hdiv : (il.colMajorIndex l + l.numel * ir.colMajorIndex r) / l.numel =
          ir.colMajorIndex r := by
        rw [Nat.add_comm, Nat.mul_comm]
        exact Nat.mul_add_div_of_lt hil
      simp [colMajorUnflatten, colMajorIndex, hdiv, Nat.mod_eq_of_lt hil, hl il hi.1, hr ir hi.2]

end HTuple

end NumLean
