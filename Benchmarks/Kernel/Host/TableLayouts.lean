/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# The layouts of the performance table of the host tensor algebra

The layouts that `Benchmarks/Kernel/Host/TableBench.lean` measures every method of `TensorRingOps` through, with the
proofs the methods ask for (the destination is injective, the two slices of `tensorAxpySelf` do not meet). The
contiguous layouts are `Layout.rowMajor` and `Layout.contiguous1D`; here are the other two families.

**Strided.**

* `stride2 n : Layout h(n) h(2 * n)`: every second entry of a tensor of `2 * n` entries (`i ↦ 2 * i`);
* `stride2Lo n`, `stride2Hi n : Layout h(n) h(4 * n)`: every second entry of the first half and of the second
  half of a tensor of `4 * n` entries (the two slices of `tensorAxpySelf`);
* `subMatrix n : Layout h(n, n) h(n * (2 * n))`: an `n x n` sub-matrix of an `n x 2n` row-major matrix, the
  first `n` columns of every row (`(i, j) ↦ i * (2 * n) + j`: the row stride is twice the width, `lda = 2 * n` in
  the words of BLAS).

**Column-major.**

* `colShape n`: the 2-axis shape `h(n / 4, 4)` of a vector of `n` entries (`h(n, 1)` for `n < 4`); a vector
  operation reads it through `Layout.colMajor (colShape n)` (`(i, j) ↦ i + (n / 4) * j`), which does not
  normalise to one axis;
* `halfLo L`, `halfHi L : Layout shape h(2 * N)`: a layout `L : Layout shape h(N)` in the first and in the second
  half of a tensor of `2 * N` entries (the two slices of `tensorAxpySelf` for a column-major layout);
* matrices use `Layout.colMajor h(n, n)` (`(i, j) ↦ i + n * j`: the storage of the transpose).

**A batch of matrices** (the matrix products only).

* `batchCount`: the number of matrices of a batch, `8`;
* `batchRows nb n`: `nb` row-major matrices `n x n` one after the other (`(b, i, j) ↦ b * n^2 + i * n + j`);
* `batchCols nb n`: `nb` matrices `n x n` one after the other, each stored column-major
  (`(b, i, j) ↦ b * n^2 + i + n * j`: a batch of transposes).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.Table

open NumLean NumLean.Tensor

/-- Every second entry of a tensor of `2 * n` entries: `i ↦ 2 * i`. -/
def stride2 (n : Nat) : Layout h(n) h(2 * n) := FinHTupleMap.strided1D 0 2 (by omega)

/-- `stride2 n` is injective. -/
theorem stride2_injective (n : Nat) : (stride2 n).Injective :=
  FinHTupleMap.Lemmas.injective_strided1D 0 2 (by omega)

/-- Every second entry of the first half of a tensor of `4 * n` entries: `i ↦ 2 * i`. -/
def stride2Lo (n : Nat) : Layout h(n) h(4 * n) := FinHTupleMap.strided1D 0 2 (by omega)

/-- Every second entry of the second half of a tensor of `4 * n` entries: `i ↦ 2 * n + 2 * i`. -/
def stride2Hi (n : Nat) : Layout h(n) h(4 * n) := FinHTupleMap.strided1D (2 * n) 2 (by omega)

/-- `stride2Hi n` is injective. -/
theorem stride2Hi_injective (n : Nat) : (stride2Hi n).Injective :=
  FinHTupleMap.Lemmas.injective_strided1D (2 * n) 2 (by omega)

/-- The strided slices of the two halves do not meet. -/
theorem stride2_disjoint (n : Nat) : Disjoint (stride2Lo n).range (stride2Hi n).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < n := by simpa using i.isLt
  simp only [stride2Lo, stride2Hi, FinHTupleMap.Lemmas.eval_strided1D] at h
  simp at h
  omega

/-- The two halves of a tensor do not meet. -/
theorem halves_disjoint (n : Nat) :
    Disjoint (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)).range
      (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega)).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < n := by simpa using i.isLt
  simp only [FinHTupleMap.Lemmas.eval_contiguous1D] at h
  simp at h
  omega

/-- The 2-axis shape of a vector of `n` entries for the column-major layout: `h(n / 4, 4)`, and `h(n, 1)` for
`n < 4`. It has `n` entries when `4` divides `n` or `n < 4`. -/
def colShape (n : Nat) : Shape (.prod .leaf .leaf) := if n < 4 then h(n, 1) else h(n / 4, 4)

section

variable {r : Rank} {shape : Shape r} {N : Nat}

/-- The layout `L` in the first half of a tensor of `2 * N` entries. -/
def halfLo (L : Layout shape h(N)) : Layout shape h(2 * N) := (Layout.contiguous1D 0 (by omega)).comp L

/-- The layout `L` in the second half of a tensor of `2 * N` entries. -/
def halfHi (L : Layout shape h(N)) : Layout shape h(2 * N) := (Layout.contiguous1D N (by omega)).comp L

/-- `halfHi L` is injective when `L` is. -/
theorem halfHi_injective {L : Layout shape h(N)} (hL : L.Injective) : (halfHi L).Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_contiguous1D N (by omega)) hL

/-- The two halves do not meet, whatever the layout inside them. -/
theorem half_disjoint (L : Layout shape h(N)) : Disjoint (halfLo L).range (halfHi L).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  refine Set.disjoint_left.1 (halves_disjoint N) ⟨L.evalFin i, rfl⟩ ⟨L.evalFin j, ?_⟩
  simpa [halfLo, halfHi, FinHTupleMap.evalFin] using hj

end

/-- An `n x n` sub-matrix of an `n x 2n` row-major matrix: the first `n` columns of every row,
`(i, j) ↦ i * (2 * n) + j`. -/
def subMatrix (n : Nat) : Layout (h(n).prod h(n)) h((h(n).prod h(2 * n)).numel) :=
  (FinHTupleMap.rowMajorMap (h(n).prod h(2 * n))).comp
    ((FinHTupleMap.id h(n)).pair (FinHTupleMap.contiguous1D 0 (by omega)))

/-- `subMatrix n` is injective. -/
theorem subMatrix_injective (n : Nat) : (subMatrix n).Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (FinHTupleMap.Lemmas.injective_id _)
      (FinHTupleMap.Lemmas.injective_contiguous1D 0 (by omega)))

/-- The column-major layout of a shape is injective. -/
theorem colMajor_injective {r : Rank} (shape : Shape r) : (Layout.colMajor shape).Injective :=
  (FinHTupleMap.Lemmas.bijective_colMajorMap shape).1

/-- The number of matrices of the batch layouts. -/
def batchCount : Nat := 8

/-- A batch of `nb` row-major matrices `n x n`, one after the other: `(b, i, j) ↦ b * n^2 + i * n + j`. -/
def batchRows (nb n : Nat) : Layout (h(nb).prod (h(n).prod h(n))) h((h(nb).prod (h(n).prod h(n))).numel) :=
  Layout.rowMajor (h(nb).prod (h(n).prod h(n)))

/-- `batchRows nb n` is injective. -/
theorem batchRows_injective (nb n : Nat) : (batchRows nb n).Injective :=
  FinHTupleMap.Lemmas.injective_rowMajorMap _

/-- A batch of `nb` matrices `n x n`, one after the other, each stored column-major:
`(b, i, j) ↦ b * n^2 + i + n * j`. -/
def batchCols (nb n : Nat) :
    Layout (h(nb).prod (h(n).prod h(n))) h((h(nb).prod h((h(n).prod h(n)).numel)).numel) :=
  (FinHTupleMap.rowMajorMap (h(nb).prod h((h(n).prod h(n)).numel))).comp
    ((FinHTupleMap.id h(nb)).pair (Layout.colMajor (h(n).prod h(n))))

/-- `batchCols nb n` is injective. -/
theorem batchCols_injective (nb n : Nat) : (batchCols nb n).Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (FinHTupleMap.Lemmas.injective_id _) (colMajor_injective _))

end NumLean.Benchmarks.Host.Table
