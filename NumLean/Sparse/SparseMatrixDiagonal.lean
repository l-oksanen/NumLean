module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.SparseMatrixDiagonal.Dispatch

/-!
# The diagonal of a square sparse matrix

For a square `CsrMatrix X I I` or `CscMatrix X I I`, `A.diagonal : Tensor X I` is the dense vector of the
entries `A[(i, i)]`:

```lean
A.diagonal[i] = A[(i, i)]                  -- `getElem_diagonal`
A.diagonal[i] = (toDense A)[(i, i)]        -- `getElem_diagonal_eq_toDense`
```

An index with no stored entry on the diagonal has the diagonal entry `0` (the entry type needs only `Zero`).

## What it costs

One bisection per row (per column for `CscMatrix`), looking for the index `i` in the sorted stored indices
of the row `i`: `O(n log(row length))` for an `n × n` matrix, with no pass over the other entries of the row
and no `n × n` dense matrix. The `n` found values are then moved into the result,
block by block. The index width is chosen once per call (`CompressedLayout.Internal.diagonal`); the cold
formula, used where a size does not fit a machine word, is `n` searches of `CompressedLayout.get`.

## Exactness

The values are moved, not computed: the laws hold for every entry type `X` with a flat representation
(floats, small tensors, …), exactly, with no condition on `X` and no rounding. A stored `-0.0` is returned
as `-0.0`; a missing entry is `0`.

The kernel is `Internal/SparseMatrixDiagonal/Kernel.lean` (specification in `Internal/SparseMatrixDiagonal/KernelSpec.lean`) and the
dispatch over the storages of the pointers and of the indices is `Internal/SparseMatrixDiagonal/Dispatch.lean`.
-/

@[expose] public section

namespace NumLean

universe u v

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

namespace CsrMatrix

/-- The diagonal of `A`: entry `i` is `A[(i, i)]` (`getElem_diagonal`), `0` if the diagonal entry is not
stored. One search per row (`Internal.diagonal`); `O(nI * log(row length))`. -/
@[inline] def diagonal (A : CsrMatrix X I I) : Tensor X I := Internal.diagonal A

/-- Entry `i` of the diagonal of `A` is `A[(i, i)]`. Exact for every `X`. -/
theorem getElem_diagonal (A : CsrMatrix X I I) (i : I) : A.diagonal[i] = A[(i, i)] :=
  Internal.getElem_diagonal A i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : CsrMatrix X I I) (i : I) :
    A.diagonal[i] = (toDense A)[(i, i)] := by
  rw [getElem_diagonal, getElem_toDense]

attribute [irreducible] diagonal

end CsrMatrix

namespace CscMatrix

/-- The diagonal of `A`: entry `i` is `A[(i, i)]` (`getElem_diagonal`), `0` if the diagonal entry is not
stored. One search per column (`Internal.diagonal`); `O(nJ * log(column length))`. -/
@[inline] def diagonal (A : CscMatrix X I I) : Tensor X I := Internal.diagonal A

/-- Entry `i` of the diagonal of `A` is `A[(i, i)]`. Exact for every `X`. -/
theorem getElem_diagonal (A : CscMatrix X I I) (i : I) : A.diagonal[i] = A[(i, i)] :=
  Internal.getElem_diagonal A i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : CscMatrix X I I) (i : I) :
    A.diagonal[i] = (toDense A)[(i, i)] := by
  rw [getElem_diagonal, getElem_toDense]

attribute [irreducible] diagonal

end CscMatrix

end NumLean
