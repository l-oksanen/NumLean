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
public import NumLean.Sparse.Internal.Compressed.Fold
public import NumLean.Sparse.Internal.BlockMatrixProduct.Layout
public import NumLean.Sparse.Internal.BlockMatrixProduct.Expand
public import NumLean.Sparse.Internal.BlockMatrixProduct.ExpandSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Spec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterDispatch
public import NumLean.Sparse.SparseMatrixProduct

/-!
# Products of a block matrix with a vector of small vectors

A block matrix is a `CsrMatrix (SmallTensor R h(m, n)) I J`: a sparse matrix whose stored entries are
small `m × n` matrices. There is no block format (decisions 6 and 7): a tensor of small tensors is
stored flat, so the values array has the block sparse row layout
(`SmallTensor.getElem_getElem_eq_getElem_flat`: entry `(a, b)` of block `k` is the scalar
`k * (m * n) + a * n + b`). With `A : CsrMatrix (SmallTensor R h(m, n)) I J`:

| | | |
|---|---|---|
| `A *ᵥ x` | `x : Tensor (SmallTensor R h(n)) J` | `Tensor (SmallTensor R h(m)) I` |
| `x *ᵥ A` | `x : Tensor (SmallTensor R h(m)) I` | `Tensor (SmallTensor R h(n)) J` |

Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] x[j]`, and entry `j` of `x *ᵥ A` is `∑ i, A[i, j]ᵀ x[i]`,
sums over the stored blocks. The two are the definitions `blockMatVecMul` and
`blockVecMatMul`, with the instances of `VMul` and the entry laws `getElem_blockMatVecMul`,
`getElem_blockVecMatMul`. They need only `Zero`, `Add` and `Mul` on the scalars.

## The summation order

* `A *ᵥ x`: the block products `v.matVecMul x[j]` of a row are added in stored order
  (`foldSegment`), from `0`, the accumulator on the left;
* `x *ᵥ A`: the block products `(SmallTensor.transpose v).matVecMul x[i]` into a column are added in
  increasing stored position (`foldInner`), from `0`, the accumulator on the left;
* a block product is NumLean's `SmallTensor.matVecMul`, a left-associated `unrolledSum` of the scalar
  products.

The stored scalar is the left factor of every scalar product, `v[a, b] * x[j][b]` and
`v[a, b] * x[i][a]`: the block entries are not commutative, and this is the order of the products
with scalar entries.

## The kernels

`A *ᵥ x` runs a row kernel and `x *ᵥ A` a scatter kernel
(`Internal/BlockMatrixProduct/Kernels.lean`, `ScatterKernels.lean`), one pass each over the stored
blocks, with the additions of the sums above in their order; the meaning is the `getElem_` theorems. NumLean's
batched GEMV takes affine layouts and cannot read the blocks of `x` at `idx[k] * n`
(`NUMLEAN_GAPS.md`, "A segmented block product with a gathered operand"). The bodies are inlined so
that the shape reaches the loops: call the products at a literal shape.

## The specification

`A.expandBlocks : CsrMatrix R (I × Fin m) (J × Fin n)` is the scalar matrix of the blocks: its entry
`((i, a), (j, b))` is the component `(a, b)` of the block `A[i, j]` (`getElem_toDense_expandBlocks`,
`getElem_expandBlocks`, for a scalar with `0 + v = v`). Over a commutative ring the products agree
with the scalar products of `A.expandBlocks` on the flattened vectors
`(SmallTensor.toTensors x).uncurry`, the zero-copy view as a scalar vector over `J × Fin n`:
`toDense_expandBlocks_blockMatVecMul`, `blockVecMatMul_toDense_expandBlocks` (dense matrix),
`expandBlocks_blockMatVecMul` and `blockVecMatMul_expandBlocks` (sparse matrix). The additions are
in different orders, so these are not facts about `Float64`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI]
  [IndexType J nJ] {m n : Nat}

namespace CsrMatrix

/-- The scalar matrix of the blocks of `A`: the entry `((i, a), (j, b))` is the component `(a, b)`
of the block at `(i, j)`, stored where the block is. It has no kernel of its own: it is `ofCoo` of
the scalar entries in block order (`Internal.expandedCoo`), a composition of `ofCoo`'s kernels, like
`dot` of a sparse vector. The cost is a sort of `nnz * m * n` positions, so it is meant for
specifications and tests, not for hot paths. -/
def expandBlocks [Zero R] [Add R] (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    CsrMatrix R (I × Fin m) (J × Fin n) :=
  ofCoo (Internal.expandedCoo A)

section Expand

variable [AddZeroClass R]

/-- The entry `((i, a), (j, b))` of the dense expanded matrix is the component `(a, b)` of the dense
block at `(i, j)`. The scalars are an `AddZeroClass` because `0 + v = v` is what is used: `ofCoo`
sums the entries at each position starting from `0`, so a stored scalar `v` reads back as `0 + v`.
At `Float64`, which has no such instance, a stored `-0.0` reads back as `0.0 + -0.0 = 0.0`; every
other value is unchanged. -/
theorem getElem_toDense_expandBlocks (A : CsrMatrix (SmallTensor R h(m, n)) I J) (i : I) (a : Fin m)
    (j : J) (b : Fin n) :
    (toDense A.expandBlocks)[((i, a), (j, b))] = (toDense A)[(i, j)][a, b] := by
  rw [expandBlocks, toDense_ofCoo]
  exact Internal.getElem_toDense_expandedCoo A i a j b

/-- The entry `((i, a), (j, b))` of the expanded matrix is the component `(a, b)` of the block
`A[i, j]`, for a scalar with `0 + v = v` (at `Float64` a stored `-0.0` reads back as `0.0`, see
`getElem_toDense_expandBlocks`). -/
theorem getElem_expandBlocks (A : CsrMatrix (SmallTensor R h(m, n)) I J) (i : I) (a : Fin m) (j : J)
    (b : Fin n) : A.expandBlocks[((i, a), (j, b))] = A[(i, j)][a, b] := by
  have h := getElem_toDense_expandBlocks A i a j b
  rwa [getElem_toDense, getElem_toDense] at h

end Expand

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x` of a block matrix with a vector of small vectors: entry `i` adds the small
products `v.matVecMul x[j]` over the stored blocks `v` of the row `i`, in stored order
(`foldSegment`), from `0`, with the accumulator on the left. Each block product is NumLean's
`SmallTensor.matVecMul`, whose sums are left-associated (`unrolledSum`), and the stored scalar is the
left factor of every scalar product, `v[a, b] * x[j][b]`, as in the products with scalar entries
(`CsrMatrix.matVecMul`).

At run time the row kernel (`Internal.blockMatVecMul`): the blocks of `x` gathered by column, one
block product per stored block and the sum over the row, in one pass with the accumulator in the
output, and the same additions, so the same bits at `Float64`. The definition is inlined into the
caller, so that the shape reaches the loop: call it at a literal shape. At a concrete scalar and a
variable shape, the code generator does not finish (`NUMLEAN_GAPS.md`, "Code generation of
`SmallTensor.matVecMul` at a concrete scalar"). -/
@[inline] def blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J) :
    Tensor (SmallTensor R h(m)) I :=
  Internal.blockMatVecMul A x

/-- The product `x *ᵥ A`: entry `j` adds the small products `(SmallTensor.transpose v).matVecMul x[i]`
over the stored blocks `v` of the column `j`, in increasing stored position (`foldInner`), from `0`,
with the accumulator on the left. The scalar products are `v[a, b] * x[i][a]`: the stored scalar is
on the left, as in `blockMatVecMul`.

At run time the scatter kernel (`Internal.blockVecMatMul`): for the rows in order, the block
`x[i]` read once, and each stored block `v` of the row adding `(SmallTensor.transpose v).matVecMul x[i]`
in place to the output block of its column. An output block so receives its additions in increasing
stored position, from `0`, the order of `foldInner`, so the bits at `Float64` are those of this
definition. As for `blockMatVecMul`, the definition is inlined into the caller: call it at a literal
shape. -/
@[inline] def blockVecMatMul (x : Tensor (SmallTensor R h(m)) I) (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    Tensor (SmallTensor R h(n)) J :=
  Internal.blockVecMatMul x A

instance : VMul (CsrMatrix (SmallTensor R h(m, n)) I J) (Tensor (SmallTensor R h(n)) J)
    (Tensor (SmallTensor R h(m)) I) := ⟨blockMatVecMul⟩

instance : VMul (Tensor (SmallTensor R h(m)) I) (CsrMatrix (SmallTensor R h(m, n)) I J)
    (Tensor (SmallTensor R h(n)) J) := ⟨blockVecMatMul⟩

/-- Entry `i` of `A *ᵥ x`: the fold over the blocks of the row `i`. Exact for every `R`. -/
theorem getElem_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) (i : I) :
    (A *ᵥ x)[i] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)] :=
  Internal.getElem_blockMatVecMul A x i

attribute [irreducible] blockMatVecMul

/-- Entry `j` of `x *ᵥ A`: the fold over the blocks of the column `j`. Exact for every `R`. -/
theorem getElem_blockVecMatMul (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v =>
      acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)] :=
  Internal.getElem_blockVecMatMul x A j

attribute [irreducible] blockVecMatMul

end Product

section Specification

variable [CommRing R] [Star R] [TensorRingOps Ks R] [LawfulTensorRingOps Ks R]

/-- The block product `A *ᵥ x`, flattened, is the dense scalar product of the expanded matrix with
the flattened `x`: entry `(i, a)` of both is `∑ j, ∑ b, A[i, j][a, b] * x[j][b]`. The flattening is
the zero-copy `SmallTensor.toTensors` followed by `Tensor.uncurry`. An identity of a commutative ring:
the two sides add the same products in different orders (by block, then within the block, against
the row of the scalar matrix), so at `Float64` they agree up to rounding, which the run-time tests
check. -/
theorem toDense_expandBlocks_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) :
    toDense A.expandBlocks *ᵥ (SmallTensor.toTensors (J := Fin n) x).uncurry =
      (SmallTensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  Tensor.ext fun (i, a) => by
    rw [Tensor.getElem_matVecMul, Fintype.sum_prod_type, Tensor.getElem_uncurry,
      SmallTensor.getElem_toTensors, SmallTensor.getElem_toTensor, getElem_blockMatVecMul]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_).trans
      (Internal.getElem_foldSegment_matVecMul A.layout (toFin i) (fun j => x[j]) a).symm
    rw [getElem_toDense_expandBlocks, Tensor.getElem_uncurry, SmallTensor.getElem_toTensors,
      SmallTensor.getElem_toTensor, getElem_toDense]
    rfl

/-- The transposed block product `x *ᵥ A`, flattened, is the dense scalar product of the flattened
`x` with the expanded matrix: entry `(j, b)` of both is `∑ i, ∑ a, x[i][a] * A[i, j][a, b]`. An
identity of a commutative ring, as `toDense_expandBlocks_blockMatVecMul`. -/
theorem blockVecMatMul_toDense_expandBlocks (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    (SmallTensor.toTensors (J := Fin m) x).uncurry *ᵥ toDense A.expandBlocks =
      (SmallTensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  Tensor.ext fun (j, b) => by
    rw [Tensor.getElem_vecMatMul, Fintype.sum_prod_type, Tensor.getElem_uncurry,
      SmallTensor.getElem_toTensors, SmallTensor.getElem_toTensor, getElem_blockVecMatMul]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_).trans
      (Internal.getElem_foldInner_transpose_matVecMul A.layout (toFin j) (fun i => x[i]) b).symm
    rw [getElem_toDense_expandBlocks, Tensor.getElem_uncurry, SmallTensor.getElem_toTensors,
      SmallTensor.getElem_toTensor, getElem_toDense]
    rfl

/-- The block product `A *ᵥ x`, flattened, is the sparse scalar product of the expanded matrix with
the flattened `x` (`toDense_expandBlocks_blockMatVecMul` and `toDense_matVecMul`). -/
theorem expandBlocks_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) :
    A.expandBlocks *ᵥ (SmallTensor.toTensors (J := Fin n) x).uncurry =
      (SmallTensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  (toDense_matVecMul _ _).symm.trans (toDense_expandBlocks_blockMatVecMul A x)

/-- The transposed block product `x *ᵥ A`, flattened, is the sparse scalar product of the flattened
`x` with the expanded matrix (`blockVecMatMul_toDense_expandBlocks` and `vecMatMul_toDense`). -/
theorem blockVecMatMul_expandBlocks (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    (SmallTensor.toTensors (J := Fin m) x).uncurry *ᵥ A.expandBlocks =
      (SmallTensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  (vecMatMul_toDense _ _).symm.trans (blockVecMatMul_toDense_expandBlocks x A)

end Specification

end CsrMatrix

end NumLean
