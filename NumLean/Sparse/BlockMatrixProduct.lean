module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Sparse.Internal.BlockMatrixProduct.Expand
public import NumLean.Sparse.Internal.BlockMatrixProduct.ExpandSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Spec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterDispatch
public import NumLean.Sparse.SparseMatrixProductLemmas

/-!
# Products of a block matrix with a vector of small vectors

A block matrix is a `CsrMatrix (SmallTensor R h(m, n)) I J`: a sparse matrix whose stored entries are
small `m × n` matrices. There is no separate block format: a tensor of small tensors is
stored flat, so the values array has the block sparse row layout
(`SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat`: entry `(a, b)` of block `k` is the scalar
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
* a block product is `SmallTensor.matVecMul`, a left-associated `unrolledSum` of the scalar
  products.

The stored scalar is the left factor of every scalar product, `v[a, b] * x[j][b]` and
`v[a, b] * x[i][a]`: the block entries are not commutative, and this is the order of the products
with scalar entries.

## The kernels

The definitions are the folds above; compiled code runs `blockMatVecMulImpl`, a row kernel, and
`blockVecMatMulImpl`, a scatter kernel (`@[csimp]`; `Internal/BlockMatrixProduct/Kernels.lean`,
`Internal/BlockMatrixProduct/ScatterKernels.lean`), one pass each over the stored blocks, with the additions of the
sums above in their order. A
batched GEMV takes affine layouts and cannot read the blocks of `x` at `idx[k] * n`
(a segmented block product with a gathered operand has no batched form). The run-time bodies are inlined
so that the shape reaches the loops: call the products at a literal shape.

## The specification

`A.expandBlocks : CsrMatrix R (I × Fin m) (J × Fin n)` is the scalar matrix of the blocks: its entry
`((i, a), (j, b))` is the component `(a, b)` of the block `A[i, j]` (`getElem_toDense_expandBlocks`,
`getElem_expandBlocks`, for a scalar with `0 + v = v`). Over a commutative ring the products agree
with the scalar products of `A.expandBlocks` on the flattened vectors
`(Tensor.toTensors x).uncurry`, the zero-copy view as a scalar vector over `J × Fin n`:
`toDense_expandBlocks_blockMatVecMul`, `blockVecMatMul_toDense_expandBlocks` (dense matrix),
`expandBlocks_blockMatVecMul` and `blockVecMatMul_expandBlocks` (sparse matrix). The additions are
in different orders, so these are not facts about `Float64`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI]
  [IndexType J nJ] {m n : Nat}

namespace CsrMatrix

/-! ### Proof obligations

The side condition of `scalarEntries`: the position of a scalar of a block is below the scalar count. -/

/-- The row-major position of `((i, a), (j, b))` in `(I × Fin m) × (J × Fin n)`, for the block at the linear
position `p = toFin j + nJ * toFin i` and `e = k * (m * n) + a * n + b`, is below `nI * m * (nJ * n)`. -/
theorem Lemmas.scalarEntries_lt (A : CsrMatrix (SmallTensor R h(m, n)) I J) (e : Fin (A.nnz * (m * n))) :
    (e.modNat.modNat.1 + n * (A.pattern.toLinear.indices[e.divNat] % nJ)) +
      (nJ * n) * (e.modNat.divNat.1 + m * (A.pattern.toLinear.indices[e.divNat] / nJ)) < nI * m * (nJ * n) :=
  NumLean.Internal.blockPosition_lt (A.pattern.toLinear.bounded _) e.modNat.divNat.2 e.modNat.modNat.2

/-- The scalars of the blocks of `A` as a `CooTensor` over `(I × Fin m) × (J × Fin n)`, in block order: the
entry `e = k * (m * n) + a * n + b` is the component `(a, b)` of the stored block `k`, at the row-major position
of `((i, a), (j, b))`, `(b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))` for the linear position `p` of the
block (`CompressedPattern.toLinear`). The values are the flat view of `A.values` (`Tensor.flat`, the block sparse
row layout), without a copy. -/
def scalarEntries (A : CsrMatrix (SmallTensor R h(m, n)) I J) : CooTensor R ((I × Fin m) × (J × Fin n)) :=
  let p := A.pattern.toLinear.indices
  ⟨A.nnz * (m * n),
    IndexArray.ofFn (nI * m * (nJ * n))
      (fun e => (e.modNat.modNat.1 + n * (p[e.divNat] % nJ)) +
        (nJ * n) * (e.modNat.divNat.1 + m * (p[e.divNat] / nJ)))
      (Lemmas.scalarEntries_lt A),
    IndexArray.Lemmas.bounded_ofFn _ _ _, (Tensor.flat A.values : Tensor R (Fin (A.nnz * (m * n))))⟩

/-- The scalar matrix of the blocks of `A`: the entry `((i, a), (j, b))` is the component `(a, b)`
of the block at `(i, j)`, stored where the block is. It has no kernel of its own: it is `ofCoo` of
the scalar entries in block order (`scalarEntries`), a composition of `ofCoo`'s kernels, like
`dot` of a sparse vector. The cost is a sort of `nnz * m * n` positions, so it is meant for
specifications and tests, not for hot paths. -/
def expandBlocks [Zero R] [Add R] (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    CsrMatrix R (I × Fin m) (J × Fin n) :=
  ofCoo A.scalarEntries

section Expand

variable [AddZeroClass R]

/-- The entry `((i, a), (j, b))` of the dense expanded matrix is the component `(a, b)` of the dense
block at `(i, j)`. The scalars are an `AddZeroClass` because `0 + v = v` is what is used: `ofCoo`
sums the entries at each position starting from `0`, so a stored scalar `v` reads back as `0 + v`.
At `Float64`, which has no such instance, a stored `-0.0` reads back as `0.0 + -0.0 = 0.0`; every
other value is unchanged. -/
theorem Lemmas.getElem_toDense_expandBlocks (A : CsrMatrix (SmallTensor R h(m, n)) I J) (i : I) (a : Fin m)
    (j : J) (b : Fin n) :
    (toDense A.expandBlocks)[((i, a), (j, b))] = (toDense A)[(i, j)][a, b] := by
  rw [expandBlocks, Lemmas.toDense_ofCoo]
  exact Internal.getElem_toDense_expandedCoo A i a j b

/-- The entry `((i, a), (j, b))` of the expanded matrix is the component `(a, b)` of the block
`A[i, j]`, for a scalar with `0 + v = v` (at `Float64` a stored `-0.0` reads back as `0.0`, see
`Lemmas.getElem_toDense_expandBlocks`). -/
theorem Lemmas.getElem_expandBlocks (A : CsrMatrix (SmallTensor R h(m, n)) I J) (i : I) (a : Fin m) (j : J)
    (b : Fin n) : A.expandBlocks[((i, a), (j, b))] = A[(i, j)][a, b] := by
  have h := Lemmas.getElem_toDense_expandBlocks A i a j b
  rwa [Lemmas.getElem_toDense, Lemmas.getElem_toDense] at h

end Expand

section Product

variable [Zero R] [Add R] [Mul R]

/-- The product `A *ᵥ x` of a block matrix with a vector of small vectors: entry `i` adds the small
products `v.matVecMul x[j]` over the stored blocks `v` of the row `i`, in stored order
(`foldSegment`), from `0`, with the accumulator on the left. Each block product is
`SmallTensor.matVecMul`, whose sums are left-associated (`unrolledSum`), and the stored scalar is the
left factor of every scalar product, `v[a, b] * x[j][b]`, as in the products with scalar entries
(`CsrMatrix.matVecMul`). Compiled code runs `blockMatVecMulImpl` (`Lemmas.blockMatVecMul_eq_blockMatVecMulImpl`),
the row kernel, with the same additions, so the same bits at `Float64`. -/
def blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J) :
    Tensor (SmallTensor R h(m)) I :=
  Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)]

/-- The run-time body of `blockMatVecMul` (`Lemmas.blockMatVecMul_eq_blockMatVecMulImpl`): the block row kernel on
the layout, the blocks of `x` gathered by column, one block product per stored block and the sum over the row, in
one pass with the accumulator in the output; `x` is read as a `Tensor _ (Fin nJ)` (no copy). It is inlined into
the caller, so that the shape reaches the loop: call the product at a literal shape. At a concrete scalar and a
variable shape, the code generator does not finish (`SmallTensor.matVecMul` at a concrete scalar). -/
@[inline] def blockMatVecMulImpl (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J) :
    Tensor (SmallTensor R h(m)) I :=
  (CompressedLayout.Internal.blockProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- The product `x *ᵥ A`: entry `j` adds the small products `(SmallTensor.transpose v).matVecMul x[i]`
over the stored blocks `v` of the column `j`, in increasing stored position (`foldInner`), from `0`,
with the accumulator on the left. The scalar products are `v[a, b] * x[i][a]`: the stored scalar is
on the left, as in `blockMatVecMul`. Compiled code runs `blockVecMatMulImpl`
(`Lemmas.blockVecMatMul_eq_blockVecMatMulImpl`), the scatter kernel. -/
def blockVecMatMul (x : Tensor (SmallTensor R h(m)) I) (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    Tensor (SmallTensor R h(n)) J :=
  Tensor.ofFn fun j => A.layout.foldInner (toFin j) 0 fun acc i v =>
    acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)]

/-- The run-time body of `blockVecMatMul` (`Lemmas.blockVecMatMul_eq_blockVecMatMulImpl`): the block scatter kernel
on the layout; for the rows in order, the block `x[i]` read once, and each stored block `v` of the row adding
`(SmallTensor.transpose v).matVecMul x[i]` in place to the output block of its column, so an output block receives
its additions in increasing stored position, from `0`, the order of `foldInner`. As for `blockMatVecMulImpl`, it is
inlined into the caller: call the product at a literal shape. -/
@[inline] def blockVecMatMulImpl (x : Tensor (SmallTensor R h(m)) I) (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    Tensor (SmallTensor R h(n)) J :=
  (CompressedLayout.Internal.blockScatter A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-! ### Proof obligations

The block kernels compute the folds. -/

/-- Compiled code runs `blockMatVecMul` as `blockMatVecMulImpl`. -/
@[csimp] theorem Lemmas.blockMatVecMul_eq_blockMatVecMulImpl : @blockMatVecMul = @blockMatVecMulImpl := by
  funext R Rs _ Ks _ _ I J nI nJ _ _ m n _ _ _ A x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [blockMatVecMul, blockMatVecMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_blockProduct]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

/-- Compiled code runs `blockVecMatMul` as `blockVecMatMulImpl`. -/
@[csimp] theorem Lemmas.blockVecMatMul_eq_blockVecMatMulImpl : @blockVecMatMul = @blockVecMatMulImpl := by
  funext R Rs _ Ks _ _ I J nI nJ _ _ m n _ _ _ x A
  refine Tensor.Lemmas.ext fun j => ?_
  rw [blockVecMatMul, blockVecMatMulImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_blockScatter]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

instance : VMul (CsrMatrix (SmallTensor R h(m, n)) I J) (Tensor (SmallTensor R h(n)) J)
    (Tensor (SmallTensor R h(m)) I) := ⟨blockMatVecMul⟩

instance : VMul (Tensor (SmallTensor R h(m)) I) (CsrMatrix (SmallTensor R h(m, n)) I J)
    (Tensor (SmallTensor R h(n)) J) := ⟨blockVecMatMul⟩

/-- Entry `i` of `A *ᵥ x`: the fold over the blocks of the row `i`. Exact for every `R`. -/
theorem Lemmas.getElem_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) (i : I) :
    (A *ᵥ x)[i] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)] :=
  Tensor.Lemmas.getElem_ofFn _ i

attribute [irreducible] blockMatVecMul

/-- Entry `j` of `x *ᵥ A`: the fold over the blocks of the column `j`. Exact for every `R`. -/
theorem Lemmas.getElem_blockVecMatMul (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) (j : J) :
    (x *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v =>
      acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)] :=
  Tensor.Lemmas.getElem_ofFn _ j

attribute [irreducible] blockVecMatMul

end Product

section Specification

variable [CommRing R] [Star R] [TensorRingOps Ks R] [LawfulTensorRingOps Ks R]

/-- The block product `A *ᵥ x`, flattened, is the dense scalar product of the expanded matrix with
the flattened `x`: entry `(i, a)` of both is `∑ j, ∑ b, A[i, j][a, b] * x[j][b]`. The flattening is
the zero-copy `Tensor.toTensors` followed by `Tensor.uncurry`. An identity of a commutative ring:
the two sides add the same products in different orders (by block, then within the block, against
the row of the scalar matrix), so at `Float64` they agree up to rounding, which the run-time tests
check. -/
theorem Lemmas.toDense_expandBlocks_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) :
    toDense A.expandBlocks *ᵥ (Tensor.toTensors (J := Fin n) x).uncurry =
      (Tensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  Tensor.Lemmas.ext fun (i, a) => by
    rw [Tensor.Lemmas.getElem_matVecMul, Fintype.sum_prod_type, Tensor.Lemmas.getElem_uncurry,
      Tensor.Lemmas.getElem_toTensors, SmallTensor.Lemmas.getElem_toTensor, Lemmas.getElem_blockMatVecMul]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_).trans
      (Internal.getElem_foldSegment_matVecMul A.layout (toFin i) (fun j => x[j]) a).symm
    rw [Lemmas.getElem_toDense_expandBlocks, Tensor.Lemmas.getElem_uncurry, Tensor.Lemmas.getElem_toTensors,
      SmallTensor.Lemmas.getElem_toTensor, Lemmas.getElem_toDense]
    rfl

/-- The transposed block product `x *ᵥ A`, flattened, is the dense scalar product of the flattened
`x` with the expanded matrix: entry `(j, b)` of both is `∑ i, ∑ a, x[i][a] * A[i, j][a, b]`. An
identity of a commutative ring, as `Lemmas.toDense_expandBlocks_blockMatVecMul`. -/
theorem Lemmas.blockVecMatMul_toDense_expandBlocks (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    (Tensor.toTensors (J := Fin m) x).uncurry *ᵥ toDense A.expandBlocks =
      (Tensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  Tensor.Lemmas.ext fun (j, b) => by
    rw [Tensor.Lemmas.getElem_vecMatMul, Fintype.sum_prod_type, Tensor.Lemmas.getElem_uncurry,
      Tensor.Lemmas.getElem_toTensors, SmallTensor.Lemmas.getElem_toTensor, Lemmas.getElem_blockVecMatMul]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_).trans
      (Internal.getElem_foldInner_transpose_matVecMul A.layout (toFin j) (fun i => x[i]) b).symm
    rw [Lemmas.getElem_toDense_expandBlocks, Tensor.Lemmas.getElem_uncurry, Tensor.Lemmas.getElem_toTensors,
      SmallTensor.Lemmas.getElem_toTensor, Lemmas.getElem_toDense]
    rfl

/-- The block product `A *ᵥ x`, flattened, is the sparse scalar product of the expanded matrix with
the flattened `x` (`Lemmas.toDense_expandBlocks_blockMatVecMul` and `Lemmas.toDense_matVecMul`). -/
theorem Lemmas.expandBlocks_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J)
    (x : Tensor (SmallTensor R h(n)) J) :
    A.expandBlocks *ᵥ (Tensor.toTensors (J := Fin n) x).uncurry =
      (Tensor.toTensors (J := Fin m) (A *ᵥ x)).uncurry :=
  (Lemmas.toDense_matVecMul _ _).symm.trans (Lemmas.toDense_expandBlocks_blockMatVecMul A x)

/-- The transposed block product `x *ᵥ A`, flattened, is the sparse scalar product of the flattened
`x` with the expanded matrix (`Lemmas.blockVecMatMul_toDense_expandBlocks` and `Lemmas.vecMatMul_toDense`). -/
theorem Lemmas.blockVecMatMul_expandBlocks (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    (Tensor.toTensors (J := Fin m) x).uncurry *ᵥ A.expandBlocks =
      (Tensor.toTensors (J := Fin n) (x *ᵥ A)).uncurry :=
  (Lemmas.vecMatMul_toDense _ _).symm.trans (Lemmas.blockVecMatMul_toDense_expandBlocks x A)

end Specification

end CsrMatrix

end NumLean
