module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Reshape
public import NumLean.Algebra.VMul
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# Products of tensors

The `Tensor` operations that call the kernels of `TensorRingOps` on the flat components:
* `Tensor.dot`, the single `Inner R (Tensor X I)` (`instInnerTensor`), and `Tensor.sum`;
* the three `*ᵥ` products `vecMatMul`, `matVecMul`, `matMul`, each with its `VMul` instance
  (vector–matrix, matrix–vector, matrix–matrix), `outer`, the batched products `batchMatMul`,
  `batchMatMulSharedLeft`, `batchMatMulSharedRight`, and the conjugated products
  `conjTransposeMatMul` and `matMulConjTranspose`.

Every product is one `tensorGemvNew` or `tensorGemmNew` call (no loop, replication, conjugation pass or
copy), writing into a fresh output, so no destination is filled first. The batched and conjugated
products are named functions and not `*ᵥ` instances, because `Tensor R (S × I × J)` is also the matrix
`Tensor R (S × (I × J))`, whose `*ᵥ` already has a meaning. There is no lazy `ᴴ` wrapper: tensors have
no transpose, conjugation is the flag of the operand and transposition is a layout. A shared operand
(`batchMatMulSharedLeft`, `batchMatMulSharedRight`) is a layout that ignores the batch coordinate; the
`View` form is `View.batchMatMul` with a view whose layout ignores the batch coordinate
(`Tensor/Algebra/ViewProducts.lean`). In statements, write
`star (A[j, i])` with parentheses (`star A[j, i]` reads the argument as the core single-index `A[j]`) and
annotate sums as `∑ j : Fin 4`, so that the index type is determined. The entry formulas (`getElem_matMul`, …) are in `Tensor/Algebra/ProductsLemmas.lean`;
the products of views are in `Tensor/Algebra/ViewProducts.lean`.
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor TensorRingOps

section Dot
variable {X : Type u} {I : Type v}
    {Rs : Type} {R nX nI} [HasDefaultFlatRepr X Rs] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    [HasFlatRepr X Rs nX] [IndexType I nI] [RingOps R] [Star R] [TensorRingOps Rs R]

def dot (x y : Tensor X I) : R :=
  let map := Layout.id h(nI * nX)
  tensorDot x.flat map y.flat map

/-- The single `Inner R (Tensor X I)`: the computable, sesquilinear `dot`
(`⟪x, y⟫ = ∑ star xᵢ * yᵢ`, conjugate-linear in `x`, Mathlib's convention). The tensor norm
(`Ops.lean`) and Mathlib's `InnerProductSpace` (`Normed.lean`, `NormedRCLike.lean`) are built from it. -/
instance instInnerTensor : Inner R (Tensor X I) where
  inner x y := x.dot y

/-- The sum of all entries of a tensor of scalars: one `tensorSum` over the storage, which on the
host storages runs as a left fold from `0` (`sumStrided`). The exact law is
`Tensor.sum_eq_sum`. Floats have no exact law (the rounding bounds of `tensorSum` apply); for a
fold law at floats use `x.mapSum fun v => v`. -/
def sum (x : Tensor R I) : R :=
  tensorSum (x.reindex (J := Fin nI) rfl) (Layout.id h(nI))

end Dot


section VectorMatrixMul

variable {X : Type u} {I : Type v}
    {Rs : Type} {R nI} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [IndexType I nI]
    [RingOps R] [Star R] [TensorRingOps Rs R]

variable
  {J nJ} [IndexType J nJ]
  {L nL} [IndexType L nL]
  {S nS} [IndexType S nS]


def vecMatMul (x : Tensor R I) (A : Tensor R (I × J)) : Tensor R J :=
  let amap : Layout h(nJ, nI) h(nI * nJ * 1) :=
    Layout.colMajor h(nJ, nI) |>.cast _ _ rfl (by simp; ring)
  let xmap : Layout h(nI) h(nI * 1) := (Layout.id h(nI)).cast h(nI) h(nI * 1)
  ofFlat ((tensorGemvNew false (1 : R) A.flat amap x.flat xmap).reindex
    (J := Fin (nJ * 1)) (Nat.mul_one nJ).symm)

instance : VMul (Tensor R I) (Tensor R (I × J)) (Tensor R J) where
  vmul x A := vecMatMul x A


def matVecMul (A : Tensor R (I × J)) (y : Tensor R J)  : Tensor R I :=
  let amap : Layout h(nI, nJ) h(nI * nJ * 1) := Layout.rowMajor h(nI, nJ) |>.cast _ _
  let ymap : Layout h(nJ) h(nJ * 1) := (Layout.id h(nJ)).cast h(nJ) h(nJ * 1)
  ofFlat ((tensorGemvNew false (1 : R) A.flat amap y.flat ymap).reindex
    (J := Fin (nI * 1)) (Nat.mul_one nI).symm)

instance : VMul (Tensor R (I × J)) (Tensor R J) (Tensor R I) where
  vmul A y := matVecMul A y


def matMul (A : Tensor R (I × J)) (B : Tensor R (J × L))  : Tensor R (I × L) :=
  let amap := ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) _).unitBatch
  let bmap := ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) _).unitBatch
  ofFlat ((tensorGemmNew false false (1 : R) A.flat amap B.flat bmap).reindex
    (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm))

instance : VMul (Tensor R (I × J)) (Tensor R (J × L)) (Tensor R (I × L)) where
  vmul A B := matMul A B

/-- The outer product: entry `(i, j)` is `x[i] * y[j]` (`Tensor.getElem_outer`).

It is the product of the column `x` and the row `y` over an inner axis of length `1`: one
`tensorGemmNew` into a fresh output, through `matMul`. This avoids the zero fill that
`tensorGer` into `0` would need; the two `reindex`es only change the index type, not the storage. -/
def outer (x : Tensor R I) (y : Tensor R J) : Tensor R (I × J) :=
  matMul (x.reindex (J := I × Fin 1) (Nat.mul_one nI).symm)
    (y.reindex (J := Fin 1 × J) (Nat.one_mul nJ).symm)

/-- The batched matrix product: slice `s` of the result is `A[s] *ᵥ B[s]`. -/
def batchMatMul (A : Tensor R (S × I × J)) (B : Tensor R (S × J × L)) : Tensor R (S × I × L) :=
  let amap := (Layout.rowMajor h(nS, nI, nJ)).cast h(nS, nI, nJ) _
  let bmap := (Layout.rowMajor h(nS, nJ, nL)).cast h(nS, nJ, nL) _
  ofFlat ((tensorGemmNew false false (1 : R) A.flat amap B.flat bmap).reindex
    (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel]))

/-- The conjugate-transpose product `Aᴴ B`: entry `(i, l)` is `∑ j, star A[j, i] * B[j, l]`.
`A` is read through a column-major layout, which is the transpose of its row-major storage, and
conjugated inside the kernel. -/
def conjTransposeMatMul (A : Tensor R (J × I)) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  let amap := ((Layout.colMajor h(nI, nJ)).cast h(nI, nJ) h(nJ * nI * 1) rfl
    (by simp [HTuple.numel]; ring)).unitBatch
  let bmap := ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) _).unitBatch
  ofFlat ((tensorGemmNew true false (1 : R) A.flat amap B.flat bmap).reindex
    (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm))

/-- The product `A Bᴴ`: entry `(i, l)` is `∑ j, A[i, j] * star B[l, j]`. `B` is read through a
column-major layout, which is the transpose of its row-major storage, and conjugated inside the
kernel. -/
def matMulConjTranspose (A : Tensor R (I × J)) (B : Tensor R (L × J)) : Tensor R (I × L) :=
  let amap := ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) _).unitBatch
  let bmap := ((Layout.colMajor h(nJ, nL)).cast h(nJ, nL) h(nL * nJ * 1) rfl
    (by simp [HTuple.numel]; ring)).unitBatch
  ofFlat ((tensorGemmNew false true (1 : R) A.flat amap B.flat bmap).reindex
    (J := Fin (nI * nL * 1)) ((Nat.one_mul _).trans (Nat.mul_one _).symm))

/-- Slice `s` of the result is `A *ᵥ B[s]`; `A` is shared by every batch entry. -/
def batchMatMulSharedLeft (A : Tensor R (I × J)) (B : Tensor R (S × J × L)) : Tensor R (S × I × L) :=
  let amap := ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) _).comp
    (FinHTupleMap.sndMap h(nS) h(nI, nJ))
  let bmap := (Layout.rowMajor h(nS, nJ, nL)).cast h(nS, nJ, nL) _
  ofFlat ((tensorGemmNew false false (1 : R) A.flat amap B.flat bmap).reindex
    (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel]))

/-- Slice `s` of the result is `A[s] *ᵥ B`; `B` is shared by every batch entry. -/
def batchMatMulSharedRight (A : Tensor R (S × I × J)) (B : Tensor R (J × L)) :
    Tensor R (S × I × L) :=
  let amap := (Layout.rowMajor h(nS, nI, nJ)).cast h(nS, nI, nJ) _
  let bmap := ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) _).comp
    (FinHTupleMap.sndMap h(nS) h(nJ, nL))
  ofFlat ((tensorGemmNew false false (1 : R) A.flat amap B.flat bmap).reindex
    (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel]))
