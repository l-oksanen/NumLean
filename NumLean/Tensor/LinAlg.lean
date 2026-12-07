/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Flat
public import NumLean.Tensor.View
public import NumLean.Algebra.VMul
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.TensorType

/-!
# Linear algebra on tensors and views

The products of tensors and of views, each one call of a `TensorRingOps` kernel on the flat
components:

* tensors: `dot` (and the single `Inner R (Tensor X I)`), `sum`, the `*ᵥ` products `vecMatMul`,
  `matVecMul`, `matMul` with their `VMul` instances, `outer`, the batched products `batchMatMul`,
  `batchMatMulSharedLeft`, `batchMatMulSharedRight`, and the conjugated products
  `conjTransposeMatMul`, `matMulConjTranspose`;
* views: `View.vecMatMul`, `View.matVecMul`, `View.matMul`, `View.conjTransposeMatMul`,
  `View.matMulConjTranspose`, `View.batchMatMul` into a fresh tensor, the accumulating
  `InjectiveView.vecMatMulAdd`, `matVecMulAdd`, `matMulAdd`, and the `VMul` instances for the pairs
  (view, view), (tensor, view) and (view, tensor).

The entry formulas (`getElem_matMul`, …) and the equations between the view and tensor products are
in `Tensor/LinAlgLemmas.lean`, in the namespace `Tensor.Lemmas`. The entry-wise operations (`+`, `•`,
…) are instances in `Tensor/Algebra/Ops.lean`.
-/

@[expose] public section

namespace NumLean.Tensor

/-! ## Products of tensors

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
(`Tensor/LinAlg.lean`). In statements, write
`star (A[j, i])` with parentheses (`star A[j, i]` reads the argument as the core single-index `A[j]`) and
annotate sums as `∑ j : Fin 4`, so that the index type is determined. The entry formulas (`getElem_matMul`, …) are in `Tensor/LinAlgLemmas.lean`;
the products of views are in `Tensor/LinAlg.lean`. -/

section Products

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
`Tensor.Lemmas.sum_eq_sum`. Floats have no exact law (the rounding bounds of `tensorSum` apply); for a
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

/-- The outer product: entry `(i, j)` is `x[i] * y[j]` (`Tensor.Lemmas.getElem_outer`).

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

end VectorMatrixMul

end Products

/-! ## Matrix products of views

The products of views at the layouts of their operands, as the kernels `tensorGemv`, `tensorGemm`
(and their fresh-output versions) take them:

* `InjectiveView.vecMatMulAdd`, `matVecMulAdd`, `matMulAdd`: `x *ᵥ A + y`, `A *ᵥ y + x`,
  `A *ᵥ B + C`, written into the injective view of the last operand;
* `View.vecMatMul`, `matVecMul`, `matMul`, `conjTransposeMatMul`, `matMulConjTranspose`,
  `batchMatMul`: the products into a fresh dense tensor;
* the `VMul` instances of `*ᵥ` for the pairs (view, view), (tensor, view) and (view, tensor).

At the identity views of tensors they are the `Tensor` products (`Tensor/LinAlgLemmas.lean`),
in exact arithmetic only: the float storages have no such equation, because the kernel classes carry no
laws. -/

section ViewProducts

section MatrixOperations

variable
    {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [RingOps R] [Star R]
    [TensorRingOps Rs R] [TensorType Rs]

section VecMatMul

variable
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {IX : Type*} {nIX ixrank ixshape} [IndexType IX nIX] [TensorIndexType IX nIX ixrank ixshape]
    {IA : Type*} {nIA iarank iashape} [IndexType IA nIA] [TensorIndexType IA nIA iarank iashape]
    {IY : Type*} {nIY iyrank iyshape} [IndexType IY nIY] [TensorIndexType IY nIY iyrank iyshape]

namespace InjectiveView

/-- `x *ᵥ A + y`, accumulated into the injective view `y`. -/
def vecMatMulAdd (x : View R I IX) (A : View R (I × J) IA) (y : InjectiveView R J IY) :
    InjectiveView R J IY :=
  let At : View R (J × I) IA := ⟨A.data, A.layout.comp (Layout.swap jshape ishape)⟩
  let data := TensorRingOps.tensorGemv false (1 : R) (some 1)
    A.data.flat At.linearLayout
    x.data.flat x.linearLayout
    y.data.flat y.linearLayout (by grind)
  { data := Tensor.ofFlat data, layout := y.layout, injective := y.injective }

end InjectiveView

namespace View

/-- `x *ᵥ A` into a fresh dense tensor: `tensorGemvNew` at `α = 1` on the layouts of the operands
(those of `InjectiveView.vecMatMulAdd`), with no destination to fill first. -/
def vecMatMul (x : View R I IX) (A : View R (I × J) IA) : Tensor R J :=
  let At : View R (J × I) IA := ⟨A.data, A.layout.comp (Layout.swap jshape ishape)⟩
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank:= jrank)
  let data := TensorRingOps.tensorGemvNew false (1 : R)
    A.data.flat At.linearLayout
    x.data.flat x.linearLayout
  Tensor.ofFlat (data.reindex (J := Fin (nJ * 1)) (hj.symm.trans (Nat.mul_one nJ).symm))

/-- View / View: vector matrix product. -/
instance : VMul (View R I IX) (View R (I × J) IA) (Tensor R J) where
  vmul x A := vecMatMul x A

/-- Tensor / View: vector matrix product. -/
instance : VMul (Tensor R I) (View R (I × J) IA) (Tensor R J) where
  vmul x A := vecMatMul x.asView A

/-- View / Tensor: vector matrix product. -/
instance : VMul (View R I IX) (Tensor R (I × J)) (Tensor R J) where
  vmul x A := vecMatMul x A.asView

end View

end VecMatMul

section MatVecMul

variable
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {IA : Type*} {nIA iarank iashape} [IndexType IA nIA] [TensorIndexType IA nIA iarank iashape]
    {IY : Type*} {nIY iyrank iyshape} [IndexType IY nIY] [TensorIndexType IY nIY iyrank iyshape]
    {IX : Type*} {nIX ixrank ixshape} [IndexType IX nIX] [TensorIndexType IX nIX ixrank ixshape]

namespace InjectiveView

/-- `A *ᵥ y + x`, accumulated into the injective view `x`. -/
def matVecMulAdd (A : View R (I × J) IA) (y : View R J IY) (x : InjectiveView R I IX) :
    InjectiveView R I IX :=
  let data := TensorRingOps.tensorGemv false (1 : R) (some 1)
    A.data.flat A.linearLayout
    y.data.flat y.linearLayout
    x.data.flat x.linearLayout (by grind)
  { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }

end InjectiveView

namespace View

/-- `A *ᵥ y` into a fresh dense tensor: `tensorGemvNew` at `α = 1` on the layouts of the operands
(those of `InjectiveView.matVecMulAdd`), with no destination to fill first. -/
def matVecMul (A : View R (I × J) IA) (y : View R J IY) : Tensor R I :=
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  let data := TensorRingOps.tensorGemvNew false (1 : R)
    A.data.flat A.linearLayout
    y.data.flat y.linearLayout
  Tensor.ofFlat (data.reindex (J := Fin (nI * 1)) (hi.symm.trans (Nat.mul_one nI).symm))

/-- View / View: matrix vector product. -/
instance : VMul (View R (I × J) IA) (View R J IY) (Tensor R I) where
  vmul A y := matVecMul A y

/-- View / Tensor: matrix vector product. -/
instance : VMul (View R (I × J) IA) (Tensor R J) (Tensor R I) where
  vmul A y := matVecMul A y.asView

/-- Tensor / View: matrix vector product. -/
instance : VMul (Tensor R (I × J)) (View R J IY) (Tensor R I) where
  vmul A y := matVecMul A.asView y

end View

end MatVecMul

section MatMul

variable
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]
    {IA : Type*} {nIA iarank iashape} [IndexType IA nIA] [TensorIndexType IA nIA iarank iashape]
    {IB : Type*} {nIB ibrank ibshape} [IndexType IB nIB] [TensorIndexType IB nIB ibrank ibshape]
    {IC : Type*} {nIC icrank icshape} [IndexType IC nIC] [TensorIndexType IC nIC icrank icshape]

namespace InjectiveView

/-- `A *ᵥ B + C`, accumulated into the injective view `C`. -/
def matMulAdd (A : View R (I × J) IA) (B : View R (J × L) IB) (C : InjectiveView R (I × L) IC) :
    InjectiveView R (I × L) IC :=
  let data := TensorRingOps.tensorGemm false false (1 : R) (some 1)
    A.data.flat A.linearLayout.unitBatch
    B.data.flat B.linearLayout.unitBatch
    C.data.flat C.linearLayout.unitBatch (by grind)
  { data := Tensor.ofFlat data, layout := C.layout, injective := C.injective }

end InjectiveView

namespace View

/-- `A *ᵥ B` into a fresh dense tensor: `tensorGemmNew` at `α = 1` on the layouts of the operands
(those of `InjectiveView.matMulAdd`, behind the rank-0 batch axis), with no destination to fill
first. -/
def matMul (A : View R (I × J) IA) (B : View R (J × L) IB) : Tensor R (I × L) :=
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew false false (1 : R)
    A.data.flat A.linearLayout.unitBatch
    B.data.flat B.linearLayout.unitBatch
  Tensor.ofFlat (data.reindex (J := Fin (nI * nL * 1)) (by simp [HTuple.numel, ← hi, ← hl]))

/-- `Aᴴ B` of views into a fresh dense tensor: entry `(i, l)` is `∑ j, star A[j, i] * B[j, l]`.
One `tensorGemmNew` with the conjugation flag on `A`, whose layout is read through the swap of its
two axes, as `View.vecMatMul` reads its matrix. -/
def conjTransposeMatMul (A : View R (J × I) IA) (B : View R (J × L) IB) : Tensor R (I × L) :=
  let At : View R (I × J) IA := ⟨A.data, A.layout.comp (Layout.swap ishape jshape)⟩
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew true false (1 : R)
    A.data.flat At.linearLayout.unitBatch
    B.data.flat B.linearLayout.unitBatch
  Tensor.ofFlat (data.reindex (J := Fin (nI * nL * 1)) (by simp [HTuple.numel, ← hi, ← hl]))

/-- `A Bᴴ` of views into a fresh dense tensor: entry `(i, l)` is `∑ j, A[i, j] * star B[l, j]`.
One `tensorGemmNew` with the conjugation flag on `B`, whose layout is read through the swap of its
two axes. -/
def matMulConjTranspose (A : View R (I × J) IA) (B : View R (L × J) IB) : Tensor R (I × L) :=
  let Bt : View R (J × L) IB := ⟨B.data, B.layout.comp (Layout.swap jshape lshape)⟩
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew false true (1 : R)
    A.data.flat A.linearLayout.unitBatch
    B.data.flat Bt.linearLayout.unitBatch
  Tensor.ofFlat (data.reindex (J := Fin (nI * nL * 1)) (by simp [HTuple.numel, ← hi, ← hl]))

/-- The batched product of views into a fresh dense tensor: slice `s` is `A[s] *ᵥ B[s]`. A shared
operand is a view whose layout ignores the batch coordinate. One `tensorGemmNew` on the linearized
layouts of the operands, whose source `sshape.prod (ishape.prod jshape)` is already the batched
source (batch, rows, inner) of the kernel. -/
def batchMatMul {S : Type*} {nS srank sshape} [IndexType S nS] [TensorIndexType S nS srank sshape]
    (A : View R (S × I × J) IA) (B : View R (S × J × L) IB) : Tensor R (S × I × L) :=
  have hs := TensorIndexTypeOfRank.card_eq_numel (I := S) (rank:= srank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew false false (1 : R)
    A.data.flat A.linearLayout
    B.data.flat B.linearLayout
  Tensor.ofFlat
    (data.reindex (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel, ← hs, ← hi, ← hl]))

/-- View / View: matrix matrix product. -/
instance : VMul (View R (I × J) IA) (View R (J × L) IB) (Tensor R (I × L)) where
  vmul A B := matMul A B

/-- Tensor / View: matrix matrix product. -/
instance : VMul (Tensor R (I × J)) (View R (J × L) IB) (Tensor R (I × L)) where
  vmul A B := matMul A.asView B

/-- View / Tensor: matrix matrix product. -/
instance : VMul (View R (I × J) IA) (Tensor R (J × L)) (Tensor R (I × L)) where
  vmul A B := matMul A B.asView

end View

end MatMul

end MatrixOperations

end ViewProducts

end NumLean.Tensor
