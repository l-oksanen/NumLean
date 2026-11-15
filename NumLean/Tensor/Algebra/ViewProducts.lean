module

public import NumLean.Tensor.View
public import NumLean.Algebra.VMul
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorType

/-!
# Matrix products of views

The products of views at the layouts of their operands, as the kernels `tensorGemv`, `tensorGemm`
(and their fresh-output versions) take them:

* `InjectiveView.vecMatMulAdd`, `matVecMulAdd`, `matMulAdd`: `x *ᵥ A + y`, `A *ᵥ y + x`,
  `A *ᵥ B + C`, written into the injective view of the last operand;
* `View.vecMatMul`, `matVecMul`, `matMul`, `conjTransposeMatMul`, `matMulConjTranspose`,
  `batchMatMul`: the products into a fresh dense tensor;
* the `VMul` instances of `*ᵥ` for the pairs (view, view), (tensor, view) and (view, tensor).

At the identity views of tensors they are the `Tensor` products (`Tensor/Algebra/ViewProductsLemmas.lean`),
in exact arithmetic only: the float storages have no such equation, because the kernel classes carry no
laws.
-/

@[expose] public section

namespace NumLean.Tensor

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

end NumLean.Tensor
