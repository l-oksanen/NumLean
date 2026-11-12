module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Algebra.MatrixOps
public import NumLean.Interfaces.TensorAlgebra

@[expose] public section

namespace NumLean.Tensor

open Interfaces.Algebra Tensor TensorRingOps

section Dot
variable {X : Type u} {I : Type v}
    {Rs : Type} {R nX nI} [HasDefaultFlatRepr X Rs] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    [HasFlatRepr X Rs nX] [IndexType I nI] [RingOps R] [Star R] [TensorRingOps Rs R]

def dot (x y : Tensor X I) : R :=
  let map := Layout.id h(nI * nX)
  tensorDot x.flat map y.flat map

/-- The single `Inner R (Tensor X I)`: the computable, sesquilinear `dot`
(`⟪x, y⟫ = ∑ star xᵢ * yᵢ`, conjugate-linear in `x`, Mathlib's convention). The tensor norm
(`Ops.lean`) and Mathlib's `InnerProductSpace` (`Lawful.lean`) are built from it. -/
instance instInnerTensor : Inner R (Tensor X I) where
  inner x y := x.dot y

private theorem dot_def (x y : Tensor X I) :
    Inner.inner R x y
    =
    let map := Layout.id h(nI * nX)
    tensorDot x.flat map y.flat map := by rfl

end Dot


section VectorMatrixMul

variable {X : Type u} {I : Type v}
    {Rs : Type} {R nI} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [IndexType I nI]
    [RingOps R] [Star R] [TensorRingOps Rs R]

variable
  {J nJ} [IndexType J nJ]
  {L nL} [IndexType L nL]


def vecMatMul (x : Tensor R I) (A : Tensor R (I × J)) : Tensor R J :=
  let amap : Layout h(nJ, nI) h(nI * nJ * 1) :=
    Layout.colMajor h(nJ, nI) |>.cast _ _ rfl (by simp; ring)
  let xmap : Layout h(nI) h(nI * 1) := (Layout.id h(nI)).cast h(nI) h(nI * 1)
  let ymap : Layout h(nJ) h(nJ * 1) := (Layout.id h(nJ)).cast h(nJ) h(nJ * 1)
  ofFlat (tensorGemv false (1 : R) (some 0) (rows := h(nJ)) (cols := h(nI))
    A.flat amap x.flat xmap (Tensor.replicate (I := Fin (nJ * 1)) (0 : R)) ymap (by grind))

instance : VMul (Tensor R I) (Tensor R (I × J)) (Tensor R J) where
  vmul x A := vecMatMul x A


def matVecMul (A : Tensor R (I × J)) (y : Tensor R J)  : Tensor R I :=
  let amap : Layout h(nI, nJ) h(nI * nJ * 1) := Layout.rowMajor h(nI, nJ) |>.cast _ _
  let xmap : Layout h(nI) h(nI * 1) := (Layout.id h(nI)).cast h(nI) h(nI * 1)
  let ymap : Layout h(nJ) h(nJ * 1) := (Layout.id h(nJ)).cast h(nJ) h(nJ * 1)
  ofFlat (tensorGemv false (1 : R) (some 0) (rows := h(nI)) (cols := h(nJ))
    A.flat amap y.flat ymap (Tensor.replicate (I := Fin (nI * 1)) (0 : R)) xmap (by grind))

instance : VMul (Tensor R (I × J)) (Tensor R J) (Tensor R I) where
  vmul A y := matVecMul A y


def matMul (A : Tensor R (I × J)) (B : Tensor R (J × L))  : Tensor R (I × L) :=
  let amap := ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) _).unitBatch
  let bmap := ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) _).unitBatch
  let cmap := ((Layout.rowMajor h(nI, nL)).cast h(nI, nL) _).unitBatch
  ofFlat (tensorGemm false false (1 : R) (some 0)
    A.flat amap B.flat bmap
    (Tensor.replicate (I := Fin (nI * nL * 1)) (0 : R)) cmap (by grind))

instance : VMul (Tensor R (I × J)) (Tensor R (J × L)) (Tensor R (I × L)) where
  vmul A B := matMul A B
