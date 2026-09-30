module

public import NumLean.Data.FinHTuple
public import NumLean.Data.Tensor.Layout
public import NumLean.Interfaces.IndexType

@[expose] public section

namespace NumLean

open Tensor

namespace Tensor

/-- Convert a shape to its recursively structured dense index type. -/
def indexTypeOfShape {r} (shape : Shape r) : Type :=
  match shape with
  | .unit => Unit
  | .leaf n => Fin n
  | .prod s s' => indexTypeOfShape s × indexTypeOfShape s'

end Tensor

/-- `I` is tensor index type of given rank `rank`. -/
class TensorIndexTypeOfRank (I : Type u) (n : outParam Nat) (rank : Rank)
  (shape : outParam (Shape rank))
    extends IndexType I n where

  size_eq_shape_size : n = shape.numel

  layout : Layout shape h(n)
  compact_layout : layout.Compact

  -- Tensor-shaped view of this flat index type.
  tensorEquiv : I ≃ FinHTuple shape

  /-- The `IndexType` flat position is the dense tensor offset for the configured axis order. -/
  layout_eval_tensorEquiv_eq_toFin (i : I) :
    layout (tensorEquiv i).1 = (toFin i).1


/-- `I` is tensor index type of canonical rank `rank`. -/
class TensorIndexType (I : Type u) (n : outParam Nat) (rank : outParam Rank)
  (shape : outParam (HTuple ℕ rank))
    extends TensorIndexTypeOfRank I n rank shape

namespace TensorIndexType

open TensorIndexTypeOfRank

section API
variable {I : Type u} {n : Nat} {rank} {shape : HTuple ℕ rank}
    [TensorIndexType I n rank shape]

/-- Convert a flat index type to its tensor-shaped index. -/
def toFinHTuple (i : I) : FinHTuple shape := tensorEquiv i

/-- Convert a tensor-shaped index back to the flat index type. -/
def fromFinHTuple (idx : FinHTuple shape) : I := tensorEquiv.symm idx

@[simp]
theorem fromFinHTuple_toFinHTuple (i : I) :
    fromFinHTuple (toFinHTuple i) = i := by
  simp [fromFinHTuple, toFinHTuple]

@[simp]
theorem toFinHTuple_fromFinHTuple (idx : FinHTuple shape) :
    toFinHTuple (fromFinHTuple (I := I) idx) = idx := by
  simp [fromFinHTuple, toFinHTuple]

end API

/-- `Unit` is the canonical scalar-tensor index: rank zero has one entry. -/
instance : TensorIndexTypeOfRank Unit 1 .unit h() where
  size_eq_shape_size := rfl
  layout := Layout.rowMajor h()
  compact_layout := FinHTupleMap.bijective_rowMajorMap h()
  tensorEquiv := (IndexType.equivFin (I := Unit)).trans (FinHTuple.equivFin h()).symm
  layout_eval_tensorEquiv_eq_toFin := by
    intro i
    cases i
    change (FinHTupleMap.rowMajorMap h())
      ((FinHTuple.equivFin h()).symm ⟨0, by simp⟩) = h(0)
    rw [FinHTupleMap.eval_rowMajorMap]
    rfl

/-- Any index type is tensor index type of rank 1. -/
instance {I nI} [IndexType I nI] : TensorIndexTypeOfRank I nI .leaf (.leaf nI) where
  size_eq_shape_size := by rfl
  layout := .id nI
  compact_layout := FinHTupleMap.bijective_id h(nI)
  tensorEquiv := (IndexType.equivFin (I := I)).trans (FinHTuple.equivFin h(nI)).symm
  layout_eval_tensorEquiv_eq_toFin := by
    intro i; simp [FinHTuple.equivFin, IndexType.equivFin]

instance {r} {shape : HTuple Nat r} : TensorIndexTypeOfRank (FinHTuple shape) shape.numel r shape where
  toFin i := (FinHTuple.equivFin shape) i
  fromFin i := (FinHTuple.equivFin shape).symm i
  left_inv := by exact Equiv.leftInverse_symm (FinHTuple.equivFin shape)
  right_inv := by exact Equiv.rightInverse_symm (FinHTuple.equivFin shape)
  size_eq_shape_size := by simp
  layout := (FinHTupleMap.id shape).linearize
  compact_layout := by
    exact FinHTupleMap.bijective_comp (FinHTupleMap.rowMajorMap shape)
      (FinHTupleMap.id shape) (FinHTupleMap.bijective_rowMajorMap shape)
      (FinHTupleMap.bijective_id shape)
  tensorEquiv := Equiv.refl _
  layout_eval_tensorEquiv_eq_toFin := by
    intros; simp
    simp [FinHTuple.equivFin_val_eq_linearIndex_zero]
    exact (HTuple.Range.linearIndex_zero shape _).symm

/-- Default h-rank of `Fin n` is `.leaf` -/
instance : TensorIndexType (Fin n) n .leaf (.leaf n) where

/-- The canonical rank-zero tensor index is `Unit`. -/
instance : TensorIndexType Unit 1 .unit h() where

open TensorIndexTypeOfRank

instance {I : Type u} {J : Type v} {nI nJ : Nat}
    {p q : HTuple.Profile} {shapeI : HTuple Nat p} {shapeJ : HTuple Nat q}
    [TensorIndexTypeOfRank I nI p shapeI] [TensorIndexTypeOfRank J nJ q shapeJ] :
    TensorIndexTypeOfRank (I × J) (nI * nJ) (.prod p q) (HTuple.prod shapeI shapeJ) where
  size_eq_shape_size := by
    simp [HTuple.numel, size_eq_shape_size (I:=I) (rank := p), size_eq_shape_size (I:=J) (rank := q)]
  layout :=
    (Layout.rowMajor (h(nI).prod h(nJ))).comp
      ((layout I).pair (layout J))
  compact_layout := by
    exact FinHTupleMap.bijective_comp (Layout.rowMajor (HTuple.prod h(nI) h(nJ)))
      ((layout I).pair (layout J))
      (FinHTupleMap.bijective_rowMajorMap (HTuple.prod h(nI) h(nJ)))
      (FinHTupleMap.bijective_pair (compact_layout (I := I) (rank := p))
        (compact_layout (I := J) (rank := q)))
  tensorEquiv := (Equiv.prodCongr tensorEquiv tensorEquiv).trans (FinHTuple.prodEquiv _ _).symm
  layout_eval_tensorEquiv_eq_toFin := by
    intro ij
    cases ij with | mk i j =>
    have hi := layout_eval_tensorEquiv_eq_toFin (I := I) (rank := p) i
    have hj := layout_eval_tensorEquiv_eq_toFin (I := J) (rank := q) j
    have hprod : (toFin (i, j) : Fin (nI * nJ)) = finProdFinEquiv (toFin i, toFin j) := rfl
    rw [hprod]
    simp [FinHTuple.prodEquiv, hi, hj]
    change (FinHTupleMap.rowMajorMap (HTuple.prod h(nI) h(nJ)))
        (HTuple.prod h((toFin i).val) h((toFin j).val)) =
      h((toFin j).val + nJ * (toFin i).val)
    rw [FinHTupleMap.eval_rowMajorMap]
    rfl

instance {I : Type u} {J : Type v} {nI nJ : Nat}
    {p q : HTuple.Profile} {shapeI : HTuple Nat p} {shapeJ : HTuple Nat q}
    [TensorIndexType I nI p shapeI] [TensorIndexType J nJ q shapeJ] :
    TensorIndexType (I × J) (nI * nJ) (.prod p q) (HTuple.prod shapeI shapeJ) where

/-- The recursively computed index type of any shape carries its canonical tensor layout.

This instance is useful when the shape is a runtime value: once the shape is brought into scope,
the resulting index type is still available without requiring its profile to be known in advance. -/
@[reducible] def indexTypeOfShapeTensorIndexType : {r : Rank} → (shape : Shape r) →
    TensorIndexType (Tensor.indexTypeOfShape shape) shape.numel r shape
  | _, .unit => by
      change TensorIndexType Unit 1 .unit h()
      infer_instance
  | _, .leaf n => by
      change TensorIndexType (Fin n) n .leaf h(n)
      infer_instance
  | _, .prod left right => by
      letI := indexTypeOfShapeTensorIndexType left
      letI := indexTypeOfShapeTensorIndexType right
      change TensorIndexType (Tensor.indexTypeOfShape left × Tensor.indexTypeOfShape right)
        (left.numel * right.numel) (.prod _ _) (.prod left right)
      exact inferInstance

instance indexTypeOfShape_tensorIndexType {r} (shape : Shape r) :
    TensorIndexType (Tensor.indexTypeOfShape shape) shape.numel r shape :=
  indexTypeOfShapeTensorIndexType shape

end TensorIndexType

end NumLean
