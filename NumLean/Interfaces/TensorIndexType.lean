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

/-- `I` is a tensor index type of rank `rank`, with the rank given as an input. Use it for lookups at
a known rank (e.g. `Data/Tensor/View.lean`); `TensorIndexType` is the variant whose rank and shape
are `outParam`s inferred from `I`. -/
class TensorIndexTypeOfRank (I : Type u) (n : outParam Nat) (rank : Rank)
  (shape : outParam (Shape rank)) [IndexType I n] where

  card_eq_numel : n = shape.numel

  layout : Layout shape h(n)
  compact_layout : layout.Compact

  -- Tensor-shaped view of this flat index type.
  tensorEquiv : I ≃ FinHTuple shape

  /-- The `IndexType` flat position is the dense tensor offset for the configured axis order. -/
  layout_eval_tensorEquiv_eq_toFin (i : I) :
    layout (tensorEquiv i).1 = (toFin i).1


/-- `I` is a tensor index type whose rank and shape are `outParam`s, inferred from `I` (its canonical
rank). It extends `TensorIndexTypeOfRank`, which takes the rank as an input. -/
class TensorIndexType (I : Type u) (n : outParam Nat) (rank : outParam Rank)
  (shape : outParam (HTuple ℕ rank)) [IndexType I n]
    extends TensorIndexTypeOfRank I n rank shape

namespace TensorIndexType

open TensorIndexTypeOfRank

section API
variable {I : Type u} {n : Nat} {rank} {shape : HTuple ℕ rank}
    [IndexType I n] [TensorIndexType I n rank shape]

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
  card_eq_numel := rfl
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
  card_eq_numel := by rfl
  layout := .id nI
  compact_layout := FinHTupleMap.bijective_id h(nI)
  tensorEquiv := (IndexType.equivFin (I := I)).trans (FinHTuple.equivFin h(nI)).symm
  layout_eval_tensorEquiv_eq_toFin := by
    intro i; simp [FinHTuple.equivFin, IndexType.equivFin]

/-- Bounded tuples are flat-indexed row-major. `toFin` is computed by `HTuple.rowMajorIndex`
(equal to `FinHTuple.equivFin`, see `finHTuple_toFin_eq_equivFin`) so that compiled code does not
build the nested `Equiv`s of `equivFin` on every access. -/
instance finHTupleIndexType {r} {shape : HTuple Nat r} :
    IndexType (FinHTuple shape) shape.numel where
  toFin i := ⟨i.val.rowMajorIndex shape, HTuple.rowMajorIndex_lt_numel i.2⟩
  fromFin i := (FinHTuple.equivFin shape).symm i
  left_inv := by
    intro i
    have h : (⟨i.val.rowMajorIndex shape, HTuple.rowMajorIndex_lt_numel i.2⟩ : Fin shape.numel)
        = FinHTuple.equivFin shape i := by
      ext; rw [FinHTuple.equivFin_val_eq_linearIndex_zero, HTuple.Range.linearIndex_zero]
    change (FinHTuple.equivFin shape).symm ⟨_, _⟩ = i
    rw [h, Equiv.symm_apply_apply]
  right_inv := by
    intro i
    apply Fin.ext
    have h := FinHTuple.equivFin_val_eq_linearIndex_zero shape ((FinHTuple.equivFin shape).symm i)
    rw [Equiv.apply_symm_apply, HTuple.Range.linearIndex_zero] at h
    exact h.symm

/-- `fromFin` of the leaf tuple `FinHTuple h(n)` wraps the index. -/
theorem _root_.NumLean.FinHTuple.fromFin_leaf (n : Nat) (j : Fin n) :
    fromFin (I := FinHTuple h(n)) j = ⟨h(j.1), j.2⟩ :=
  rfl

/-- The row-major index of the tuple at flat position `k` is `k`. -/
@[simp] theorem _root_.NumLean.FinHTuple.rowMajorIndex_fromFin {r} (shape : HTuple Nat r)
    (k : Fin shape.numel) :
    (fromFin (I := FinHTuple shape) k).val.rowMajorIndex shape = k.val :=
  congrArg Fin.val (IndexType.toFin_fromFin (I := FinHTuple shape) k)

/-- The identity layout at a `Fin` index. -/
@[simp]
theorem _root_.NumLean.Tensor.layout_id_fromFin (N : Nat) (j : Fin (HTuple.numel (h(N) : HTuple Nat _))) :
    ((Tensor.Layout.id h(N) : Tensor.Layout h(N) h(N)) (fromFin (I := FinHTuple h(N)) j) : Nat) =
      j.val := by
  simp [fromFin, FinHTuple.equivFin]
  rfl

theorem finHTuple_toFin_eq_equivFin {r} {shape : HTuple Nat r} (i : FinHTuple shape) :
    toFin i = FinHTuple.equivFin shape i := by
  ext; change i.val.rowMajorIndex shape = _
  rw [FinHTuple.equivFin_val_eq_linearIndex_zero, HTuple.Range.linearIndex_zero]

theorem finHTuple_fromFin_eq_equivFin_symm {r} {shape : HTuple Nat r} (i : Fin shape.numel) :
    (fromFin i : FinHTuple shape) = (FinHTuple.equivFin shape).symm i := rfl

/-- A sum over `Fin shape.numel` of a function of `fromFin j` is the sum over the tuples of `shape`
(the form in which the kernel laws sum over the entries of an operand). -/
theorem _root_.NumLean.FinHTuple.sum_fromFin {M : Type*} [AddCommMonoid M] {r}
    (shape : HTuple Nat r) (g : FinHTuple shape → M) :
    ∑ j : Fin shape.numel, g (fromFin j) = ∑ i : FinHTuple shape, g i :=
  Fintype.sum_equiv (FinHTuple.equivFin shape).symm _ _ fun _ => rfl

instance {r} {shape : HTuple Nat r} :
    @TensorIndexTypeOfRank (FinHTuple shape) shape.numel r shape
      (finHTupleIndexType (r := r) (shape := shape)) where
  card_eq_numel := by simp
  layout := (FinHTupleMap.id shape).linearizeRowMajor
  compact_layout := by
    exact FinHTupleMap.bijective_comp (FinHTupleMap.rowMajorMap shape)
      (FinHTupleMap.id shape) (FinHTupleMap.bijective_rowMajorMap shape)
      (FinHTupleMap.bijective_id shape)
  tensorEquiv := Equiv.refl _
  layout_eval_tensorEquiv_eq_toFin := by
    intro i
    simp
    exact (rfl : (toFin i).val = i.val.rowMajorIndex shape).symm

/-- A tensor-shaped index type is its own tensor index type: its shape is the canonical one. -/
instance {r} {shape : HTuple Nat r} :
    TensorIndexType (FinHTuple shape) shape.numel r shape where

/-- Default h-rank of `Fin n` is `.leaf` -/
instance : TensorIndexType (Fin n) n .leaf (.leaf n) where

/-- The canonical rank-zero tensor index is `Unit`. -/
instance : TensorIndexType Unit 1 .unit h() where

open TensorIndexTypeOfRank

instance {I : Type u} {J : Type v} {nI nJ : Nat}
    {p q : HTuple.Profile} {shapeI : HTuple Nat p} {shapeJ : HTuple Nat q}
    [IndexType I nI] [IndexType J nJ]
    [TensorIndexTypeOfRank I nI p shapeI] [TensorIndexTypeOfRank J nJ q shapeJ] :
    TensorIndexTypeOfRank (I × J) (nI * nJ) (.prod p q) (HTuple.prod shapeI shapeJ) where
  card_eq_numel := by
    simp [HTuple.numel, card_eq_numel (I:=I) (rank := p), card_eq_numel (I:=J) (rank := q)]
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
    change (layout I).eval (tensorEquiv i).val = h((toFin i).val) at hi
    change (layout J).eval (tensorEquiv j).val = h((toFin j).val) at hj
    have hprod : (toFin (i, j) : Fin (nI * nJ)) = finProdFinEquiv (toFin i, toFin j) := rfl
    rw [hprod]
    simp [FinHTuple.prodEquiv, FinHTupleMap.eval, FinHTupleMap.pair,
      FinHTupleMap.comp, FinHTupleMap.prod, FinHTupleMap.fstMap, FinHTupleMap.sndMap,
      FinHTupleMap.id, FinHTupleMap.fst, FinHTupleMap.snd, Layout.rowMajor,
      FinHTupleMap.rowMajorMap]
    dsimp only [FinHTupleMap.eval] at hi hj ⊢
    rw [hi, hj]
    rfl

instance {I : Type u} {J : Type v} {nI nJ : Nat}
    {p q : HTuple.Profile} {shapeI : HTuple Nat p} {shapeJ : HTuple Nat q}
    [IndexType I nI] [IndexType J nJ]
    [TensorIndexType I nI p shapeI] [TensorIndexType J nJ q shapeJ] :
    TensorIndexType (I × J) (nI * nJ) (.prod p q) (HTuple.prod shapeI shapeJ) where

/-- The flat position of `I` is the row-major offset of its tensor-shaped index. Every index type of
this file has it (`Unit`, `Fin n`, `FinHTuple shape` and their products); it is what makes a flat
storage of `I`-indexed values readable as the row-major storage of `shape`-indexed values (the
zero-copy conversions of `NumLean/Data/STensor/Convert.lean`). -/
class RowMajor (I : Type u) (n : outParam Nat) (rank : outParam Rank)
    (shape : outParam (HTuple ℕ rank)) [IndexType I n] [TensorIndexType I n rank shape] : Prop where
  toFin_eq_rowMajorIndex (i : I) :
    (toFin i).1 = (TensorIndexTypeOfRank.tensorEquiv (shape := shape) i).1.rowMajorIndex shape

instance {r} {shape : HTuple Nat r} : RowMajor (FinHTuple shape) shape.numel r shape where
  toFin_eq_rowMajorIndex _ := rfl

instance {n : Nat} : RowMajor (Fin n) n .leaf (.leaf n) where
  toFin_eq_rowMajorIndex i := by
    simp [TensorIndexTypeOfRank.tensorEquiv, FinHTuple.equivFin, IndexType.equivFin,
      HTuple.rowMajorIndex]

instance : RowMajor Unit 1 .unit h() where
  toFin_eq_rowMajorIndex i := by
    cases i
    have := (toFin PUnit.unit).2
    change (toFin PUnit.unit).1 = 0
    omega

instance {I : Type u} {J : Type v} {nI nJ : Nat}
    {p q : HTuple.Profile} {shapeI : HTuple Nat p} {shapeJ : HTuple Nat q}
    [IndexType I nI] [IndexType J nJ]
    [TensorIndexType I nI p shapeI] [TensorIndexType J nJ q shapeJ]
    [RowMajor I nI p shapeI] [RowMajor J nJ q shapeJ] :
    RowMajor (I × J) (nI * nJ) (.prod p q) (HTuple.prod shapeI shapeJ) where
  toFin_eq_rowMajorIndex ij := by
    cases ij with | mk i j =>
    have hi := RowMajor.toFin_eq_rowMajorIndex (I := I) i
    have hj := RowMajor.toFin_eq_rowMajorIndex (I := J) j
    have hJ := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank := q)
    change (toFin j).1 + nJ * (toFin i).1 = HTuple.rowMajorIndex
      (HTuple.prod (tensorEquiv i).1 (tensorEquiv j).1) (HTuple.prod shapeI shapeJ)
    simp only [HTuple.rowMajorIndex]
    rw [hi, hj, ← hJ]

@[reducible] def indexTypeOfShapeIndexType : {r : Rank} → (shape : Shape r) →
    IndexType (Tensor.indexTypeOfShape shape) shape.numel
  | _, .unit => by
      change IndexType Unit 1
      infer_instance
  | _, .leaf n => by
      change IndexType (Fin n) n
      infer_instance
  | _, .prod left right => by
      letI := indexTypeOfShapeIndexType left
      letI := indexTypeOfShapeIndexType right
      change IndexType (Tensor.indexTypeOfShape left × Tensor.indexTypeOfShape right)
        (left.numel * right.numel)
      exact inferInstance

instance indexTypeOfShape_indexType {r} (shape : Shape r) :
    IndexType (Tensor.indexTypeOfShape shape) shape.numel :=
  indexTypeOfShapeIndexType shape

/-- The recursively computed index type of any shape carries its canonical tensor layout.

This instance is useful when the shape is a runtime value: once the shape is brought into scope,
the resulting index type is still available without requiring its profile to be known in advance. -/
@[reducible] def indexTypeOfShapeTensorIndexType : {r : Rank} → (shape : Shape r) →
    TensorIndexType (Tensor.indexTypeOfShape shape) shape.numel r shape
  | _, .unit => by
      letI := indexTypeOfShapeIndexType h()
      change TensorIndexType Unit 1 .unit h()
      infer_instance
  | _, .leaf n => by
      letI := indexTypeOfShapeIndexType h(n)
      change TensorIndexType (Fin n) n .leaf h(n)
      infer_instance
  | _, .prod left right => by
      letI := indexTypeOfShapeIndexType left
      letI := indexTypeOfShapeIndexType right
      letI := indexTypeOfShapeIndexType (.prod left right)
      letI := indexTypeOfShapeTensorIndexType left
      letI := indexTypeOfShapeTensorIndexType right
      change TensorIndexType (Tensor.indexTypeOfShape left × Tensor.indexTypeOfShape right)
        (left.numel * right.numel) (.prod _ _) (.prod left right)
      exact inferInstance

instance indexTypeOfShape_tensorIndexType {r} (shape : Shape r) :
    TensorIndexType (Tensor.indexTypeOfShape shape) shape.numel r shape :=
  let _ := indexTypeOfShapeIndexType shape
  indexTypeOfShapeTensorIndexType shape

end TensorIndexType

end NumLean
