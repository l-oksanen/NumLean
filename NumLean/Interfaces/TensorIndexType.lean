module

public import NumLean.Data.FinHTuple
public import NumLean.Data.Tensor.Layout
public import NumLean.Index.IndexType
public import NumLean.Index.Instances.IndexType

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

  -- Tensor-shaped view of this flat index type.
  tensorEquiv : I ≃ FinHTuple shape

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
  tensorEquiv := (IndexType.equivFin (I := Unit)).trans (FinHTuple.equivFin h()).symm

/-- Any index type is tensor index type of rank 1. -/
instance {I nI} [IndexType I nI] : TensorIndexTypeOfRank I nI .leaf (.leaf nI) where
  card_eq_numel := by rfl
  tensorEquiv := (IndexType.equivFin (I := I)).trans (FinHTuple.equivFin h(nI)).symm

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

/-- The one-entry tuple of an index `i : I` of an `IndexType I n`: its flat position `toFin i` as a
leaf of `FinHTuple h(n)` (the row index the products of `Algebra/VMul.lean` pass to the kernels).
It is `fromFin (toFin i)` (`FinHTuple.fromFin_leaf`); an `abbrev`, so that the anonymous constructor
it stands for matches it. -/
abbrev _root_.NumLean.FinHTuple.ofIndex {I : Type*} {n : Nat} [IndexType I n] (i : I) :
    FinHTuple h(n) :=
  ⟨h((toFin i).1), (toFin i).2⟩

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

/-- A sum over the leaf tuples `FinHTuple h(n)` is the sum over an index type `I` with `n` elements,
at `FinHTuple.ofIndex`. -/
theorem _root_.NumLean.FinHTuple.sum_ofIndex {M : Type*} [AddCommMonoid M] {I : Type*} {n : Nat}
    [IndexType I n] (f : FinHTuple h(n) → M) :
    ∑ i : I, f (FinHTuple.ofIndex i) = ∑ k : FinHTuple h(n), f k :=
  Fintype.sum_equiv ((IndexType.equivFin (I := I)).trans (FinHTuple.equivFin h(n)).symm) _ _
    fun _ => rfl

instance {r} {shape : HTuple Nat r} :
    @TensorIndexTypeOfRank (FinHTuple shape) shape.numel r shape
      (finHTupleIndexType (r := r) (shape := shape)) where
  card_eq_numel := by simp
  tensorEquiv := Equiv.refl _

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
  tensorEquiv := (Equiv.prodCongr tensorEquiv tensorEquiv).trans (FinHTuple.prodEquiv _ _).symm

instance {I : Type u} {J : Type v} {nI nJ : Nat}
    {p q : HTuple.Profile} {shapeI : HTuple Nat p} {shapeJ : HTuple Nat q}
    [IndexType I nI] [IndexType J nJ]
    [TensorIndexType I nI p shapeI] [TensorIndexType J nJ q shapeJ] :
    TensorIndexType (I × J) (nI * nJ) (.prod p q) (HTuple.prod shapeI shapeJ) where

/-- The flat position of `I` is the row-major offset of its tensor-shaped index. Every index type of
this file has it (`Unit`, `Fin n`, `FinHTuple shape` and their products); it is what makes a flat
storage of `I`-indexed values readable as the row-major storage of `shape`-indexed values (the
zero-copy conversions of `NumLean/Data/SmallTensor/Convert.lean`). -/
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

attribute [instance] indexTypeOfShapeIndexType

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

attribute [instance] indexTypeOfShapeTensorIndexType

end TensorIndexType

end NumLean
