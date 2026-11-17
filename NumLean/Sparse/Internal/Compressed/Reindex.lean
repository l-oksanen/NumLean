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

/-!
# `Tensor.reindex` between `Fin n` and an index type

The entry `i` of a tensor reindexed from `Fin nI` is the entry `toFin i`, and the entry `j` of a tensor
reindexed to `Fin nI` is the entry `fromFin j`. NumLean's `Tensor.getElem_reindex_of_fin` and
`Tensor.getElem_reindex_to_fin` are stated for `I : Type`; these are the same statements for index types in
any universe and any entry type with a flat representation (`NUMLEAN_GAPS.md`). The operations of the
compressed layouts that return a `Tensor X I` (`CsrMatrix.matVecMul`, `CsrMatrix.diagonal`, …) read the
`Tensor X (Fin n)` of their kernel through them.
-/

@[expose] public section

namespace NumLean

universe u v w

variable {I : Type v} {J : Type w} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

namespace Tensor

section Reindex

variable {X : Type u} {Xs : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Xs] [ArrayType Xs K]
  [HasFlatRepr X Xs nX]

/-- The entry `i` of a tensor reindexed from `Fin nI` is the entry `toFin i`: NumLean's
`Tensor.getElem_reindex_of_fin` for index types in any universe and any entry type with a flat
representation (scalars and small tensors). -/
theorem getElem_reindex_of_fin' (y : Tensor X (Fin nI)) (i : I) :
    (y.reindex (I := Fin nI) (J := I) rfl)[i] = y[IndexType.toFin i] := rfl

/-- The entry `j` of `x` reindexed to `Fin nI` is the entry `fromFin j`: NumLean's
`Tensor.getElem_reindex_to_fin` for index types in any universe and any entry type with a flat
representation. -/
theorem getElem_reindex_to_fin' (x : Tensor X I) (j : Fin nI) :
    (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] := by
  rw [Tensor.getElem_reindex]
  rfl

end Reindex

end Tensor

end NumLean
