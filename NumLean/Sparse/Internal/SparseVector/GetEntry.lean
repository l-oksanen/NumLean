/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseVector

/-!
# `SparseVector.get` as `Tensor.Internal.entry`

`x[i]` is a `match` on the search `x.indices.table.findSorted 0 x.nnz (toFin i).1`; the kernels and their
specifications state their results with `Tensor.Internal.entry` of the same search, which is the same `match`
with another matcher, not definitionally the same term. `get_eq_entry` rewrites the one into the other, as
`CompressedLayout.Lemmas.get_eq_entry` does for the layout.
-/

@[expose] public section

namespace NumLean

universe u v

namespace SparseVector.Internal

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

/-- `get` is the read `Tensor.Internal.entry` of the value found by the search. -/
theorem get_eq_entry (x : SparseVector X I) (i : I) :
    x.get i = Tensor.Internal.entry x.values (x.indices.table.findSorted 0 x.nnz (toFin i).1) := by
  unfold SparseVector.get Tensor.Internal.entry
  cases x.indices.table.findSorted 0 x.nnz (toFin i).1 <;> rfl

end SparseVector.Internal

end NumLean
