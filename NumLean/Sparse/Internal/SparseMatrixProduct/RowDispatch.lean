module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.Compressed.Reindex
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec

/-!
# `CompressedLayout.Internal.segmentProduct`: the dispatch of the row kernel

`segmentProduct L x` is the tensor whose entry `o` adds `v * x[j]` over the stored entries of the segment `o`
of `L`, in stored order, from `0`. Its meaning is the cold formula `segmentProductFormula`
(`L.foldSegment o 0 fun acc j v => acc + v * x[j]` at each `o`), and its code is the two-input form of the
template of `Internal/IndexArray/Dispatch.lean` (`CompressedPattern.Internal.positions`,
`SparseVector.Internal.add`):

* the outer `withStorage` on the pointers applies one call, `segmentProductInner`, which takes the pointer
  store and its link; its `withStorage` on the indices applies one call, `segmentProductArray`, at each of the
  9 pairs of storages. The size rule of each array (`nOuter + 1` for the pointers, `nnz` for the indices) is
  that of `withStorage`;
* `segmentProductArray` runs the row kernel (`Internal/SparseMatrixProduct/Kernels.lean`) and falls back to
  the formula where it gives `none` (the pointers, the stored entries or `x` do not fit a `USize`):
  `match segmentProductKernel … with | some y => y | none => segmentProductFormula L x`. The bound of the
  indices that the kernel needs comes from `L.pattern.bounded` through the link of the store, so no proof by
  assumption is used. On the stores of `L` its `some` result is the formula
  (`getElem_segmentProductKernel`), so each level is the formula (`segmentProductArray_eq`,
  `segmentProductInner_eq`, by `withStorage_eq`) and `segmentProduct_eq` holds.

The products `CsrMatrix.matVecMul` and `CscMatrix.vecMatMul` read the dense vector as a `Tensor R (Fin n)`
(`Tensor.reindex`, no copy) and call `segmentProduct` on the layout; their entries are the folds of tier 1
(`getElem_matVecMul`, `getElem_vecMatMul`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] [Add R] [Mul R]
  {nOuter nInner : Nat}

/-- The meaning of `segmentProduct`: entry `o` is `L.foldSegment o 0 fun acc j v => acc + v * x[j]`. Built
from `ArrayType.ofFn` directly, so that its cold copy has no closure of a tensor structure. The cold branch of
the size rules and the fallback of the kernel. -/
@[noinline] def segmentProductFormula (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nInner)) : Tensor R (Fin nOuter) :=
  ⟨ArrayType.ofFn nOuter fun o => L.foldSegment o 0 fun acc j v => acc + v * x[j],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `o` of `segmentProductFormula`. -/
theorem getElem_segmentProductFormula (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nInner)) (o : Fin nOuter) :
    (segmentProductFormula L x)[o] = L.foldSegment o 0 fun acc j v => acc + v * x[j] := by
  rw [getElem_eq_get_data _ o (by rw [(segmentProductFormula L x).size_data, Nat.mul_one]; exact o.2)]
  simp only [segmentProductFormula, ArrayType.get_ofFn]

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The row kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlp`,
`hlx`); the formula where the kernel gives `none`. -/
@[specialize] def segmentProductArray (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nInner)) (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    Tensor R (Fin nOuter) :=
  match segmentProductKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) L.values x with
  | some y => y
  | none => segmentProductFormula L x

/-- On the stores of `L`, `segmentProductArray` is the formula. -/
theorem segmentProductArray_eq (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nInner))
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    segmentProductArray L x sp hp sx hx hlx = segmentProductFormula L x := by
  unfold segmentProductArray
  split
  · rename_i y hy
    exact Tensor.ext fun o => by
      rw [getElem_segmentProductKernel L sp hp sx hx hlp hlx _ x hy o,
        getElem_segmentProductFormula]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `segmentProductArray`. -/
@[specialize] def segmentProductInner (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nInner)) (sp : Store ι) (hp : size sp = nOuter + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) : Tensor R (Fin nOuter) :=
  withStorage L.pattern.indices (fun _ => segmentProductFormula L x)
    (fun sx hx _ hlx => segmentProductArray L x sp hp sx hx hlx)
    (fun sx hx _ hlx => segmentProductArray_eq L x sp hp sx hx hlp hlx)

theorem segmentProductInner_eq (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nInner))
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    segmentProductInner L x sp hp hlp = segmentProductFormula L x :=
  withStorage_eq _ _ _ _

/-- The tensor whose entry `o` adds `v * x[j]` over the stored entries of the segment `o` of `L`, in stored
order, from `0`: one match on the storage of the pointers, whose branch runs the dispatch on the indices.
The function passed to `withStorage` is one call. -/
@[inline] def segmentProduct (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nInner)) :
    Tensor R (Fin nOuter) :=
  withStorage L.pattern.pointers (fun _ => segmentProductFormula L x)
    (fun sp hp _ hlp => segmentProductInner L x sp hp hlp)
    (fun sp hp _ hlp => segmentProductInner_eq L x sp hp hlp)

/-- `segmentProduct` is its formula. -/
theorem segmentProduct_eq (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nInner)) :
    segmentProduct L x = segmentProductFormula L x :=
  withStorage_eq _ _ _ _

/-- Entry `o` of `segmentProduct`: the fold over the segment `o`. -/
theorem getElem_segmentProduct (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nInner))
    (o : Fin nOuter) :
    (segmentProduct L x)[o] = L.foldSegment o 0 fun acc j v => acc + v * x[j] := by
  rw [segmentProduct_eq, getElem_segmentProductFormula]

end CompressedLayout.Internal

universe v w

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w}
  {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] [Zero R] [Add R] [Mul R]

namespace CsrMatrix.Internal

/-- `A *ᵥ x`: the row kernel on the layout, `x` read as a `Tensor R (Fin nJ)` (no copy). -/
@[inline] def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  (CompressedLayout.Internal.segmentProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- Entry `i` of `A *ᵥ x`: the fold over the row `i`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (matVecMul A x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] := by
  rw [matVecMul, Tensor.getElem_reindex_of_fin', CompressedLayout.Internal.getElem_segmentProduct]
  simp only [Tensor.getElem_reindex_to_fin']

end CsrMatrix.Internal

namespace CscMatrix.Internal

/-- `x *ᵥ A`: the row kernel on the layout (a segment is a column), `x` read as a `Tensor R (Fin nI)` (no
copy). -/
@[inline] def vecMatMul (x : Tensor R I) (A : CscMatrix R I J) : Tensor R J :=
  (CompressedLayout.Internal.segmentProduct A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- Entry `j` of `x *ᵥ A`: the fold over the column `j`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : CscMatrix R I J) (j : J) :
    (vecMatMul x A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * x[(fromFin i : I)] := by
  rw [vecMatMul, Tensor.getElem_reindex_of_fin', CompressedLayout.Internal.getElem_segmentProduct]
  simp only [Tensor.getElem_reindex_to_fin']

end CscMatrix.Internal

end NumLean
