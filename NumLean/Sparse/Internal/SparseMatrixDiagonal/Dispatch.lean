module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.Compressed.Reindex
public import NumLean.Sparse.Internal.SparseMatrixDiagonal.KernelSpec

/-!
# `CompressedLayout.Internal.diagonal`: the dispatch of the diagonal kernel

`diagonal L` is the tensor whose entry `o` is `L.get o o`, for a square layout `L`. Its meaning is the cold
formula `diagonalFormula`, and its code is the two-input form of the template of
`Internal/IndexArray/Dispatch.lean` (as `segmentProduct`, `Internal/SparseMatrixProduct/RowDispatch.lean`):

* the outer `withStorage` on the pointers applies one call, `diagonalInner`, which takes the pointer store
  and its link; its `withStorage` on the indices applies one call, `diagonalArray`, at each of the 9 pairs of
  storages. The size rule of each array (`n + 1` for the pointers, `nnz` for the indices) is that of
  `withStorage`;
* `diagonalArray` runs the kernel (`Internal/SparseMatrixDiagonal/Kernel.lean`) and falls back to the formula
  where it gives `none` (a size does not fit a `USize`):
  `match diagonalKernel … with | some d => d | none => diagonalFormula L`. On the stores of `L` its `some`
  result is the formula (`getElem_diagonalKernel`), so each level is the formula (`diagonalArray_eq`,
  `diagonalInner_eq`, by `withStorage_eq`) and `getElem_diagonal` holds.

`CsrMatrix.Internal.diagonal` and `CscMatrix.Internal.diagonal` read the result as a `Tensor X I` (no copy).
-/

@[expose] public section

namespace NumLean

universe u v

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X] {n : Nat} {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The diagonal kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlx`);
the formula where the kernel gives `none`. -/
@[specialize] def diagonalArray (L : CompressedLayout X n n) (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (hx : size sx = L.pattern.nnz) : Tensor X (Fin n) :=
  match diagonalKernel sp hp sx hx L.values with
  | some d => d
  | none => diagonalFormula L

/-- On the stores of `L`, `diagonalArray` is the formula. -/
theorem diagonalArray_eq (L : CompressedLayout X n n) (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    diagonalArray L sp hp sx hx = diagonalFormula L := by
  unfold diagonalArray
  split
  · rename_i d hd
    exact Tensor.ext fun o => by
      rw [getElem_diagonalKernel L hlp hlx hd o, diagonalFormula, Tensor.getElem_ofFn]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `diagonalArray`. -/
@[specialize] def diagonalInner (L : CompressedLayout X n n) (sp : Store ι) (hp : size sp = n + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) : Tensor X (Fin n) :=
  withStorage L.pattern.indices (fun _ => diagonalFormula L)
    (fun sx hx _ _ => diagonalArray L sp hp sx hx)
    (fun sx hx _ hlx => diagonalArray_eq L sp hp sx hx hlp hlx)

theorem diagonalInner_eq (L : CompressedLayout X n n) (sp : Store ι) (hp : size sp = n + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    diagonalInner L sp hp hlp = diagonalFormula L :=
  withStorage_eq _ _ _ _

/-- The tensor whose entry `o` is `L.get o o`: one match on the storage of the pointers, whose branch runs
the dispatch on the indices. The function passed to `withStorage` is one call. -/
@[inline] def diagonal (L : CompressedLayout X n n) : Tensor X (Fin n) :=
  withStorage L.pattern.pointers (fun _ => diagonalFormula L)
    (fun sp hp _ hlp => diagonalInner L sp hp hlp)
    (fun sp hp _ hlp => diagonalInner_eq L sp hp hlp)

/-- `diagonal` is its formula. -/
theorem diagonal_eq (L : CompressedLayout X n n) : diagonal L = diagonalFormula L :=
  withStorage_eq _ _ _ _

/-- Entry `o` of `diagonal`: the entry `L.get o o` of the layout. Exact for every `X`. -/
theorem getElem_diagonal (L : CompressedLayout X n n) (o : Fin n) : (diagonal L)[o] = L.get o o := by
  rw [diagonal_eq, diagonalFormula, Tensor.getElem_ofFn]

end CompressedLayout.Internal

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

namespace CsrMatrix.Internal

/-- The diagonal of `A`: the diagonal kernel on the layout, read as a `Tensor X I` (no copy). -/
@[inline] def diagonal (A : CsrMatrix X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal A.layout).reindex rfl

/-- Entry `i` of the diagonal of `A` is `A[(i, i)]`. -/
theorem getElem_diagonal (A : CsrMatrix X I I) (i : I) : (diagonal A)[i] = A[(i, i)] := by
  rw [diagonal, Tensor.getElem_reindex_of_fin', CompressedLayout.Internal.getElem_diagonal]
  rfl

end CsrMatrix.Internal

namespace CscMatrix.Internal

/-- The diagonal of `A`: the diagonal kernel on the layout (a segment is a column), read as a `Tensor X I`
(no copy). -/
@[inline] def diagonal (A : CscMatrix X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal A.layout).reindex rfl

/-- Entry `i` of the diagonal of `A` is `A[(i, i)]`. -/
theorem getElem_diagonal (A : CscMatrix X I I) (i : I) : (diagonal A)[i] = A[(i, i)] := by
  rw [diagonal, Tensor.getElem_reindex_of_fin', CompressedLayout.Internal.getElem_diagonal]
  rfl

end CscMatrix.Internal

end NumLean
