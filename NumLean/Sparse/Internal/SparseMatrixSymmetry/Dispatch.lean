module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.KernelsSpec
public import NumLean.Sparse.CscMatrixLemmas

/-!
# `CompressedLayout.Internal.mirrorFold`: the dispatch of the mirrored-entry fold

`mirrorFold L init f` folds `f acc v w` over the stored entries of the square layout `L`, segment by segment
and in stored order, with `v` the stored value at `(o, j)` and `w` the entry `L.get j o` across the diagonal.
Its meaning is the cold formula `mirrorFoldFormula` (`L.foldStored init fun acc o j v => f acc v (L.get j o)`),
and its code is the two-input form of the template of `Storage/Internal/IndexArray/Dispatch.lean`
(`segmentProduct`, `Internal/SparseMatrixProduct/RowDispatch.lean`):

* the outer `withStorage` on the pointers applies one call, `mirrorFoldInner`, which takes the pointer store
  and its link; its `withStorage` on the indices applies one call, `mirrorFoldArray`, at each of the 9 pairs
  of storages. The size rule of each array (`n + 1` for the pointers, `nnz` for the indices) is that of
  `withStorage`;
* `mirrorFoldArray` runs the kernel (`Internal/SparseMatrixSymmetry/Kernels.lean`) and falls back to the
  formula where it gives `none` (`n + 1` or `nnz` does not fit a `USize`). The bound of the indices that the
  kernel needs comes from `L.pattern.bounded` through the link of the store. On the stores of `L` its `some`
  result is the formula (`mirrorFoldKernel_eq`), so each level is the formula (`mirrorFoldArray_eq`,
  `mirrorFoldInner_eq`, by `withStorage_eq`) and `mirrorFold_eq` holds.

`CsrMatrix.isSymmetric` and `CsrMatrix.symmetryDefect` (and the same for `CscMatrix`) are `mirrorFold` of the
layout with the combining function of the check; their folds are the theorems `isSymmetric_eq_foldStored` and
`symmetryDefect_eq` of `SparseMatrixSymmetry.lean`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] {n : Nat} {Y : Type}
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The meaning of `mirrorFold`: `f acc v w` over the stored entries, `v` at `(o, j)` and `w = L.get j o`. The
cold branch of the size rules and the fallback of the kernel. It is `@[specialize]` as well as `@[noinline]`:
the function `f` is inlined into its copy at each call, so the cold branch passes no closure and applies none. -/
@[noinline, specialize] def mirrorFoldFormula (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y) : Y :=
  L.foldStored init fun acc o j v => f acc v (L.get j o)

/-- The kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlx`); the
formula where the kernel gives `none`. -/
@[specialize] def mirrorFoldArray (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) : Y :=
  match mirrorFoldKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) L.values init f with
  | some y => y
  | none => mirrorFoldFormula L init f

/-- On the stores of `L`, `mirrorFoldArray` is the formula. -/
theorem mirrorFoldArray_eq (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    mirrorFoldArray L init f sp hp sx hx hlx = mirrorFoldFormula L init f := by
  unfold mirrorFoldArray
  split
  · rename_i y hy
    exact mirrorFoldKernel_eq L hlp hlx _ init f hy
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `mirrorFoldArray`. -/
@[specialize] def mirrorFoldInner (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) : Y :=
  withStorage L.pattern.indices (fun _ => mirrorFoldFormula L init f)
    (fun sx hx _ hlx => mirrorFoldArray L init f sp hp sx hx hlx)
    (fun sx hx _ hlx => mirrorFoldArray_eq L init f sp hp sx hx hlp hlx)

theorem mirrorFoldInner_eq (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    mirrorFoldInner L init f sp hp hlp = mirrorFoldFormula L init f :=
  withStorage_eq _ _ _ _

/-- The fold of `f acc v w` over the stored entries of `L`, `v` at `(o, j)` and `w = L.get j o`: one match on
the storage of the pointers, whose branch runs the dispatch on the indices. The function passed to
`withStorage` is one call. -/
@[inline] def mirrorFold (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y) : Y :=
  withStorage L.pattern.pointers (fun _ => mirrorFoldFormula L init f)
    (fun sp hp _ hlp => mirrorFoldInner L init f sp hp hlp)
    (fun sp hp _ hlp => mirrorFoldInner_eq L init f sp hp hlp)

/-- `mirrorFold` is its formula. -/
theorem mirrorFold_eq (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y) :
    mirrorFold L init f = mirrorFoldFormula L init f :=
  withStorage_eq _ _ _ _

end CompressedLayout.Internal

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]

namespace CsrMatrix.Internal

section Check

variable [Zero R] [BEq R]

/-- `true` if every stored value equals the entry across the diagonal: `mirrorFold` of the layout. -/
@[inline] def isSymmetric (A : CsrMatrix R I I) : Bool :=
  CompressedLayout.Internal.mirrorFold A.layout true fun acc v w => acc && v == w

/-- The fold of `isSymmetric`: the stored entry at the row `i` and the column `j` against `A[(j, i)]`. -/
theorem isSymmetric_eq_foldStored (A : CsrMatrix R I I) :
    isSymmetric A = A.layout.foldStored true fun acc i j v => acc && v == A[((fromFin j : I), (fromFin i : I))] := by
  rw [isSymmetric, CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CsrMatrix.Lemmas.getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

end Check

section Defect

variable [ROps R]

/-- The largest `|v - w|` over the stored values `v`, `w` the entry across the diagonal, from `0`: `mirrorFold`
of the layout. -/
@[inline] def symmetryDefect (A : CsrMatrix R I I) : R :=
  CompressedLayout.Internal.mirrorFold A.layout 0 fun acc v w => ROps.max acc (ROps.abs (v - w))

/-- The fold of `symmetryDefect`: the stored entry at the row `i` and the column `j` against `A[(j, i)]`. -/
theorem symmetryDefect_eq (A : CsrMatrix R I I) :
    symmetryDefect A = A.layout.foldStored 0 fun acc i j v =>
      ROps.max acc (ROps.abs (v - A[((fromFin j : I), (fromFin i : I))])) := by
  rw [symmetryDefect, CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CsrMatrix.Lemmas.getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

end Defect

end CsrMatrix.Internal

namespace CscMatrix.Internal

section Check

variable [Zero R] [BEq R]

/-- `true` if every stored value equals the entry across the diagonal: `mirrorFold` of the layout (a segment
is a column). -/
@[inline] def isSymmetric (A : CscMatrix R I I) : Bool :=
  CompressedLayout.Internal.mirrorFold A.layout true fun acc v w => acc && v == w

/-- The fold of `isSymmetric`: the stored entry at the column `o` and the row `n` against `A[(o, n)]`. -/
theorem isSymmetric_eq_foldStored (A : CscMatrix R I I) :
    isSymmetric A = A.layout.foldStored true fun acc o n v => acc && v == A[((fromFin o : I), (fromFin n : I))] := by
  rw [isSymmetric, CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CscMatrix.Lemmas.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

end Check

section Defect

variable [ROps R]

/-- The largest `|v - w|` over the stored values `v`, `w` the entry across the diagonal, from `0`: `mirrorFold`
of the layout (a segment is a column). -/
@[inline] def symmetryDefect (A : CscMatrix R I I) : R :=
  CompressedLayout.Internal.mirrorFold A.layout 0 fun acc v w => ROps.max acc (ROps.abs (v - w))

/-- The fold of `symmetryDefect`: the stored entry at the column `o` and the row `n` against `A[(o, n)]`. -/
theorem symmetryDefect_eq (A : CscMatrix R I I) :
    symmetryDefect A = A.layout.foldStored 0 fun acc o n v =>
      ROps.max acc (ROps.abs (v - A[((fromFin o : I), (fromFin n : I))])) := by
  rw [symmetryDefect, CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CscMatrix.Lemmas.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

end Defect

end CscMatrix.Internal

end NumLean
