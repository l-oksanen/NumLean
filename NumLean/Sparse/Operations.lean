module

public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.SparseVector.PatternLemmas
public import NumLean.Sparse.Internal.Compressed.Dispatch
public import NumLean.Sparse.Internal.Diagonal.Dispatch
public import NumLean.Sparse.Internal.Submatrix.Formula
public import NumLean.Sparse.Internal.Submatrix.Dispatch
public import NumLean.Sparse.Internal.Symmetry.Dispatch
public import NumLean.Sparse.Internal.Symmetry.FoldLaws

/-!
# Operations on sparse matrices

Operations on `CsrMatrix X I J` and `CscMatrix X I J`, in four sections:

* **Conversions between CSR and CSC.** `CsrMatrix.transpose A : CscMatrix X J I` and `CscMatrix.transpose` are the
  same layout read the other way, no data moves; `CsrMatrix.toCsc` and `CscMatrix.toCsr` are the real conversions
  (`CompressedLayout.compressByInner`, at run time a counting sort by the other index); `CscMatrix.ofDense x` is
  `(CsrMatrix.ofDense x).toCsc`.
* **The diagonal.** `A.diagonal : Tensor X I` of a square matrix, and `diagonalImpl`, one bisection per row (per
  column for `CscMatrix`).
* **Submatrices.** `A.submatrix rows cols` by two selections (`SparseVector.Pattern`), its run-time body
  `submatrixImpl`, and the checked form `submatrix?` of `IndexArray`s.
* **Symmetry.** `IsSymmetric`, the check `isSymmetric` with its `Decidable` instance, the distance
  `symmetryDefect` from a symmetric matrix, and the run-time bodies `isSymmetricImpl` and `symmetryDefectImpl`.

The theorems are in `Sparse/OperationsLemmas.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`. The `@[csimp]`
lemmas that make compiled code run `diagonalImpl`, `submatrixImpl`, `isSymmetricImpl` and `symmetryDefectImpl`
stay here, in the `Proof obligations` blocks after their definitions.

The proof obligations kept here are the `@[csimp]` lemmas `Lemmas.diagonal_eq_diagonalImpl`,
`Lemmas.submatrix_eq_submatrixImpl`, `Lemmas.isSymmetric_eq_isSymmetricImpl` and
`Lemmas.symmetryDefect_eq_symmetryDefectImpl`, one for each of `CsrMatrix` and `CscMatrix`.
-/

@[expose] public section

namespace NumLean

universe u v w

/-! ## Conversions between CSR and CSC

`transpose` reinterprets the layout (`Lemmas.getElem_transpose`, `Lemmas.transpose_transpose`); `toCsc` and `toCsr`
move the entries (`Lemmas.toDense_toCsc`, `Lemmas.toDense_toCsr`). The COO tensor of a CSC matrix is the
`CooTensor.transpose` of that of its transpose (`CscMatrix.Lemmas.toCoo_eq_transpose`).
-/

section Convert

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CsrMatrix

/-- The transpose of a CSR matrix: the CSC matrix of the same layout, no data moved. -/
def transpose (A : CsrMatrix X I J) : CscMatrix X J I := ⟨A.layout⟩

/-- The same matrix in CSC layout: the entries compressed by the column index. A real conversion that
moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other index);
`transpose` is the free reinterpretation (`Lemmas.toDense_toCsc`). -/
def toCsc [Zero X] (A : CsrMatrix X I J) : CscMatrix X I J := ⟨A.layout.compressByInner⟩

end CsrMatrix

namespace CscMatrix

/-- The transpose of a CSC matrix: the CSR matrix of the same layout, no data moved. -/
def transpose (A : CscMatrix X I J) : CsrMatrix X J I := ⟨A.layout⟩

/-- The same matrix in CSR layout: the entries compressed by the row index. A real conversion that
moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other index);
`transpose` is the free reinterpretation (`Lemmas.toDense_toCsr`). -/
def toCsr [Zero X] (A : CscMatrix X I J) : CsrMatrix X I J := ⟨A.layout.compressByInner⟩

/-- The CSC matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`): `CsrMatrix.ofDense x`
converted to CSC. For `Float64` the entries `-0.0` are dropped and `NaN` is kept, as in
`SparseVector.ofDense` (`Lemmas.toDense_ofDense`). -/
def ofDense [Zero X] [BEq X] (x : X^[I, J]) : CscMatrix X I J := (CsrMatrix.ofDense x).toCsc

end CscMatrix

end Convert

/-! ## The diagonal

For a square matrix, `A.diagonal : Tensor X I` is the dense vector of the entries `A[i, i]`
(`Lemmas.getElem_diagonal`); an index with no stored diagonal entry has the entry `0`, so the entry type needs only
`Zero`. Compiled code runs `diagonalImpl` (`@[csimp]`), one bisection per row, `O(n log(row length))`, described in
`Internal/Diagonal/Dispatch.lean`.
-/

section Diagonal

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

namespace CsrMatrix

/-- The diagonal of `A`: entry `i` is `A[i, i]` (`Lemmas.getElem_diagonal`), `0` if the diagonal entry is not
stored. Compiled code runs `diagonalImpl`, one search per row, `O(nI * log(row length))`. -/
def diagonal (A : CsrMatrix X I I) : Tensor X I := Tensor.ofFn fun i => A[i, i]

/-- The run-time body of `diagonal` (`Lemmas.diagonal_eq_diagonalImpl`): the diagonal kernel on the layout, read
as a `Tensor X I` (no copy). -/
@[inline] def diagonalImpl (A : CsrMatrix X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal A.layout).reindex rfl

/-! ### Proof obligations

The kernel computes the entries `A[i, i]`. -/

/-- Compiled code runs `diagonal` as `diagonalImpl`. -/
@[csimp] theorem Lemmas.diagonal_eq_diagonalImpl : @diagonal = @diagonalImpl := by
  funext X I Ks K nX nI _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun i => ?_
  rw [diagonal, diagonalImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_diagonal]
  rfl

attribute [irreducible] diagonal

end CsrMatrix

namespace CscMatrix

/-- The diagonal of `A`: entry `i` is `A[i, i]` (`Lemmas.getElem_diagonal`), `0` if the diagonal entry is not
stored. Compiled code runs `diagonalImpl`, one search per column, `O(nI * log(column length))`. -/
def diagonal (A : CscMatrix X I I) : Tensor X I := Tensor.ofFn fun i => A[i, i]

/-- The run-time body of `diagonal` (`Lemmas.diagonal_eq_diagonalImpl`): the diagonal kernel on the layout (a
segment is a column), read as a `Tensor X I` (no copy). -/
@[inline] def diagonalImpl (A : CscMatrix X I I) : Tensor X I :=
  (CompressedLayout.Internal.diagonal A.layout).reindex rfl

/-! ### Proof obligations

The kernel computes the entries `A[i, i]`. -/

/-- Compiled code runs `diagonal` as `diagonalImpl`. -/
@[csimp] theorem Lemmas.diagonal_eq_diagonalImpl : @diagonal = @diagonalImpl := by
  funext X I Ks K nX nI _ _ _ _ _ A
  refine Tensor.Lemmas.ext fun i => ?_
  rw [diagonal, diagonalImpl, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_reindex_of_fin,
    CompressedLayout.Internal.getElem_diagonal]
  rfl

attribute [irreducible] diagonal

end CscMatrix

end Diagonal

/-! ## Submatrices

`A.submatrix rows cols` is the matrix of the rows `rows[i]` and the columns `cols[j]` of `A`, for selections that
are `SparseVector.Pattern`s, so rows and columns keep their order and are not repeated; the values are moved, not
computed (`Lemmas.getElem_submatrix`). The checked form `A.submatrix? rows cols` takes `IndexArray`s and gives
`none` unless they are patterns. `CscMatrix.submatrix` is the CSR one through `transpose`
(`Lemmas.transpose_submatrix`). The definition is the formula; compiled code runs `submatrixImpl` (`@[csimp]`), the
kernel of `Internal/Submatrix/`, described in `Dispatch.lean`.
-/

section Submatrix

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ]
  [Zero X]

namespace CsrMatrix

variable (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`Lemmas.getElem_submatrix`), in their order. The formula:
the linear positions `r` of `Fin (rows.nnz * cols.nnz)` whose entry `A.pattern.find rows[r.divNat] cols[r.modNat]`
is stored (`SparseVector.Pattern.filter`), as the linear pattern of the result (`CompressedLayout.ofLinear`), with
the values `A.layout.get rows[r.divNat] cols[r.modNat]`, moved and never added. Compiled code runs `submatrixImpl`,
`O(nJ + rows.nnz + stored entries of the selected rows)`. -/
def submatrix : CsrMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  let kept := SparseVector.Pattern.filter (rows.nnz * cols.nnz) fun r =>
    (A.pattern.find rows[r.divNat] (cols[r.modNat]).1).isSome
  ⟨CompressedLayout.ofLinear kept (Tensor.ofFn fun j =>
    let r := kept[j]
    A.layout.get rows[r.divNat] cols[r.modNat])⟩

/-- The run-time body of `submatrix` (`Lemmas.submatrix_eq_submatrixImpl`): the submatrix kernel on the layout, the
segments being the rows. -/
@[inline] def submatrixImpl : CsrMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  ⟨CompressedLayout.Internal.submatrix A.layout rows cols⟩

/-- The submatrix of the arrays `rows` and `cols` if they are patterns, `none` otherwise: the test of
`SparseVector.Pattern.mk?` (sorted and bounded), on both (`Lemmas.submatrix?_eq_some`). -/
def submatrix? {k l : Nat} (rows : IndexArray k) (cols : IndexArray l) :
    Option (CsrMatrix X (Fin k) (Fin l)) :=
  match SparseVector.Pattern.mk? (n := nI) rows, SparseVector.Pattern.mk? (n := nJ) cols with
  | some r, some c =>
    if hr : r.nnz = k then if hc : c.nnz = l then some (hr ▸ hc ▸ A.submatrix r c) else none else none
  | _, _ => none

end CsrMatrix

namespace CscMatrix

variable (A : CscMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The rows `rows[i]` and the columns `cols[j]` of `A` (`Lemmas.getElem_submatrix`), in their order. The formula,
as for `CsrMatrix.submatrix` with the segments being the columns: the linear positions `r` of
`Fin (cols.nnz * rows.nnz)` whose entry `A.pattern.find cols[r.divNat] rows[r.modNat]` is stored, as the linear
pattern of the result, with the values `A.layout.get cols[r.divNat] rows[r.modNat]`. Compiled code runs
`submatrixImpl`, `O(nI + cols.nnz + stored entries of the selected columns)`. -/
def submatrix : CscMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  let kept := SparseVector.Pattern.filter (cols.nnz * rows.nnz) fun r =>
    (A.pattern.find cols[r.divNat] (rows[r.modNat]).1).isSome
  ⟨CompressedLayout.ofLinear kept (Tensor.ofFn fun j =>
    let r := kept[j]
    A.layout.get cols[r.divNat] rows[r.modNat])⟩

/-- The run-time body of `submatrix` (`Lemmas.submatrix_eq_submatrixImpl`): the submatrix kernel on the layout, the
segments being the columns. -/
@[inline] def submatrixImpl : CscMatrix X (Fin rows.nnz) (Fin cols.nnz) :=
  ⟨CompressedLayout.Internal.submatrix A.layout cols rows⟩

/-- The submatrix of the arrays `rows` and `cols` if they are patterns, `none` otherwise: the test of
`SparseVector.Pattern.mk?` (sorted and bounded), on both (`Lemmas.submatrix?_eq_some`). -/
def submatrix? {k l : Nat} (rows : IndexArray k) (cols : IndexArray l) :
    Option (CscMatrix X (Fin k) (Fin l)) :=
  match SparseVector.Pattern.mk? (n := nI) rows, SparseVector.Pattern.mk? (n := nJ) cols with
  | some r, some c =>
    if hr : r.nnz = k then if hc : c.nnz = l then some (hr ▸ hc ▸ A.submatrix r c) else none else none
  | _, _ => none

end CscMatrix

/-! ### Proof obligations

The kernel computes the formula. -/

namespace CsrMatrix

/-- Compiled code runs `submatrix` as `submatrixImpl`. -/
@[csimp] theorem Lemmas.submatrix_eq_submatrixImpl : @submatrix = @submatrixImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A rows cols
  unfold submatrix submatrixImpl
  rw [CompressedLayout.Internal.submatrix_eq, CompressedLayout.Internal.submatrixFormula_eq]

end CsrMatrix

namespace CscMatrix

/-- Compiled code runs `submatrix` as `submatrixImpl`. -/
@[csimp] theorem Lemmas.submatrix_eq_submatrixImpl : @submatrix = @submatrixImpl := by
  funext X I J Ks K nX nI nJ _ _ _ _ _ _ A rows cols
  unfold submatrix submatrixImpl
  rw [CompressedLayout.Internal.submatrix_eq, CompressedLayout.Internal.submatrixFormula_eq]

end CscMatrix

end Submatrix

/-! ## Symmetry

For a square matrix with scalar entries `R`: `A.IsSymmetric` is `∀ i j, A[i, j] = A[j, i]`, decided by the check
`A.isSymmetric : Bool` (`Lemmas.isSymmetric_eq_true_iff`, for a lawful `==`); `A.symmetryDefect : R` is the distance
from a symmetric matrix, the sup norm of `A[i, j] - A[j, i]` at exact real scalars
(`Lemmas.symmetryDefect_eq_norm`). Both are folds over the stored entries, each compared with its mirror
(`Lemmas.isSymmetric_eq_foldStored`, `Lemmas.symmetryDefect_eq_foldStored`); compiled code runs `isSymmetricImpl`
and `symmetryDefectImpl` (`@[csimp]`). A matrix of blocks is symmetric when its expansion `expandBlocks` is.
-/

section Symmetry

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]

namespace CsrMatrix

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : CsrMatrix R I I) : Prop := ∀ i j : I, A[i, j] = A[j, i]

/-- The check that `A` is symmetric: every stored value `v` at the row `i` and the column `j` equals the entry
`A[j, i]` across the diagonal, with `==`. For a lawful `==` it is `true` iff `A.IsSymmetric`
(`Lemmas.isSymmetric_eq_true_iff`); at floats it is this fold (`Lemmas.isSymmetric_eq_foldStored`). Compiled code
runs `isSymmetricImpl`, one search per stored entry. -/
def isSymmetric [BEq R] (A : CsrMatrix R I I) : Bool :=
  A.layout.foldStored true fun acc i j v => acc && v == A[(fromFin j : I), (fromFin i : I)]

/-- The run-time body of `isSymmetric` (`Lemmas.isSymmetric_eq_isSymmetricImpl`): `mirrorFold` of the layout. -/
@[inline] def isSymmetricImpl [BEq R] (A : CsrMatrix R I I) : Bool :=
  CompressedLayout.Internal.mirrorFold A.layout true fun acc v w => acc && v == w

/-! ### Proof obligations

The kernel computes the fold. -/

/-- Compiled code runs `isSymmetric` as `isSymmetricImpl`. -/
@[csimp] theorem Lemmas.isSymmetric_eq_isSymmetricImpl : @isSymmetric = @isSymmetricImpl := by
  funext R Rs _ _ I nI _ _ _ A
  unfold isSymmetric isSymmetricImpl
  rw [CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CsrMatrix.Lemmas.getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

/-- Symmetry is decided by the check `isSymmetric` (`Lemmas.isSymmetric_eq_true_iff`). -/
instance [BEq R] [LawfulBEq R] (A : CsrMatrix R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff (A.isSymmetric = true) (Internal.foldStored_mirror_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[j, i]|` over the stored values `v` at the entries `(i, j)`, from `0`. At exact real scalars
it is the sup norm of `A[i, j] - A[j, i]` over all pairs (`Lemmas.symmetryDefect_eq_norm`); at floats it is this
fold (`Lemmas.symmetryDefect_eq_foldStored`). Compiled code runs `symmetryDefectImpl`, one search per stored
entry. -/
def symmetryDefect (A : CsrMatrix R I I) : R :=
  A.layout.foldStored 0 fun acc i j v =>
    ROps.max acc (ROps.abs (v - A[(fromFin j : I), (fromFin i : I)]))

/-- The run-time body of `symmetryDefect` (`Lemmas.symmetryDefect_eq_symmetryDefectImpl`): `mirrorFold` of the
layout. -/
@[inline] def symmetryDefectImpl (A : CsrMatrix R I I) : R :=
  CompressedLayout.Internal.mirrorFold A.layout 0 fun acc v w => ROps.max acc (ROps.abs (v - w))

/-! ### Proof obligations

The kernel computes the fold. -/

/-- Compiled code runs `symmetryDefect` as `symmetryDefectImpl`. -/
@[csimp] theorem Lemmas.symmetryDefect_eq_symmetryDefectImpl :
    @symmetryDefect = @symmetryDefectImpl := by
  funext R Rs _ _ I nI _ _ A
  unfold symmetryDefect symmetryDefectImpl
  rw [CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CsrMatrix.Lemmas.getElem_eq_get, CsrMatrix.get, IndexType.toFin_fromFin]

attribute [irreducible] symmetryDefect

end Defect

end CsrMatrix

namespace CscMatrix

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : CscMatrix R I I) : Prop := ∀ i j : I, A[i, j] = A[j, i]

/-- The check that `A` is symmetric: every stored value `v` at the column `o` and the row `n` (the entry `A[n, o]`)
equals the entry `A[o, n]` across the diagonal, with `==`. For a lawful `==` it is `true` iff `A.IsSymmetric`
(`Lemmas.isSymmetric_eq_true_iff`); at floats it is this fold (`Lemmas.isSymmetric_eq_foldStored`). Compiled code
runs `isSymmetricImpl`, one search per stored entry. -/
def isSymmetric [BEq R] (A : CscMatrix R I I) : Bool :=
  A.layout.foldStored true fun acc o n v => acc && v == A[(fromFin o : I), (fromFin n : I)]

/-- The run-time body of `isSymmetric` (`Lemmas.isSymmetric_eq_isSymmetricImpl`): `mirrorFold` of the layout. -/
@[inline] def isSymmetricImpl [BEq R] (A : CscMatrix R I I) : Bool :=
  CompressedLayout.Internal.mirrorFold A.layout true fun acc v w => acc && v == w

/-! ### Proof obligations

The kernel computes the fold. -/

/-- Compiled code runs `isSymmetric` as `isSymmetricImpl`. -/
@[csimp] theorem Lemmas.isSymmetric_eq_isSymmetricImpl : @isSymmetric = @isSymmetricImpl := by
  funext R Rs _ _ I nI _ _ _ A
  unfold isSymmetric isSymmetricImpl
  rw [CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CscMatrix.Lemmas.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

/-- Symmetry is decided by the check `isSymmetric` (`Lemmas.isSymmetric_eq_true_iff`). -/
instance [BEq R] [LawfulBEq R] (A : CscMatrix R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff (A.isSymmetric = true) (Internal.foldStored_mirror_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[o, n]|` over the stored values `v` at the entries `(n, o)`, from `0`. At exact real scalars
it is the sup norm of `A[i, j] - A[j, i]` over all pairs (`Lemmas.symmetryDefect_eq_norm`); at floats it is this
fold (`Lemmas.symmetryDefect_eq_foldStored`). Compiled code runs `symmetryDefectImpl`, one search per stored
entry. -/
def symmetryDefect (A : CscMatrix R I I) : R :=
  A.layout.foldStored 0 fun acc o n v =>
    ROps.max acc (ROps.abs (v - A[(fromFin o : I), (fromFin n : I)]))

/-- The run-time body of `symmetryDefect` (`Lemmas.symmetryDefect_eq_symmetryDefectImpl`): `mirrorFold` of the
layout. -/
@[inline] def symmetryDefectImpl (A : CscMatrix R I I) : R :=
  CompressedLayout.Internal.mirrorFold A.layout 0 fun acc v w => ROps.max acc (ROps.abs (v - w))

/-! ### Proof obligations

The kernel computes the fold. -/

/-- Compiled code runs `symmetryDefect` as `symmetryDefectImpl`. -/
@[csimp] theorem Lemmas.symmetryDefect_eq_symmetryDefectImpl :
    @symmetryDefect = @symmetryDefectImpl := by
  funext R Rs _ _ I nI _ _ A
  unfold symmetryDefect symmetryDefectImpl
  rw [CompressedLayout.Internal.mirrorFold_eq, CompressedLayout.Internal.mirrorFoldFormula]
  simp only [CscMatrix.Lemmas.getElem_eq_get, CscMatrix.get, IndexType.toFin_fromFin]

attribute [irreducible] symmetryDefect

end Defect

end CscMatrix

end Symmetry

end NumLean
