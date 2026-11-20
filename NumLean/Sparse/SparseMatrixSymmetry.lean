module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Dispatch
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Spec

/-!
# Symmetry of a square sparse matrix

For a square `CsrMatrix R I I` or `CscMatrix R I I` with scalar entries `R`:

* `A.IsSymmetric` is the proposition `∀ i j, A[i, j] = A[j, i]`;
* `A.isSymmetric : Bool` is the check that runs: every stored value equals the entry across the diagonal
  (`Lemmas.isSymmetric_eq_foldStored`); for a lawful `==` it is `true` exactly when `A.IsSymmetric`
  (`Lemmas.isSymmetric_eq_true_iff`), which makes `A.IsSymmetric` decidable;
* `A.symmetryDefect : R` is the largest `|A[i, j] - A[j, i]|` over the stored entries `(i, j)`, from `0`
  (`Lemmas.symmetryDefect_eq`); `A.symmetryDefect ≤ tol` is the tolerance check of SciLeanFEM's `CSR.isSymmetric tol`.

Symmetry is entrywise, for scalar entries; a matrix of blocks is symmetric when its expansion `expandBlocks` is,
which is not what these checks say about the blocks. The checks are folds over the stored entries in stored order
and the theorems state exactly that fold, for every `R`, floats included: an entry whose mirror is not stored is
compared with `0`, `isSymmetric` compares with `==` (so a `NaN` gives `false`, `-0.0 == 0.0` is `true`), and
`symmetryDefect` follows `ROps.max` and `ROps.abs`. Compiled code runs `isSymmetricImpl` and `symmetryDefectImpl`
(`@[csimp]`), one search per stored entry, `O(nnz log(row length))`, described in
`Internal/SparseMatrixSymmetry/Dispatch.lean`.
-/

@[expose] public section

namespace NumLean

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]

namespace CsrMatrix

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : CsrMatrix R I I) : Prop := ∀ i j : I, A[i, j] = A[j, i]

/-- The check that `A` is symmetric: every stored value `v` at the row `i` and the column `j` equals the entry
`A[j, i]` across the diagonal, with `==` (`Lemmas.isSymmetric_eq_true_iff`). Compiled code runs `isSymmetricImpl`,
one search per stored entry. -/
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

/-- The fold of `isSymmetric`: the stored value `v` at the row `i` and the column `j`, with the entry `A[j, i]`
across the diagonal. -/
theorem Lemmas.isSymmetric_eq_foldStored [BEq R] (A : CsrMatrix R I I) :
    A.isSymmetric = A.layout.foldStored true fun acc i j v => acc && v == A[(fromFin j : I), (fromFin i : I)] :=
  rfl

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem Lemmas.isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : CsrMatrix R I I) :
    A.isSymmetric = true ↔ A.IsSymmetric := by
  rw [Lemmas.isSymmetric_eq_foldStored]
  exact Internal.foldStored_mirror_iff A

/-- Symmetry is decided by the check `isSymmetric`. -/
instance [BEq R] [LawfulBEq R] (A : CsrMatrix R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff _ (Lemmas.isSymmetric_eq_true_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[j, i]|` over the stored values `v` at the entries `(i, j)`, from `0`: the distance of `A`
from a symmetric matrix on its stored entries. Compiled code runs `symmetryDefectImpl`, one search per stored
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

/-- The fold of `symmetryDefect`: the stored value `v` at the row `i` and the column `j`, with the entry
`A[j, i]` across the diagonal. -/
theorem Lemmas.symmetryDefect_eq (A : CsrMatrix R I I) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc i j v =>
      ROps.max acc (ROps.abs (v - A[(fromFin j : I), (fromFin i : I)])) :=
  rfl

attribute [irreducible] symmetryDefect

end Defect

end CsrMatrix

namespace CscMatrix

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : CscMatrix R I I) : Prop := ∀ i j : I, A[i, j] = A[j, i]

/-- The check that `A` is symmetric: every stored value `v` at the column `o` and the row `n` (the entry `A[n, o]`) equals
the entry `A[o, n]` across the diagonal, with `==` (`Lemmas.isSymmetric_eq_true_iff`). Compiled code runs `isSymmetricImpl`,
one search per stored entry. -/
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

/-- The fold of `isSymmetric`, over the columns: the stored value `v` at the column `o` and the row `n`, that is the
entry `A[n, o]`, with the entry `A[o, n]` across the diagonal. -/
theorem Lemmas.isSymmetric_eq_foldStored [BEq R] (A : CscMatrix R I I) :
    A.isSymmetric = A.layout.foldStored true fun acc o n v => acc && v == A[(fromFin o : I), (fromFin n : I)] :=
  rfl

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem Lemmas.isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : CscMatrix R I I) :
    A.isSymmetric = true ↔ A.IsSymmetric := by
  rw [Lemmas.isSymmetric_eq_foldStored]
  exact Internal.foldStored_mirror_iff A

/-- Symmetry is decided by the check `isSymmetric`. -/
instance [BEq R] [LawfulBEq R] (A : CscMatrix R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff _ (Lemmas.isSymmetric_eq_true_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[o, n]|` over the stored values `v` at the entries `(n, o)`, from `0`: the distance of `A`
from a symmetric matrix on its stored entries. Compiled code runs `symmetryDefectImpl`, one search per stored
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

/-- The fold of `symmetryDefect`, over the columns: the stored value `v` at the column `o` and the row `n`, that is
the entry `A[n, o]`, with the entry `A[o, n]` across the diagonal. -/
theorem Lemmas.symmetryDefect_eq (A : CscMatrix R I I) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc o n v =>
      ROps.max acc (ROps.abs (v - A[(fromFin o : I), (fromFin n : I)])) :=
  rfl

attribute [irreducible] symmetryDefect

end Defect

end CscMatrix

end NumLean
