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
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Dispatch
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Spec

/-!
# Symmetry of a square sparse matrix

For a square `CsrMatrix R I I` or `CscMatrix R I I` with scalar entries `R`:

* `A.IsSymmetric` is the proposition `∀ i j, A[(i, j)] = A[(j, i)]`;
* `A.isSymmetric : Bool` is the check that runs: every stored value equals the entry across the diagonal
  (`isSymmetric_eq_foldStored`); for a lawful `==` it is `true` exactly when `A.IsSymmetric`
  (`isSymmetric_eq_true_iff`), which makes `A.IsSymmetric` decidable;
* `A.symmetryDefect : R` is the largest `|A[(i, j)] - A[(j, i)]|` over the stored entries `(i, j)`, from `0`
  (`symmetryDefect_eq`). `A.symmetryDefect ≤ tol` is the tolerance check that SciLeanFEM's
  `CSR.isSymmetric tol` makes.

## Scalar entries only

Symmetry is entrywise, for scalar entries. A matrix of blocks (`CsrMatrix (SmallTensor R h(m, n)) …`) is
symmetric when its expansion `expandBlocks` is, which is not what these checks say about the blocks; it is out
of scope here.

## What it costs

One search per stored entry: the stored value at `(i, j)` is compared with the entry at `(j, i)`, found by
bisection in the sorted indices of the segment `j` (`CompressedPattern.Internal.searchSegment`), so the cost is
`O(nnz log(row length))`, with no `n × n` dense matrix and no transpose. The index widths are chosen once per
call (`CompressedLayout.Internal.mirrorFold`); where a size does not fit a machine word, the cold formula
`foldStored` with `CompressedLayout.get` runs.

## Exactness and floats

The checks are folds over the stored entries, in stored order (segment by segment), and the theorems state
exactly that fold, for every `R`; there are no identities about the order of floating point operations.

* A stored entry whose mirror is not stored is compared with `0`: `isSymmetric` is `false` unless it is `0`,
  and `symmetryDefect` takes `|v - 0|`.
* `isSymmetric` compares with `==`, so at floats an entry that is `NaN` gives `false` (`NaN == NaN` is
  `false`), and `-0.0 == 0.0` is `true`. A `NaN` in `symmetryDefect` follows `ROps.max` and `ROps.abs`.
* `symmetryDefect` is the check for noisy data: the `Bool` check demands equal entries, the defect lets the
  caller choose the tolerance.

The kernel is `Internal/SparseMatrixSymmetry/Kernels.lean` (specification in `Internal/SparseMatrixSymmetry/KernelsSpec.lean`) and the
dispatch over the storages of the pointers and of the indices is `Internal/SparseMatrixSymmetry/Dispatch.lean`.
-/

@[expose] public section

namespace NumLean

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]

namespace CsrMatrix

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : CsrMatrix R I I) : Prop := ∀ i j : I, A[(i, j)] = A[(j, i)]

/-- The check that `A` is symmetric: every stored value equals the entry across the diagonal, with `==`. One
search per stored entry (`Internal.isSymmetric`), `O(nnz log(row length))`. -/
@[inline] def isSymmetric [BEq R] (A : CsrMatrix R I I) : Bool := Internal.isSymmetric A

/-- The fold of `isSymmetric`: the stored value `v` at the row `i` and the column `j`, with the entry `A[(j, i)]`
across the diagonal. -/
theorem isSymmetric_eq_foldStored [BEq R] (A : CsrMatrix R I I) :
    A.isSymmetric = A.layout.foldStored true fun acc i j v => acc && v == A[((fromFin j : I), (fromFin i : I))] :=
  Internal.isSymmetric_eq_foldStored A

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : CsrMatrix R I I) : A.isSymmetric = true ↔ A.IsSymmetric := by
  rw [isSymmetric_eq_foldStored]
  exact Internal.foldStored_mirror_iff A

/-- Symmetry is decided by the check `isSymmetric`. -/
instance [BEq R] [LawfulBEq R] (A : CsrMatrix R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff _ (isSymmetric_eq_true_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[(j, i)]|` over the stored values `v` at the entries `(i, j)`, from `0`: the distance of `A`
from a symmetric matrix on its stored entries. One search per stored entry (`Internal.symmetryDefect`),
`O(nnz log(row length))`. -/
@[inline] def symmetryDefect (A : CsrMatrix R I I) : R := Internal.symmetryDefect A

/-- The fold of `symmetryDefect`: the stored value `v` at the row `i` and the column `j`, with the entry
`A[(j, i)]` across the diagonal. -/
theorem symmetryDefect_eq (A : CsrMatrix R I I) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc i j v =>
      ROps.max acc (ROps.abs (v - A[((fromFin j : I), (fromFin i : I))])) :=
  Internal.symmetryDefect_eq A

attribute [irreducible] symmetryDefect

end Defect

end CsrMatrix

namespace CscMatrix

section Check

variable [Zero R]

/-- `A` is symmetric: the entry `(i, j)` is the entry `(j, i)`, for every `i` and `j` (not stored entries are `0`). -/
def IsSymmetric (A : CscMatrix R I I) : Prop := ∀ i j : I, A[(i, j)] = A[(j, i)]

/-- The check that `A` is symmetric: every stored value equals the entry across the diagonal, with `==`. One
search per stored entry (`Internal.isSymmetric`), `O(nnz log(column length))`. -/
@[inline] def isSymmetric [BEq R] (A : CscMatrix R I I) : Bool := Internal.isSymmetric A

/-- The fold of `isSymmetric`, over the columns: the stored value `v` at the column `o` and the row `n`, that is
the entry `A[(n, o)]`, with the entry `A[(o, n)]` across the diagonal. -/
theorem isSymmetric_eq_foldStored [BEq R] (A : CscMatrix R I I) :
    A.isSymmetric = A.layout.foldStored true fun acc o n v => acc && v == A[((fromFin o : I), (fromFin n : I))] :=
  Internal.isSymmetric_eq_foldStored A

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : CscMatrix R I I) : A.isSymmetric = true ↔ A.IsSymmetric := by
  rw [isSymmetric_eq_foldStored]
  exact Internal.foldStored_mirror_iff A

/-- Symmetry is decided by the check `isSymmetric`. -/
instance [BEq R] [LawfulBEq R] (A : CscMatrix R I I) : Decidable A.IsSymmetric :=
  decidable_of_iff _ (isSymmetric_eq_true_iff A)

attribute [irreducible] isSymmetric

end Check

section Defect

variable [ROps R]

/-- The largest `|v - A[(o, n)]|` over the stored values `v` at the entries `(n, o)`, from `0`: the distance of `A`
from a symmetric matrix on its stored entries. One search per stored entry (`Internal.symmetryDefect`),
`O(nnz log(column length))`. -/
@[inline] def symmetryDefect (A : CscMatrix R I I) : R := Internal.symmetryDefect A

/-- The fold of `symmetryDefect`, over the columns: the stored value `v` at the column `o` and the row `n`, that
is the entry `A[(n, o)]`, with the entry `A[(o, n)]` across the diagonal. -/
theorem symmetryDefect_eq (A : CscMatrix R I I) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc o n v =>
      ROps.max acc (ROps.abs (v - A[((fromFin o : I), (fromFin n : I))])) :=
  Internal.symmetryDefect_eq A

attribute [irreducible] symmetryDefect

end Defect

end CscMatrix

end NumLean
