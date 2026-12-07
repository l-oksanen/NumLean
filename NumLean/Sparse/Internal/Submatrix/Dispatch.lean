/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.Submatrix.Assembly

/-!
# `CompressedLayout.Internal.submatrix`: the dispatch of the submatrix kernel

`submatrix L outerSel innerSel` is the layout whose entry `(o', n')` is `L.get outerSel[o'] innerSel[n']`. Its
meaning is the cold formula `submatrixFormula` (`Formula.lean`), and its code is the two-input form of the
template of `Storage/Internal/IndexArray/WithStorage.lean`, with an output entry type chosen from a size, as
`Tensor.Offsets.Internal.positions` (`Tensor/Internal/Offsets/Positions/Dispatch.lean`):

* the 64-bit words of the selections (`selectionTable`) are built once, outside the dispatch, and passed down
  with their equations: they do not depend on the storages of `L`, so the nine kernel copies do not each widen
  them;
* the output entry type `μ` of the new pointers and inner indices is chosen once, outside the dispatch, from
  `submatrixBound L innerSel`, a bound of every new pointer (at most `nnz`) and every new inner index (below
  `innerSel.nnz`): `UInt32` if the bound is at most `2 ^ 31`, `UInt64` if at most `2 ^ 63` and `USize.size`, with
  the exactness `hμ` of `ofNatUSize` from `Storage/IndexInteger.lean`. Beyond, the layout or the selection has `2 ^ 63`
  entries, which no machine holds, and the cold formula runs (as `positions` does beyond its machine words); a
  `Nat` output would build the new inner indices through `Array.ofFn`, which takes a closure;
* the outer `withStorage` on the pointers (`submatrixAt`) applies one call, `submatrixInner`, whose
  `withStorage` on the indices applies one call, `submatrixArray`, at each of the 9 pairs of storages;
* `submatrixArray` runs the kernel (`Assembly.lean`) and falls back to the formula where it gives `none`. On
  the stores of `L` its `some` result is the formula (`submatrixKernel_eq`), so each level is the formula
  (`submatrixArray_eq`, `submatrixInner_eq`, `submatrixAt_eq`, by `withStorage_eq`) and
  `get_submatrix` holds.

`SparseMatrix.submatrixImpl` (`Sparse/Operations.lean`) selects, with this kernel, the rows and then the columns of
the layout of a matrix by rows, and the columns and then the rows of a matrix by columns (the segments being the
columns). It is the run-time body of `SparseMatrix.submatrix` (`@[csimp]`). The values are moved, not computed: the entries are those of the matrix at
the selected indices, exactly, for every entry type with a flat representation (a stored `-0.0` stays `-0.0`).
The cost is one pass over the columns (the rank table of the column selection), one pass over the stored entries
of the selected rows counting the kept entries per row, the prefix sum for the pointers and a second pass writing
the new column indices and the source positions through which the values are gathered: `O(nJ + rows.nnz +
stored entries of the selected rows)` by rows (rows and columns exchanged by columns).
-/

@[expose] public section

namespace NumLean

universe u v w

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X] {nOuter nInner : Nat} {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- A bound of every pointer (at most `nnz`) and every inner index (below `innerSel.nnz`) of the submatrix:
the output entry type is chosen from it. -/
def submatrixBound (L : CompressedLayout X nOuter nInner) (innerSel : SparseVector.Pattern nInner) : Nat :=
  max (L.pattern.nnz + 1) innerSel.nnz

/-- The submatrix kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlp` and
`hlx`), at the output entry type `μ` (exact below `submatrixBound`, `hμ`); the formula where the kernel gives
`none`. -/
@[specialize] def submatrixArray (μ : Type) [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < submatrixBound L innerSel + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) :
    CompressedLayout X outerSel.nnz innerSel.nnz :=
  match submatrixKernel μ L outerSel innerSel sp hp sx hx hlp hlx rowsW colsW hrowsW hcolsW
      (fun v hv => hμ v (by unfold submatrixBound; omega))
      (fun v hv => hμ v (by unfold submatrixBound; omega)) with
  | some r => r
  | none => submatrixFormula L outerSel innerSel

/-- On the stores of `L`, `submatrixArray` is the formula. -/
theorem submatrixArray_eq (μ : Type) [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < submatrixBound L innerSel + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) :
    submatrixArray μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ sp hp sx hx hlp hlx =
      submatrixFormula L outerSel innerSel := by
  unfold submatrixArray
  split
  · rename_i r hr
    exact submatrixKernel_eq μ L outerSel innerSel sp hp sx hx hlp hlx rowsW colsW hrowsW hcolsW _ _ hr
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `submatrixArray`. -/
@[specialize] def submatrixInner (μ : Type) [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < submatrixBound L innerSel + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) :
    CompressedLayout X outerSel.nnz innerSel.nnz :=
  withStorage L.pattern.indices.table (fun _ => submatrixFormula L outerSel innerSel)
    (fun sx hx _ hlx => submatrixArray μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ sp hp sx hx hlp hlx)
    (fun sx hx _ hlx => submatrixArray_eq μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ sp hp sx hx hlp hlx)

theorem submatrixInner_eq (μ : Type) [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < submatrixBound L innerSel + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) :
    submatrixInner μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ sp hp hlp =
      submatrixFormula L outerSel innerSel :=
  withStorage_eq _ _ _ _

/-- The dispatch on the storage of the pointers, at the output entry type `μ`: one `withStorage`, whose function
is one call of `submatrixInner`. `@[inline]`, so that the match on the storage of the pointers is in the caller,
as the dispatch of `positions` is. -/
@[inline] def submatrixAt (μ : Type) [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < submatrixBound L innerSel + 1 → toNat (ofNatUSize v v.toUSize : μ) = v) :
    CompressedLayout X outerSel.nnz innerSel.nnz :=
  withStorage L.pattern.pointers.table (fun _ => submatrixFormula L outerSel innerSel)
    (fun sp hp _ hlp => submatrixInner μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ sp hp hlp)
    (fun sp hp _ hlp => submatrixInner_eq μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ sp hp hlp)

theorem submatrixAt_eq (μ : Type) [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < submatrixBound L innerSel + 1 → toNat (ofNatUSize v v.toUSize : μ) = v) :
    submatrixAt μ L outerSel innerSel rowsW colsW hrowsW hcolsW hμ = submatrixFormula L outerSel innerSel :=
  withStorage_eq _ _ _ _

/-- The submatrix of `L` by the selections `outerSel` of its segments and `innerSel` of its inner indices: the
words of the selections (`selectionTable`, which do not depend on the storages of `L`), then the output entry type
chosen from `submatrixBound` (module docstring), then the dispatch on the storages of the pointers and of the
indices. -/
@[inline] def submatrix (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) : CompressedLayout X outerSel.nnz innerSel.nnz :=
  -- the words of the selections, once per call, outside the dispatch
  let rowsW := selectionTable outerSel
  let colsW := selectionTable innerSel
  if h1 : submatrixBound L innerSel + 1 ≤ 2 ^ 31 then
    submatrixAt UInt32 L outerSel innerSel rowsW colsW rfl rfl (toNat_ofNatUSize_uint32 h1)
  else if h3 : submatrixBound L innerSel + 1 ≤ 2 ^ 63 ∧ submatrixBound L innerSel + 1 ≤ USize.size then
    submatrixAt UInt64 L outerSel innerSel rowsW colsW rfl rfl (toNat_ofNatUSize_uint64_of_le h3.2)
  else
    submatrixFormula L outerSel innerSel

/-- `submatrix` is its formula. -/
theorem submatrix_eq (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) :
    submatrix L outerSel innerSel = submatrixFormula L outerSel innerSel := by
  unfold submatrix
  dsimp only
  split_ifs
  · exact submatrixAt_eq ..
  · exact submatrixAt_eq ..
  · rfl

/-- The entry `(o', n')` of `submatrix L outerSel innerSel` is the entry `(outerSel[o'], innerSel[n'])` of `L`.
Exact for every `X`. -/
theorem get_submatrix (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) (o' : Fin outerSel.nnz) (n' : Fin innerSel.nnz) :
    (submatrix L outerSel innerSel).get o' n' = L.get outerSel[o'] innerSel[n'] := by
  rw [submatrix_eq]
  exact get_submatrixFormula L outerSel innerSel o' n'

end CompressedLayout.Internal

end NumLean
