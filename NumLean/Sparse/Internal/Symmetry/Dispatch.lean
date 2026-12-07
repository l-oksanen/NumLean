/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.CompressedLemmas
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.Symmetry.KernelsSpec

/-!
# `CompressedLayout.Internal.mirrorFold`: the dispatch of the mirrored-entry fold

`mirrorFold L init f` folds `f acc v w` over the stored entries of the square layout `L`, segment by segment
and in stored order, with `v` the stored value at `(o, j)` and `w` the entry `L.get j o` across the diagonal.
Its meaning is the cold formula `mirrorFoldFormula` (`L.foldStored init fun acc o j v => f acc v (L.get j o)`),
and its code is the two-input form of the template of `Storage/Internal/IndexArray/WithStorage.lean`
(`segmentGatherDot`, `Tensor/Internal/Ragged/DotDispatch.lean`):

* the outer `withStorage` on the pointers applies one call, `mirrorFoldInner`, which takes the pointer store
  and its link; its `withStorage` on the indices applies one call, `mirrorFoldArray`, at each of the 9 pairs
  of storages. The size rule of each array (`n + 1` for the pointers, `nnz` for the indices) is that of
  `withStorage`;
* `mirrorFoldArray` runs the kernel (`Internal/Symmetry/Kernels.lean`) and falls back to the
  formula where it gives `none` (`n + 1` or `nnz` does not fit a `USize`). The bound of the indices that the
  kernel needs comes from `L.pattern.indices.bounded` through the link of the store. On the stores of `L` its `some`
  result is the formula (`mirrorFoldKernel_eq`), so each level is the formula (`mirrorFoldArray_eq`,
  `mirrorFoldInner_eq`, by `withStorage_eq`) and `mirrorFold_eq` holds.

`SparseMatrix.isSymmetricImpl` and `SparseMatrix.symmetryDefectImpl` (`Sparse/Operations.lean`) are `mirrorFold` of
the layout of a square matrix of either orientation (`SparseMatrix.Internal.squareLayout`) with the combining
function of the check, and the run-time bodies of `isSymmetric` and `symmetryDefect` (`@[csimp]`). The cost is one search per stored entry: the
stored value at `(i, j)` is compared with the entry at `(j, i)`, found by bisection in the sorted indices of the
segment `j` (`Tensor.Offsets.Internal.searchSegment`), so `O(nnz log(row length))`, with no `n × n` dense
matrix and no transpose. The index widths are chosen once per call; where a size does not fit a machine word the
cold formula `foldStored` with `CompressedLayout.get` runs. The kernel is `Kernels.lean` (specification in
`KernelsSpec.lean`).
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
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) : Y :=
  match mirrorFoldKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.indices.bounded) L.values init f with
  | some y => y
  | none => mirrorFoldFormula L init f

/-- On the stores of `L`, `mirrorFoldArray` is the formula. -/
theorem mirrorFoldArray_eq (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) :
    mirrorFoldArray L init f sp hp sx hx hlx = mirrorFoldFormula L init f := by
  unfold mirrorFoldArray
  split
  · rename_i y hy
    exact mirrorFoldKernel_eq L hlp hlx _ init f hy
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `mirrorFoldArray`. -/
@[specialize] def mirrorFoldInner (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) : Y :=
  withStorage L.pattern.indices.table (fun _ => mirrorFoldFormula L init f)
    (fun sx hx _ hlx => mirrorFoldArray L init f sp hp sx hx hlx)
    (fun sx hx _ hlx => mirrorFoldArray_eq L init f sp hp sx hx hlp hlx)

theorem mirrorFoldInner_eq (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y)
    (sp : Store ι) (hp : size sp = n + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) :
    mirrorFoldInner L init f sp hp hlp = mirrorFoldFormula L init f :=
  withStorage_eq _ _ _ _

/-- The fold of `f acc v w` over the stored entries of `L`, `v` at `(o, j)` and `w = L.get j o`: one match on
the storage of the pointers, whose branch runs the dispatch on the indices. The function passed to
`withStorage` is one call. -/
@[inline] def mirrorFold (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y) : Y :=
  withStorage L.pattern.pointers.table (fun _ => mirrorFoldFormula L init f)
    (fun sp hp _ hlp => mirrorFoldInner L init f sp hp hlp)
    (fun sp hp _ hlp => mirrorFoldInner_eq L init f sp hp hlp)

/-- `mirrorFold` is its formula. -/
theorem mirrorFold_eq (L : CompressedLayout R n n) (init : Y) (f : Y → R → R → Y) :
    mirrorFold L init f = mirrorFoldFormula L init f :=
  withStorage_eq _ _ _ _

end CompressedLayout.Internal

end NumLean
