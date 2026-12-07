/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Compressed.Formula
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.SparseVector.Pattern

/-!
# The formula of `CompressedLayout.Internal.submatrix`

The submatrix of a layout `L` by a selection `outerSel` of its segments and a selection `innerSel` of its inner
indices (both patterns: strictly increasing and bounded) has the segments `0 ≤ o' < outerSel.nnz`, the inner
indices `0 ≤ n' < innerSel.nnz`, and the entry `L.get outerSel[o'] innerSel[n']` at `(o', n')`.
`Internal.submatrixFormula L outerSel innerSel` lists the linear positions `o' * innerSel.nnz + n'` (a position
of `Fin (outerSel.nnz * innerSel.nnz)`, with segment `r.divNat` and inner index `r.modNat`) at which that entry
is stored in `L` in increasing order (`SparseVector.Internal.keptPositions` of `Internal.storedInSubmatrix`),
reads them as a linear pattern (`CompressedLayout.ofLinear`), and takes the stored value at each: one search per
position of `outerSel.nnz * innerSel.nnz`. The values are moved, never added, so the entries are equal for every
`X` (`Internal.get_submatrixFormula`).

It is the meaning of the submatrix and the cold branch of its dispatch, `@[noinline, nospecialize]` so that it is
compiled once.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {nOuter nInner : Nat}

open SparseVector.Internal

/-- The linear position `r` of `Fin (outerSel.nnz * innerSel.nnz)` holds a stored entry of `L`: the inner index
`innerSel[r.modNat]` is stored in the segment `outerSel[r.divNat]`. -/
def Internal.storedInSubmatrix (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (r : Fin (outerSel.nnz * innerSel.nnz)) : Bool :=
  (L.pattern.find outerSel[r.divNat] (innerSel[r.modNat]).1).isSome

/-- The linear positions `o' * innerSel.nnz + n'` of the stored entries of the submatrix, in increasing order:
the linear pattern of the submatrix. The storage is chosen from the bound `outerSel.nnz * innerSel.nnz`. -/
def Internal.submatrixLinearPattern (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) :
    SparseVector.Pattern (outerSel.nnz * innerSel.nnz) :=
  ⟨(keptPositions (outerSel.nnz * innerSel.nnz) (Internal.storedInSubmatrix L outerSel innerSel)).length,
    ⟨keptIndices _ (Internal.storedInSubmatrix L outerSel innerSel), bounded_keptIndices _ _⟩,
    sorted_keptIndices _ _⟩

/-- The formula of the submatrix, its meaning and the cold branch of its dispatch: the linear positions of the
stored entries (`Internal.submatrixLinearPattern`), the pattern `ofLinear` of them, and the stored values
`L.get outerSel[r.divNat] innerSel[r.modNat]`, moved and never added. One search per position of
`outerSel.nnz * innerSel.nnz`. `nospecialize`: a specialised copy would build the closure of
`storedInSubmatrix`, and the formula is called once per conversion, in the cold branch. -/
@[noinline, nospecialize] def Internal.submatrixFormula [Zero X] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) :
    CompressedLayout X outerSel.nnz innerSel.nnz :=
  CompressedLayout.ofLinear (Internal.submatrixLinearPattern L outerSel innerSel) (Tensor.ofFn fun j =>
    let r := (keptPositions (outerSel.nnz * innerSel.nnz) (Internal.storedInSubmatrix L outerSel innerSel))[j]
    L.get outerSel[r.divNat] innerSel[r.modNat])

/-- The formula of the submatrix in public names, as the docstring of `SparseMatrix.submatrix` states it: the
linear pattern of the positions `r` whose entry `L.pattern.find outerSel[r.divNat] innerSel[r.modNat]` is stored
(`SparseVector.Pattern.filter`), read through `CompressedLayout.ofLinear`, with the values
`L.get outerSel[r.divNat] innerSel[r.modNat]`. It reads the kept position through the filtered pattern, which
`SparseVector.Lemmas.Pattern.val_getElem_filter` connects to the list of `submatrixFormula`. -/
theorem Internal.submatrixFormula_eq [Zero X] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) :
    Internal.submatrixFormula L outerSel innerSel =
      let kept := SparseVector.Pattern.filter (outerSel.nnz * innerSel.nnz) fun r =>
        (L.pattern.find outerSel[r.divNat] (innerSel[r.modNat]).1).isSome
      CompressedLayout.ofLinear kept (Tensor.ofFn fun j =>
        let r := kept[j]
        L.get outerSel[r.divNat] innerSel[r.modNat]) := by
  unfold Internal.submatrixFormula
  refine congrArg (CompressedLayout.ofLinear _) (Tensor.Lemmas.ext fun j => ?_)
  rw [Tensor.Lemmas.getElem_ofFn]
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn
    (fun j : Fin (SparseVector.Pattern.filter (outerSel.nnz * innerSel.nnz) fun r =>
        (L.pattern.find outerSel[r.divNat] (innerSel[r.modNat]).1).isSome).nnz =>
      L.get outerSel[((SparseVector.Pattern.filter (outerSel.nnz * innerSel.nnz) fun r =>
        (L.pattern.find outerSel[r.divNat] (innerSel[r.modNat]).1).isSome)[j]).divNat]
        innerSel[((SparseVector.Pattern.filter (outerSel.nnz * innerSel.nnz) fun r =>
        (L.pattern.find outerSel[r.divNat] (innerSel[r.modNat]).1).isSome)[j]).modNat]) j).symm
  have h := SparseVector.Lemmas.Pattern.val_getElem_filter
    (fun r : Fin (outerSel.nnz * innerSel.nnz) => (L.pattern.find outerSel[r.divNat] (innerSel[r.modNat]).1).isSome) j
  exact congrArg (fun r : Fin (outerSel.nnz * innerSel.nnz) => L.get outerSel[r.divNat] innerSel[r.modNat])
    (Fin.ext h.symm)

/-- The entries of `Internal.submatrixFormula L outerSel innerSel` are those of `L` at the selected indices:
exact for every `X`, since the values are moved and never added, and a pair that is not stored is `0` on both
sides. -/
theorem Internal.get_submatrixFormula [Zero X] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (o' : Fin outerSel.nnz) (n' : Fin innerSel.nnz) :
    (Internal.submatrixFormula L outerSel innerSel).get o' n' = L.get outerSel[o'] innerSel[n'] := by
  rw [Internal.submatrixFormula, CompressedLayout.Lemmas.get_ofLinear, SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry]
  obtain ⟨hn, ho⟩ := Internal.divNat_modNat_toFin n' o'
  refine CooTensor.Internal.entry_findSorted _ (sorted_keptIndices _ _) _ _ _
    (fun j hj => ?_) (fun h => ?_)
  · refine (Tensor.Lemmas.getElem_ofFn _ j).trans ?_
    have hr : (keptPositions (outerSel.nnz * innerSel.nnz) (Internal.storedInSubmatrix L outerSel innerSel))[j] =
        toFin (o', n') :=
      Fin.ext ((getElem_keptIndices _ _ j).symm.trans hj)
    have key : ∀ r : Fin (outerSel.nnz * innerSel.nnz), r = toFin (o', n') →
        L.get outerSel[r.divNat] innerSel[r.modNat] = L.get outerSel[o'] innerSel[n'] := by
      rintro r rfl
      simp only [hn, ho]
    exact key _ hr
  · have hs : Internal.storedInSubmatrix L outerSel innerSel (toFin (o', n')) = false := by
      refine Bool.eq_false_iff.2 fun hs => ?_
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ((mem_keptPositions _ _ _).2 hs)
      exact h ⟨i, hi⟩ ((getElem_keptIndices _ _ ⟨i, hi⟩).trans (congrArg Fin.val he))
    rw [Internal.storedInSubmatrix] at hs
    simp only [hn, ho, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    exact CompressedLayout.Lemmas.get_of_find_eq_none L _ _ hs

end CompressedLayout

end NumLean
