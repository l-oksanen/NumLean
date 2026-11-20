module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.Internal.CooTensor.CompressFormula

/-!
# The formula of `CompressedLayout.compressByInner`

A layout with `a` segments over inner indices below `b` (the rows of a CSR matrix over its columns)
has the same entries as a layout with `b` segments over inner indices below `a` (the columns over the
rows). `Internal.compressByInnerFormula L` lists the inner-major positions `r = outer + a * inner` (a
position of `Fin (b * a)`, whose segment of the result is `r.divNat` and inner index `r.modNat`) of the
stored entries of `L` in increasing order (`SparseVector.Internal.keptPositions` of
`Internal.storedByInner`), reads them as a linear pattern of the result (`CompressedLayout.Internal.ofLinear`),
and takes the stored value `L.get (r % a) (r / a)` at each: one search per position of `b * a`. The
values are moved, never added, so the entries are equal for every `X`
(`Internal.get_compressByInnerFormula`).

It is the formula of `compressByInner` (`Sparse/Compressed.lean`, written there with `Pattern.filter` and `ofLinear`,
the same term) and the cold branch of its dispatch, `@[noinline, nospecialize]` so that it is compiled once.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal

/-- The inner-major position `r` of `Fin (b * a)` holds a stored entry of `L`: the inner index
`r.divNat` is stored in the segment `r.modNat`. -/
def Internal.storedByInner (L : CompressedLayout X a b) (r : Fin (b * a)) : Bool :=
  (L.pattern.find r.modNat r.divNat.1).isSome

/-- The inner-major positions `outer + a * inner` of the stored entries of `L`, in increasing order: the
linear pattern of `compressByInner L`. The storage is chosen from the bound `b * a`. -/
def Internal.patternByInner (L : CompressedLayout X a b) : SparseVector.Pattern (b * a) :=
  ⟨(keptPositions (b * a) (Internal.storedByInner L)).length,
    keptIndices (b * a) (Internal.storedByInner L), sorted_keptIndices _ _, bounded_keptIndices _ _⟩

/-- The formula of `compressByInner`, its meaning and the cold branch of its dispatch: the inner-major
positions of the stored entries (`Internal.patternByInner`), the pattern `ofLinear` of them, and the
stored values `L.get (r % a) (r / a)`, moved and never added. One search per position of `b * a`.
`nospecialize`: a specialised copy would build the closure of `storedByInner`, and the formula is called once
per conversion, in the cold branch. -/
@[noinline, nospecialize] def Internal.compressByInnerFormula [Zero X] (L : CompressedLayout X a b) :
    CompressedLayout X b a :=
  Internal.ofLinear (Internal.patternByInner L) (Tensor.ofFn fun j =>
    let r := (keptPositions (b * a) (Internal.storedByInner L))[j]
    L.get r.modNat r.divNat)

/-- The outer index of every stored entry is below the number of segments: the bound of
`positions 1 0 a`. -/
theorem Internal.outer_lt (L : CompressedLayout X a b) (k : Fin L.pattern.nnz) :
    (L.pattern.outer k).1 * 1 + L.pattern.indices[k] * 0 < a := by
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  exact (L.pattern.outer k).2

/-- The inner-major position of `(n, o)` splits back into `o` and `n`. -/
theorem Internal.divNat_modNat_toFin (o : Fin a) (n : Fin b) :
    (toFin (n, o) : Fin (b * a)).divNat = n ∧ (toFin (n, o) : Fin (b * a)).modNat = o := by
  have h := IndexType.fromFin_toFin (n, o)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The entries of `Internal.compressByInnerFormula L` are those of `L` with the outer and inner index
exchanged: exact for every `X`, since the values are moved and never added. -/
theorem Internal.get_compressByInnerFormula [Zero X] (L : CompressedLayout X a b) (o : Fin a)
    (n : Fin b) : (Internal.compressByInnerFormula L).get n o = L.get o n := by
  rw [Internal.compressByInnerFormula, Internal.get_ofLinear, SparseVector.Lemmas.getElem_eq_get,
    SparseVector.Internal.get_eq_entry]
  obtain ⟨hn, ho⟩ := Internal.divNat_modNat_toFin o n
  refine CooTensor.Internal.entry_findSorted _ (sorted_keptIndices _ _) _ _ _
    (fun j hj => ?_) (fun h => ?_)
  · refine (Tensor.Lemmas.getElem_ofFn _ j).trans ?_
    have hr : (keptPositions (b * a) (Internal.storedByInner L))[j] = toFin (n, o) :=
      Fin.ext ((getElem_keptIndices _ _ j).symm.trans hj)
    have key : ∀ r : Fin (b * a), r = toFin (n, o) → L.get r.modNat r.divNat = L.get o n := by
      rintro r rfl
      rw [hn, ho]
    exact key _ hr
  · -- `(n, o)` is not kept, so `n` is not stored in the segment `o`
    have hs : Internal.storedByInner L (toFin (n, o)) = false := by
      refine Bool.eq_false_iff.2 fun hs => ?_
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ((mem_keptPositions _ _ _).2 hs)
      exact h ⟨i, hi⟩ ((getElem_keptIndices _ _ ⟨i, hi⟩).trans (congrArg Fin.val he))
    rw [Internal.storedByInner, hn, ho, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    exact CompressedLayout.Lemmas.get_of_find_eq_none L o n hs

end CompressedLayout

end NumLean
