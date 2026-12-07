/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Indirect
public import NumLean.Tensor.ViewLemmas
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.Internal.Compressed.Segment
public import NumLean.Sparse.Internal.Compressed.Dispatch

/-!
# The compressed layout read as sparse vectors

`CompressedPattern` and `CompressedLayout` (`Tensor/Compressed.lean`) know nothing of `SparseVector`. This file
reads them as sparse vectors.

* `CompressedPattern.toLinear p`: the stored entries at their row-major linear positions
  `pointers.segmentOf k * nInner + indices.table[k]`, a `SparseVector.Pattern (nOuter * nInner)`. `ofLinear q` goes
  back: the position `v` is the inner index `v % nInner` in the segment `v / nInner`, the pointers count the
  positions per segment (`Tensor.countOffsets`); `CompressedLayout.ofLinear q values` is the layout with that pattern.
* `CompressedPattern.segmentPattern p o` and `CompressedLayout.segment L o`: the segment `o` (a row of CSR, a
  column of CSC) as a pattern and as a sparse vector, copied, `O(entries of the segment)`.
* `CompressedLayout.compressByInner L`: the same entries compressed by the inner index, the conversion between CSR
  and CSC. The formula is the layout `ofLinear` of the stored inner-major positions (`Pattern.filter`), with the
  values moved, never added; compiled code runs `compressByInnerImpl`, a counting sort, `O(nnz)` per pass.

The laws are in `Sparse/CompressedLemmas.lean`, in `CompressedPattern.Lemmas` and `CompressedLayout.Lemmas`:
`getElem_toLinear`, `findSorted_toLinear`, `toLinear_ofLinear`, `get_eq_getElem_toLinear` (the entry of the layout is
the entry of the vector of its linear pattern), `get_ofLinear`, `getElem_segment` (the entry of the segment `o` is
`L.get o n`) and `get_compressByInner` (`(compressByInner L).get n o = L.get o n`, for every `X`). The proof
obligations kept here are the side conditions of the definitions and the `@[csimp]` lemmas.

The proof obligations kept here are `Lemmas.linear_lt`, `Lemmas.sorted_linear`, `Lemmas.bounded_linear` (for
`toLinear`), `Lemmas.div_lt_of_linear`, `Lemmas.mod_lt_of_linear`, `Lemmas.bounded_div_linear`,
`Lemmas.sorted_ofLinear` (for `ofLinear`), and the `@[csimp]` lemmas `Lemmas.toLinear_eq_toLinearImpl` and
`Lemmas.compressByInner_eq_compressByInnerImpl` (with `Lemmas.compressByInner_eq_impl`).
-/

@[expose] public section

namespace NumLean

universe u v

namespace CompressedPattern

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-! ### Proof obligations

The side conditions of `toLinear`: the linear positions are below `nOuter * nInner`, strictly increasing and bounded
(the segments follow each other, and the indices are sorted within a segment). -/

/-- The row-major linear position of a stored entry is below `nOuter * nInner`. -/
theorem Lemmas.linear_lt (k : Fin p.nnz) : (p.pointers.segmentOf k).1 * nInner + p.indices.table[k] < nOuter * nInner :=
  Internal.linear_lt p k

/-- The linear positions of the stored entries, read in stored order, are strictly increasing: the array that
`toLinear` stores is sorted. -/
theorem Lemmas.sorted_linear :
    (IndexArray.ofFn (nOuter * nInner) (fun k => (p.pointers.segmentOf k).1 * nInner + p.indices.table[k])
      (Lemmas.linear_lt p)).Sorted 0 p.nnz :=
  Internal.sorted_linearIndices p

/-- The linear positions of the stored entries are below `nOuter * nInner`: the array that `toLinear` stores is
bounded. -/
theorem Lemmas.bounded_linear :
    (IndexArray.ofFn (nOuter * nInner) (fun k => (p.pointers.segmentOf k).1 * nInner + p.indices.table[k])
      (Lemmas.linear_lt p)).Bounded (nOuter * nInner) :=
  Internal.bounded_linearIndices p

/-- The compressed pattern as the pattern of a sparse vector over `Fin nOuter × Fin nInner`: the stored position
`k` at the row-major linear position `outer k * nInner + indices[k]`, the order of `toFin (o, n) = n + nInner * o`
of `IndexType` (`Lemmas.getElem_toLinear`). Compiled code runs `toLinearImpl`, the expansion kernel. -/
def toLinear : SparseVector.Pattern (nOuter * nInner) :=
  ⟨p.nnz, ⟨IndexArray.ofFn (nOuter * nInner) (fun k => (p.pointers.segmentOf k).1 * nInner + p.indices.table[k])
    (Lemmas.linear_lt p), Lemmas.bounded_linear p⟩, Lemmas.sorted_linear p⟩

/-- The run-time body of `toLinear` (`Lemmas.toLinear_eq_toLinearImpl`): the expansion of the pointers, one pass
over the segments (`Tensor.Offsets.positions`), through the compiled `Internal.linearCompiled`. -/
@[inline] def toLinearImpl : SparseVector.Pattern (nOuter * nInner) :=
  ⟨p.nnz, ⟨Internal.linearCompiled p nInner 1 (nOuter * nInner) (Internal.linear_lt_mul_one p),
    Internal.bounded_positions_linear p⟩, Internal.sorted_positions p⟩

/-- Compiled code runs `toLinear` as `toLinearImpl`. -/
@[csimp] theorem Lemmas.toLinear_eq_toLinearImpl : @toLinear = @toLinearImpl := by
  funext nOuter nInner p
  unfold toLinear toLinearImpl
  have key : ∀ (a b : IndexArray p.nnz) (ha : a.Sorted 0 p.nnz) (hb : a.Bounded (nOuter * nInner))
      (ha' : b.Sorted 0 p.nnz) (hb' : b.Bounded (nOuter * nInner)), a = b →
      (⟨p.nnz, ⟨a, hb⟩, ha⟩ : SparseVector.Pattern (nOuter * nInner)) = ⟨p.nnz, ⟨b, hb'⟩, ha'⟩ := by
    rintro a b _ _ _ _ rfl
    rfl
  exact key _ _ _ _ _ _ (Internal.linearCompiled_eq_linearIndices p).symm

section OfLinear

variable (q : SparseVector.Pattern (nOuter * nInner))

/-! ### Proof obligations

The side conditions of `ofLinear`: the segment `v / nInner` is below `nOuter` and the inner index `v % nInner` below
`nInner`, so the arrays are bounded, and they satisfy the invariant of a pattern. -/

/-- The segment `v / nInner` of a linear position `v < nOuter * nInner` is below `nOuter`. -/
theorem Lemmas.div_lt_of_linear (i : Fin q.nnz) : q.indices.table[i] / nInner < nOuter :=
  Internal.div_lt_of_linear q i

/-- The inner index `v % nInner` of a linear position `v < nOuter * nInner` is below `nInner`. -/
theorem Lemmas.mod_lt_of_linear (i : Fin q.nnz) : q.indices.table[i] % nInner < nInner :=
  Internal.mod_lt_of_linear q i

/-- The outer indices `v / nInner` of the linear positions of `q` are below `nOuter`: the array `ofLinear` builds
from `q` is bounded. -/
theorem Lemmas.bounded_div_linear :
    (q.indices.table.map nOuter (· / nInner) (Lemmas.div_lt_of_linear q)).Bounded nOuter :=
  Internal.bounded_outerOfLinear q

/-- The indices of `ofLinear q` in every segment of its pointers increase: within a segment the positions of `q`
increase and share the quotient by `nInner`, so their remainders increase. The pointers are the counted
`Internal.offsetsOfLinear q`, the indices the lookup map `Internal.mapOfLinear q` of the remainders. -/
theorem Lemmas.sorted_ofLinear :
    SortedSegments (Internal.offsetsOfLinear q) (Internal.mapOfLinear q) :=
  Internal.sorted_ofLinear q

/-- The compressed pattern of the linear positions `q` of a sparse vector over `Fin nOuter × Fin nInner`: the
position `v` in the segment `v / nInner` at the inner index `v % nInner`, the pointers by counting the positions
per segment. The inverse of `toLinear` (`Lemmas.toLinear_ofLinear`). -/
def ofLinear : CompressedPattern nOuter nInner :=
  ⟨q.nnz, Internal.offsetsOfLinear q, Internal.mapOfLinear q, Lemmas.sorted_ofLinear q⟩

end OfLinear

/-- The pattern of the segment `o`: its stored indices (copied, in the storage of `indices`), sorted and below
`nInner` (`Lemmas.getElem_segmentPattern_indices`; it is `Tensor.Offsets.segment` of the pointers). -/
def segmentPattern (o : Fin nOuter) : SparseVector.Pattern nInner :=
  ⟨p.pointers.segmentLength o,
    ⟨p.pointers.segment p.indices.table o, IndexArray.Lemmas.Bounded.extract p.indices.bounded _ _ _⟩,
    Tensor.Lemmas.Offsets.sorted_segment p.pointers p.indices.table o (p.sorted o)⟩

end CompressedPattern

namespace CompressedLayout

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The compressed layout of a sparse vector over `Fin nOuter × Fin nInner` with the linear pattern `q` and the
values `values`: the pattern `CompressedPattern.ofLinear q`, the values unchanged (`Lemmas.get_ofLinear`). -/
def ofLinear (q : SparseVector.Pattern (nOuter * nInner)) (values : X^[q.nnz]) :
    CompressedLayout X nOuter nInner :=
  ⟨CompressedPattern.ofLinear q, values⟩

variable [HasDefaultFlatRepr K Ks] [Zero X] {J : Type v} [IndexType J nInner]

/-- The segment `o` as a sparse vector over `J`: the stored indices and values of the segment, copied
(`O(entries of the segment)`). The values are `values[pointers.start o + k]`, one contiguous copy of a window of
`L.values`.
Its entry at `j` is `L.get o (toFin j)` (`Lemmas.getElem_segment`). -/
def segment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) : SparseVector X J :=
  ⟨L.pattern.segmentPattern o,
    Tensor.View.extract (⟨L.values, Tensor.Layout.contiguous1D (L.pattern.pointers.start o)
      (Tensor.Lemmas.Offsets.start_add_segmentLength_le L.pattern.pointers o)⟩ :
        Tensor.View X (Fin (L.pattern.pointers.segmentLength o)) (Fin L.pattern.nnz))⟩

variable {a b : Nat}

/-- The same entries as `L`, compressed by the inner index: the layout with `b` segments over inner indices below
`a`, so that `(compressByInner L).get n o = L.get o n` (`Lemmas.get_compressByInner`). The formula: the inner-major
positions `outer + a * inner` of the stored entries, in increasing order, as the linear pattern of the result, and
the stored values `L.get r.modNat r.divNat` at them, moved and never added. Compiled code runs
`compressByInnerImpl`. -/
def compressByInner (L : CompressedLayout X a b) : CompressedLayout X b a :=
  let kept := SparseVector.Pattern.filter (b * a) fun r => (L.pattern.find r.modNat r.divNat.1).isSome
  ofLinear kept (Tensor.ofFn fun j => let r := kept[j]; L.get r.modNat r.divNat)

/-- The run-time body of `compressByInner` (`Lemmas.compressByInner_eq_compressByInnerImpl`): a counting sort by the
inner index, one `bucket?` pass or LSD radix passes, the pointers by counting, the outer indices and the values
gathered through the permutation, `O(nnz)` per pass plus `O(a + b)` (`Internal/Compressed/Kernels.lean`). -/
@[inline] def compressByInnerImpl (L : CompressedLayout X a b) : CompressedLayout X b a :=
  Internal.compressByInner L

/-! ### Proof obligations

The counting sort computes the formula. -/

omit [HasDefaultFlatRepr K Ks] in
/-- The counting sort `compressByInnerImpl` is the formula `compressByInner`. -/
theorem Lemmas.compressByInner_eq_impl (L : CompressedLayout X a b) :
    L.compressByInner = L.compressByInnerImpl := by
  rw [compressByInnerImpl, Internal.compressByInner_eq]
  unfold compressByInner Internal.compressByInnerFormula Internal.ofLinear ofLinear
  dsimp only
  refine congrArg (CompressedLayout.mk _) (Tensor.Lemmas.ext fun j => ?_)
  rw [Tensor.Lemmas.getElem_ofFn]
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn
    (fun j : Fin (SparseVector.Internal.keptPositions (b * a) (Internal.storedByInner L)).length =>
      L.get ((SparseVector.Internal.keptPositions (b * a) (Internal.storedByInner L))[j]).modNat
        ((SparseVector.Internal.keptPositions (b * a) (Internal.storedByInner L))[j]).divNat) j).symm
  have h := SparseVector.Lemmas.Pattern.val_getElem_filter
    (fun r : Fin (b * a) => (L.pattern.find r.modNat r.divNat.1).isSome) j
  exact congrArg (fun r : Fin (b * a) => L.get r.modNat r.divNat) (Fin.ext h)

/-- Compiled code runs `compressByInner` as `compressByInnerImpl`. -/
@[csimp] theorem Lemmas.compressByInner_eq_compressByInnerImpl :
    @compressByInner = @compressByInnerImpl := by
  funext X Ks K nX i1 i2 i3 i4 a b L
  exact Lemmas.compressByInner_eq_impl L

attribute [irreducible] compressByInner

end CompressedLayout

end NumLean
