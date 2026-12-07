/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Algebra.Ops
public import NumLean.Tensor.Indirect
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.Notation

/-!
# `CompressedPattern`: the layout of CSR and CSC

A compressed matrix with `nOuter` segments (the rows of a CSR matrix, the columns of a CSC matrix) over
inner indices below `nInner` is three flat arrays, as in SuiteSparse: `pointers` (`nOuter + 1`
entries), `indices` (`nnz` entries) and, in `CompressedLayout`, `values` (`nnz` entries). The segment
`o` is the stored positions `pointers.start o ≤ k < pointers.finish o`. The pattern holds the pointers as
`Tensor.Offsets nOuter nnz` and the indices as `Tensor.LookupMap nnz nInner` (`Tensor/Lookup.lean`: monotone pointers
from `0` to `nnz`, indices below `nInner`), and the one fact of its own: in every segment the indices are strictly
increasing (`SortedSegments`, `decideSortedSegments`, `mk?`). It is the same layout for both formats. The start,
end and length of a segment, the segment that holds a stored position and the bound of the indices are those of
`Offsets` and `LookupMap`: `p.pointers.start o`, `p.pointers.finish o`, `p.pointers.segmentLength o`,
`p.pointers.segmentOf k`, `p.indices.bounded`.

* `CompressedPattern`: `find` (an inner index in a segment, by bisection), `empty`, `decideEq` (the `DecidableEq`
  instance), `mk?` (the checked constructor from two `IndexArray`s).
* `CompressedLayout`: a pattern and its values; `get` is the entry at `(o, n)`, `0` where nothing is stored;
  `foldSegment`, `foldInner`, `foldStored` fold the stored entries in stored order (`@[specialize]`); `toRagged` is the
  values and segments as a `Tensor.Ragged`. A layout keeps its pattern and its values apart because layouts share
  patterns (`addSamePattern`, the `DecidableEq` of patterns, conversions that keep the pattern).
* `pointersBuffer`, `indicesBuffer` and `ofBuffers`: the arrays as buffers of `UInt32` or `UInt64` words, for foreign code.
* `Zero`, `SMul K`, `Neg` and `addSamePattern` act on the values and keep the pattern: `O(nnz)`, no index moves.

The theorems are in `Tensor/CompressedLemmas.lean`, in `CompressedPattern.Lemmas` and `CompressedLayout.Lemmas`:
`find_eq_some_iff`, `get_of_find_eq_some`, `get_smul`, `sum_segmentOf_eq_sum`, …; those of the pointers and the
indices are the lemmas of `Offsets` and `LookupMap` (`Tensor/LookupLemmas.lean`). The segment loops over the
pointers and indices are in `Tensor/Internal/Compressed/`; the search of a segment and the expansion of the positions
are on `Offsets` (`Tensor/Internal/Offsets/`).
-/

@[expose] public section

namespace NumLean

universe u v

/-- The pointers and indices of a compressed matrix with `nOuter` segments of inner indices below
`nInner`: `nnz` stored entries, the pointers monotone from `0` to `nnz`, the indices below `nInner`, and the
indices strictly increasing within each segment. -/
structure CompressedPattern (nOuter nInner : Nat) where
  /-- The number of stored entries. -/
  nnz : Nat
  /-- The start of every segment, and `nnz` at the end. -/
  pointers : Tensor.Offsets nOuter nnz
  /-- The inner index of every stored entry. -/
  indices : Tensor.LookupMap nnz nInner
  sorted : ∀ o : Fin nOuter, indices.table.Sorted (pointers.start o) (pointers.finish o)

namespace CompressedPattern

section Check

variable {nOuter nInner k : Nat}

/-- In every segment of `pointers`, the `indices` are strictly increasing: the field `sorted` of
`CompressedPattern`. -/
def SortedSegments (pointers : Tensor.Offsets nOuter k) (indices : Tensor.LookupMap k nInner) : Prop :=
  ∀ o : Fin nOuter, indices.table.Sorted (pointers.start o) (pointers.finish o)

/-- `SortedSegments` is decided by `IndexArray.isSorted` for every segment (`Nat.decideForallFin`, one loop per
segment). It is a `def` and the instance only names it: the compiler specialises `Nat.decideForallFin` to the loop
over the segments in a `def`, and compiles it in the body of an `instance` to a closure `pap` and the generic
`Nat.allTR.loop`. -/
def decideSortedSegments (pointers : Tensor.Offsets nOuter k) (indices : Tensor.LookupMap k nInner) :
    Decidable (SortedSegments pointers indices) :=
  Nat.decideForallFin nOuter fun o : Fin nOuter =>
    indices.table.Sorted (pointers.start o) (pointers.finish o)

instance (pointers : Tensor.Offsets nOuter k) (indices : Tensor.LookupMap k nInner) :
    Decidable (SortedSegments pointers indices) :=
  decideSortedSegments pointers indices

/-- The pattern with the pointers `pointers` and the indices `indices`, if they are valid offsets, bounded
(`Tensor.Offsets.mk?`, `Tensor.LookupMap.mk?`) and the indices are increasing in every segment
(`decideSortedSegments`). -/
def mk? (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Option (CompressedPattern nOuter nInner) :=
  match Tensor.Offsets.mk? k pointers, Tensor.LookupMap.mk? nInner indices with
  | some ptr, some idx => if h : SortedSegments ptr idx then some ⟨k, ptr, idx, h⟩ else none
  | _, _ => none

end Check

variable {nOuter nInner : Nat}

/-- Equality of patterns: the numbers of entries, then the pointers and the indices, decided by the
loops over the entries. It is a `def` and the instance only names it: in the body of an `instance` the
compiler turns the two loops `Nat.decideForallFin` into closures `pap` and the generic `Nat.allTR.loop`,
and in a `def` it specialises them to the packed loops. -/
def decideEq (p q : CompressedPattern nOuter nInner) : Decidable (p = q) :=
  match p, q with
  | ⟨a, ptr, idx, h⟩, ⟨b, ptr', idx', h'⟩ =>
    if hab : a = b then
      match b, hab with
      | _, rfl =>
        decidable_of_iff (ptr.table = ptr'.table ∧ idx.table = idx'.table)
          ⟨fun ⟨e, e'⟩ => by
            obtain ⟨t, _, _⟩ := ptr
            obtain ⟨t', _, _⟩ := ptr'
            obtain ⟨u, _⟩ := idx
            obtain ⟨u', _⟩ := idx'
            cases e
            cases e'
            rfl,
          fun e => by cases e; exact ⟨rfl, rfl⟩⟩
    else
      isFalse fun e => hab (by cases e; rfl)

instance : DecidableEq (CompressedPattern nOuter nInner) := decideEq

/-- The pattern with no stored entry: every pointer is `0`. -/
def empty (nOuter nInner : Nat) : CompressedPattern nOuter nInner :=
  let zeros : IndexArray (nOuter + 1) := IndexArray.ofFn 1 (fun _ => 0) (fun _ => Nat.one_pos)
  have hz : ∀ i : Fin (nOuter + 1), zeros[i] = 0 := fun i => IndexArray.Lemmas.getElem_ofFn _ _ _ i
  ⟨0, ⟨zeros, ⟨Nat.succ_pos _, hz _, fun i hi => Nat.le_of_eq ((hz ⟨i, by omega⟩).trans (hz ⟨i + 1, hi⟩).symm),
      fun i => Nat.le_of_eq (hz i)⟩, hz _⟩,
    Tensor.LookupMap.ofFn fun i : Fin 0 => i.elim0, fun o i => i.elim0⟩

variable (p : CompressedPattern nOuter nInner)

/-- The position of the inner index `n` among the stored entries of the segment `o`, by binary search
in the sorted indices of the segment. -/
def find (o : Fin nOuter) (n : Nat) : Option (Fin p.nnz) :=
  p.indices.table.findSorted (p.pointers.start o) (p.pointers.finish o) n

/-! ### Foreign code

The arrays as buffers of `UInt32` or `UInt64` words, for the C kernels of SuiteSparse and BLAS-like libraries.
`pointersBuffer W` and `indicesBuffer W` hand out the pointers and the indices as `Buffer UInt32` (`cs_di`) or
`Buffer UInt64` (`cs_dl`), with no copy when the stored words have that width and a converted copy otherwise
(`IndexArray.toBuffer`, bounded by `Tensor.Lemmas.Offsets.bounded_table` and `IndexArray.Lemmas.Bounded.mono`); the bounds that the signed words need are hypotheses (`nnz < IndexWord.bound W`,
`nInner ≤ IndexWord.bound W`). `ofBuffers` wraps foreign arrays without a copy and checks the invariant (`mk?`):
a word that is not below `nInner`, such as a negative `int32_t`, makes the result `none`. The laws are
`Lemmas.size_pointersBuffer`, `size_indicesBuffer`, `get_pointersBuffer` and `get_indicesBuffer`. -/

section Foreign

open IndexArray (IndexWord)

/-- The pointers as words of `W` (`W := UInt32`: the `int32_t` of `cs_di`, `W := UInt64`: the `int64_t` of
`cs_dl`): the stored buffer if the pointers are stored in words of `W`, a copy otherwise. For foreign code. -/
def pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (h : p.nnz < IndexWord.bound W) : Buffer W :=
  p.pointers.table.toBuffer W (Tensor.Lemmas.Offsets.bounded_table p.pointers _ h)

/-- The indices as words of `W` (`int32_t` of `cs_di`, `int64_t` of `cs_dl`): the stored buffer if the
indices are stored in words of `W`, a copy otherwise. For foreign code. -/
def indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (h : nInner ≤ IndexWord.bound W) : Buffer W :=
  p.indices.table.toBuffer W (IndexArray.Lemmas.Bounded.mono p.indices.bounded h)

/-- The pattern of foreign arrays of words of `W`, wrapped without a copy, if they satisfy the invariant. -/
def ofBuffers {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] {k : Nat}
    (pointers : Buffer W) (hp : pointers.size = nOuter + 1)
    (indices : Buffer W) (hi : indices.size = k) : Option (CompressedPattern nOuter nInner) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi)

end Foreign

end CompressedPattern

/-- A compressed matrix: a pattern and the values at its stored entries, `values[k]` at the stored
position `k`. -/
structure CompressedLayout (X : Type u) (nOuter nInner : Nat)
    {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] where
  /-- The pointers and indices. -/
  pattern : CompressedPattern nOuter nInner
  /-- The stored values. -/
  values : X^[pattern.nnz]

namespace CompressedLayout

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The layout of the pointers, indices and values, if the pointers and indices satisfy the invariant
of `CompressedPattern` (`CompressedPattern.mk?`). -/
def mk? {k : Nat} (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k)
    (values : X^[k]) : Option (CompressedLayout X nOuter nInner) :=
  match Tensor.Offsets.mk? k pointers, Tensor.LookupMap.mk? nInner indices with
  | some ptr, some idx =>
    if h : CompressedPattern.SortedSegments ptr idx then some ⟨⟨k, ptr, idx, h⟩, values⟩ else none
  | _, _ => none

/-- The entry at the segment `o` and the inner index `n`: the stored value if `n` is stored in the
segment `o`, found by binary search, and `0` otherwise. -/
def get [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Fin nInner) : X :=
  match L.pattern.find o n.1 with
  | some k => L.values[k]
  | none => 0

/-- The layout with no stored entry: the empty pattern. -/
instance : Zero (CompressedLayout X nOuter nInner) :=
  ⟨⟨CompressedPattern.empty nOuter nInner, Tensor.ofFn fun i => i.elim0⟩⟩

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- `c • L` has the pattern of `L` and the values `c • L.values`. -/
instance : SMul K (CompressedLayout X nOuter nInner) := ⟨fun c L => ⟨L.pattern, c • L.values⟩⟩

/-- `-L` has the pattern of `L` and the values `-L.values`. -/
instance : Neg (CompressedLayout X nOuter nInner) := ⟨fun L => ⟨L.pattern, -L.values⟩⟩

/-- The sum of two layouts with the same pattern: the pattern of `L` and the sum of the values
(`Tensor.reindex` moves no data). -/
def addSamePattern (L M : CompressedLayout X nOuter nInner) (h : L.pattern = M.pattern) :
    CompressedLayout X nOuter nInner :=
  ⟨L.pattern, L.values + M.values.reindex (congrArg CompressedPattern.nnz h).symm⟩

end Ops

/-! ### The folds

`foldSegment L o init f` folds the stored entries of the segment `o` (a row of CSR, a column of CSC) in
stored order; `foldInner L n init f` folds the stored entries whose inner index is `n`, segment by segment, so
in increasing stored position; `foldStored L init f` folds all the stored entries, segment by segment. They are
the loops the products and the symmetry check are stated with: the fold fixes the order of the additions, so
at floats they are the specification of a sequential evaluation and nothing more. They are `@[specialize]`, so
that the loops of a caller are compiled for its function `f`. For a commutative monoid the order does not matter
and the positional sums are sums over the dense entries `L.get o n` (`Lemmas.sum_segmentOf_eq_sum`,
`Lemmas.sum_indices_eq_sum`, in `CompressedLemmas.lean`). -/

section Fold

universe w

variable {Y : Type w}

/-- Fold `f` over the stored entries of the segment `o`, in stored order: `f acc n v` for the inner
index `n` and the value `v` at `pointers.start o`, then `pointers.start o + 1`, …, up to `pointers.finish o`. The
additions of a fold that adds happen in stored order. -/
@[specialize] def foldSegment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (init : Y)
    (f : Y → Fin nInner → X → Y) : Y :=
  L.pattern.pointers.foldSegment o init fun acc k => f acc (L.pattern.indices.get k) L.values[k]

/-- Fold `f` over the stored entries whose inner index is `n`: `f acc o v` for every segment `o` that
stores `n`, with the value `v` stored there. The segments are visited in order and each one by
`foldSegment`, so the additions of a fold that adds happen in increasing stored position; the work is
one pass over the stored entries, with no search of the segment of a position. -/
@[specialize] def foldInner (L : CompressedLayout X nOuter nInner) (n : Fin nInner) (init : Y)
    (f : Y → Fin nOuter → X → Y) : Y :=
  Fin.foldl nOuter
    (fun acc o => L.foldSegment o acc fun acc' n' v => if n' = n then f acc' o v else acc') init

/-- Fold `f` over all the stored entries, segment by segment and in stored order within a segment:
`f acc o n v` for the segment `o`, the inner index `n` and the value `v` of every stored entry, in
increasing stored position. -/
@[specialize] def foldStored (L : CompressedLayout X nOuter nInner) (init : Y)
    (f : Y → Fin nOuter → Fin nInner → X → Y) : Y :=
  Fin.foldl nOuter (fun acc o => L.foldSegment o acc fun acc' n v => f acc' o n v) init

end Fold

/-- The values and segments as a ragged tensor: segment `o` of `L.toRagged` is the stored entries of the segment
`o` of `L`. -/
def toRagged (L : CompressedLayout X nOuter nInner) : Tensor.Ragged X nOuter L.pattern.nnz :=
  ⟨L.values, L.pattern.pointers⟩

end CompressedLayout

end NumLean
