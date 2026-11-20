module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.Internal.Compressed.Entry

/-!
# `CompressedPattern`: the layout of CSR and CSC

A compressed matrix with `nOuter` segments (the rows of a CSR matrix, the columns of a CSC matrix) over
inner indices below `nInner` is three flat arrays, as in SuiteSparse: `pointers` (`nOuter + 1`
entries), `indices` (`nnz` entries) and, in `CompressedLayout`, `values` (`nnz` entries). The segment
`o` is the stored positions `pointers[o] ≤ k < pointers[o + 1]`.

The invariant is checked data (`Valid`): the pointers are monotone from `0` to `nnz`, and in every
segment the indices are below `nInner` and strictly increasing (sorted, no duplicate). It is
the same layout for both formats, which differ only in what the outer index means.

A compressed matrix is a ragged array of sparse segments: `Ragged` offsets (`IndexArray.OffsetsValid`
for any storage) together with an inner index array that shares the offsets. `Tensor.Ragged` has
`offsets : Buffer UInt64`, so the layout is written here; a `Ragged` over `IndexArray` is deferred to the
index-storage unification (`Ragged.offsets` and `Tensor.OffsetsValid` are
fixed to `Buffer UInt64`).

`find` looks up an inner index in a segment by bisection, `outer` is the segment that holds a stored
position, `segmentLength` is the number of stored entries of a segment, and `CompressedLayout.get` is the entry
at `(o, n)`. `foldSegment`, `foldInner` and `foldStored` fold the stored entries in stored order (`@[specialize]`);
their laws, and the laws of `outer`, are in `Tensor/CompressedLemmas.lean`. The kernels over the pointers and
indices (the segment loops, the search of a segment, the expansion of the positions) are in
`Tensor/Internal/Compressed/`.
-/

@[expose] public section

namespace NumLean

universe u v

/-- The pointers and indices of a compressed matrix with `nOuter` segments of inner indices below
`nInner`: `nnz` stored entries, the pointers monotone from `0` to `nnz`, and the indices bounded and
strictly increasing within each segment. -/
structure CompressedPattern (nOuter nInner : Nat) where
  /-- The number of stored entries. -/
  nnz : Nat
  /-- The start of every segment, and `nnz` at the end. -/
  pointers : IndexArray (nOuter + 1)
  /-- The inner index of every stored entry. -/
  indices : IndexArray nnz
  pointersValid : pointers.OffsetsValid nnz
  getElem_pointers_last : pointers[nOuter] = nnz
  bounded : indices.Bounded nInner
  sorted : ∀ o : Fin nOuter, indices.Sorted pointers[o.castSucc] pointers[o.succ]

namespace CompressedPattern

section Valid

variable {nOuter nInner k : Nat}

/-- The arrays `pointers` and `indices` are the pointers and indices of a compressed pattern: the four
facts of the fields of `CompressedPattern`. -/
def Valid (nInner : Nat) (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) : Prop :=
  pointers.OffsetsValid k ∧ pointers[nOuter] = k ∧ indices.Bounded nInner ∧
    ∀ o : Fin nOuter, indices.Sorted pointers[o.castSucc] pointers[o.succ]

/-- `Valid` is decided by the checks of the four facts: `IndexArray.isOffsetsValid` (one loop), the
last pointer, `IndexArray.isBounded` (one loop) and `IndexArray.isSorted` for every segment
(`Nat.decideForallFin`, one loop per segment). It is a `def` and the instance only names it: the
compiler specialises `Nat.decideForallFin` to the loop over the segments in a `def`, and compiles it in the
body of an `instance` to a closure `pap` and the generic `Nat.allTR.loop`. -/
def decideValid (nInner : Nat) (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Decidable (Valid nInner pointers indices) :=
  haveI : Decidable (pointers[nOuter] = k) := Nat.decEq _ _
  haveI := Nat.decideForallFin nOuter fun o : Fin nOuter =>
    indices.Sorted pointers[o.castSucc] pointers[o.succ]
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (nInner : Nat) (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Decidable (Valid nInner pointers indices) :=
  decideValid nInner pointers indices

/-- The pattern of valid arrays. -/
def ofValid (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k)
    (h : Valid nInner pointers indices) : CompressedPattern nOuter nInner :=
  ⟨k, pointers, indices, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The pattern with the pointers `pointers` and the indices `indices`, if they satisfy the invariant
(`Valid`, checked by `decideValid`). -/
def mk? (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Option (CompressedPattern nOuter nInner) :=
  if h : Valid nInner pointers indices then some (ofValid pointers indices h) else none

end Valid

variable {nOuter nInner : Nat}

/-- Equality of patterns: the numbers of entries, then the pointers and the indices, decided by the
loops over the entries. It is a `def` and the instance only names it: in the body of an `instance` the
compiler turns the two loops `Nat.decideForallFin` into closures `pap` and the generic `Nat.allTR.loop`,
and in a `def` it specialises them to the packed loops. -/
def decideEq (p q : CompressedPattern nOuter nInner) : Decidable (p = q) :=
  match p, q with
  | ⟨a, ptr, x, h1, h2, h3, h4⟩, ⟨b, ptr', y, h1', h2', h3', h4'⟩ =>
    if h : a = b then
      match b, h with
      | _, rfl =>
        decidable_of_iff (ptr = ptr' ∧ x = y)
          ⟨fun ⟨e, e'⟩ => by subst e e'; rfl, fun e => by cases e; exact ⟨rfl, rfl⟩⟩
    else
      isFalse fun e => h (by cases e; rfl)

instance : DecidableEq (CompressedPattern nOuter nInner) := decideEq

/-- The pattern with no stored entry: every pointer is `0`. -/
def empty (nOuter nInner : Nat) : CompressedPattern nOuter nInner :=
  let zeros : IndexArray (nOuter + 1) := IndexArray.ofFn 1 (fun _ => 0) (fun _ => Nat.one_pos)
  have hz : ∀ i : Fin (nOuter + 1), zeros[i] = 0 := fun i => IndexArray.Lemmas.getElem_ofFn _ _ _ i
  ⟨0, zeros, IndexArray.ofFn nInner (fun i : Fin 0 => i.elim0) (fun i => i.elim0),
    ⟨Nat.succ_pos _, hz _, fun i hi => Nat.le_of_eq ((hz ⟨i, by omega⟩).trans (hz ⟨i + 1, hi⟩).symm),
      fun i => Nat.le_of_eq (hz i)⟩, hz _, fun i => i.elim0, fun o i => i.elim0⟩

variable (p : CompressedPattern nOuter nInner)

/-- The first stored position of the segment `o`: `pointers[o]`. -/
def start (o : Fin nOuter) : Nat := p.pointers[o.castSucc]

/-- The end of the segment `o`, exclusive: `pointers[o + 1]`. -/
def stop (o : Fin nOuter) : Nat := p.pointers[o.succ]

theorem start_eq (o : Fin nOuter) : p.start o = p.pointers[o.1] := rfl

theorem stop_eq (o : Fin nOuter) : p.stop o = p.pointers[o.1 + 1] := rfl

/-- The start of the segment `o` as a `USize`, read at the `USize` position `o`: `pointers[o]` by the machine-word
read `IndexArray.Internal.uentry` (a word read and its `USize` conversion, no `Nat` formed). It is
`(p.start o).toUSize` (`Internal.ustart_eq`). -/
@[inline] def Internal.ustart (o : USize) (ho : o.toNat < nOuter) : USize :=
  IndexArray.Internal.uentry p.pointers o (Nat.lt_succ_of_lt ho)

/-- The position `o + 1` of the pointers, in `USize` arithmetic, is a position of the pointers: it is `o.toNat + 1`
or, where it wraps, `0`. -/
theorem Internal.toNat_add_one_lt (o : USize) (ho : o.toNat < nOuter) : (o + 1).toNat < nOuter + 1 := by
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.succ_lt_succ ho)

/-- The end of the segment `o` as a `USize`, read at the `USize` position `o + 1` (a `USize` addition, no `Nat`
arithmetic): `pointers[o + 1]` by the machine-word read `IndexArray.Internal.uentry`. It is `(p.stop o).toUSize`
where `o + 1` does not wrap (`Internal.ustop_eq`). -/
@[inline] def Internal.ustop (o : USize) (ho : o.toNat < nOuter) : USize :=
  IndexArray.Internal.uentry p.pointers (o + 1) (Internal.toNat_add_one_lt o ho)

theorem Internal.ustart_eq (o : USize) (ho : o.toNat < nOuter) :
    Internal.ustart p o ho = (p.start ⟨o.toNat, ho⟩).toUSize :=
  IndexArray.Internal.uentry_eq_getElem _ _ _

theorem Internal.ustop_eq (o : USize) (ho : o.toNat < nOuter) (hU : o.toNat + 1 < USize.size) :
    Internal.ustop p o ho = (p.stop ⟨o.toNat, ho⟩).toUSize := by
  have e : (o + 1).toNat = o.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hU]
  refine (IndexArray.Internal.uentry_eq_getElem _ _ _).trans ?_
  show (p.pointers.get ⟨(o + 1).toNat, _⟩).toUSize = (p.pointers.get _).toUSize
  congr 2
  exact Fin.ext e

theorem start_le_stop (o : Fin nOuter) : p.start o ≤ p.stop o :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (by simp))

theorem stop_le_nnz (o : Fin nOuter) : p.stop o ≤ p.nnz :=
  IndexArray.Lemmas.OffsetsValid.le_nValues p.pointersValid _

theorem start_le_nnz (o : Fin nOuter) : p.start o ≤ p.nnz :=
  (p.start_le_stop o).trans (p.stop_le_nnz o)

/-- The segments follow each other: the end of a segment is at most the start of a later one. -/
theorem stop_le_start {o o' : Fin nOuter} (h : o < o') : p.stop o ≤ p.start o' :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (by have := Fin.lt_def.1 h; show o.1 + 1 ≤ o'.1; omega))

theorem start_mono {o o' : Fin nOuter} (h : o ≤ o') : p.start o ≤ p.start o' :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (Fin.le_def.1 h))

theorem stop_mono {o o' : Fin nOuter} (h : o ≤ o') : p.stop o ≤ p.stop o' :=
  IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid (Fin.le_def.2 (Nat.succ_le_succ (Fin.le_def.1 h)))

/-- The position of the inner index `n` among the stored entries of the segment `o`, by binary search
in the sorted indices of the segment. -/
def find (o : Fin nOuter) (n : Nat) : Option (Fin p.nnz) :=
  p.indices.findSorted (p.start o) (p.stop o) n

theorem find_eq_some_iff (o : Fin nOuter) (n : Nat) (k : Fin p.nnz) :
    p.find o n = some k ↔ p.start o ≤ k.1 ∧ k.1 < p.stop o ∧ p.indices[k] = n :=
  IndexArray.Lemmas.findSorted_eq_some_iff (p.sorted o) n k

theorem find_eq_none_iff (o : Fin nOuter) (n : Nat) :
    p.find o n = none ↔ ∀ k : Fin p.nnz, p.start o ≤ k.1 → k.1 < p.stop o → p.indices[k] ≠ n :=
  IndexArray.Lemmas.findSorted_eq_none_iff (p.sorted o) n

/-- Every stored position lies below the end of some segment. -/
theorem exists_lt_stop (k : Fin p.nnz) : ∃ o : Fin nOuter, k.1 < p.stop o := by
  rcases nOuter with _ | m
  · have h0 := IndexArray.Lemmas.OffsetsValid.zero p.pointersValid
    have h1 := p.getElem_pointers_last
    exact absurd (h1.symm.trans h0) (by have := k.2; omega)
  · exact ⟨Fin.last m, by
      show k.1 < p.pointers[m + 1]
      rw [p.getElem_pointers_last]
      exact k.2⟩

/-- The segment that holds the stored position `k`: the first segment that ends after `k`. -/
def outer (k : Fin p.nnz) : Fin nOuter :=
  Fin.find (fun o : Fin nOuter => k.1 < p.stop o) (p.exists_lt_stop k)

/-- The number of stored entries of the segment `o`. -/
def segmentLength (o : Fin nOuter) : Nat := p.stop o - p.start o

theorem start_add_segmentLength (o : Fin nOuter) : p.start o + p.segmentLength o = p.stop o := by
  have := p.start_le_stop o
  unfold segmentLength; omega

theorem start_add_segmentLength_le (o : Fin nOuter) : p.start o + p.segmentLength o ≤ p.nnz :=
  (p.start_add_segmentLength o).symm ▸ p.stop_le_nnz o

end CompressedPattern

/-- A compressed matrix: a pattern and the values at its stored entries, `values[k]` at the stored
position `k`. -/
structure CompressedLayout (X : Type u) (nOuter nInner : Nat)
    {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] where
  /-- The pointers and indices. -/
  pattern : CompressedPattern nOuter nInner
  /-- The stored values. -/
  values : Tensor X (Fin pattern.nnz)

namespace CompressedLayout

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The layout of the pointers, indices and values, if the pointers and indices satisfy the invariant
of `CompressedPattern`. -/
def mk? {k : Nat} (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) : Option (CompressedLayout X nOuter nInner) :=
  if h : CompressedPattern.Valid nInner pointers indices then
    some ⟨CompressedPattern.ofValid pointers indices h, values⟩
  else
    none

/-- The entry at the segment `o` and the inner index `n`: the stored value if `n` is stored in the
segment `o`, found by binary search, and `0` otherwise. -/
def get [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Fin nInner) : X :=
  Tensor.Internal.entry L.values (L.pattern.find o n.1)

theorem get_of_find_eq_some [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) (k : Fin L.pattern.nnz) (h : L.pattern.find o n.1 = some k) :
    L.get o n = L.values[k] := by
  simp only [get, h, Tensor.Internal.entry]

theorem get_of_find_eq_none [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) (h : L.pattern.find o n.1 = none) : L.get o n = 0 := by
  simp only [get, h, Tensor.Internal.entry]

/-! ### The folds

`foldSegment L o init f` folds the stored entries of the segment `o` (a row of CSR, a column of CSC) in
stored order; `foldInner L n init f` folds the stored entries whose inner index is `n`, segment by segment, so
in increasing stored position; `foldStored L init f` folds all the stored entries, segment by segment. They are
the loops the products and the symmetry check are stated with: the fold fixes the order of the additions, so
at floats they are the specification of a sequential evaluation and nothing more. They are `@[specialize]`, so
that the loops of a caller are compiled for its function `f`. For a commutative monoid the order does not matter
and the folds that add are sums over the dense entries `L.get o n` (`foldSegment_add_eq_sum`,
`foldInner_add_eq_sum`, in `CompressedLemmas.lean`). -/

section Fold

universe w

variable {Y : Type w}

/-- The stored position of the entry `t` of the segment `o`: `start o + t`. -/
def segmentPosition (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.segmentLength o)) : Fin L.pattern.nnz :=
  ⟨L.pattern.start o + t.1, by have := L.pattern.start_add_segmentLength_le o; omega⟩

/-- The inner index of the stored position `k`, as a `Fin nInner` (the pattern is bounded). -/
def innerIndex (L : CompressedLayout X nOuter nInner) (k : Fin L.pattern.nnz) : Fin nInner :=
  ⟨L.pattern.indices[k], L.pattern.bounded k⟩

/-- Fold `f` over the stored entries of the segment `o`, in stored order: `f acc n v` for the inner
index `n` and the value `v` at `start o`, then `start o + 1`, …, up to `stop o`. The additions of a
fold that adds happen in stored order. -/
@[specialize] def foldSegment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (init : Y)
    (f : Y → Fin nInner → X → Y) : Y :=
  Fin.foldl (L.pattern.segmentLength o)
    (fun acc t => f acc (L.innerIndex (L.segmentPosition o t)) L.values[L.segmentPosition o t]) init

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

end CompressedLayout

end NumLean
