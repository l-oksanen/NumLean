/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Internal.LookupMap.CompDispatch

/-!
# Checked index tables: lookup maps and offsets

`LookupMap m n` is a table of `m` entries below `n`: an `IndexArray m` that is `Bounded n`, for the non-affine
index maps (permutations, gathers) that a `Layout` cannot express. The storage of the table (32-bit words, 64-bit
words or `Nat`s) is invisible in the logic, as for every `IndexArray`. `mk?` checks a table with the compiled test
`IndexArray.isBounded` (a `Buffer` of `UInt32` or `UInt64` words enters through `IndexArray.ofBuffer`, without a
copy). `get` reads an entry, `ofFn` and `identity` build tables whose storage is chosen from `n`, `comp` composes
two maps with the kernel `LookupMap.Internal.comp` (`get_comp`), and `Tensor.gather` (`Tensor/Indirect.lean`) uses a
map to read a tensor.

`Offsets nSegments nValues` is the table of the boundaries of `nSegments` consecutive segments of `nValues` values: an
`IndexArray (nSegments + 1)` that is `IndexArray.OffsetsValid nValues` (the one definition of valid offsets, whatever the
storage of the array) and whose last entry is `nValues`. `Offsets.mk?` checks a table with the compiled test
`IndexArray.isOffsetsValid` and one read, and `start`/`finish`/`segmentLength` are the first and the past-the-end position of a segment.
`segmentIndex s t` is the position of the entry `t` of the segment `s` and `foldSegment` folds over a segment in order.
`segmentOf k` is the segment that holds the position `k` (a search; the segment of every position at once is
`Offsets.positions`, `Tensor/Indirect.lean`).

`StableSortOf key σ` says that a permutation `σ` of the positions, a map from a sorted position to a source
position (the convention of the `LookupMap` tables), reads the keys `key` in non-decreasing order and keeps the source
order of equal keys: the specification of a stable sort. It is the specification of each `bucket?` pass and of
`Tensor.radixSort?` (`Tensor/RadixSort.lean`).

The theorems are in `Tensor/LookupLemmas.lean`, in the namespace `Tensor.Lemmas`: for `LookupMap` (namespace
`Tensor.Lemmas.LookupMap`) `ext`, `mk?_eq_some`, `mk?_eq_none`, `get_val`, `getElem_table_lt`, `get_ofFn`,
`getElem_table_ofFn`, `get_identity`, `getElem_table_comp`, `get_comp`, and for `Offsets` (namespace
`Tensor.Lemmas.Offsets`) `mk?_eq_some`, `mk?_eq_none`, `start_eq`, `finish_eq`, `getElem_zero`,
`getElem_le_getElem`, `getElem_le`, `start_le_finish`, `finish_le`, `segmentOf_eq_iff`. The bound of the table of
`comp` is the proof obligation `Lemmas.LookupMap.comp_bounded`, kept in this file, as are the obligations
`Lemmas.Offsets.start_add_segmentLength_le` of `segment` and `segmentIndex`, `Lemmas.Offsets.bounded_table` of the table
(the bound of its words) and `Lemmas.Offsets.exists_lt_finish` of `segmentOf`.
-/

@[expose] public section

namespace NumLean.Tensor

universe w

/-- A rank-one lookup map stored as a table of indices.

`Layout` intentionally remains the affine offset/stride representation used by tensor kernels.
This type represents the distinct, non-affine case needed for permutations and gathers. -/
structure LookupMap (m n : Nat) where
  table : IndexArray m
  bounded : table.Bounded n

namespace LookupMap

variable {l m n : Nat}

/-- Check a table before using it as a lookup map: `some` when every entry is below `n` (decided by the compiled
loop `IndexArray.isBounded`), `none` otherwise. Its meaning is `Lemmas.LookupMap.mk?_eq_some` and
`Lemmas.LookupMap.mk?_eq_none`. -/
def mk? (n : Nat) (table : IndexArray m) : Option (LookupMap m n) :=
  if h : table.Bounded n then some ⟨table, h⟩ else none

/-- Look up an in-range destination index: entry `i` of the table, with one branch on its storage. -/
def get (map : LookupMap m n) (i : Fin m) : Fin n :=
  ⟨map.table[i], map.bounded i⟩

/-- The lookup table of a function `f : Fin m → Fin n`. The storage of the table is chosen from `n`
(`IndexArray.ofFn`). -/
def ofFn (f : Fin m → Fin n) : LookupMap m n where
  table := IndexArray.ofFn n (fun i => (f i).1) (fun i => (f i).2)
  bounded := IndexArray.Lemmas.bounded_ofFn _ _ _

/-- The identity lookup table: `ofFn` of `id`. -/
def identity (n : Nat) : LookupMap n n := ofFn id

/-- The table of the composition `i ↦ outer (inner i)` is below `n`: the proof obligation of `comp`, from
`getElem_comp` (the entries of the kernel are those of `outer` read at the entries of `inner`) and the bound of
`outer`. -/
theorem _root_.NumLean.Tensor.Lemmas.LookupMap.comp_bounded (outer : LookupMap m n) (inner : LookupMap l m) :
    (Internal.comp outer.table inner.table inner.bounded).Bounded n := fun i => by
  rw [Internal.getElem_comp]
  exact outer.bounded _

/-- The composition `i ↦ outer (inner i)` of two lookup maps. Its table is the kernel `Internal.comp` on the
tables (one read of `outer` per entry of `inner`, in the storage of `outer`), not an entry-wise `ofFn` through
`get`. -/
def comp (outer : LookupMap m n) (inner : LookupMap l m) : LookupMap l n where
  table := Internal.comp outer.table inner.table inner.bounded
  bounded := Lemmas.LookupMap.comp_bounded outer inner

end LookupMap

/-- `σ` is a stable sort permutation of the keys `key`: `σ p` is the source position of the entry at the
sorted position `p` (the convention of the `LookupMap` tables), the entries read along
`σ` are non-decreasing, and equal keys keep their source order. -/
structure StableSortOf {n : Nat} (key : Fin n → Nat) (σ : Fin n → Fin n) : Prop where
  injective : Function.Injective σ
  monotone : ∀ p q : Fin n, p ≤ q → key (σ p) ≤ key (σ q)
  stable : ∀ p q : Fin n, p < q → key (σ p) = key (σ q) → σ p < σ q

/-- The offsets of `nSegments` consecutive segments of `nValues` values: `nSegments + 1` valid offsets
(`IndexArray.OffsetsValid nValues`: the first is `0`, they do not decrease, none is above `nValues`) whose last
entry is `nValues`. Segment `i` is the positions `start i ≤ k < finish i`, and the segments cover all `nValues`
positions. The storage of the table is any storage of an `IndexArray`. -/
structure Offsets (nSegments nValues : Nat) where
  /-- The boundaries of the segments: entry `i` is the position where segment `i` starts. -/
  table : IndexArray (nSegments + 1)
  valid : table.OffsetsValid nValues
  getElem_last : table[nSegments] = nValues

namespace Offsets

/-- Check a table before using it as offsets: it is `IndexArray.OffsetsValid nValues`, decided by the compiled test
`IndexArray.isOffsetsValid`, and its last entry is `nValues` (one read). Its meaning is `Lemmas.Offsets.mk?_eq_some`
and `Lemmas.Offsets.mk?_eq_none`. -/
def mk? {nSegments : Nat} (nValues : Nat) (table : IndexArray (nSegments + 1)) :
    Option (Offsets nSegments nValues) :=
  if h : table.OffsetsValid nValues then
    if hl : table[nSegments] = nValues then some ⟨table, h, hl⟩ else none
  else none

/-- The position where segment `i` starts: entry `i` of the table. -/
def start {nSegments nValues : Nat} (o : Offsets nSegments nValues) (i : Fin nSegments) : Nat :=
  o.table[i.castSucc]

/-- The position where segment `i` ends (the start of the next one): entry `i + 1` of the table. -/
def finish {nSegments nValues : Nat} (o : Offsets nSegments nValues) (i : Fin nSegments) : Nat :=
  o.table[i.succ]

/-- The number of positions of segment `s`: `finish s - start s`. It fits: `Lemmas.Offsets.start_add_segmentLength_le`. -/
def segmentLength {nSegments nValues : Nat} (o : Offsets nSegments nValues) (s : Fin nSegments) : Nat :=
  o.finish s - o.start s

/-- The segment fits in the values: `start s + segmentLength s ≤ nValues`. The proof obligation of `segment` (so it
is with the definition, as `LookupMap.comp_bounded` is). -/
theorem _root_.NumLean.Tensor.Lemmas.Offsets.start_add_segmentLength_le {nSegments nValues : Nat}
    (o : Offsets nSegments nValues) (s : Fin nSegments) : o.start s + o.segmentLength s ≤ nValues := by
  have h₁ : o.start s ≤ o.finish s :=
    IndexArray.Lemmas.OffsetsValid.le_of_le o.valid (Fin.castSucc_le_succ s)
  have h₂ : o.finish s ≤ nValues := o.valid.getElem_le s.succ
  unfold segmentLength
  omega

/-- The entries of `x` in segment `s`, copied (`IndexArray.extract`, in the storage of `x`): entry `k` is
`x[o.start s + k]` (`Lemmas.Offsets.getElem_segment`). -/
def segment {nSegments nValues : Nat} (o : Offsets nSegments nValues) (x : IndexArray nValues)
    (s : Fin nSegments) : IndexArray (o.segmentLength s) :=
  x.extract (o.start s) (o.segmentLength s) (Lemmas.Offsets.start_add_segmentLength_le o s)

/-- The entries of the table are at most `nValues`, so they are below `m` if `nValues < m`. The proof obligation of
`IndexArray.toBuffer` for the table (`CompressedPattern.pointersBuffer`), so it is with the definitions. -/
theorem _root_.NumLean.Tensor.Lemmas.Offsets.bounded_table {nSegments nValues : Nat}
    (o : Offsets nSegments nValues) (m : Nat) (h : nValues < m) : o.table.Bounded m := fun i =>
  Nat.lt_of_le_of_lt (o.valid.getElem_le i) h

/-- The position of the entry `t` of the segment `s`: `start s + t`. -/
def segmentIndex {nSegments nValues : Nat} (o : Offsets nSegments nValues) (s : Fin nSegments)
    (t : Fin (o.segmentLength s)) : Fin nValues :=
  ⟨o.start s + t.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _)
    (Lemmas.Offsets.start_add_segmentLength_le o s)⟩

/-- Fold `f` over the positions of the segment `s`, in increasing order: `f acc k` for `k = start s`,
`start s + 1`, …, up to `finish s` (exclusive). `@[specialize]`, so that the loop of a caller is compiled for
its function `f`. -/
@[specialize] def foldSegment {nSegments nValues : Nat} {Y : Type w} (o : Offsets nSegments nValues)
    (s : Fin nSegments) (init : Y) (f : Y → Fin nValues → Y) : Y :=
  Fin.foldl (o.segmentLength s) (fun acc t => f acc (o.segmentIndex s t)) init

/-- Every position `k` lies below the end of some segment: the last segment ends at `nValues`. The proof obligation of
`segmentOf` (so it is with the definition). -/
theorem _root_.NumLean.Tensor.Lemmas.Offsets.exists_lt_finish {nSegments nValues : Nat}
    (o : Offsets nSegments nValues) (k : Fin nValues) : ∃ s : Fin nSegments, k.1 < o.finish s := by
  rcases nSegments with _ | m
  · have h0 : o.table[0] = 0 := o.valid.getElem_zero
    have h1 := o.getElem_last
    exact absurd (h1.symm.trans h0) (by have := k.2; omega)
  · exact ⟨Fin.last m, by
      show k.1 < o.table[m + 1]
      rw [o.getElem_last]
      exact k.2⟩

/-- The segment that holds the position `k`: the first segment that ends after `k` (`Fin.find`). It is the segment
`s` with `start s ≤ k < finish s` (`Lemmas.Offsets.segmentOf_eq_iff`). Computed by a search over the segments; the
segment of every position at once is `Offsets.positions` with `so = 1`, `si = 0` (`Tensor/Indirect.lean`). -/
def segmentOf {nSegments nValues : Nat} (o : Offsets nSegments nValues) (k : Fin nValues) : Fin nSegments :=
  Fin.find (fun s : Fin nSegments => k.1 < o.finish s) (Lemmas.Offsets.exists_lt_finish o k)

end Offsets

end NumLean.Tensor
