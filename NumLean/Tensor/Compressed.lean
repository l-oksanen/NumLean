module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Algebra.Ops
public import NumLean.Tensor.Notation

/-!
# `CompressedPattern`: the layout of CSR and CSC

A compressed matrix with `nOuter` segments (the rows of a CSR matrix, the columns of a CSC matrix) over
inner indices below `nInner` is three flat arrays, as in SuiteSparse: `pointers` (`nOuter + 1`
entries), `indices` (`nnz` entries) and, in `CompressedLayout`, `values` (`nnz` entries). The segment
`o` is the stored positions `pointers[o] ≤ k < pointers[o + 1]`. The invariant is checked data
(`Valid`, `decideValid`, `mk?`): monotone pointers from `0` to `nnz`, and in every segment indices below
`nInner` and strictly increasing. It is the same layout for both formats.

* `CompressedPattern`: `start`, `stop`, `segmentLength`, `find` (an inner index in a segment, by bisection),
  `outer` (the segment of a stored position), `empty`, `ofValid` (from the proof of `Valid`), `decideEq` (the
  `DecidableEq` instance).
* `CompressedLayout`: a pattern and its values; `get` is the entry at `(o, n)`, `0` where nothing is stored;
  `foldSegment`, `foldInner`, `foldStored` fold the stored entries in stored order (`@[specialize]`);
  `segmentPosition`, `innerIndex`.
* `pointersBuffer`, `indicesBuffer` and `ofBuffers`: the arrays as buffers of `UInt32` or `UInt64` words, for foreign code.
* `Zero`, `SMul K`, `Neg` and `addSamePattern` act on the values and keep the pattern: `O(nnz)`, no index moves.

The theorems are in `Tensor/CompressedLemmas.lean`, in `CompressedPattern.Lemmas` and `CompressedLayout.Lemmas`:
`start_le_stop`, `stop_le_nnz`, `find_eq_some_iff`, `get_of_find_eq_some`, `get_smul`, `foldSegment_add_eq_sum`, …
The proof obligations kept here are `CompressedPattern.Lemmas.exists_lt_stop` (for `outer`),
`CompressedPattern.Lemmas.start_add_segmentLength_le` (for `segmentPosition`) and `pointers_bounded` and
`indices_bounded` (for the buffers). The segment loops over the pointers and indices are in
`Tensor/Internal/Compressed/`; the search of a segment and the expansion of the positions are on `Offsets`
(`Tensor/Internal/Offsets/`).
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

/-- The position of the inner index `n` among the stored entries of the segment `o`, by binary search
in the sorted indices of the segment. -/
def find (o : Fin nOuter) (n : Nat) : Option (Fin p.nnz) :=
  p.indices.findSorted (p.start o) (p.stop o) n

/-- The number of stored entries of the segment `o`. -/
def segmentLength (o : Fin nOuter) : Nat := p.stop o - p.start o

/-! ### Proof obligations

What `outer` and `segmentPosition` need: a stored position lies below the end of some segment, and a segment
lies inside the stored entries. -/

/-- Every stored position lies below the end of some segment. -/
theorem Lemmas.exists_lt_stop (k : Fin p.nnz) : ∃ o : Fin nOuter, k.1 < p.stop o := by
  rcases nOuter with _ | m
  · have h0 := IndexArray.Lemmas.OffsetsValid.zero p.pointersValid
    have h1 := p.getElem_pointers_last
    exact absurd (h1.symm.trans h0) (by have := k.2; omega)
  · exact ⟨Fin.last m, by
      show k.1 < p.pointers[m + 1]
      rw [p.getElem_pointers_last]
      exact k.2⟩

/-- The segment `o` ends at or before `nnz`: `start o + segmentLength o ≤ nnz`. Proof obligation of
`segmentPosition`. -/
theorem Lemmas.start_add_segmentLength_le (o : Fin nOuter) :
    p.start o + p.segmentLength o ≤ p.nnz := by
  have h1 := IndexArray.Lemmas.OffsetsValid.le_of_le p.pointersValid
    (i := o.castSucc) (j := o.succ) (Fin.le_def.2 (by simp))
  have h2 := IndexArray.Lemmas.OffsetsValid.le_nValues p.pointersValid o.succ
  unfold segmentLength start stop
  omega

/-- The segment that holds the stored position `k`: the first segment that ends after `k`. -/
def outer (k : Fin p.nnz) : Fin nOuter :=
  Fin.find (fun o : Fin nOuter => k.1 < p.stop o) (Lemmas.exists_lt_stop p k)

/-! ### Foreign code

The arrays as buffers of `UInt32` or `UInt64` words, for the C kernels of SuiteSparse and BLAS-like libraries.
`pointersBuffer W` and `indicesBuffer W` hand out the pointers and the indices as `Buffer UInt32` (`cs_di`) or
`Buffer UInt64` (`cs_dl`), with no copy when the stored words have that width and a converted copy otherwise
(`IndexArray.toBuffer`); the bounds that the signed words need are hypotheses (`nnz < IndexWord.bound W`,
`nInner ≤ IndexWord.bound W`). `ofBuffers` wraps foreign arrays without a copy and checks the invariant (`mk?`):
a word that is not below `nInner`, such as a negative `int32_t`, makes the result `none`. The laws are
`Lemmas.size_pointersBuffer`, `size_indicesBuffer`, `get_pointersBuffer` and `get_indicesBuffer`. -/

section Foreign

open IndexArray (IndexWord)

/-- The entries of the pointers are at most `nnz`, so they are below `m` if `nnz < m`. -/
theorem Lemmas.pointers_bounded (m : Nat) (h : p.nnz < m) : p.pointers.Bounded m := fun i =>
  Nat.lt_of_le_of_lt (IndexArray.Lemmas.OffsetsValid.le_nValues p.pointersValid i) h

/-- The indices are below `nInner`, so below `m` if `nInner ≤ m`. -/
theorem Lemmas.indices_bounded (m : Nat) (h : nInner ≤ m) : p.indices.Bounded m :=
  IndexArray.Lemmas.Bounded.mono p.bounded h

/-- The pointers as words of `W` (`W := UInt32`: the `int32_t` of `cs_di`, `W := UInt64`: the `int64_t` of
`cs_dl`): the stored buffer if the pointers are stored in words of `W`, a copy otherwise. For foreign code. -/
def pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (h : p.nnz < IndexWord.bound W) : Buffer W :=
  p.pointers.toBuffer W (CompressedPattern.Lemmas.pointers_bounded p _ h)

/-- The indices as words of `W` (`int32_t` of `cs_di`, `int64_t` of `cs_dl`): the stored buffer if the
indices are stored in words of `W`, a copy otherwise. For foreign code. -/
def indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (h : nInner ≤ IndexWord.bound W) : Buffer W :=
  p.indices.toBuffer W (CompressedPattern.Lemmas.indices_bounded p _ h)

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
of `CompressedPattern`. -/
def mk? {k : Nat} (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k)
    (values : X^[k]) : Option (CompressedLayout X nOuter nInner) :=
  if h : CompressedPattern.Valid nInner pointers indices then
    some ⟨CompressedPattern.ofValid pointers indices h, values⟩
  else
    none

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
and the folds that add are sums over the dense entries `L.get o n` (`Lemmas.foldSegment_add_eq_sum`,
`Lemmas.foldInner_add_eq_sum`, in `CompressedLemmas.lean`). -/

section Fold

universe w

variable {Y : Type w}

/-- The stored position of the entry `t` of the segment `o`: `start o + t`. -/
def segmentPosition (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.segmentLength o)) : Fin L.pattern.nnz :=
  ⟨L.pattern.start o + t.1, by have := CompressedPattern.Lemmas.start_add_segmentLength_le L.pattern o; omega⟩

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
