module

public import NumLean.Tensor.Notation
public import NumLean.Mathlib.Data.Nat.All
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.TensorType
public import NumLean.Interface.TensorScatter
public import NumLean.Interface.Host.TensorType
public import NumLean.Tensor.View
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas
public import NumLean.Tensor.Internal.BucketCertificate
public import NumLean.Tensor.Internal.BucketSort
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Internal.Gather.Dispatch
public import NumLean.Tensor.Internal.ScatterAdd.Dispatch
public import NumLean.Tensor.Internal.CountOffsetsDispatch

/-!
# Indirect access: lookup maps, gathers, scatters, ragged tensors, bucketing

Reading and writing tensors through index maps that a `Layout` cannot express:

* `gather xs map` through a lookup map `LookupMap m n` (`Tensor/Lookup.lean`, a table of any storage): the tensor with
  entry `i` equal to `xs[map.get i]`;
* `scatterAdd dst map src` through a lookup map: `dst` with `src[k]` added at `map.get k`, in table order, a
  repeated position accumulating; `View.scatterAdd`: the same through the layouts of two views;
* `Ragged X nSegments nValues`: packed CSR data, the values of a vector and the `Offsets nSegments nValues` of
  `Tensor/Lookup.lean` (`mk?`, `start`, `finish`, `segmentLength`, `segmentIndex`, `segment`, all on `Fin nSegments`);
* `bucket? nBuckets keys`: a stable counting sort of positions by packed keys, giving the
  proof-carrying `Bucketed nBuckets n` (`gather`, `toRagged`, `sourceMap`);
* `StableSortOf key σ`: the specification of a stable sort permutation, and `countOffsets nBuckets keys h`:
  the counting step of a counting sort on keys in an `IndexArray`.

`Ragged` carries its offsets as an `Offsets` (an `IndexArray` that `Offsets.mk?` checks with the compiled test
`IndexArray.isOffsetsValid`), so `Ragged.mk?` takes an `IndexArray`. `Bucketed` (like `LookupMap`) carries one
`valid` field, of a `Prop` structure with named fields, which `mk?` decides with `Nat.decideForallFin`; its
tables are `UInt64` buffers (`UInt64.toUSize` is free on 64-bit targets), read as a `Nat` with `Buffer.getNat!`,
and `Bucketed.toRagged` wraps its offsets buffer as an `IndexArray` without a copy.

The theorems are in `Tensor/IndirectLemmas.lean`, in the namespace `Tensor.Lemmas`, except the two
proof obligations of the definitions, `Lemmas.Ragged.start_add_segmentLength_le` and
`Lemmas.Bucketed.offsetsValid`.
-/

@[expose] public section

namespace NumLean.Tensor

/-! ## Gathering entries through a lookup map

`Tensor.gather xs map` is the tensor whose entry `i` is `xs[map.get i]`, for a lookup map `LookupMap m n`
(`Tensor/Lookup.lean`) that need not be affine, whose table is an `IndexArray` of any storage. It is one
`TensorType.copyGather` on the flat components, which runs the gather dispatch `Tensor.Internal.gatherBlocks`
(`Tensor/Internal/Gather/Dispatch.lean`): the size rule and one match on the storage of the table run one kernel at
`UInt32`, `UInt64` or `Nat` entries. `getElem_gather` is its entry law. The gather of an index array through a lookup
map is the composition `LookupMap.comp`, and the gather through an index array and its bound is `gather` through the
lookup map `⟨idx, h⟩`. -/

section Gather

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather rank-one tensor elements through a possibly non-affine lookup map.

The result is allocated by `TensorType.copyGather` on the flat components (no destination to
fill first). -/
def gather {m n : Nat} (xs : X^[n]) (map : LookupMap m n) : X^[m] :=
  ofFlat (TensorType.copyGather (width := nX) xs.flat map)

end Gather

/-! ## Scatter-add

`Tensor.scatterAdd dst map src` is the indirect scatter-add: `dst` with, for `k = 0, 1, …, m - 1` in this order,
`src[k]` added at the position `map.get k` of a lookup map `LookupMap m n` (`Tensor/Lookup.lean`, a table of any
storage), with `X`'s `+` and the accumulator on the left. A position that the table repeats accumulates, and the
update is in place when `dst` is exclusive. It is one line, a call of `Tensor.Internal.scatterAdd`
(`Tensor/Internal/ScatterAdd/Dispatch.lean`): the size rule and one match on the storage of the table run one kernel
at `UInt32`, `UInt64` or `Nat` entries, the shared block loop `ArrayType.Internal.blocksLoop` with the element
operation `ArrayType.Internal.addElem` (`Storage/Internal/Scatter.lean`). Its law is `Lemmas.getElem_scatterAdd`, the
order-independent sum at a commutative monoid: `dst[i] + ∑ k with map.get k = i, src[k]`.

`View.scatterAdd` is the affine scatter-add: the entries of a source view added into a destination view through their
layouts, which may repeat a location, accumulated in logical traversal order (`TensorScatterAddOps`). -/

section Scatter

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- `dst` with `src[k]` added at the position `map.get k`, for `k = 0, 1, …, m - 1` in order, with `X`'s `+` and the
accumulator on the left: a repeated position accumulates. In place when `dst` is exclusive. -/
@[inline] def scatterAdd [Add X] {m n : Nat} (dst : X^[n]) (map : LookupMap m n) (src : X^[m]) : X^[n] :=
  Internal.scatterAdd dst map src

end Scatter

section ViewScatter

variable {Ks : Type} {K : Type} [Add K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [TensorScatterAddOps Ks K]

/-- Scatter-add from a scalar source view into a scalar destination view backed by packed vectors, through their
layouts: the destination layout may be non-injective, and repeated locations accumulate in logical traversal
order (`TensorScatterAddOps.tensorScatterAdd`). -/
def View.scatterAdd {m n nJ : Nat} {J : Type} {r : Rank} {shape : Shape r}
    [IndexType J nJ] [TensorIndexType J nJ r shape]
    (src : View K J (Fin n)) (dst : View K J (Fin m)) : K^[m] :=
  TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K) src.data src.layout dst.data dst.layout

end ViewScatter

/-! ## Ragged tensors

`Ragged X nSegments nValues` is packed CSR data: the `values` of a vector tensor and the `Offsets nSegments nValues`
(`Tensor/Lookup.lean`) of `nSegments` segments. `mk?` checks an `IndexArray` of offsets at run time. Segment `i`,
`i : Fin nSegments`, is the run of values from `start i` to `finish i`; `segment` reads it as a view of the values,
and the segment lemmas (`start_le_finish`, `segmentLength`, …) are stated next to the definitions.
`Tensor.Bucketed.toRagged` produces ragged tensors. -/

section Ragged

/-- Packed CSR ragged data: `nSegments` segments of the `nValues` packed `values`, delimited by checked offsets.
`values` and `offsets` retain their packed representations; only segment metadata is computed when a segment view
is requested. -/
structure Ragged (X : Type u) (nSegments nValues : Nat)
    {Ks : Type v} {K : Type w} {nX : Nat}
    [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] where
  values : X^[nValues]
  offsets : Offsets nSegments nValues

namespace Ragged

variable {X : Type u} {nSegments nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Check CSR offsets before constructing a ragged tensor (`Offsets.mk?`). -/
def mk? (values : X^[nValues]) (offsets : IndexArray (nSegments + 1)) :
    Option (Ragged X nSegments nValues) :=
  match Offsets.mk? nValues offsets with
  | some o => some { values, offsets := o }
  | none => none

/-- The first packed value index in a segment. -/
def start (xs : Ragged X nSegments nValues) (i : Fin nSegments) : Nat := xs.offsets.start i

/-- The exclusive packed value index after a segment. -/
def finish (xs : Ragged X nSegments nValues) (i : Fin nSegments) : Nat := xs.offsets.finish i

/-- The number of packed values in a segment. -/
def segmentLength (xs : Ragged X nSegments nValues) (i : Fin nSegments) : Nat :=
  xs.finish i - xs.start i

/-- The segment interval fits entirely in the packed value payload: the proof obligation of
`segmentIndex` and `segment`. -/
theorem _root_.NumLean.Tensor.Lemmas.Ragged.start_add_segmentLength_le (xs : Ragged X nSegments nValues)
    (i : Fin nSegments) : xs.start i + xs.segmentLength i ≤ nValues := by
  have h₁ : xs.start i ≤ xs.finish i := Lemmas.Offsets.start_le_finish xs.offsets i
  have h₂ : xs.finish i ≤ nValues := Lemmas.Offsets.finish_le xs.offsets i
  unfold segmentLength
  omega

/-- The payload index selected by a segment-relative index. -/
def segmentIndex (xs : Ragged X nSegments nValues) (i : Fin nSegments)
    (j : Fin (xs.segmentLength i)) : Fin nValues :=
  ⟨xs.start i + j.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (Lemmas.Ragged.start_add_segmentLength_le xs i)⟩

/-- A zero-copy contiguous view of one CSR segment. -/
def segment (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    Tensor.View X (Fin (xs.segmentLength i)) (Fin nValues) where
  data := xs.values
  layout := Layout.contiguous1D (xs.start i) (Lemmas.Ragged.start_add_segmentLength_le xs i)

end Ragged

end Ragged

/-! ## Stable bucketing of packed keys

`Tensor.bucket? nBuckets keys` sorts the source positions `0 … n - 1` stably by their key, a
packed `Buffer UInt64` of values below `nBuckets`, and returns the result as proof-carrying
metadata `Tensor.Bucketed nBuckets n`, or `none` when a key is out of range
(`bucket?_eq_none_of_key_out_of_range`).

`Bucketed` holds the four packed tables and `valid`, a `Bucketed.Certificate` of them. The
certificate guarantees, for the tables `keys`, `permutation` (sorted position to source position),
`inverse` and `offsets`:
* `permutation` and `inverse` are mutually inverse bijections of `Fin n`, and every key is
  `< nBuckets`;
* the keys are sorted along the sorted positions, and equal keys keep their source order
  (stability);
* bucket `b` is exactly the sorted positions `p` with `offsets[b] ≤ p < offsets[b + 1]`, and
  `offsets` runs monotonically from `0` to `n`.

Its fields are documented in `Tensor/Internal/BucketCertificate.lean`; the counting sort that fills
the tables is in `Tensor/Internal/BucketSort.lean`. `bucket?` checks the filled tables with the
linear-time `LinearCertificate` (`mkLinear?`), so the certificate is a run-time check, not a
trusted claim; `mk?` checks raw tables with the full `Certificate`.

Consumers: `sourceMap` (the permutation as a `LookupMap`), `gather` (the values in bucket order),
`toRagged` (the gathered values with the certified offsets as a `Ragged` tensor, bucket `b` being segment `b`). -/

section Bucket

/-- Proof-carrying metadata for a stable bucket ordering of `n` source elements. -/
structure Bucketed (nBuckets n : Nat) where
  /-- The original bucket key for every source element. -/
  keys : Buffer UInt64
  /-- Packed map from sorted position to source position. -/
  permutation : Buffer UInt64
  /-- Packed inverse map from source position to sorted position. -/
  inverse : Buffer UInt64
  /-- CSR bucket boundaries in sorted-position space. -/
  offsets : Buffer UInt64
  valid : Bucketed.Certificate nBuckets n keys permutation inverse offsets

namespace Bucketed

/-- Check raw packed arrays before treating them as stable bucket metadata. -/
def mk? (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Option (Bucketed nBuckets n) :=
  if h : Certificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, valid := h }
  else
    none

/-- Check raw packed bucket arrays in linear time before attaching the global certificate. -/
def mkLinear? (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Option (Bucketed nBuckets n) :=
  if h : LinearCertificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, valid := h.toCertificate }
  else
    none

/-- The certified packed source map from sorted positions to original positions. -/
def sourceMap (bucketed : Bucketed nBuckets n) : LookupMap n n where
  table := IndexArray.ofBuffer bucketed.permutation bucketed.valid.permutation_size
  bounded := fun i => by
    have h := bucketed.valid.permutation_lt i
    rwa [Bucketed.sourceAt, IndexArray.Lemmas.getNat!_eq_getElem bucketed.permutation
      bucketed.valid.permutation_size i] at h

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather source values into the packed stable bucket order. -/
def gather (bucketed : Bucketed nBuckets n) (xs : X^[n]) : X^[n] :=
  Tensor.gather xs bucketed.sourceMap

/-- The bucket offsets as an index array: the buffer `offsets` wrapped without a copy. -/
def offsetsTable (bucketed : Bucketed nBuckets n) : IndexArray (nBuckets + 1) :=
  IndexArray.ofBuffer bucketed.offsets bucketed.valid.offsets_size

/-- The wrapped bucket offsets are valid offsets of the `n` positions, and the last one is `n`, without a
second runtime check: the proof obligation of `toRagged`. -/
theorem _root_.NumLean.Tensor.Lemmas.Bucketed.offsetsValid (bucketed : Bucketed nBuckets n) :
    bucketed.offsetsTable.OffsetsValid n ∧ bucketed.offsetsTable[nBuckets] = n := by
  have hsize := bucketed.valid.offsets_size
  have e (i : Nat) (hi : i < nBuckets + 1) :
      bucketed.offsets.getNat! i = bucketed.offsetsTable[i] :=
    IndexArray.Lemmas.getNat!_eq_getElem bucketed.offsets hsize ⟨i, hi⟩
  refine ⟨⟨by omega, ?_, fun i hi => ?_, fun i => ?_⟩, ?_⟩
  · exact (e 0 (by omega)).symm.trans bucketed.valid.offsets_zero
  · have h : bucketed.offsets.getNat! i ≤ bucketed.offsets.getNat! (i + 1) :=
      bucketed.valid.offsets_mono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Nat.le_succ _)
    exact (e i (by omega)).symm.trans_le (h.trans_eq (e (i + 1) hi))
  · exact (e i i.2).symm.trans_le (bucketed.valid.offsets_le i)
  · exact (e nBuckets (by omega)).symm.trans bucketed.valid.offsets_last

/-- The gathered values and certified CSR offsets viewed as a ragged tensor: bucket `b` is the segment `b`. -/
def toRagged (bucketed : Bucketed nBuckets n) (xs : X^[n]) : Ragged X nBuckets n where
  values := bucketed.gather xs
  offsets := ⟨bucketed.offsetsTable, (Lemmas.Bucketed.offsetsValid bucketed).1,
    (Lemmas.Bucketed.offsetsValid bucketed).2⟩

end Bucketed

/-- Stably bucket packed source indices by packed integer key.

The kernel first validates key bounds, then uses packed count, offset, cursor, permutation, and
inverse buffers.  The final checked constructor attaches the stable-bucketing certificate. -/
def bucket? (nBuckets : Nat) (keys : Buffer UInt64) : Option (Bucketed nBuckets keys.size) :=
  if _ : KeysInRange nBuckets keys then
    let counts := bucketCounts nBuckets keys
    let offsets := bucketOffsets nBuckets counts
    let cursors := bucketCursors nBuckets offsets
    let (permutation, inverse) := bucketMaps keys cursors
    Bucketed.mkLinear? nBuckets keys.size keys permutation inverse offsets
  else
    none

/-! ### The specification of a sort permutation, and the counting step on an index array

`Tensor.StableSortOf key σ` says that the permutation `σ`, a map from a sorted position to a source position, reads the
keys `key` in non-decreasing order and keeps the source order of equal keys (`Lemmas.StableSortOf.eq_sort` ties it
to Mathlib's `Tuple.sort`, `Lemmas.StableSortOf.comp` is the step of an LSD radix sort). It is the specification of
each `bucket?` pass and of `Tensor.radixSort?` (`Tensor/RadixSort.lean`).

`Tensor.countOffsets nBuckets keys h` is the counting step of a counting sort on keys in an `IndexArray` of any
storage (`bucket?` takes `Buffer UInt64` keys): entry `s` of the result is the number of keys below `s`
(`Lemmas.getElem_countOffsets`), they are valid offsets (`Lemmas.offsetsValid_countOffsets`), and for
non-decreasing keys the bucket `s` is exactly the positions with the key `s`
(`Lemmas.countOffsets_le_and_lt_iff`). Its kernel and the proofs are in `Tensor/Internal/CountOffsets*.lean`.
`bucketCounts` and `bucketOffsets` of the counting sort above are not defined through it. -/

/-- `σ` is a stable sort permutation of the keys `key`: `σ p` is the source position of the entry at the
sorted position `p` (the convention of the `LookupMap` tables), the entries read along
`σ` are non-decreasing, and equal keys keep their source order. -/
structure StableSortOf {n : Nat} (key : Fin n → Nat) (σ : Fin n → Fin n) : Prop where
  injective : Function.Injective σ
  monotone : ∀ p q : Fin n, p ≤ q → key (σ p) ≤ key (σ q)
  stable : ∀ p q : Fin n, p < q → key (σ p) = key (σ q) → σ p < σ q

/-- The offsets of the buckets of the positions `k < n` by the key `keys[k] < nBuckets`: entry `s` is the
number of positions `k` with `keys[k] < s`. The keys need not be sorted; for non-decreasing keys the bucket
`s` holds the positions with the key `s`. The bound `h` is the one that the counting kernel needs. The storage
of the result is chosen from `n + 1` as in `IndexArray.ofFn`. At run time one pass counts the keys and one pass
sums the counts, `O(n + nBuckets)`. -/
def countOffsets {n : Nat} (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    IndexArray (nBuckets + 1) :=
  Internal.countOffsets nBuckets keys h

attribute [irreducible] countOffsets

end Bucket

end NumLean.Tensor
