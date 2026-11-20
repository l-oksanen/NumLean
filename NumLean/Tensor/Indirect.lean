module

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
public import NumLean.Tensor.Internal.BucketCertificate
public import NumLean.Tensor.Internal.BucketSort
public import NumLean.Storage.IndexArray
public import NumLean.Tensor.Internal.GatherAt.Dispatch
public import NumLean.Tensor.Internal.IndexArrayGather
public import NumLean.Tensor.Internal.CountOffsetsDispatch

/-!
# Indirect access: lookup maps, gathers, scatters, ragged tensors, bucketing

Reading and writing tensors through index maps that a `Layout` cannot express:

* `gather xs map` through a packed lookup map `LookupMap m n` (`Tensor/Lookup.lean`): the tensor with entry `i` equal to `xs[map.get i]`;
* `gatherAt xs idx h` (checked form `gatherAt? xs idx`) through an `IndexArray` of any storage, and `IndexArray.gather x map`, the gather of an
  index array through a lookup map;
* `scatterAdd src srcMap dst dstMap` and `View.scatterAdd`: add entries into a destination through
  layouts that may repeat a location;
* `Ragged X nValues`: packed CSR data, the values of a vector and checked `offsets` (`mk?`,
  `segmentCount`, `start`, `finish`, `segmentLength`, `segmentIndex`, `segment`);
* `bucket? nBuckets keys`: a stable counting sort of positions by packed keys, giving the
  proof-carrying `Bucketed nBuckets n` (`gather`, `toRagged`, `raggedBucket`, `sourceMap`);
* `StableSortOf key σ`: the specification of a stable sort permutation, and `countOffsets nBuckets keys h`:
  the counting step of a counting sort on keys in an `IndexArray`.

`Ragged` and `Bucketed` (like `LookupMap`) each carry one `valid` field, of a `Prop` structure with named
fields, which `mk?` decides with `Nat.decideForallFin`. Indices and offsets are `UInt64`
(`UInt64.toUSize` is free on 64-bit targets), read as a `Nat` with `Buffer.getNat!`.

The theorems are in `Tensor/IndirectLemmas.lean`, in the namespace `Tensor.Lemmas`, except the two
proof obligations of the definitions, `Lemmas.Ragged.start_add_segmentLength_le` and
`Lemmas.Bucketed.offsetsValid`.
-/

@[expose] public section

namespace NumLean.Tensor

/-! ## Gathering entries through a lookup map

`Tensor.gather xs map` is the tensor whose entry `i` is `xs[map.get i]`, for a packed lookup map
`LookupMap m n` (`Tensor/Indirect.lean`) that need not be affine. It is one `TensorType.copyGather`
on the flat components, and `getElem_gather` is its entry law. -/

section Gather

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather rank-one tensor elements through a packed, possibly non-affine lookup map.

The result is allocated by `TensorType.copyGather` on the flat components (no destination to
fill first). -/
def gather {m n : Nat} (xs : Tensor X (Fin n)) (map : LookupMap m n) : Tensor X (Fin m) :=
  ofFlat (TensorType.copyGather (width := nX) xs.flat map)

end Gather

/-! ## Gathering through an index array

`Tensor.gatherAt xs idx h` is the tensor of the entries `xs[idx[k]]`, `k < m`, for an `IndexArray` `idx` whose
entries are below the length `n` of `xs` (`h`): the same gather with the index array in place of a
`LookupMap`, which is a `Buffer UInt64` and so a 64-bit table. `gatherAt` is one line, a call of
`Tensor.Internal.gatherAt` (`Internal/GatherAt/Dispatch.lean`), and `@[inline]`: it is generic in the entry
type, so a caller specialises it, as for `IndexArray.foldl`. The size rule and one match on the storage of
`idx` run one kernel (`Internal/GatherAt/Kernels.lean`, spec in `Internal/GatherAt/KernelsSpec.lean`) at `UInt32`,
`UInt64` or `Nat`, built like `copyGatherImpl` (one `ArrayType.ofFnBlocks`, the reads unchecked); the cold
formula runs where a size does not fit a `USize`. Its meaning is the theorem `Lemmas.getElem_gatherAt`; `gatherAt?` checks `h` at run time.

`IndexArray.gather x map` is the index array of the entries `x[map.get i]`, `i < m`, for a `LookupMap m n` and an
`IndexArray n` of any storage and any values: the same gather with an index array as the source in place of a
tensor. The output keeps the entry type of `x`. It is one line, a call of `IndexArray.Internal.gather`
(`Internal/IndexArrayGather.lean`): the size rule and one match on the storage of `x` run one kernel at `UInt32`,
`UInt64` or `Nat`, and the cold formula runs where `n` or `m` does not fit a `USize`. Its meaning is the theorem
`IndexArray.Lemmas.getElem_gather`, and a bound of `x` is a bound of the result (`IndexArray.Lemmas.Bounded.gather`).

Both are irreducible; their theorems are in `Tensor/IndirectLemmas.lean`. -/

section GatherAt

variable {X : Type} {Ks : Type} {K : Type} {nX n m : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

/-- The tensor of the entries `xs[idx[k]]`: the size rule and one match on the storage of `idx`, which runs
the gather kernel at the entry type of the storage. -/
@[inline] def gatherAt [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) : Tensor X (Fin m) :=
  Internal.gatherAt xs idx h

/-- The checked form of `gatherAt`: `some (gatherAt xs idx h)` when the entries of `idx` are below `n` (decided by the
loop `IndexArray.isBounded`), `none` otherwise. Its meaning is `Lemmas.gatherAt?_eq_some` and
`Lemmas.gatherAt?_eq_none`. -/
@[inline] def gatherAt? [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) : Option (Tensor X (Fin m)) :=
  if h : idx.Bounded n then some (gatherAt xs idx h) else none

attribute [irreducible] gatherAt

/-- The index array of the entries `x[map.get i]`: the size rule and one match on the storage of `x`, which runs
the gather kernel at the entry type of the storage. -/
@[inline] def _root_.NumLean.IndexArray.gather (x : IndexArray n) (map : Tensor.LookupMap m n) :
    IndexArray m :=
  IndexArray.Internal.gather x map

attribute [irreducible] _root_.NumLean.IndexArray.gather

end GatherAt

/-! ## Scatter-add

`Tensor.scatterAdd src srcMap dst dstMap` adds the entries of `src` read through `srcMap` into
`dst` at the locations of `dstMap`; the destination layout may be non-injective, and repeated
locations accumulate in logical traversal order (`TensorScatterAddOps`). `View.scatterAdd` is the
same for views of vectors. -/

section Scatter

variable {Ks : Type} {K : Type} [Add K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [TensorScatterAddOps Ks K]

/-- Scatter-add scalar tensor values through arbitrary source and destination layouts.

The destination layout may be non-injective; repeated locations accumulate in logical traversal
order. -/
def scatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap

/-- Scatter-add from a scalar source view into a scalar destination view backed by packed vectors. -/
def View.scatterAdd {m n nJ : Nat} {J : Type} {r : Rank} {shape : Shape r}
    [IndexType J nJ] [TensorIndexType J nJ r shape]
    (src : View K J (Fin n)) (dst : View K J (Fin m)) : Tensor K (Fin m) :=
  Tensor.scatterAdd src.data src.layout dst.data dst.layout

end Scatter

/-! ## Ragged tensors

`Ragged X nValues` is packed CSR data: the `values` of a vector tensor and a `Buffer UInt64` of
`offsets` that `OffsetsValid` checks at run time (`mk?`). Segment `i` is the run of values from
`start i` to `finish i`; `segment` reads it as a view of the values, and the segment lemmas (`start_le_finish`,
`segmentLength`, …) are stated next to the definitions. `Tensor.Bucketed.toRagged`
(`Tensor/Indirect.lean`) produces ragged tensors. -/

section Ragged

/-- The runtime-checkable CSR conditions for a packed ragged tensor.

The offsets are a packed `Buffer UInt64`: this is the representation used by native
kernels, rather than a boxed `Array Nat`. A nonempty boundary array contains one more entry than
there are segments. -/
@[mk_iff]
structure OffsetsValid (nValues : Nat) (offsets : Buffer UInt64) : Prop where
  size_pos : 0 < offsets.size
  getNat!_zero : offsets.getNat! 0 = 0
  getNat!_le_getNat! : ∀ i : Fin (offsets.size - 1), offsets.getNat! i ≤ offsets.getNat! (i + 1)
  getNat!_le : ∀ i : Fin offsets.size, offsets.getNat! i ≤ nValues

/-- The decision procedure of the instance of the same name, as a `def` (see
`LookupMap.decideValid`). -/
def decideOffsetsValid (nValues : Nat) (offsets : Buffer UInt64) :
    Decidable (OffsetsValid nValues offsets) :=
  haveI := Nat.decideForallFin (offsets.size - 1) fun i =>
    offsets.getNat! i ≤ offsets.getNat! (i + 1)
  haveI := Nat.decideForallFin offsets.size fun i => offsets.getNat! i ≤ nValues
  decidable_of_iff' _ (offsetsValid_iff nValues offsets)

instance offsetsValidDecidable (nValues : Nat) (offsets : Buffer UInt64) :
    Decidable (OffsetsValid nValues offsets) :=
  decideOffsetsValid nValues offsets

/-- Runtime validator for native CSR boundaries. -/
def offsetsValid? (nValues : Nat) (offsets : Buffer UInt64) : Bool :=
  decide (OffsetsValid nValues offsets)

/-- Packed CSR ragged data. `values` and `offsets` retain their native packed representations;
only segment metadata is computed when a segment view is requested. -/
structure Ragged (X : Type u) (nValues : Nat)
    {Ks : Type v} {K : Type w} {nX : Nat}
    [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] where
  values : Tensor X (Fin nValues)
  offsets : Buffer UInt64
  valid : OffsetsValid nValues offsets

namespace Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Check native CSR offsets before constructing a ragged tensor. -/
def mk? (values : Tensor X (Fin nValues)) (offsets : Buffer UInt64) : Option (Ragged X nValues) :=
  if h : OffsetsValid nValues offsets then
    some { values, offsets, valid := h }
  else
    none

/-- The number of CSR segments, one fewer than the number of boundaries. -/
def segmentCount (xs : Ragged X nValues) : Nat := xs.offsets.size - 1

end Ragged

namespace Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The first packed value index in a segment. -/
def start (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  xs.offsets.getNat! i.1

/-- The exclusive packed value index after a segment. -/
def finish (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  xs.offsets.getNat! (i.1 + 1)

/-- The number of packed values in a segment. -/
def segmentLength (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  xs.finish i - xs.start i

/-- The segment interval fits entirely in the packed value payload: the proof obligation of
`segmentIndex` and `segment`. -/
theorem _root_.NumLean.Tensor.Lemmas.Ragged.start_add_segmentLength_le (xs : Ragged X nValues)
    (i : Fin xs.segmentCount) : xs.start i + xs.segmentLength i ≤ nValues := by
  have h₁ : xs.start i ≤ xs.finish i := xs.valid.getNat!_le_getNat! i
  have h₂ : xs.finish i ≤ nValues :=
    xs.valid.getNat!_le ⟨i.1 + 1, by have := i.2; change i.1 < xs.offsets.size - 1 at this; omega⟩
  unfold segmentLength
  omega

/-- The payload index selected by a segment-relative index. -/
def segmentIndex (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.segmentLength i)) : Fin nValues :=
  ⟨xs.start i + j.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (Lemmas.Ragged.start_add_segmentLength_le xs i)⟩

/-- A zero-copy contiguous view of one CSR segment. -/
def segment (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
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
`toRagged` (the gathered values with the certified offsets as a `Ragged` tensor) and `raggedBucket`. -/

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
  table := bucketed.permutation
  valid := ⟨bucketed.valid.permutation_size, bucketed.valid.permutation_lt⟩

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather source values into the packed stable bucket order. -/
def gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Tensor X (Fin n) :=
  Tensor.gather xs bucketed.sourceMap

/-- The bucket offsets satisfy the ragged CSR validator without a second runtime check: the
proof obligation of `toRagged`. -/
theorem _root_.NumLean.Tensor.Lemmas.Bucketed.offsetsValid (bucketed : Bucketed nBuckets n) :
    OffsetsValid n bucketed.offsets := by
  have hsize := bucketed.valid.offsets_size
  refine ⟨by omega, bucketed.valid.offsets_zero, fun i => ?_, fun i => ?_⟩
  · exact bucketed.valid.offsets_mono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ _)
  · exact bucketed.valid.offsets_le ⟨i, by omega⟩

/-- The gathered values and certified CSR offsets viewed as a ragged tensor. -/
def toRagged (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Ragged X n where
  values := bucketed.gather xs
  offsets := bucketed.offsets
  valid := Lemmas.Bucketed.offsetsValid bucketed

/-- The ragged segment index corresponding to a bucket index. -/
def raggedBucket (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n))
    (bucket : Fin nBuckets) : Fin (bucketed.toRagged xs).segmentCount :=
  ⟨bucket.1, by
    simp [toRagged, Ragged.segmentCount, bucketed.valid.offsets_size]⟩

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
