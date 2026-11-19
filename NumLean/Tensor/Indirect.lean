module

public import NumLean.Mathlib.Data.Nat.All
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.TensorType
public import NumLean.Interface.TensorScatter
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Tensor.View
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.Internal.BucketCertificate
public import NumLean.Tensor.Internal.BucketSort

/-!
# Indirect access: lookup maps, gathers, scatters, ragged tensors, bucketing

Reading and writing tensors through index maps that a `Layout` cannot express:

* `gather xs map` through a packed lookup map `LookupMap m n` (`Tensor/Lookup.lean`): the tensor with entry `i` equal to `xs[map.get i]`;
* `scatterAdd src srcMap dst dstMap` and `View.scatterAdd`: add entries into a destination through
  layouts that may repeat a location;
* `Ragged X nValues`: packed CSR data, the values of a vector and checked `offsets` (`mk?`,
  `segmentCount`, `start`, `finish`, `segmentLength`, `segmentIndex`, `segment`);
* `bucket? nBuckets keys`: a stable counting sort of positions by packed keys, giving the
  proof-carrying `Bucketed nBuckets n` (`gather`, `toRagged`, `raggedBucket`, `sourceMap`).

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

end Bucket

end NumLean.Tensor
