/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
public import NumLean.Tensor.Internal.Bucket.Certificate
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Internal.Gather.Dispatch
public import NumLean.Tensor.Internal.ScatterAdd.Dispatch
public import NumLean.Tensor.Internal.CountOffsetsDispatch
public import NumLean.Tensor.Internal.Offsets.Positions.Dispatch
public import NumLean.Tensor.Internal.Ragged.DotDispatch
public import NumLean.Tensor.Internal.Ragged.RowsDispatch
public import NumLean.Tensor.Internal.Ragged.ScatterDispatch

/-!
# Indirect access: lookup maps, gathers, scatters, ragged tensors, bucketing

Reading and writing tensors through index maps that a `Layout` cannot express:

* `gather xs map` through a lookup map `LookupMap m n` (`Tensor/Lookup.lean`, a table of any storage): the tensor with
  entry `i` equal to `xs[map.get i]`;
* `scatterAdd dst map src` through a lookup map: `dst` with `src[k]` added at `map.get k`, in table order, a
  repeated position accumulating; `View.scatterAdd`: the same through the layouts of two views;
* `Ragged X nSegments nValues`: packed CSR data, the values of a vector and the `Offsets nSegments nValues` of
  `Tensor/Lookup.lean` (`mk?`, `start`, `finish`, `segmentLength`, `segment`, all on `Fin nSegments`; `Offsets.segmentIndex` is the position of an entry of a segment, `Offsets.segment` copies the segment of an `IndexArray`);
* `Ragged.segmentFold xs init f`: the fold of every segment in stored order, with the accumulator on the left, as a
  tensor with one entry per segment (the segment sum is `Lemmas.Ragged.getElem_segmentFold_add_eq_sum`);
* `Ragged.segmentGatherDot xs map x`: the segmented reduction with a gathered operand, entry `s` the sum of
  `xs.values[k] * x[map.get k]` over the positions `k` of segment `s` (the product of a CSR matrix with a vector),
  fused in one pass with no gathered array (`Lemmas.Ragged.getElem_segmentGatherDot`);
* `Ragged.scatterAddScaled xs map scale dst`: the scaled scatter-add, `dst` with `xs.values[k] * scale[s]` added at
  `map.get k` for the positions `k` of every segment `s` (the product of a CSR matrix with a vector from the left, in
  place when `dst` is exclusive; `Lemmas.Ragged.getElem_scatterAddScaled`);
* `Ragged.segmentGatherRowsDot xs map B` and `Ragged.scatterAddScaledRows xs map scale dst`: the two with a row of `w` entries
  in place of a scalar (the product of a CSR matrix with a dense matrix, and its scatter form), the entry `(s, l)` or
  `(i, l)` as the scalar form at the column `l` (`Lemmas.Ragged.getElem_segmentGatherRowsDot`,
  `Lemmas.Ragged.getElem_scatterAddScaledRows`);
* `bucket? nBuckets keys`: the stable counting sort of the positions by keys in an `IndexArray`, giving the
  proof-carrying `Bucketed nBuckets n` (`gather`, `toRagged`, `sourceMap`);
* `countOffsets nBuckets keys h`: the counting step of a counting sort on keys in an `IndexArray` (the stability of a
  sort is `StableSortOf key σ`, `Tensor/Lookup.lean`).

`Ragged` carries its offsets as an `Offsets` (an `IndexArray` that `Offsets.mk?` checks with the compiled test
`IndexArray.isOffsetsValid`), so `Ragged.mk?` takes an `IndexArray`. `Bucketed` holds three `IndexArray` tables and an
`Offsets`, with one `valid` field, the `Prop` structure `Bucketed.Certificate` with named fields
(`Tensor/Internal/Bucket/Certificate.lean`). `bucket?` proves it of the tables of its counting sort;
`Bucketed.mk?` and `mkLinear?` decide it for tables that come from outside.

The theorems are in `Tensor/IndirectLemmas.lean`, in the namespace `Tensor.Lemmas`; the proof obligation of
`Offsets.segmentIndex` and `segment` is `Lemmas.Offsets.start_add_segmentLength_le` (`Tensor/Lookup.lean`).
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
`Tensor.Bucketed.toRagged` produces ragged tensors.

`Offsets.positions o values so si bound h` expands offsets into the segment of every value, fused with an affine
map: entry `k` is `o.segmentOf k * so + values[k] * si` (`Lemmas.Offsets.getElem_positions`); with `so = 1`, `si = 0`
it is the segment of every value. It is here and not in `Tensor/Lookup.lean` because its kernel
(`Tensor/Internal/Offsets/Positions/`) is stated on `Offsets`. -/

section Ragged

/-- The values `o.segmentOf k * so + values[k] * si` at every position `k`, all below `bound` (`h`), in the storage
chosen from `bound` as in `IndexArray.ofFn`: the expansion of the offsets fused with an affine map. With `so = 1`,
`si = 0` it is the segment of every value; with `so = nInner`, `si = 1` the row-major position of a compressed
pattern. At run time one pass over the segments and their positions, `O(nSegments + nValues)`, with no search
(`Internal.positions`, compiled once here). -/
def Offsets.positions {nSegments nValues : Nat} (o : Offsets nSegments nValues) (values : IndexArray nValues)
    (so si bound : Nat) (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound) :
    IndexArray nValues :=
  Offsets.Internal.positions o values so si bound h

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
  xs.offsets.segmentLength i

/-- A zero-copy contiguous view of one CSR segment. -/
def segment (xs : Ragged X nSegments nValues) (i : Fin nSegments) :
    Tensor.View X (Fin (xs.segmentLength i)) (Fin nValues) where
  data := xs.values
  layout := Layout.contiguous1D (xs.start i) (Lemmas.Offsets.start_add_segmentLength_le xs.offsets i)

end Ragged

end Ragged

/-! ## Segmented reductions of a ragged tensor

`Ragged.segmentFold xs init f` folds every segment of `xs` in stored order, with the accumulator on the left: entry `s`
is `f (… (f (f init v₀) v₁) …) vₙ` over the values `v₀ … vₙ` of segment `s`. It is `Tensor.ofFn` of
`Offsets.foldSegment`, so at run time two offset reads per segment and one loop over its values; it has no kernel of
its own, because the fused segmented reductions with a gathered operand are its specialisations (they fuse the
gather into the loop). At an additive commutative monoid and `f = (· + ·)` from `0` it is the segment sum
(`Lemmas.Ragged.getElem_segmentFold_add_eq_sum`); at floats it is the specification of a sequential evaluation and
nothing more. -/

section SegmentFold

variable {X : Type u} {Y : Type y} {nSegments nValues : Nat}
  {Ks : Type v} {K : Type w} {nX : Nat} {Ys : Type v'} {L : Type w'} {nY : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr Y Ys] [ArrayType Ys L] [HasFlatRepr Y Ys nY]

/-- Fold every segment of `xs` in stored order, with the accumulator on the left: entry `s` is
`xs.offsets.foldSegment s init fun acc k => f acc xs.values[k]`, the values of segment `s` in increasing position
folded into `init` by `f`. -/
@[specialize] def Ragged.segmentFold (xs : Ragged X nSegments nValues) (init : Y) (f : Y → X → Y) :
    Y^[nSegments] :=
  Tensor.ofFn fun s => xs.offsets.foldSegment s init fun acc k => f acc xs.values[k]

end SegmentFold

/-! ### A segmented reduction with a gathered operand (the CSR product)

`xs.segmentGatherDot map x` is the tensor whose entry `s` is the sum of `xs.values[k] * x[map.get k]` over the
positions `k` of segment `s`: a gather of `x` through `map`, a multiplication by the values and the segment sum, the
product of a compressed matrix with a vector along its segments (the values and offsets of a CSR matrix, `map` its
column indices). At a semiring it is the segment sum of the values times the gathered operand
(`Lemmas.Ragged.getElem_segmentGatherDot`); for every `R` it adds in increasing position from `0`, the value on the
left (`Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment`), so at floats it is that sequential evaluation. It is
one call of `Ragged.Internal.segmentGatherDot` (`Tensor/Internal/Ragged/DotDispatch.lean`): one dispatch on the
storages of the offsets and of `map`, then a fused kernel that keeps the sum of a segment in a register and writes
each entry once, with no gathered array and no checked read. -/

section SegmentGatherDot

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {nSegments nValues n : Nat}

/-- The segmented reduction with a gathered operand: entry `s` adds `xs.values[k] * x[map.get k]` over the positions
`k` of segment `s`, in increasing position, from `0`, in one pass with no gathered array. -/
@[inline] def Ragged.segmentGatherDot [Zero R] [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (x : R^[n]) : R^[nSegments] :=
  Ragged.Internal.segmentGatherDot xs.offsets xs.values map x

end SegmentGatherDot

/-! ### A scaled scatter-add along the segments (the CSR product from the left)

`xs.scatterAddScaled map scale dst` is `dst` with, for the segments `s` in order and the positions `k` of each in order,
`xs.values[k] * scale[s]` added at the entry `map.get k`: the scatter-add (`Tensor.scatterAdd`) of the values, each scaled
by the entry of `scale` of its segment. It is the product of a compressed matrix with a vector along the other axis
(`scale` the vector, `map` the inner indices, `dst` the start of the result). For a commutative additive structure it is
`dst` plus the sum of the scaled values that the map sends to each entry
(`Lemmas.Ragged.getElem_scatterAddScaled`); for every `R` it adds in increasing position, from `dst`, the value on the
left (`Lemmas.Ragged.getElem_scatterAddScaled_eq_foldl`), so at floats it is that sequential evaluation, and a target
that is repeated across segments accumulates. It is one call of `Ragged.Internal.scatterAddScaled`
(`Tensor/Internal/Ragged/ScatterDispatch.lean`): one dispatch on the storages of the offsets and of `map`, then a fused
kernel that reads `scale[s]` once per segment and updates the data of `dst` in place when `dst` is exclusive. -/

section ScatterAddScaled

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {nSegments nValues n : Nat}

/-- The scaled scatter-add: `dst` with `xs.values[k] * scale[s]` added at the entry `map.get k`, for the segments `s`
in order and the positions `k` of each in order, the accumulator and the stored value on the left. A repeated entry
accumulates, and the update is in place when `dst` is exclusive. `scale[s]` is read once per segment. -/
@[inline] def Ragged.scatterAddScaled [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments]) (dst : R^[n]) : R^[n] :=
  Ragged.Internal.scatterAddScaled xs.offsets xs.values map scale dst

end ScatterAddScaled

/-! ### The row-block forms (the products with a dense matrix)

`xs.segmentGatherRowsDot map B` and `xs.scatterAddScaledRows map scale dst` are `segmentGatherDot` and `scatterAddScaled` with
a row of `w` entries in place of a scalar: the operand `B : R^[n, w]` has the row `B[j, ·]` gathered by `map`, and `scale :
R^[nSegments, w]` has the row `scale[s, ·]` of the segment `s`. Their entry `(s, l)` or `(i, l)` is that of the scalar form
at the column `l` (`Lemmas.Ragged.getElem_segmentGatherRowsDot`, `Lemmas.Ragged.getElem_scatterAddScaledRows`), and the
order of the additions is that of the scalar form, so at floats they are that sequential evaluation. Each is one call of its
dispatch (`Tensor/Internal/Ragged/RowsDispatch.lean`) on the dense operands read as flat matrices (`Tensor.reindex`, no
copy), with a loop over the `w` entries of a row in place of one entry per position. -/

section Rows

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {nSegments nValues n w : Nat}

/-- The row-block segmented reduction with a gathered operand: entry `(s, l)` adds `xs.values[k] * B[map.get k, l]` over
the positions `k` of segment `s`, in increasing position, from `0`. -/
@[inline] def Ragged.segmentGatherRowsDot [Zero R] [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (B : R^[n, w]) : R^[nSegments, w] :=
  (Ragged.Internal.segmentGatherRowsDot xs.offsets xs.values map (B.reindex (J := Fin (n * w)) rfl)).reindex rfl

/-- The row-block scaled scatter-add: `dst` with `xs.values[k] * scale[s, l]` added at the entry `(map.get k, l)` for the
segments `s` in order and the positions `k` of each in order, the accumulator and the stored value on the left. A repeated
entry accumulates, and the update is in place when `dst` is exclusive. -/
@[inline] def Ragged.scatterAddScaledRows [Add R] [Mul R] (xs : Ragged R nSegments nValues)
    (map : LookupMap nValues n) (scale : R^[nSegments, w]) (dst : R^[n, w]) : R^[n, w] :=
  (Ragged.Internal.scatterAddScaledRows xs.offsets xs.values map (scale.reindex (J := Fin (nSegments * w)) rfl)
    (dst.reindex (J := Fin (n * w)) rfl)).reindex rfl

end Rows

/-! ## Stable bucketing

`Tensor.bucket? nBuckets keys` sorts the source positions `0 … n - 1` stably by their key, an `IndexArray n` of
values below `nBuckets`, and returns the result as the proof-carrying `Tensor.Bucketed nBuckets n`, or `none` when a
key is out of range (`Lemmas.bucket?_eq_none_iff`).

`Bucketed` holds the tables `keys`, `permutation` (sorted position ↦ source position), `inverse` (back) and the
`offsets : Offsets nBuckets n` of the buckets, and `valid`, a `Bucketed.Certificate` of them
(`Tensor/Internal/Bucket/Certificate.lean`):
* every key is below `nBuckets`, and `permutation` and `inverse` are inverse maps of the positions below `n`;
* the keys read along the permutation are a stable sort of the keys (`StableSortOf`, `Tensor/Lookup.lean`);
* the bucket `b` is exactly the sorted positions `p` with `offsets.start b ≤ p < offsets.finish b`.

`bucket?` is certified by proof: its tables are those of the counting sort `Tensor.Internal.bucketTables`
(`Tensor/Internal/Bucket/Dispatch.lean`), which are the tables of the stable sort `Tuple.sort` of the keys
(`bucketTables_eq`), so `certificate_bucketTables` proves the certificate and nothing is checked at run time but
the range of the keys. `Bucketed.mk?` (the full `Certificate`, quadratic) and `mkLinear?` (`LinearCertificate`, on
adjacent positions, linear) check tables that come from outside.

Consumers: `sourceMap` (the permutation as a `LookupMap`), `gather` (the values in bucket order),
`toRagged` (the gathered values with the offsets as a `Ragged` tensor, bucket `b` being segment `b`). -/

section Bucket

/-- Proof-carrying tables of a stable bucket ordering of `n` source positions by keys below `nBuckets`. -/
structure Bucketed (nBuckets n : Nat) where
  /-- The bucket key of every source position. -/
  keys : IndexArray n
  /-- The source position of every sorted position. -/
  permutation : IndexArray n
  /-- The sorted position of every source position. -/
  inverse : IndexArray n
  /-- The boundaries of the buckets among the sorted positions. -/
  offsets : Offsets nBuckets n
  valid : Bucketed.Certificate keys permutation inverse offsets

namespace Bucketed

/-- Check tables from outside before treating them as stable bucket tables: the offsets with `Offsets.mk?`, then the
full `Certificate` (quadratic in `n`). -/
def mk? (nBuckets : Nat) (keys permutation inverse : IndexArray n) (offsets : IndexArray (nBuckets + 1)) :
    Option (Bucketed nBuckets n) :=
  match Offsets.mk? n offsets with
  | some o =>
    if h : Certificate keys permutation inverse o then
      some { keys, permutation, inverse, offsets := o, valid := h }
    else none
  | none => none

/-- Check tables from outside in linear time: the offsets with `Offsets.mk?`, then the `LinearCertificate`, which
gives the `Certificate`. -/
def mkLinear? (nBuckets : Nat) (keys permutation inverse : IndexArray n) (offsets : IndexArray (nBuckets + 1)) :
    Option (Bucketed nBuckets n) :=
  match Offsets.mk? n offsets with
  | some o =>
    if h : LinearCertificate keys permutation inverse o then
      some { keys, permutation, inverse, offsets := o, valid := h.toCertificate }
    else none
  | none => none

/-- The certified map from sorted positions to source positions: the permutation with its bound, no conversion. -/
def sourceMap (bucketed : Bucketed nBuckets n) : LookupMap n n :=
  ⟨bucketed.permutation, bucketed.valid.permutation_lt⟩

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather source values into the stable bucket order. -/
def gather (bucketed : Bucketed nBuckets n) (xs : X^[n]) : X^[n] :=
  Tensor.gather xs bucketed.sourceMap

/-- The gathered values and the offsets of the buckets viewed as a ragged tensor: bucket `b` is the segment `b`. -/
def toRagged (bucketed : Bucketed nBuckets n) (xs : X^[n]) : Ragged X nBuckets n where
  values := bucketed.gather xs
  offsets := bucketed.offsets

end Bucketed

/-- Stably bucket the positions `0 … n - 1` by their keys `keys`, all below `nBuckets`; `none` if a key is not.

The compiled range test `IndexArray.isBounded` (one pass over the keys), then the counting sort
`Internal.bucketTables`: one pass counts the keys, one sums the counts, one fills the permutation and the inverse,
`O(n + nBuckets)`, in the storage chosen from `n + 1`. The certificate is a proof (`certificate_bucketTables`): no
certificate is checked at run time. -/
def bucket? (nBuckets : Nat) (keys : IndexArray n) : Option (Bucketed nBuckets n) :=
  if h : keys.Bounded nBuckets then
    -- the counting sort runs once: the three tables are read from one result
    let tables := Internal.bucketTables nBuckets keys h
    some { keys
           permutation := tables.1
           inverse := tables.2.1
           offsets := ⟨tables.2.2, Internal.offsetsValid_bucketTables nBuckets keys h,
             Internal.getElem_bucketTables_last nBuckets keys h⟩
           valid := Internal.certificate_bucketTables nBuckets keys h }
  else
    none

/-! ### The counting step on an index array

`Tensor.countOffsets nBuckets keys h` is the counting step of a counting sort on keys in an `IndexArray` of any
storage: entry `s` of the result is the number of keys below `s`
(`Lemmas.getElem_countOffsets`), they are valid offsets (`Lemmas.offsetsValid_countOffsets`), and for
non-decreasing keys the bucket `s` is exactly the positions with the key `s`
(`Lemmas.countOffsets_le_and_lt_iff`). Its kernel and the proofs are in `Tensor/Internal/CountOffsets*.lean`; the
counting sort of `bucket?` counts with the same kernel. -/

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
