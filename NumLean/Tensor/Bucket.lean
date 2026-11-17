module

public import NumLean.Tensor.Gather
public import NumLean.Tensor.Ragged
public import NumLean.Tensor.Internal.BucketCertificate
public import NumLean.Tensor.Internal.BucketSort
public import NumLean.Tensor.Internal.CountOffsetsDispatch

/-!
# Stable bucketing of packed keys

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

`Tensor.countOffsets nBuckets keys h` is the counting step of a counting sort on keys in an `IndexArray` of any
storage (`bucket?` takes `Buffer UInt64` keys): entry `s` of the result is the number of keys below `s`
(`getElem_countOffsets`), they are valid offsets (`offsetsValid_countOffsets`), and for non-decreasing keys the
bucket `s` is exactly the positions with the key `s` (`countOffsets_le_and_lt_iff`). Its kernel and the proofs
are in `Tensor/Internal/CountOffsets*.lean`. `bucketCounts` and `bucketOffsets` of the counting sort above are
not defined through it.

Consumers: `sourceMap` (the permutation as a `LookupMap`), `gather` (the values in bucket order),
`toRagged` (the gathered values with the certified offsets as a `Ragged` tensor) and `raggedBucket`.
-/

@[expose] public section

namespace NumLean
namespace Tensor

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

@[simp]
theorem mk?_eq_some (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64)
    (h : Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets =
      some { keys, permutation, inverse, offsets, valid := h } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64)
    (h : ¬ Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets = none := by
  simp [mk?, h]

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

@[simp]
theorem sourceMap_get (bucketed : Bucketed nBuckets n) (i : Fin n) :
    (bucketed.sourceMap.get i).1 = sourceAt bucketed.permutation i := rfl

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather source values into the packed stable bucket order. -/
def gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Tensor X (Fin n) :=
  Tensor.gather xs bucketed.sourceMap

/-- Reading a gathered bucket position reads its packed permutation source. -/
theorem getElem_gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) (i : Fin n) :
    (bucketed.gather xs)[i] = xs[bucketed.sourceMap.get i] :=
  Tensor.getElem_gather xs bucketed.sourceMap i

/-- The bucket offsets satisfy the ragged CSR validator without a second runtime check. -/
theorem offsetsValid (bucketed : Bucketed nBuckets n) :
    OffsetsValid n bucketed.offsets := by
  have hsize := bucketed.valid.offsets_size
  refine ⟨by omega, bucketed.valid.offsets_zero, fun i => ?_, fun i => ?_⟩
  · exact bucketed.valid.offsets_mono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ _)
  · exact bucketed.valid.offsets_le ⟨i, by omega⟩

/-- The gathered values and certified CSR offsets viewed as a ragged tensor. -/
def toRagged (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Ragged X n where
  values := bucketed.gather xs
  offsets := bucketed.offsets
  valid := bucketed.offsetsValid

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

/-- A source key outside the requested bucket range makes `bucket?` reject the input. -/
theorem bucket?_eq_none_of_key_out_of_range (nBuckets : Nat) (keys : Buffer UInt64)
    (i : Fin keys.size) (h : nBuckets ≤ keys.getNat! i) :
    bucket? nBuckets keys = none := by
  unfold bucket?
  split
  · next hRange =>
    exact False.elim ((Nat.not_lt_of_ge h) (hRange i))
  · rfl

section CountOffsets

variable {n : Nat}

/-- The offsets of the buckets of the positions `k < n` by the key `keys[k] < nBuckets`: entry `s` is the
number of positions `k` with `keys[k] < s`. The keys need not be sorted; for non-decreasing keys the bucket
`s` holds the positions with the key `s`. The bound `h` is the one that the counting kernel needs. The storage
of the result is chosen from `n + 1` as in `IndexArray.ofFn`. At run time one pass counts the keys and one pass
sums the counts, `O(n + nBuckets)`. -/
def countOffsets (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    IndexArray (nBuckets + 1) :=
  Internal.countOffsets nBuckets keys h

variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- Entry `s` of `countOffsets` is the number of positions with a key below `s`. -/
theorem getElem_countOffsets (s : Fin (nBuckets + 1)) :
    (countOffsets nBuckets keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card :=
  Internal.getElem_countOffsets nBuckets keys h s

/-- The counts are valid offsets into `n` values: `0` first, non-decreasing, at most `n`. -/
theorem offsetsValid_countOffsets : (countOffsets nBuckets keys h).OffsetsValid n :=
  Internal.offsetsValid_countOffsets nBuckets keys h

/-- Every key is below `nBuckets`, so the last count is `n`. -/
theorem getElem_countOffsets_last : (countOffsets nBuckets keys h)[nBuckets] = n :=
  Internal.getElem_countOffsets_last nBuckets keys h

variable {nBuckets keys}

/-- For non-decreasing keys the positions with a key below `s` are the first `countOffsets[s]`. -/
theorem lt_countOffsets_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin (nBuckets + 1))
    (k : Fin n) : k.1 < (countOffsets nBuckets keys h)[s] ↔ keys[k] < s.1 :=
  Internal.lt_countOffsets_iff h hm s k

/-- For non-decreasing keys the bucket `s` is the positions with the key `s`. -/
theorem countOffsets_le_and_lt_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin nBuckets)
    (k : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ k.1 ∧ k.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[k] = s.1 :=
  Internal.countOffsets_le_and_lt_iff h hm s k

attribute [irreducible] countOffsets

end CountOffsets

end Tensor
end NumLean
