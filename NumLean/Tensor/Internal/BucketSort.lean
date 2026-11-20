module

public import NumLean.Storage.Buffer
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Buffer.Ops
public import NumLean.Mathlib.Data.Nat.All
import Mathlib.Order.Monotone.Basic

/-!
# The counting sort of `Tensor.bucket?`

The packed-buffer kernel behind `Tensor.bucket?` (`Tensor/Indirect.lean`): `KeysInRange` (every key
is a bucket index, with its decision procedure), then `bucketCounts` (keys per bucket),
`bucketOffsets` (the CSR offsets, a prefix sum), `bucketCursors` (a copy of the first `nBuckets`
offsets) and `bucketMaps` (the stable permutation and its inverse, filled by source order through
the cursors). The loops are recursions, not `for` loops, which are slower on these rows
(`Benchmarks/BucketBenchmark.lean`).
-/

@[expose] public section

namespace NumLean
namespace Tensor

/-- All source keys are valid bucket indices. -/
def KeysInRange (nBuckets : Nat) (keys : Buffer UInt64) : Prop :=
  ∀ i : Fin keys.size, keys.getNat! i < nBuckets

/-- The decision procedure of the instance of the same name, as a `def` (the compiler does not specialise the body of an
`instance`, so the decision is a `def` and the instance names it). -/
def decideKeysInRange (nBuckets : Nat) (keys : Buffer UInt64) :
    Decidable (KeysInRange nBuckets keys) :=
  Nat.decideForallFin keys.size fun i => keys.getNat! i < nBuckets

instance keysInRangeDecidable (nBuckets : Nat) (keys : Buffer UInt64) :
    Decidable (KeysInRange nBuckets keys) :=
  decideKeysInRange nBuckets keys

/-- Count source keys into a packed bucket-count buffer. A recursion, not a `for` loop: the `for`
version (`Std.Range` loop, same reads and writes) is 40 % slower on the `bucketCounts` row. -/
def bucketCounts (nBuckets : Nat) (keys : Buffer UInt64) : Buffer UInt64 :=
  let rec loop (i : Nat) (counts : Buffer UInt64) : Buffer UInt64 :=
    if i < keys.size then
      let key := keys.getNat! i
      loop (i + 1) (counts.set! key (counts.get! key + 1))
    else
      counts
  termination_by keys.size - i
  decreasing_by omega
  loop 0 (Buffer.replicate nBuckets 0)

/-- Turn packed bucket counts into CSR offsets: `offsets[b + 1] = offsets[b] + counts[b]`. The
running total is read back from the buffer, not carried as a second loop variable (a `UInt64` in a
loop tuple is boxed). -/
def bucketOffsets (nBuckets : Nat) (counts : Buffer UInt64) : Buffer UInt64 := Id.run do
  let mut offsets := Buffer.replicate (nBuckets + 1) 0
  for bucket in [0:nBuckets] do
    offsets := offsets.set! (bucket + 1) (offsets.get! bucket + counts.get! bucket)
  return offsets

/-- Copy the first `nBuckets` CSR offsets into the packed cursor buffer. -/
def bucketCursors (nBuckets : Nat) (offsets : Buffer UInt64) : Buffer UInt64 :=
  offsets.copyRange 0 (Buffer.replicate nBuckets 0) 0 (min nBuckets offsets.size)
    (by simp) (by simp)

/-- Fill stable source-order permutation and inverse buffers using packed cursors. A recursion, not
a `for` loop: the `for` version is 10 % slower on the `bucketMaps` row. -/
def bucketMaps (keys : Buffer UInt64) (cursors : Buffer UInt64) : Buffer UInt64 × Buffer UInt64 :=
  let rec loop (source : Nat) (cursors permutation inverse : Buffer UInt64) :
      Buffer UInt64 × Buffer UInt64 :=
    if source < keys.size then
      let key := keys.getNat! source
      let position := cursors.get! key
      loop (source + 1) (cursors.set! key (position + 1))
        (permutation.set! position.toNat source.toUInt64)
        (inverse.set! source position)
    else
      (permutation, inverse)
  termination_by keys.size - source
  decreasing_by omega
  loop 0 cursors (Buffer.replicate keys.size 0) (Buffer.replicate keys.size 0)

end Tensor
end NumLean
