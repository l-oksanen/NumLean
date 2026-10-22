module

public import NumLean
public import Tests.Bucket
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.BucketScatter

set_option backward.do.legacy false

/-- Contiguous source traversal for the three logical scatter visits. -/
def sourceMap : Tensor.Layout h(3) h(3) :=
  FinHTupleMap.contiguous1D 0 (by omega)

/-- All three logical visits collide at destination zero. -/
def collisionMap : Tensor.Layout h(3) h(2) :=
  FinHTupleMap.const h(3) h(2) h(0)

/-- The rank-zero range contains its one unit index. -/
def scalarMap : Tensor.Layout h() h(1) :=
  FinHTupleMap.const h() h(1) h(0)

/-! The checked stable bucket gives the CSR/gather end-to-end part of this test.  In particular,
the proof-carrying metadata records both inverse permutation directions, ordered keys, stable
repeated keys, and the `toRagged` segment boundaries. -/

example : (Bucket.valid.inverse.get! (Bucket.valid.permutation.get! 3).toNat).toNat = 3 := by
  simpa using Bucket.valid.inverse_permutation ⟨3, by omega⟩

example : (Bucket.valid.permutation.get! (Bucket.valid.inverse.get! 4).toNat).toNat = 4 := by
  simpa using Bucket.valid.permutation_inverse ⟨4, by omega⟩

example : (Bucket.valid.keys.get! (Bucket.valid.permutation.get! (0 : Fin 5).1).toNat).toNat ≤
    (Bucket.valid.keys.get! (Bucket.valid.permutation.get! (4 : Fin 5).1).toNat).toNat := by
  exact Bucket.valid.sortedness 0 4 (by omega)

example : (Bucket.valid.toRagged Bucket.values).start (Bucket.valid.raggedBucket Bucket.values 1) = 1 := by
  simp [Bucketed.toRagged, Bucketed.raggedBucket, Ragged.start, Bucket.valid,
    Bucket.offsets]

example : (Bucket.valid.toRagged Bucket.values).finish (Bucket.valid.raggedBucket Bucket.values 1) = 4 := by
  simp [Bucketed.toRagged, Bucketed.raggedBucket, Ragged.finish, Bucket.valid,
    Bucket.offsets]

example : (Bucket.valid.gather Bucket.values)[(3 : Fin 5)] = Bucket.values[(4 : Fin 5)] := by
  rw [Bucket.valid.gather_access]
  simp [Bucketed.sourceMap, Bucket.valid, Bucket.permutation, LookupMap.get]

/-- Exact real-valued reference scatter-add with a repeated destination. -/
def realScatter : Vector ℝ 2 :=
  Vector.tensorScatterAdd #v[1, 2, 3] sourceMap #v[10, 20] collisionMap

example : realScatter[0] =
    Vector.tensorScatterAddAt #v[1, 2, 3] sourceMap #v[10, 20] collisionMap 0 := by
  simpa [realScatter] using
    (Vector.get_tensorScatterAdd #v[1, 2, 3] sourceMap #v[10, 20] collisionMap (0 : Fin 2))

example : Vector.tensorScatterAddAt #v[1, 2, 3] sourceMap #v[10, 20] collisionMap 0 =
    10 + Vector.tensorScatterContributionSum #v[1, 2, 3] sourceMap collisionMap 0 := by
  exact Vector.tensorScatterAddAt_eq_initial_add_contributionSum
    #v[1, 2, 3] sourceMap #v[10, 20] collisionMap 0

def floatSource : Tensor Float (Fin 3) := Tensor.ofVector #v[1e16, -1e16, 1]
def floatDestination : Tensor Float (Fin 2) := Tensor.ofVector #v[0, 10]

/-- The result is one only for the documented left-to-right logical traversal:
`((0 + 1e16) + -1e16) + 1`. -/
def floatScatter : Tensor Float (Fin 2) :=
  Tensor.scatterAdd floatSource sourceMap floatDestination collisionMap

def floatScalarScatter : Tensor Float (Fin 1) :=
  Tensor.scatterAdd (Tensor.ofVector #v[4]) scalarMap (Tensor.ofVector #v[3]) scalarMap

def c (re im : Float) : Complex64 := ⟨re, im⟩

def complexSource : Tensor Complex64 (Fin 3) :=
  Tensor.ofVector #v[c 1 2, c 3 4, c 5 6]
def complexDestination : Tensor Complex64 (Fin 2) :=
  Tensor.ofVector #v[c 10 20, c 30 40]
def complexScatter : Tensor Complex64 (Fin 2) :=
  Tensor.scatterAdd complexSource sourceMap complexDestination collisionMap

/-- Bucket gathering of packed complex particle values uses the generic `TensorType` kernel at
`Buffer Complex64`. -/
def complexBucketValues : Tensor Complex64 (Fin 5) :=
  Tensor.ofVector #v[c 1 10, c 2 20, c 3 30, c 4 40, c 5 50]

def complexBucketGatherChecks : Bool :=
  let gathered := Bucket.valid.gather complexBucketValues
  gathered[(0 : Fin 5)] == c 2 20 && gathered[(1 : Fin 5)] == c 1 10 &&
    gathered[(2 : Fin 5)] == c 3 30 && gathered[(3 : Fin 5)] == c 5 50 &&
    gathered[(4 : Fin 5)] == c 4 40

/-- Route every element of a ragged segment to one bucket slot through a zero-stride layout. -/
def scatterSegmentToBucket {len : Nat} (src : Tensor.View Float (Fin len) (Fin 5))
    (dst : Tensor Float (Fin 4)) (bucket : Fin 4) : Tensor Float (Fin 4) :=
  let dstMap : Tensor.Layout h(len) h(4) :=
    FinHTupleMap.const h(len) h(4) h(bucket.1) (by simp [bucket.2])
  src.scatterAdd (dst.mkView dstMap)

/-- A packed Float particle payload with repeated keys and two empty buckets. -/
def pipelineKeys : Buffer UInt64 := Buffer.ofArray #[2, 0, 2, 0, 2]
def pipelineValues : Tensor Float (Fin 5) :=
  Tensor.ofVector #v[1, 2, 3, 4, 5]
def pipelineDestination : Tensor Float (Fin 4) :=
  Tensor.ofVector #v[0, 0, 0, 0]

def floatAt5 (xs : Tensor Float (Fin 5)) (i : Fin 5) : Float := xs[i]
def floatAt4 (xs : Tensor Float (Fin 4)) (i : Fin 4) : Float := xs[i]

/-- End-to-end packed Float bucket → gather → CSR segment → scatter-add evaluation. -/
def packedBucketGatherScatterChecksOf (bucketed : Bucketed 4 5) : Bool :=
  let gathered := bucketed.gather pipelineValues
  let ragged := bucketed.toRagged pipelineValues
  let dst0 := scatterSegmentToBucket
    (ragged.segment (bucketed.raggedBucket pipelineValues 0)) pipelineDestination 0
  let dst1 := scatterSegmentToBucket
    (ragged.segment (bucketed.raggedBucket pipelineValues 1)) dst0 1
  let dst2 := scatterSegmentToBucket
    (ragged.segment (bucketed.raggedBucket pipelineValues 2)) dst1 2
  let dst3 := scatterSegmentToBucket
    (ragged.segment (bucketed.raggedBucket pipelineValues 3)) dst2 3
  let g0 := floatAt5 gathered 0
  let g1 := floatAt5 gathered 1
  let g2 := floatAt5 gathered 2
  let g3 := floatAt5 gathered 3
  let g4 := floatAt5 gathered 4
  let d0 := floatAt4 dst3 0
  let d1 := floatAt4 dst3 1
  let d2 := floatAt4 dst3 2
  let d3 := floatAt4 dst3 3
  g0 == 2 && g1 == 4 && g2 == 1 && g3 == 3 && g4 == 5 &&
    d0 == 6 && d1 == 0 && d2 == 9 && d3 == 0

theorem pipelineKeys_size : pipelineKeys.size = 5 := by simp [pipelineKeys]

/-- `Buffer.size` of a literal does not reduce by `rfl`, so the size `5` is transported along
`pipelineKeys_size`. -/
def packedBucketGatherScatterChecks : Bool :=
  match Tensor.bucket? 4 pipelineKeys with
  | some bucketed => packedBucketGatherScatterChecksOf (pipelineKeys_size ▸ bucketed)
  | none => false

def packedScatterChecks : Bool :=
  floatScatter[0] == 1 && floatScatter[1] == 10 && floatScalarScatter[0] == 7 &&
    complexScatter[0] == c 19 32 && complexScatter[1] == c 30 40 &&
    complexBucketGatherChecks && packedBucketGatherScatterChecks

def bucketScatterChecks : Bool :=
  Bucket.stableBucketChecks && Bucket.emptyBucketChecks && Bucket.emptyInputChecks &&
    Bucket.gatheredBucketChecks && packedScatterChecks

def run : IO Unit := do
  unless bucketScatterChecks do
    throw <| IO.userError "bucket/scatter end-to-end test failed"

end NumLean.Tests.BucketScatter
