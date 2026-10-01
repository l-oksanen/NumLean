module

public import NumLean
public import Tests.Bucket
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.BucketScatter

set_option backward.do.legacy false

local instance : Inhabited Complex64 := ⟨0⟩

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
    Bucket.offsets, USizeArray.get!]

example : (Bucket.valid.toRagged Bucket.values).finish (Bucket.valid.raggedBucket Bucket.values 1) = 4 := by
  simp [Bucketed.toRagged, Bucketed.raggedBucket, Ragged.finish, Bucket.valid,
    Bucket.offsets, USizeArray.get!]

example : (Bucket.valid.gather Bucket.values)[(3 : Fin 5)] = Bucket.values[(4 : Fin 5)] := by
  rw [Bucket.valid.gather_access]
  simp [Bucketed.sourceMap, Bucket.valid, Bucket.permutation, LookupMap.get, USizeArray.get!]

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

def floatSource : Float64Vector 3 := VectorType.fromVector #v[1e16, -1e16, 1]
def floatDestination : Float64Vector 2 := VectorType.fromVector #v[0, 10]

/-- The result is one only for the documented left-to-right logical traversal:
`((0 + 1e16) + -1e16) + 1`. -/
def floatScatter : Float64Vector 2 :=
  Float64Vector.tensorScatterAdd floatSource sourceMap floatDestination collisionMap

def floatScalarScatter : Float64Vector 1 :=
  Float64Vector.tensorScatterAdd (VectorType.fromVector #v[4]) scalarMap
    (VectorType.fromVector #v[3]) scalarMap

def c (re im : Float) : Complex64 := ⟨re, im⟩

def complexSource : Complex64Vector 3 :=
  Complex64Vector.ofVector #v[c 1 2, c 3 4, c 5 6]
def complexDestination : Complex64Vector 2 :=
  Complex64Vector.ofVector #v[c 10 20, c 30 40]
def complexScatter : Complex64Vector 2 :=
  Complex64Vector.tensorScatterAdd complexSource sourceMap complexDestination collisionMap

/-- Bucket gathering of packed complex particle values uses the generic `VectorType` kernel,
without requiring a full `TensorType Complex64Vector` instance. -/
def complexBucketValues : Tensor Complex64 (Fin 5) :=
  Tensor.ofVector #v[c 1 10, c 2 20, c 3 30, c 4 40, c 5 50]

def complexBucketGatherChecks : Bool :=
  let gathered := Bucket.valid.gather complexBucketValues
  gathered[(0 : Fin 5)] == c 2 20 && gathered[(1 : Fin 5)] == c 1 10 &&
    gathered[(2 : Fin 5)] == c 3 30 && gathered[(3 : Fin 5)] == c 5 50 &&
    gathered[(4 : Fin 5)] == c 4 40

def packedScatterChecks : Bool :=
  floatScatter[0] == 1 && floatScatter[1] == 10 && floatScalarScatter[0] == 7 &&
    complexScatter[0] == c 19 32 && complexScatter[1] == c 30 40 &&
    complexBucketGatherChecks

def bucketScatterChecks : Bool :=
  Bucket.stableBucketChecks && Bucket.emptyBucketChecks && Bucket.emptyInputChecks &&
    Bucket.gatheredBucketChecks && packedScatterChecks

def run : IO Unit := do
  unless bucketScatterChecks do
    throw <| IO.userError "bucket/scatter end-to-end test failed"

end NumLean.Tests.BucketScatter
