module

public import NumLean.SmallTensor.Basic
public import NumLean.SmallTensor.Convert
public import NumLean.SmallTensor.Cross
public import NumLean.SmallTensor.CrossLemmas
public import NumLean.SmallTensor.Det
public import NumLean.SmallTensor.DetLemmas
public import NumLean.SmallTensor.Elementwise
public import NumLean.SmallTensor.Equiv
public import NumLean.SmallTensor.GetElemLemmas
public import NumLean.SmallTensor.Internal.AdaptiveFloatDet
public import NumLean.SmallTensor.Internal.Generate
public import NumLean.SmallTensor.Internal.HasFlatRepr
public import NumLean.SmallTensor.Internal.Packed
public import NumLean.SmallTensor.Internal.Scalars.AdaptiveFloat
public import NumLean.SmallTensor.Internal.Scalars.Float32
public import NumLean.SmallTensor.Internal.Scalars.Float64
public import NumLean.SmallTensor.Internal.Scalars.Rat
public import NumLean.SmallTensor.Internal.Scalars.Real
public import NumLean.SmallTensor.Internal.Sum
public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.Map
public import NumLean.SmallTensor.MapLemmas
public import NumLean.SmallTensor.Module
public import NumLean.SmallTensor.Notation
public import NumLean.SmallTensor.Ops
public import NumLean.SmallTensor.Perm
public import NumLean.SmallTensor.RealSpec

/-!
# `SmallTensor`: small tensors of static shape

The umbrella of the `SmallTensor` modules.

* `Basic`, `Ops`, `Sum`, `LinAlg`: the type, its componentwise operations, unrolled sums, and
  contractions (`dot`, `matMul`, `trace`, …), written once for every scalar family.
* `Generate`, `Packed`, `GetElem`, `Notation`, `HasFlatRepr`, `Convert`: the per-shape
  representations, the packed fallback, indexing, the `h(…)` notation, and the conversions to `Tensor`.
* `Float32`, `Float64`: the instances at the float scalars.
* `Exact`: the packed family `SmallTensor.packedOps` and the instance at `ℚ`.
* `Map`: componentwise maps `SmallTensor.map` and the bridge `toReal` to `ℝ`.
* `Elementwise`: `min`, `max`, `abs`.
* `Real`, `RealSpec`, `Equiv`: the model at `ℝ`, the Mathlib specifications of the operations, and
  the entry-coordinate equivalences.
* `Module`, `LinAlgLemmas`: the `AddCommGroup` and `Module` instances, and the exact laws of the
  contractions in terms of the equivalences of `Equiv`.
* `Det`: the determinant and the inverse, for every `n`.
* `Cross`: the cross product of `n` vectors in dimension `n + 1`.
* `Perm`: the permanent, for every `n`.
-/
