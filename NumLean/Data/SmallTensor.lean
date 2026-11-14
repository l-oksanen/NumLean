module

public import NumLean.Data.SmallTensor.Basic
public import NumLean.Data.SmallTensor.Real
public import NumLean.Data.SmallTensor.Sum
public import NumLean.Data.SmallTensor.Packed
public import NumLean.Data.SmallTensor.Exact
public import NumLean.Data.SmallTensor.Map
public import NumLean.Data.SmallTensor.Generate
public import NumLean.Data.SmallTensor.GetElem
public import NumLean.Data.SmallTensor.Ops
public import NumLean.Data.SmallTensor.Elementwise
public import NumLean.Data.SmallTensor.HasFlatRepr
public import NumLean.Data.SmallTensor.Notation
public import NumLean.Data.SmallTensor.Convert
public import NumLean.Data.SmallTensor.Float32
public import NumLean.Data.SmallTensor.Float64
public import NumLean.Data.SmallTensor.LinAlg
public import NumLean.Data.SmallTensor.Equiv
public import NumLean.Data.SmallTensor.Det
public import NumLean.Data.SmallTensor.Cross
public import NumLean.Data.SmallTensor.Perm
public import NumLean.Data.SmallTensor.RealSpec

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
* `Det`: the determinant and the inverse, for every `n`.
* `Cross`: the cross product of `n` vectors in dimension `n + 1`.
* `Perm`: the permanent, for every `n`.
-/
