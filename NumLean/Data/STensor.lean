module

public import NumLean.Data.STensor.Basic
public import NumLean.Data.STensor.Real
public import NumLean.Data.STensor.Sum
public import NumLean.Data.STensor.Packed
public import NumLean.Data.STensor.Exact
public import NumLean.Data.STensor.Map
public import NumLean.Data.STensor.Generate
public import NumLean.Data.STensor.GetElem
public import NumLean.Data.STensor.Ops
public import NumLean.Data.STensor.Elementwise
public import NumLean.Data.STensor.HasFlatRepr
public import NumLean.Data.STensor.Notation
public import NumLean.Data.STensor.Convert
public import NumLean.Data.STensor.Float32
public import NumLean.Data.STensor.Float64
public import NumLean.Data.STensor.LinAlg
public import NumLean.Data.STensor.Equiv
public import NumLean.Data.STensor.Det
public import NumLean.Data.STensor.Cross
public import NumLean.Data.STensor.Perm
public import NumLean.Data.STensor.RealSpec

/-!
# `STensor`: small tensors of static shape

The umbrella of the `STensor` modules.

* `Basic`, `Ops`, `Sum`, `LinAlg`: the type, its componentwise operations, unrolled sums, and
  contractions (`dot`, `matMul`, `trace`, …), written once for every scalar family.
* `Generate`, `Packed`, `GetElem`, `Notation`, `HasFlatRepr`, `Convert`: the per-shape
  representations, the packed fallback, indexing, the `h(…)` notation, and the conversions to `Tensor`.
* `Float32`, `Float64`: the instances at the float scalars.
* `Exact`: the packed family `STensor.packedOps` and the instance at `ℚ`.
* `Map`: componentwise maps `STensor.map` and the bridge `toReal` to `ℝ`.
* `Elementwise`: `min`, `max`, `abs`.
* `Real`, `RealSpec`, `Equiv`: the model at `ℝ`, the Mathlib specifications of the operations, and
  the entry-coordinate equivalences.
* `Det`: the determinant and the inverse, for every `n`.
* `Cross`: the cross product of `n` vectors in dimension `n + 1`.
* `Perm`: the permanent, for every `n`.
-/
