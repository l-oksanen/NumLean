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
public import NumLean.SmallTensor.Internal.HasFlatReprLemmas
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

`SmallTensor R s` is a tensor of scalars `R` and a static shape `s` that lives in registers: at a
covered shape, a structure with one unboxed field per component, and a packed buffer elsewhere.
The modules are in three tiers.

* **Tier 1**, the definitions and the laws that hold at floats; no tier-1 file imports a lemma file
  except `GetElemLemmas` and `Module`:
  * `Basic`, `Notation`, `Ops`, `Elementwise`: the type and its storage class, the `⊞` builder, the
    componentwise operations, `min`, `max`, `abs`;
  * `Map`, `Convert`: componentwise maps and the image `toReal` in `ℝ`, the conversions to `Tensor`;
  * `LinAlg`, `Det`, `Perm`, `Cross`: the contractions, the determinant and inverse, the permanent
    and the cross product, written once for every scalar family;
  * `Equiv`: the entry-coordinate equivalences with the function and matrix types.
* **Tier 2**, the lemmas that need a ring, a field or the model at `ℝ`, each serving a tier-1 file:
  `GetElemLemmas` (the `GetElem` instances), `Module`, `LinAlgLemmas`, `DetLemmas` (also the exact
  `AdaptiveFloat` determinant), `CrossLemmas`, `MapLemmas` and `RealSpec`.
* **`Internal/`**, the representations and proofs behind them: `Generate` and `Packed` (the
  generated per-shape structures and the packed fallback), `Sum` (unrolled sums), `HasFlatRepr`,
  `Scalars/` (one `SmallTensorOps` instance per scalar) and `AdaptiveFloatDet` (the Laplace
  induction).

`Basic.lean` lists the instances with their files.
-/
