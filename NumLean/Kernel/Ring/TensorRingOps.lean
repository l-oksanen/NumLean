/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.GemmBlocks
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.Reduce

/-!
# `TensorRingOps` from the kernels, for a device: `tensorRingOpsByLanes`

`tensorRingOpsByLanes tune : TensorRingOps Rs R`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a real scalar `R`, every method one of the operations of
`NumLean/Kernel/Ops/`, which are launches of kernels (`[KernelOps R]`: a backend, or the interpreter). It is
**what a device backend instantiates**: the reductions and the matrix-vector products by lanes, the matrix
product by blocks. `tune` (`DeviceTune`, `Kernel/Ops/DeviceTune.lean`) chooses the groups of the reductions
(`reduceGroups`), the lanes of the matrix-vector products and the tiles of the matrix products; every choice is
lawful.

It is a definition, not an instance: which `TensorRingOps` a scalar uses is chosen per scalar.

| method | operation of `Ops/` |
|---|---|
| `tensorSum`, `tensorDot` | `sumByLanes G`, `dotByLanes G` with `G = reduceGroups tune shape.numel`, entry `0` of the result |
| `tensorAxpy`, `tensorAxpySelf`, `tensorScal`, `tensorMul` | `axpy`, `axpySelf`, `scal`, `mul` |
| `tensorGemvNew`, `tensorGemv` | `gemvNewByLanes`, `gemvByLanes` |
| `tensorGer` | `gerByEntry` |
| `tensorGemmNew`, `tensorGemm` | `gemmNewByBlocks`, `gemmByBlocks` |

What each operation launches, and the same methods on the host, are in the table of `Kernel/Ops.lean`. No method
falls back to the generic implementation. The arguments of the class that `Ops/` does not take:

* `conjA`, `conjB` are ignored: `R` is a real scalar, where `star` is the identity (over `ℝ` the methods are the
  generic ones at every value of the flags; the rounding laws of a real scalar are stated without `star`);
* `beta : Option R` is the argument of `gemvByLanes` and `gemmByBlocks`: `none` overwrites the destination without
  reading it, `some β` stores the fused `β * c + product`;
* the batch axes of `tensorGemm` and `tensorGemmNew` are those of `gemmByBlocks` and `gemmNewByBlocks`: one launch
  covers every batch element.

The kernels fuse (`a * x + y` is one `fma`) and reorder sums (lanes and a halving tree), so on floats the methods
are not those of the generic instance bit for bit. The theorems are in `Ring/TensorRingOpsLemmas.lean`, in the
namespace `KernelLang.Lemmas`: over `ℝ` the structure is equal to every lawful `TensorRingOps`
(`tensorRingOpsByLanes_real_eq`), and the rounding laws `LawfulRoundingTensorRingOps` hold for it on floats
(`lawfulRoundingTensorRingOps`), field by field from the bounds of the operations (`Ring/RoundingLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The number of work-groups of `tensorSum` and `tensorDot` over `n` entries**, by the device tuning `tune`
(`DeviceTune`): one group below `tune.reduceOne` entries, so one launch (`Ops.sumByLanes`, `Ops.dotByLanes`);
else a group of `256` lanes for every `tune.reducePer` entries, at least `tune.reduceMin` and at most
`tune.reduceMax`, and at least `1` whatever the table (`Lemmas.reduceGroups_pos`). One launch is cheaper for a
small reduction, and many groups keep a device busy for a large one (`docs/performance/device.md`). The
number of groups fixes what is added to what, so a backend fixes the table for a run. -/
def reduceGroups (tune : DeviceTune) (n : Nat) : Nat :=
  if n < tune.reduceOne then 1 else max 1 (min tune.reduceMax (max tune.reduceMin (n / tune.reducePer)))

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

-- an instance of a class: the attribute does not see its launches behind the methods
set_option linter.numlean.jitSites false in
/-- **The tensor algebra interface of a real scalar by kernels, for a device**: every method is the operation
of `NumLean/Kernel/Ops/` with the same arguments (the table of the module docstring). The device tuning `tune`
(`DeviceTune`) chooses the tiles of the matrix products (`Ops.gemmTileD`), the lanes of a row of the
matrix-vector products (`Ops.gemvLanesD`) and the groups of the reductions (`reduceGroups`). The conjugation
flags are ignored (a real scalar); nothing falls back to the generic implementation. Not an instance. -/
@[instance_reducible] def tensorRingOpsByLanes (tune : DeviceTune := {}) : TensorRingOps Rs R where
  tensorSum {_ _ shape} xs xmap := (sumByLanes (reduceGroups tune shape.numel) xs xmap)[(0 : Fin 1)]
  tensorAxpy a xs xmap ys ymap hymap := axpy a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst h := axpySelf a data srcMap dstMap hdst h
  tensorScal a xs xmap hxmap := scal a xs xmap hxmap
  tensorDot {_ _ _ shape} xs xmap ys ymap := (dotByLanes (reduceGroups tune shape.numel) xs xmap ys ymap)[(0 : Fin 1)]
  tensorMul xs xmap ys ymap hymap := mul xs xmap ys ymap hymap
  tensorGemv _ alpha beta A amap x xmap y ymap hymap := gemvByLanes alpha beta A amap x xmap y ymap hymap tune
  tensorGer alpha x xmap y ymap A amap hamap := gerByEntry alpha x xmap y ymap A amap hamap
  tensorGemm _ _ alpha beta A amap B bmap C cmap hcmap := gemmByBlocks alpha beta A amap B bmap C cmap hcmap tune
  tensorGemvNew _ alpha A amap x xmap := gemvNewByLanes alpha A amap x xmap tune
  tensorGemmNew _ _ alpha A amap B bmap := gemmNewByBlocks alpha A amap B bmap tune

end NumLean.KernelLang
