module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.GemmBlocks
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.Reduce

/-!
# `TensorRingOps` from the kernels

`tensorRingOpsOfKernels tune : TensorRingOps Rs R`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a real scalar `R`, every method one of the operations of
`NumLean/Kernel/Ops/`, which are launches of kernels (`[KernelOps R]`: a backend, or the interpreter). `tune`
(`DeviceTune`, `Kernel/DeviceTune.lean`) chooses the groups of the reductions, the lanes of the matrix-vector
products and the tiles of the matrix products; every choice is lawful.

It is a **definition, not an instance**: the library has the generic instance
`instTensorRingOpsOfArrayType` already, and which of the two a scalar uses is chosen per scalar.

| method | operation of `Ops/` |
|---|---|
| `tensorSum` | `sumByLanes` with `reduceGroups tune shape.numel` groups, entry `0` of the result: one launch for one group (fewer than `tune.reduceOne` entries), else two; fresh outputs |
| `tensorDot` | `dotByLanes` with `reduceGroups tune shape.numel` groups, entry `0` of the result |
| `tensorAxpy` | `axpy`: one launch, the numbers of the launch computed once |
| `tensorAxpySelf` | `axpySelf`: one launch in place, nothing gathered |
| `tensorScal` | `scal`: one launch of the kernel with the one buffer |
| `tensorMul` | `mul`: one launch, the numbers of the launch computed once |
| `tensorGemv` | `gemvByLanes`: the fresh product by one launch (`gemvNewByLanes`), then one launch into `y` through its layout |
| `tensorGer` | `gerByEntry`: for a matrix one launch in place with a work item per entry (`gerS`), the vectors read through their layouts |
| `tensorGemm` | `gemmByBlocks`: the fresh product by one launch (`gemmNewByBlocks`), then one launch into `C` through its layout |
| `tensorGemvNew` | `gemvNewByLanes`: one launch into a fresh output, `A` and `x` read through their layouts, `alpha` in the kernel |
| `tensorGemmNew` | `gemmNewByBlocks`: one launch of `gemmRegB` into a fresh output for any batch, plain row-major operands read as they are (else gathered), `alpha` in the kernel, the tile by the size and by `tune` |

No method falls back to the generic implementation. The arguments of the class that `Ops/` does not take:

* **`conjA`, `conjB`** are ignored: `R` is a real scalar, where `star` is the identity (over `ℝ` the methods are
  the generic ones at every value of the flags; the rounding laws of a real scalar are stated without `star`);
* **`beta : Option R`** is the argument of `gemvByLanes` and `gemmByBlocks`: `none` overwrites the destination without
  reading it, `some β` stores the fused `β * c + product`;
* **the batch axes of `tensorGemm` and `tensorGemmNew`** are those of `gemmByBlocks` and `gemmNewByBlocks`: one launch of the
  batched register-blocked kernel `gemmRegB` covers every batch element.

The kernels fuse (`a * x + y` is one `fma`) and reorder sums (lanes and a halving tree), so on floats the methods
are not those of the generic instance bit for bit. The theorems are in `Ring/TensorRingOpsLemmas.lean`, in the
namespace `KernelLang.Lemmas`: over `ℝ` the structure is equal to every lawful `TensorRingOps`
(`tensorRingOpsOfKernels_real_eq`), so `LawfulTensorRingOps` holds there, and the rounding laws
`LawfulRoundingTensorRingOps` hold for it on floats (`lawfulRoundingTensorRingOps`, with the hypothesis
`AddZeroExact` of `NumLean/Rounding/Scalar.lean`, which IEEE floats satisfy), field by field from the bounds of the
operations (`Ring/RoundingLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor NumLean.KernelLang.Ops

/-- The number of work-groups of the reductions `tensorSum` and `tensorDot` over `n` entries, by the device
tuning `tune` (`DeviceTune`): one group below `tune.reduceOne` entries, so one launch (`Ops.sumByLanes`,
`Ops.dotByLanes`); else a group of `256` lanes for every `tune.reducePer` entries, at least `tune.reduceMin` and at
most `tune.reduceMax` (and at least `1`, whatever the table). The default values (`2 ^ 15`; `2 ^ 13`, a lane adds
`32` entries or more; `64`; `1024`) are the rule of the hand-written reduction of NumLeanOpenCL. Few groups leave a
device bound by the latency of its memory: on the RTX 5070 Ti the sum of `10 ^ 7` `Float32` took `32` µs with at most
`64` groups against `25` with `1024`, and a sum of `10 ^ 5` `Float64` with `12` groups was `1.1` times the one with
`64` (`ai/notes/kernel_device_parity.md`).

One group against `64` (µs per call, the dot product on the RTX 5070 Ti; two launches cost about `15` µs of the
host whatever the size):

| entries | `Float32` | `Float64` | `Complex32` | `Complex64` |
|---|---|---|---|---|
| `3000` | **7.6** / 14.6 | **7.9** / 14.7 | **9.8** / 16.6 | **12.4** / 17.1 |
| `10 ^ 4` | **7.9** / 15.2 | **8.3** / 15.2 | **9.6** / 16.6 | 24.8 / **16.6** |
| `3 · 10 ^ 4` | **10.4** / 14.7 | **12.7** / 15.3 | **11.3** / 16.6 | 61.6 / **16.6** |
| `6 · 10 ^ 4` | 15.9 / **14.7** | 20.9 / **15.2** | 18.5 / **16.7** | 114 / **16.6** |

So one group below `2 ^ 15` entries, and below `2 ^ 12` for a complex scalar of 8 bytes (one group of complex
`double` products is bound by the rate of one compute unit; `DeviceTune.c64`). What is added to what is fixed by
`n` and the table, which a backend fixes for a run. It is positive (`Lemmas.reduceGroups_pos`). -/
def reduceGroups (tune : DeviceTune) (n : Nat) : Nat :=
  if n < tune.reduceOne then 1 else max 1 (min tune.reduceMax (max tune.reduceMin (n / tune.reducePer)))

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The tensor algebra interface of a real scalar, by kernels**: every method is the operation of
`NumLean/Kernel/Ops/` with the same arguments (the table of the module docstring), the tiles of the matrix
products, the lanes of a row of the matrix-vector products and the groups of the reductions chosen by the device
tuning `tune` (`DeviceTune`: `Ops.gemmTileD`, `Ops.gemvLanesD`, `reduceGroups`; the default: a scalar of 4 bytes on
the RTX 5070 Ti, `DeviceTune.f64` for 8 bytes). The
conjugation flags are ignored (a real scalar); nothing falls back to the generic implementation. Not an
instance. -/
@[instance_reducible] def tensorRingOpsOfKernels (tune : DeviceTune := {}) : TensorRingOps Rs R where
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
