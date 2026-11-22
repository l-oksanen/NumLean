module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.AxpySelf
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.GemvD
public import NumLean.Kernel.Ops.GemmD
public import NumLean.Kernel.Ops.GerE
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.GerRows
public import NumLean.Kernel.Ops.Once
public import NumLean.Kernel.Ops.ReduceD
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.Update

/-!
# `TensorRingOps` from the kernels

`tensorRingOpsOfKernels : TensorRingOps Rs R`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a real scalar `R`, every method one of the operations of
`NumLean/Kernel/Ops/`, which are launches of kernels (`[KernelOps R]`: a backend, or the interpreter).

It is a **definition, not an instance**: the library has the generic instance
`instTensorRingOpsOfArrayType` already, and which of the two a scalar uses is chosen per scalar.

| method | operation of `Ops/` |
|---|---|
| `tensorSum` | `sumD` with `reduceGroups shape.numel` groups, entry `0` of the result: one launch for one group (fewer than `2 ^ 14` entries), else the two launches of `sumR`; fresh outputs |
| `tensorDot` | `dotD` with `reduceGroups shape.numel` groups, entry `0` of the result: one launch for one group, else the two launches of `dotR`; fresh outputs |
| `tensorAxpy` | `axpyD`: `axpyR` with the numbers of the launch computed once (`Ops.Lemmas.axpyD_eq`) |
| `tensorAxpySelf` | `axpySelfD`: one launch in place, nothing gathered; the tensor of `axpySelfR` (`Ops.Lemmas.axpySelfD_eq`) |
| `tensorScal` | `scalD`: one launch of the kernel with the one buffer; the tensor of `scalR` (`Ops.Lemmas.scalD_eq`) |
| `tensorMul` | `mulD`: `mulR` with the numbers of the launch computed once (`Ops.Lemmas.mulD_eq`) |
| `tensorGemv` | `gemvD`: the fresh product by one launch (`gemvNewD`), then one launch into `y` through its layout; the tensor of `gemvR` (`Ops.Lemmas.gemvD_eq`) |
| `tensorGer` | `gerDE`: for a matrix one launch in place with a work item per entry (`gerS`), the vectors read through their layouts; the tensor of `gerR` (`Ops.Lemmas.gerDE_eq`) |
| `tensorGemm` | `gemmD`: the fresh product by one launch (`gemmNewD`), then one launch into `C` through its layout; the tensor of `gemmR` (`Ops.Lemmas.gemmD_eq`) |
| `tensorGemvNew` | `gemvNewD`: one launch into a fresh output, `A` and `x` read through their layouts, `alpha` in the kernel; the tensor of `gemvNewR` (`Ops.Lemmas.gemvNewD_eq`) |
| `tensorGemmNew` | `gemmNewD`: one launch of `gemmRegB` into a fresh output for any batch, plain row-major operands read as they are (else gathered), `alpha` in the kernel, the tile by the size and by `wide`; the tensor of `gemmNew` (`Ops.Lemmas.gemmNewD_eq`) |

No method falls back to the generic implementation. The arguments of the class that `Ops/` does not take:

* **`conjA`, `conjB`** are ignored: `R` is a real scalar, where `star` is the identity (over `ℝ` the methods are
  the generic ones at every value of the flags; the rounding laws of a real scalar are stated without `star`);
* **`beta : Option R`** is the argument of `gemvR` and `gemmR`: `none` overwrites the destination without reading
  it, `some β` stores the fused `β * c + product`;
* **the batch axes of `tensorGemm` and `tensorGemmNew`** are those of `gemmR` and `gemmNew`: the batched kernel,
  or the register-blocked kernel for one matrix and for every element of a batch of large matrices;
* **the zero tensors** the reductions and the products store into are made here (`zeros`).

The kernels fuse (`a * x + y` is one `fma`) and reorder sums (lanes and a halving tree), so on floats the methods
are not those of the generic instance bit for bit. The theorems are in `Ring/TensorRingOpsLemmas.lean`, in the
namespace `KernelLang.Lemmas`: over `ℝ` the structure is equal to every lawful `TensorRingOps`
(`tensorRingOpsOfKernels_real_eq`), so `LawfulTensorRingOps` holds there, and the rounding laws
`LawfulRoundingTensorRingOps` hold for it on floats (`lawfulRoundingTensorRingOps`, with the hypothesis
`AddZeroExact` of `Ring/ReduceBound.lean`, which IEEE floats satisfy; `lawfulRoundingTensorRingOps_float64`,
`lawfulRoundingTensorRingOps_float32`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor NumLean.KernelLang.Ops

/-- The number of work-groups of the reductions `tensorSum` and `tensorDot` over `n` entries: one group below
`2 ^ 14` entries, so one launch (`Ops.sumD`, `Ops.dotD`); else a group of `256` lanes for every `2 ^ 13` entries
(a lane adds `32` entries or more), at least `64` and at most `1024`: the rule of the hand-written reduction of
NumLeanOpenCL. Few groups leave a device bound by the latency of its memory: on the RTX 5070 Ti the sum of `10 ^ 7`
`Float32` took `32` µs with at most `64` groups against `25` with `1024`, and a sum of `10 ^ 5` `Float64` with `12`
groups was `1.1` times the one with `64` (`ai/notes/kernel_device_parity.md`). What is added to what is fixed by
`n` and this number, so the result does not depend on the device. It is positive (`Lemmas.reduceGroups_pos`). -/
def reduceGroups (n : Nat) : Nat := if n < 2 ^ 14 then 1 else min 1024 (max 64 (n / 2 ^ 13))

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- A tensor of zeros: what a launch stores into. One fill of the storage (`Tensor.replicate`), not a store per
entry. -/
def zeros (m : Nat) : R^[m] := Tensor.replicate 0

/-- `tensorRingOpsOfKernelsW wide`: the structure with the tile of the matrix products chosen for a scalar of
8 bytes (`wide = true`: `Ops.gemmTileD`) or of 4 bytes.  **The tensor algebra interface of a real scalar, by kernels**: every method is the operation of
`NumLean/Kernel/Ops/` with the same arguments (the table of the module docstring). The conjugation flags are
ignored (a real scalar); nothing falls back to the generic implementation. Not an instance. -/
@[instance_reducible] def tensorRingOpsOfKernelsW (wide : Bool) : TensorRingOps Rs R where
  tensorSum {_ _ shape} xs xmap := (sumD (reduceGroups shape.numel) xs xmap)[(0 : Fin 1)]
  tensorAxpy a xs xmap ys ymap hymap := axpyD a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst h := axpySelfD a data srcMap dstMap hdst h
  tensorScal a xs xmap hxmap := scalD a xs xmap hxmap
  tensorDot {_ _ _ shape} xs xmap ys ymap := (dotD (reduceGroups shape.numel) xs xmap ys ymap)[(0 : Fin 1)]
  tensorMul xs xmap ys ymap hymap := mulD xs xmap ys ymap hymap
  tensorGemv _ alpha beta A amap x xmap y ymap hymap := gemvD alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap := gerDE alpha x xmap y ymap A amap hamap
  tensorGemm _ _ alpha beta A amap B bmap C cmap hcmap := gemmD alpha beta A amap B bmap C cmap hcmap wide
  tensorGemvNew _ alpha A amap x xmap := gemvNewD alpha A amap x xmap
  tensorGemmNew _ _ alpha A amap B bmap := gemmNewD alpha A amap B bmap wide


/-- **The tensor algebra of a real scalar by the kernels of `Ops/`** with the tiles of the matrix products for a
scalar of 4 bytes: `tensorRingOpsOfKernelsW false`. Not an instance. -/
@[instance_reducible] def tensorRingOpsOfKernels : TensorRingOps Rs R := tensorRingOpsOfKernelsW false

end NumLean.KernelLang
