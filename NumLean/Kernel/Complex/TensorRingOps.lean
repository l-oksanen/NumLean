/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Complex.Ops.GemmTiled
public import NumLean.Kernel.Complex.Ops.GemmFused
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Complex.Ops.Strips
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# The complex kernels as `TensorRingOps`

Three structures of NumLean's interface `TensorRingOps Ks K` for a complex scalar `K` over its real scalar `R`, whose
storage can be read as pairs (`PairStorage R K Rs Ks`) and whose reals run kernels (`KernelOps R`); every method
is a launch of kernels on buffers of `real[2]` over the storage of the tensor.

* `Cx.tensorRingOps`: **the exact-order structure**. Each method does the operations of NumLean's `Vector`
  specification in its order, so it satisfies every law of `LawfulTensorRingOps`
  (`Cx.Lemmas.lawfulTensorRingOps`), in the float models too, and is NumLean's generic instance.

| method | operation (`Ops.`) | what it launches |
|---|---|---|
| `tensorAxpy`, `tensorScal`, `tensorMul` | `caxpy`, `cscal`, `cmul` | `cupdN` |
| `tensorAxpySelf` | `caxpySelf` | `cgatherN`, then `cupdN` |
| `tensorSum` | `csum` | `cgatherN`, then `csumK` |
| `tensorDot` | `cdot` | `cgatherN` twice, then `cdotK` |
| `tensorGer` | `cger` | `cgatherN` twice, `couterK`, then `cupdN` |
| `tensorGemvNew` | `cgemvNew` | `cgatherN` twice, then `cgemvK` |
| `tensorGemv` | `cgemv` | the same, then `cupdN` |
| `tensorGemmNew` | `cgemmNew` | `cgatherN` twice, then `cgemmK` |
| `tensorGemm` | `cgemm` | the same, then `cupdN` |

* `Cx.tensorRingOpsStrips strips vstrips`: the same structure for a CPU, **equal to it** (`Cx.Lemmas.tensorRingOpsStrips_eq`):
  the matrix products by strips (`cgemmNewByStrips`, `cgemmByStrips`, `cgemvNewByStrips`, `cgemvByStrips`,
  `Complex/Ops/Strips.lean`), the other methods those of `Cx.tensorRingOps`. The host runs it (`Host/Complex/Ring.lean`).

* `Cx.tensorRingOpsLanes tune fused`: the structure for a device backend, with the reductions and the products in
  parallel; `tune` is the tuning table of the device (`DeviceTune`, fixed for a run). The methods that are not in
  the table are those of `Cx.tensorRingOps`.

| method | operation (`Ops.`) | what it launches |
|---|---|---|
| `tensorSum` | `csumByLanes`, `reduceGroups tune shape.numel` groups | `csumLanesN8`, once for one group, else twice |
| `tensorDot` | `cdotByLanes`, the same number of groups | `cdotLanesN8`; for several groups then `csumLanesN8` |
| `tensorGemvNew` | `cgemvNewByLanes`, `2 ^ Ops.gemvLanesD rows.numel tune` lanes per row | `cgemvLanesNc` |
| `tensorGemv` | `cgemvByLanes` | the same, then `cupdN` |
| `tensorGemmNew` | `cgemmNewByTiles` | `cgemmRegB64` or `cgemmTiled16` (`Cx.gemmDevice`) |
| `tensorGemmNew`, `fused` | `cgemmNewFused` | `cgemmRegBFt` (`Cx.gemmFused`) |
| `tensorGemm` | `cgemmByTiles`, `cgemmFused` | the same, then `cupdN` |
| `tensorGer` | `cgerByEntry` | `cgerS` for a matrix, else as `cger` |

An operand of a matrix product is gathered first (`cgatherN`) only when its layout is not plain
(`Ops.operandPairs`). The number of groups of a reduction is `reduceGroups tune n` (`Ring/TensorRingOps.lean`), so
what is added to what is fixed by the number of entries and the table.

What `Cx.tensorRingOpsLanes` satisfies. The reductions and the matrix-vector product reorder their sums, so on
floats it does not satisfy `LawfulTensorRingOps`. Without `fused` the matrix products do not reorder: every entry
is the left fold of the exact-order kernel, and `cgemmNewByTiles`, `cgemmByTiles` are equal to `cgemmNew`, `cgemm`
in every model; with `fused` every entry is `alpha` times four fused sums (`Cx.fusedDot`). It satisfies the
rounding law `LawfulRoundingComplexTensorRingOps`, every field as the class states it, for every complex scalar
that computes on pairs over a real scalar where adding a zero is exact (`Complex64`, `Complex32`, the exact model),
with and without `fused`, and over `ℂ` (without `fused`) it is equal to every lawful `TensorRingOps`.

They are definitions, not instances: which structure a scalar uses is the choice of the backend (`Complex64` and
`Complex32` run the compiled host dispatch `Host.Cx.tensorRingOpsAuto64`, `tensorRingOpsAuto32`,
`Host/Complex/Auto.lean`). To use one locally: `attribute [local instance] Cx.tensorRingOps`.

The theorems are in `Complex/TensorRingOpsLemmas.lean`, proved in `Complex/Internal/TensorRingOps.lean` and
`Complex/Internal/TensorRingOpsLanes.lean`. No theorem is kept here.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

-- an instance of a class: the attribute does not see its launches behind the methods
set_option linter.numlean.jitSites false in
/-- The complex kernels as NumLean's `TensorRingOps` at the complex scalar `K`, in the order of the
specification: every method is an operation of `Complex/Ops.lean` or `Complex/Ops/Products.lean` (the first table
of the module docstring). -/
@[instance_reducible] def tensorRingOps : TensorRingOps Ks K where
  tensorSum xs xmap := Ops.csum xs xmap
  tensorAxpy a xs xmap ys ymap hymap := Ops.caxpy a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := Ops.caxpySelf a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := Ops.cscal a xs xmap hxmap
  tensorDot xs xmap ys ymap := Ops.cdot xs xmap ys ymap
  tensorMul xs xmap ys ymap hymap := Ops.cmul xs xmap ys ymap hymap
  tensorGemv conjA alpha beta A amap x xmap y ymap hymap := Ops.cgemv conjA alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap := Ops.cger alpha x xmap y ymap A amap hamap
  tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    Ops.cgemm conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew conjA alpha A amap x xmap := Ops.cgemvNew conjA alpha A amap x xmap
  tensorGemmNew conjA conjB alpha A amap B bmap := Ops.cgemmNew conjA conjB alpha A amap B bmap

-- an instance of a class: the attribute does not see its launches behind the methods
set_option linter.numlean.jitSites false in
/-- `Cx.tensorRingOps` with the matrix products by the strips `strips` and the matrix-vector products by the strips of rows
`vstrips`, for a CPU: the same tensors (`Cx.Lemmas.tensorRingOpsStrips_eq`). -/
@[instance_reducible] def tensorRingOpsStrips (strips : List Strip) (vstrips : List VStrip) : TensorRingOps Ks K :=
  { tensorRingOps (R := R) with
    tensorGemv := fun conjA alpha beta A amap x xmap y ymap hymap =>
      Ops.cgemvByStrips vstrips conjA alpha beta A amap x xmap y ymap hymap
    tensorGemm := fun conjA conjB alpha beta A amap B bmap C cmap hcmap =>
      Ops.cgemmByStrips strips conjA conjB alpha beta A amap B bmap C cmap hcmap
    tensorGemvNew := fun conjA alpha A amap x xmap => Ops.cgemvNewByStrips vstrips conjA alpha A amap x xmap
    tensorGemmNew := fun conjA conjB alpha A amap B bmap =>
      Ops.cgemmNewByStrips strips conjA conjB alpha A amap B bmap }

-- an instance of a class: the attribute does not see its launches behind the methods
set_option linter.numlean.jitSites false in
/-- The complex kernels as NumLean's `TensorRingOps` for a device backend (the second table of the module
docstring): the sum, the dot product and the matrix-vector products by lanes (`Complex/Ops/Lanes.lean`), the
matrix products by tiles or register-blocked (`Complex/Ops/GemmTiled.lean`) or, with `fused`, by four chains of
fused multiply-adds per entry (`Complex/Ops/GemmFused.lean`), the rank-one update of a matrix by one launch; the
other updates are those of `Cx.tensorRingOps`. `tune` is the tuning table of the device (`DeviceTune.c64` for the
parts `Float64`): it gives the number of groups of the reductions, the lanes of a row and the tiles of the matrix
products. -/
@[instance_reducible] def tensorRingOpsLanes (tune : DeviceTune := {}) (fused : Bool := false) : TensorRingOps Ks K :=
  { tensorRingOps (R := R) with
    tensorSum {_ _ shape} xs xmap := Ops.csumByLanes (reduceGroups tune shape.numel) xs xmap
    tensorDot {_ _ _ shape} xs xmap ys ymap := Ops.cdotByLanes (reduceGroups tune shape.numel) xs xmap ys ymap
    tensorGemv {_ _ _ _ _ rows _} conjA alpha beta A amap x xmap y ymap hymap :=
      Ops.cgemvByLanes conjA alpha beta A amap x xmap y ymap hymap (Ops.gemvLanesD rows.numel tune)
    tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
      if fused then Ops.cgemmFused conjA conjB alpha beta A amap B bmap C cmap hcmap tune
      else Ops.cgemmByTiles conjA conjB alpha beta A amap B bmap C cmap hcmap tune
    tensorGemvNew {_ _ _ _ rows _} conjA alpha A amap x xmap := Ops.cgemvNewByLanes conjA alpha A amap x xmap
      (Ops.gemvLanesD rows.numel tune)
    tensorGemmNew conjA conjB alpha A amap B bmap :=
      if fused then Ops.cgemmNewFused conjA conjB alpha A amap B bmap tune
      else Ops.cgemmNewByTiles conjA conjB alpha A amap B bmap tune
    tensorGer alpha x xmap y ymap A amap hamap := Ops.cgerByEntry alpha x xmap y ymap A amap hamap }

end NumLean.KernelLang.Cx
