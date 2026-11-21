module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Complex.Ops.LanesGemm
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# The complex kernels as `TensorRingOps`, with parallel reductions and products

`Cx.tensorRingOpsLanes : TensorRingOps Ks K`: NumLean's tensor algebra interface for a complex scalar `K` over
its real scalar `R`, on kernels over buffers of `real[2]`, **with the reductions and the products in parallel**:
the second complex structure, next to the exact-order `Cx.tensorRingOps` (`Complex/Instance.lean`), which the
host uses and which stays as it is.

| method | operation | launches |
|---|---|---|
| `tensorSum` | `csumL` with `reduceGroups shape.numel` groups (lanes and a tree) | 2 |
| `tensorDot` | `cdotL` with `reduceGroups shape.numel` groups (lanes and a tree) | 2 |
| `tensorGemvNew` | `cgemvNewL` (a group of `2 ^ 8` lanes per row) | 1 |
| `tensorGemv` | `cgemvL` (the same, then the update into `y`) | 2 |
| `tensorGemmNew` | `cgemmNewL` (tiles of `16 x 16` entries per work-group, the operands staged in shared arrays; the two operands gathered) | 3 |
| `tensorGemm` | `cgemmL` (the same, then the update into `C`) | 4 |
| `tensorAxpy`, `tensorScal`, `tensorMul` | `caxpyR`, `cscalR`, `cmulR` | 1 |
| `tensorAxpySelf` | `caxpySelfR` | 2 |
| `tensorGer` | `cgerR` | 4 |

The number of groups of a reduction is `reduceGroups` (`Ring/TensorRingOps.lean`: a group of `2 ^ 8` lanes for
every `2 ^ 14` entries, at least `1` and at most `64`), so what is added to what is fixed by the number of entries
and the result does not depend on the device.

**What it satisfies.** The reductions and the matrix-vector product reorder their sums, so on floats the
structure does not satisfy `LawfulTensorRingOps` (the matrix products do not reorder: every entry is the left fold
of the exact-order kernel, and `cgemmNewL`, `cgemmL` are equal to `cgemmNewR`, `cgemmR` in every model). It satisfies **the rounding law**
`LawfulRoundingComplexTensorRingOps`, every field as the class states it, for every complex scalar that computes
on pairs over a real scalar where adding a zero is exact (`Complex64`, `Complex32`, the exact model), and over
`ℂ` it is equal to every lawful `TensorRingOps` (`Complex/LanesLemmas.lean`).

A **definition, not an instance**: which structure a scalar uses is the choice of the backend. To use it
locally: `attribute [local instance] Cx.tensorRingOpsLanes`.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **The complex kernels as NumLean's `TensorRingOps`, with the reductions and the matrix-vector product by
lanes**: the sum, the dot product and the matrix-vector products are the parallel operations of
`Complex/Ops/Lanes.lean`; the matrix products are the tiled ones of
`Complex/Ops/LanesGemm.lean`; the updates in place are those of `Cx.tensorRingOps`. -/
@[reducible] def tensorRingOpsLanes : TensorRingOps Ks K where
  tensorSum {_ _ shape} xs xmap := Ops.csumL (reduceGroups shape.numel) xs xmap
  tensorAxpy a xs xmap ys ymap hymap := Ops.caxpyR a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := Ops.caxpySelfR a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := Ops.cscalR a xs xmap hxmap
  tensorDot {_ _ _ shape} xs xmap ys ymap := Ops.cdotL (reduceGroups shape.numel) xs xmap ys ymap
  tensorMul xs xmap ys ymap hymap := Ops.cmulR xs xmap ys ymap hymap
  tensorGemv conjA alpha beta A amap x xmap y ymap hymap := Ops.cgemvL conjA alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap := Ops.cgerR alpha x xmap y ymap A amap hamap
  tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    Ops.cgemmL conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew conjA alpha A amap x xmap := Ops.cgemvNewL conjA alpha A amap x xmap
  tensorGemmNew conjA conjB alpha A amap B bmap := Ops.cgemmNewL conjA conjB alpha A amap B bmap

end NumLean.KernelLang.Cx
