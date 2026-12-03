module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Complex.Ops.GemmTiled
public import NumLean.Kernel.Complex.Ops.GemmFused
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# The complex kernels as `TensorRingOps`

Two structures of NumLean's interface `TensorRingOps Ks K` for a complex scalar `K` over its real scalar `R`, whose
storage can be read as pairs (`PairStorage R K Rs Ks`) and whose reals run kernels (`KernelOps R`); every method
is a launch of kernels on buffers of `real[2]` over the storage of the tensor:

* `Cx.tensorRingOps`: **the exact-order structure**: the operations of `Complex/Ops.lean` and
  `Complex/Ops/Products.lean`, each of which does the operations of NumLean's `Vector` specification in its order
  and fuses nothing; it satisfies **every law of `LawfulTensorRingOps`** (`Cx.Lemmas.lawfulTensorRingOps`), in the
  float models too, and is NumLean's generic instance. The host compiles it (`Host/Complex/Ring.lean`);
* `Cx.tensorRingOpsLanes`: **the same structure with the reductions and the products in parallel**: the sum, the
  dot product and the matrix-vector products by lanes (`Complex/Ops/Lanes.lean`), the matrix products by tiles
  (`Complex/Ops/GemmTiled.lean`), the rank-one update of a matrix by one launch over its entries (`cgerByEntry`,
  the same tensor as `cger`); the other updates are those of `Cx.tensorRingOps`. A device runs it.

| method | operation of `Cx.tensorRingOpsLanes` | launches |
|---|---|---|
| `tensorSum` | `csumByLanes` with `reduceGroups tune shape.numel` groups (lanes and a tree) | 1 below `tune.reduceOne` entries, else 2 |
| `tensorDot` | `cdotByLanes` with `reduceGroups tune shape.numel` groups (lanes and a tree) | 1 below `tune.reduceOne` entries, else 2 |
| `tensorGemvNew` | `cgemvNewByLanes` (a group of `2 ^ lg` lanes per row, `Ops.gemvLanesD`: `256`, or `64` resp. `32` from `512` rows on, by `tune`) | 1 |
| `tensorGemv` | `cgemvByLanes` (the same, then the update into `y`) | 2 |
| `tensorGemmNew` | `cgemmNewByTiles` (`Cx.gemmDevice`: register-blocked, `4 x 4` entries per work item, for a 4-byte scalar and at least `64` blocks of `64 x 64`, else tiles of `16 x 16`; the operands staged in shared arrays, an operand gathered only when its layout is not plain); with `fused`: `cgemmNewFused` (`Cx.gemmFused`: the same with four fused sums per entry, `Cx.fusedTile`) | 1 |
| `tensorGemm` | `cgemmByTiles`, with `fused` `cgemmFused` (the same, then the update into `C`) | 2 |
| `tensorAxpy`, `tensorScal`, `tensorMul` | `caxpy`, `cscal`, `cmul` | 1 |
| `tensorAxpySelf` | `caxpySelf` | 2 |
| `tensorGer` | `cgerByEntry` (a matrix: `cgerS`, a work item per entry, the vectors read through their layouts; else `cger`; the exact-order structure: `cger`) | 1 (else 4) |

The number of groups of a reduction is `reduceGroups tune n` (`Ring/TensorRingOps.lean`: `1` below
`tune.reduceOne` entries, `2 ^ 15` by default and `2 ^ 12` for `DeviceTune.c64`, else `n / tune.reducePer` between
`tune.reduceMin` and `tune.reduceMax`), so what is added to what is fixed by the number of entries and the table
`tune` (a device tuning table, fixed for a run).

**What `Cx.tensorRingOpsLanes` satisfies.** The reductions and the matrix-vector product reorder their sums, so on
floats it does not satisfy `LawfulTensorRingOps` (without `fused` the matrix products do not reorder: every entry is
the left fold of the exact-order kernel, and `cgemmNewByTiles`, `cgemmByTiles` are equal to `cgemmNew`, `cgemm` in every
model; with `fused` every entry is `alpha` times four fused sums, `Cx.fusedDot`). It satisfies **the rounding law**
`LawfulRoundingComplexTensorRingOps`, every field as the class states it, for every complex scalar that computes on
pairs over a real scalar where adding a zero is exact (`Complex64`, `Complex32`, the exact model), with and without
`fused`, and over `ℂ` (without `fused`) it is equal to every lawful `TensorRingOps`.

Both are **definitions, not instances**: which structure a scalar uses is the choice of the backend
(`Complex64` and `Complex32` run the compiled host dispatch `Host.Cx.tensorRingOpsAuto64`, `tensorRingOpsAuto32`,
`Host/Complex/Auto.lean`). To use one locally: `attribute [local instance] Cx.tensorRingOps`.

The theorems are in `Complex/TensorRingOpsLemmas.lean`, proved in `Complex/Internal/TensorRingOps.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **The complex kernels as NumLean's `TensorRingOps`** at the complex scalar `K`: every method is a launch of
kernels on buffers of `real[2]` over the storage of the tensor. -/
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

/-- **The complex kernels as NumLean's `TensorRingOps`, with the reductions and the matrix-vector product by
lanes** (`tune`: the device tuning, `DeviceTune.c64` for the parts `Float64`, which takes the number of groups of the
reductions, `reduceOne`, and the tiles of the matrix products): the sum, the dot product and the matrix-vector
products are the parallel operations of `Complex/Ops/Lanes.lean`; the matrix products are those of
`Complex/Ops/GemmTiled.lean` (the left fold of unfused products, by tiles or register-blocked) or, with `fused`,
those of `Complex/Ops/GemmFused.lean` (four chains of fused multiply-adds per entry); the updates in place are
those of `Cx.tensorRingOps`. -/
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
