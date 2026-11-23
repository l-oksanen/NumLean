module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Complex.Ops.LanesGemm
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
  (`Complex/Ops/LanesGemm.lean`), the rank-one update of a matrix by one launch over its entries (`cgerByEntry`,
  the same tensor as `cgerR`); the other updates are those of `Cx.tensorRingOps`. A device runs it.

| method | operation of `Cx.tensorRingOpsLanes` | launches |
|---|---|---|
| `tensorSum` | `csumL` with `reduceGroups shape.numel` groups (lanes and a tree) | 1 below `2 ^ 15` entries (`2 ^ 12` with `wide`), else 2 |
| `tensorDot` | `cdotL` with `reduceGroups shape.numel` groups (lanes and a tree) | 1 below `2 ^ 15` entries (`2 ^ 12` with `wide`), else 2 |
| `tensorGemvNew` | `cgemvNewL` (a group of `2 ^ lg` lanes per row, `Ops.gemvLanesD`: `256`, or `64` resp. `32` with `wide` from `512` rows on) | 1 |
| `tensorGemv` | `cgemvL` (the same, then the update into `y`) | 2 |
| `tensorGemmNew` | `cgemmNewL` (`Cx.gemmD`: register-blocked, `4 x 4` entries per work item, for a 4-byte scalar and at least `64` blocks of `64 x 64`, else tiles of `16 x 16`; the operands staged in shared arrays, an operand gathered only when its layout is not plain); with `fused`: `cgemmNewLF` (`Cx.gemmF`: the same with four fused sums per entry, `Cx.fusedTile`) | 1 |
| `tensorGemm` | `cgemmL`, with `fused` `cgemmLF` (the same, then the update into `C`) | 2 |
| `tensorAxpy`, `tensorScal`, `tensorMul` | `caxpyR`, `cscalR`, `cmulR` | 1 |
| `tensorAxpySelf` | `caxpySelfR` | 2 |
| `tensorGer` | `cgerByEntry` (a matrix: `cgerS`, a work item per entry, the vectors read through their layouts; else `cgerR`; the exact-order structure: `cgerR`) | 1 (else 4) |

The number of groups of a reduction is `reduceGroups n (Cx.reduceOne wide)` (`Ring/TensorRingOps.lean`: `1` below
`2 ^ 15` entries, `2 ^ 12` for a complex scalar of 8 bytes (`wide`), else `min 1024 (max 64 (n / 2 ^ 13))`), so
what is added to what is fixed by the number of entries and the result does not depend on the device.

**What `Cx.tensorRingOpsLanes` satisfies.** The reductions and the matrix-vector product reorder their sums, so on
floats it does not satisfy `LawfulTensorRingOps` (without `fused` the matrix products do not reorder: every entry is
the left fold of the exact-order kernel, and `cgemmNewL`, `cgemmL` are equal to `cgemmNewR`, `cgemmR` in every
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
  tensorSum xs xmap := Ops.csumR xs xmap
  tensorAxpy a xs xmap ys ymap hymap := Ops.caxpyR a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := Ops.caxpySelfR a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := Ops.cscalR a xs xmap hxmap
  tensorDot xs xmap ys ymap := Ops.cdotR xs xmap ys ymap
  tensorMul xs xmap ys ymap hymap := Ops.cmulR xs xmap ys ymap hymap
  tensorGemv conjA alpha beta A amap x xmap y ymap hymap := Ops.cgemvR conjA alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap := Ops.cgerR alpha x xmap y ymap A amap hamap
  tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    Ops.cgemmR conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew conjA alpha A amap x xmap := Ops.cgemvNewR conjA alpha A amap x xmap
  tensorGemmNew conjA conjB alpha A amap B bmap := Ops.cgemmNewR conjA conjB alpha A amap B bmap

/-- The number of entries from which a complex reduction has more than one group (`reduceGroups`): `2 ^ 12` for a
complex scalar of 8 bytes (`wide`), `2 ^ 15` otherwise. -/
def reduceOne (wide : Bool) : Nat := if wide then 2 ^ 12 else 2 ^ 15

/-- **The complex kernels as NumLean's `TensorRingOps`, with the reductions and the matrix-vector product by
lanes** (`wide`: a complex scalar of 8 bytes, the parts `Float64`, which takes the number of groups of the
reductions, `reduceOne`, and the tiles of the matrix products): the sum, the dot product and the matrix-vector
products are the parallel operations of `Complex/Ops/Lanes.lean`; the matrix products are those of
`Complex/Ops/LanesGemm.lean` (the left fold of unfused products, by tiles or register-blocked) or, with `fused`,
those of `Complex/Ops/GemmFused.lean` (four chains of fused multiply-adds per entry); the updates in place are
those of `Cx.tensorRingOps`. -/
@[instance_reducible] def tensorRingOpsLanes (wide : Bool := false) (fused : Bool := false) : TensorRingOps Ks K :=
  { tensorRingOps (R := R) with
    tensorSum {_ _ shape} xs xmap := Ops.csumL (reduceGroups shape.numel (reduceOne wide)) xs xmap
    tensorDot {_ _ _ shape} xs xmap ys ymap := Ops.cdotL (reduceGroups shape.numel (reduceOne wide)) xs xmap ys ymap
    tensorGemv {_ _ _ _ _ rows _} conjA alpha beta A amap x xmap y ymap hymap :=
      Ops.cgemvL conjA alpha beta A amap x xmap y ymap hymap (Ops.gemvLanesD rows.numel wide)
    tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
      if fused then Ops.cgemmLF conjA conjB alpha beta A amap B bmap C cmap hcmap wide
      else Ops.cgemmL conjA conjB alpha beta A amap B bmap C cmap hcmap wide
    tensorGemvNew {_ _ _ _ rows _} conjA alpha A amap x xmap := Ops.cgemvNewL conjA alpha A amap x xmap
      (Ops.gemvLanesD rows.numel wide)
    tensorGemmNew conjA conjB alpha A amap B bmap :=
      if fused then Ops.cgemmNewLF conjA conjB alpha A amap B bmap wide
      else Ops.cgemmNewL conjA conjB alpha A amap B bmap wide
    tensorGer alpha x xmap y ymap A amap hamap := Ops.cgerByEntry alpha x xmap y ymap A amap hamap }

end NumLean.KernelLang.Cx
