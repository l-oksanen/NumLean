module

public import NumLean.Kernel.Host.GemmFast
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# `TensorRingOps` from the compiled kernels

`Host.tensorRingOps T : TensorRingOps Rs R`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a real scalar `R`, **every method a compiled operation** of
`Host/Ops.lean` and `Host/GemmFast.lean` over the codes `T : Host.TileCodes R` (`L = T.lib : Host.LibCodes R`
below). It is `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`) with every operation of `Ops/` replaced by a
compiled form; the matrix products are the products by tiles, which compute the entries of `Ops.gemmNewR` and
`Ops.gemmR`:

| method | compiled operation |
|---|---|
| `tensorSum` | `Host.Ops.sumR L` with `reduceGroups shape.numel` groups, entry `0` of the result |
| `tensorDot` | `Host.Ops.dotR L` with `reduceGroups shape.numel` groups, entry `0` of the result |
| `tensorAxpy` | `Host.Ops.axpyR L` |
| `tensorAxpySelf` | `Host.Ops.axpySelfR L` |
| `tensorScal` | `Host.Ops.scalR L` |
| `tensorMul` | `Host.Ops.mulR L` |
| `tensorGemv` | `Host.Ops.gemvR L` |
| `tensorGer` | `Host.Ops.gerR L` |
| `tensorGemm` | `Host.gemmTileR T` (the product by tiles into the destination layout) |
| `tensorGemvNew` | `Host.Ops.gemvNewR L` |
| `tensorGemmNew` | `Host.gemmNewTile T` (the product by tiles) |

* `Host.tensorRingOps32 : TensorRingOps (Buffer Float32) Float32`, the structure over `Host.tiles32`;
* `Host.tensorRingOps64 : TensorRingOps (Buffer Float64) Float64`, the structure over `Host.tiles64`.

They are **definitions, not instances**: which `TensorRingOps` a scalar uses is chosen per scalar.

The theorems are in `Host/RingLemmas.lean`: the structure is `tensorRingOpsOfKernels` through any instance of
`KernelOps` (`Host.Lemmas.tensorRingOps_eq`), and the rounding laws `LawfulRoundingTensorRingOps` hold for the two
structures (`Host.Lemmas.lawfulRoundingTensorRingOps32`, `lawfulRoundingTensorRingOps64`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The tensor algebra interface of a real scalar, by compiled kernels**: `tensorRingOpsOfKernels` with every
operation replaced by a compiled form over the codes `T` (the table of the module docstring). Not an
instance. -/
@[instance_reducible, inline] def tensorRingOps (T : TileCodes R) : TensorRingOps Rs R :=
  let L := T.lib
  { tensorSum := fun {_ _ shape} xs xmap =>
      (Ops.sumR L (reduceGroups shape.numel) xs xmap (zeros _) (zeros 1))[(0 : Fin 1)]
    tensorAxpy := fun a xs xmap ys ymap hymap => Ops.axpyR L a xs xmap ys ymap hymap
    tensorAxpySelf := fun a data srcMap dstMap hdst _ => Ops.axpySelfR L a data srcMap dstMap hdst
    tensorScal := fun a xs xmap hxmap => Ops.scalR L a xs xmap hxmap
    tensorDot := fun {_ _ _ shape} xs xmap ys ymap =>
      (Ops.dotR L (reduceGroups shape.numel) xs xmap ys ymap (zeros _) (zeros 1))[(0 : Fin 1)]
    tensorMul := fun xs xmap ys ymap hymap => Ops.mulR L xs xmap ys ymap hymap
    tensorGemv := fun _ alpha beta A amap x xmap y ymap hymap =>
      Ops.gemvR L alpha beta A amap x xmap y ymap hymap (zeros _)
    tensorGer := fun alpha x xmap y ymap A amap hamap => Ops.gerR L alpha x xmap y ymap A amap hamap
    tensorGemm := fun _ _ alpha beta A amap B bmap C cmap hcmap => gemmTileR T alpha beta A amap B bmap C cmap hcmap
    tensorGemvNew := fun _ alpha A amap x xmap => Ops.gemvNewR L alpha A amap x xmap (zeros _)
    tensorGemmNew := fun _ _ alpha A amap B bmap => gemmNewTile T alpha A amap B bmap }

/-- **The tensor algebra interface of `Float32` on `Buffer Float32`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps32 : TensorRingOps (Buffer Float32) Float32 := tensorRingOps tiles32

/-- **The tensor algebra interface of `Float64` on `Buffer Float64`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps64 : TensorRingOps (Buffer Float64) Float64 := tensorRingOps tiles64

end NumLean.KernelLang.Host
