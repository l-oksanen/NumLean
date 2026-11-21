module

public import NumLean.Kernel.Host.Direct
public import NumLean.Kernel.Host.GemmFast
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.Direct
public import NumLean.Kernel.Host.ReduceFast
public import NumLean.Kernel.Ops.ReduceChunk
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# `TensorRingOps` from the compiled kernels

`Host.tensorRingOps T C : TensorRingOps Rs R`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a real scalar `R`, **every method a compiled operation** over the
codes `T : Host.TileCodes R` (`L = T.lib : Host.LibCodes R` below), `C : Host.ChunkCodes R` and
`X : Host.XCodes R`, with the launches on the operands `[Host.Direct R]` (`Host/Direct.lean`: for a shape of one
axis, and for a matrix in `tensorGer`, an operation is the straight-line test of its launch and one call of the
C, and builds no tuple):

| method | compiled operation | the operation of `Ops/` it is |
|---|---|---|
| `tensorSum` | `Host.Ops.sumCP C`, entry `0` of the result | `Ops.sumC` (the sum in the order of the host) |
| `tensorDot` | `Host.Ops.dotCP C`, entry `0` of the result | `Ops.dotC` |
| `tensorAxpy` | `Host.Ops.axpyRP L` | `Ops.axpyR` |
| `tensorAxpySelf` | `Host.Ops.axpySelfDP X.axpySelfN` (one launch in place, nothing gathered) | `Ops.axpySelfR` |
| `tensorScal` | `Host.Ops.scalRP L` | `Ops.scalR` |
| `tensorMul` | `Host.Ops.mulRP L` | `Ops.mulR` |
| `tensorGemv` | `Host.Ops.gemvM X.mat L C` (a matrix: its kernel reads `A` and `x` through their layouts) | `Ops.gemvC` |
| `tensorGer` | `Host.Ops.gerDP X.ger L` (a matrix: one launch by rows or by columns) | `Ops.gerR` |
| `tensorGemm` | `Host.gemmTileR T` (the product by tiles into the destination layout) | `Ops.gemmR` |
| `tensorGemvNew` | `Host.Ops.gemvNewM X.mat L C` | `Ops.gemvNewC` |
| `tensorGemmNew` | `Host.gemmNewTile T` (the product by tiles) | `Ops.gemmNew` |

* `Host.tensorRingOpsModel : TensorRingOps Rs R`: the structure of the third column, by the launches of
  `KernelOps` (the interpreter, any backend): what the compiled structure is equal to. It is
  `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`) with the four reductions in the order of the host
  (`Ops/ReduceChunk.lean`) in place of the lanes of a device, so on floats its sums differ from those of
  `tensorRingOpsOfKernels` in the last bits;
* `Host.tensorRingOps32 : TensorRingOps (Buffer Float32) Float32`, over `Host.tiles32`, `Host.chunkCodes32`;
* `Host.tensorRingOps64 : TensorRingOps (Buffer Float64) Float64`, over `Host.tiles64`, `Host.chunkCodes64`.

They are **definitions, not instances**: which `TensorRingOps` a scalar uses is chosen per scalar.

The theorems are in `Host/RingLemmas.lean`: the compiled structure is the model through any instance of
`KernelOps` (`Host.Lemmas.tensorRingOps_eq`), over `ℝ` the model is every lawful `TensorRingOps`
(`Host.Lemmas.tensorRingOpsModel_real_eq`), and the rounding laws `LawfulRoundingTensorRingOps` hold for the
model and for the two structures of the host (`Host.Lemmas.lawfulRoundingTensorRingOps32`,
`lawfulRoundingTensorRingOps64`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The tensor algebra interface of a real scalar by the kernels of the host**, through the launches of
`KernelOps`: `tensorRingOpsOfKernels` with `tensorSum`, `tensorDot`, `tensorGemv` and `tensorGemvNew` by the
reductions in the order of the host (`Ops.sumC`, `dotC`, `gemvC`, `gemvNewC`). What `Host.tensorRingOps` is equal
to. Not an instance. -/
@[instance_reducible] def tensorRingOpsModel [KernelOps R] : TensorRingOps Rs R where
  tensorSum xs xmap := (KernelLang.Ops.sumC xs xmap (zeros 1))[(0 : Fin 1)]
  tensorAxpy a xs xmap ys ymap hymap := KernelLang.Ops.axpyR a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := KernelLang.Ops.axpySelfR a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := KernelLang.Ops.scalR a xs xmap hxmap
  tensorDot xs xmap ys ymap := (KernelLang.Ops.dotC xs xmap ys ymap (zeros 1))[(0 : Fin 1)]
  tensorMul xs xmap ys ymap hymap := KernelLang.Ops.mulR xs xmap ys ymap hymap
  tensorGemv _ alpha beta A amap x xmap y ymap hymap :=
    KernelLang.Ops.gemvC alpha beta A amap x xmap y ymap hymap (zeros _)
  tensorGer alpha x xmap y ymap A amap hamap := KernelLang.Ops.gerR alpha x xmap y ymap A amap hamap
  tensorGemm _ _ alpha beta A amap B bmap C cmap hcmap :=
    KernelLang.Ops.gemmR alpha beta A amap B bmap C cmap hcmap (zeros _)
  tensorGemvNew _ alpha A amap x xmap := KernelLang.Ops.gemvNewC alpha A amap x xmap (zeros _)
  tensorGemmNew _ _ alpha A amap B bmap := KernelLang.Ops.gemmNew alpha A amap B bmap (zeros _)

/-- **The tensor algebra interface of a real scalar, by compiled kernels**: every method a compiled operation
over the codes `T` and `C` (the table of the module docstring). Not an instance. -/
@[instance_reducible, inline] def tensorRingOps [Direct R] (T : TileCodes R) (C : ChunkCodes R) (X : XCodes R) :
    TensorRingOps Rs R :=
  let L := T.lib
  { tensorSum := fun xs xmap => (Ops.sumCP C xs xmap (zeros 1))[(0 : Fin 1)]
    tensorAxpy := fun a xs xmap ys ymap hymap => Ops.axpyRP L a xs xmap ys ymap hymap
    tensorAxpySelf := fun a data srcMap dstMap hdst h => Ops.axpySelfDP X.axpySelfN a data srcMap dstMap hdst h
    tensorScal := fun a xs xmap hxmap => Ops.scalRP L a xs xmap hxmap
    tensorDot := fun xs xmap ys ymap => (Ops.dotCP C xs xmap ys ymap (zeros 1))[(0 : Fin 1)]
    tensorMul := fun xs xmap ys ymap hymap => Ops.mulRP L xs xmap ys ymap hymap
    tensorGemv := fun _ alpha beta A amap x xmap y ymap hymap =>
      Ops.gemvM X.mat L C alpha beta A amap x xmap y ymap hymap (zeros _)
    tensorGer := fun alpha x xmap y ymap A amap hamap => Ops.gerDP X.ger L alpha x xmap y ymap A amap hamap
    tensorGemm := fun _ _ alpha beta A amap B bmap Cm cmap hcmap =>
      gemmTileR T alpha beta A amap B bmap Cm cmap hcmap
    tensorGemvNew := fun _ alpha A amap x xmap => Ops.gemvNewM X.mat L C alpha A amap x xmap (zeros _)
    tensorGemmNew := fun _ _ alpha A amap B bmap => gemmNewTile T alpha A amap B bmap }

/-- **The tensor algebra interface of `Float32` on `Buffer Float32`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps32 : TensorRingOps (Buffer Float32) Float32 :=
  tensorRingOps tiles32 chunkCodes32 xcodes32

/-- **The tensor algebra interface of `Float64` on `Buffer Float64`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps64 : TensorRingOps (Buffer Float64) Float64 :=
  tensorRingOps tiles64 chunkCodes64 xcodes64

end NumLean.KernelLang.Host
