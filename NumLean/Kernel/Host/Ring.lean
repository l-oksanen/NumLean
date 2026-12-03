module

public import NumLean.Kernel.Host.Ops.Direct
public import NumLean.Kernel.Host.Ops.Gemm
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.Direct
public import NumLean.Kernel.Host.Ops.Reduce
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# `TensorRingOps` from the compiled kernels

`Host.tensorRingOps K : TensorRingOps Rs R`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a real scalar `R`, **every method a compiled operation** over the
codes `K : Host.RealCodes R` (below `T = K.gemm`, `L = T.lib : Host.LibCodes R`, `C = K.chunk` and `X = K`),
with the launches on the operands `[Host.Direct R]` (`Host/Ops/Direct.lean`: for a shape of one
axis, and for a matrix in `tensorGer`, an operation is the straight-line test of its launch and one call of the
C, and builds no tuple):

| method | compiled operation | the operation of `Ops/` it is equal to |
|---|---|---|
| `tensorSum` | `Host.Ops.sumByChunksDirect C`, entry `0` of the result | `Ops.sumByChunksDense` (the sum in the order of the host; a matrix stored by columns in the order of its storage) |
| `tensorDot` | `Host.Ops.dotByChunksDirect C`, entry `0` of the result | `Ops.dotByChunksDense` |
| `tensorAxpy` | `Host.Ops.axpyDirect L` | `Ops.axpy` |
| `tensorAxpySelf` | `Host.Ops.axpySelfDirect X.axpySelfN` (one launch in place, nothing gathered) | `Ops.axpySelf` |
| `tensorScal` | `Host.Ops.scalDirect L` (one launch of `scalN`, one buffer) | `Ops.scal` |
| `tensorMul` | `Host.Ops.mulDirect L` | `Ops.mul` |
| `tensorGemv` | `Host.Ops.gemvByChunks X.mat L C` (a matrix: its kernel reads `A` and `x` through their layouts) | `Ops.gemvByChunks` |
| `tensorGer` | `Host.Ops.gerByRowsDirect X.ger L` (a matrix: one launch by rows or by columns) | `Ops.gerByEntry` (the same tensor as `Ops.gerByRows`) |
| `tensorGemm` | `Host.gemmByTiles T` (the product by tiles into the destination layout) | `Ops.gemm` |
| `tensorGemvNew` | `Host.Ops.gemvNewByChunks X.mat L C` | `Ops.gemvNewByChunks` |
| `tensorGemmNew` | `Host.gemmNewByTiles T` (the product by tiles) | `Ops.gemmNew` |

* `Host.tensorRingOpsModel : TensorRingOps Rs R`: the structure of the third column, by the launches of
  `KernelOps` (the interpreter, any backend): what the compiled structure is equal to. It is
  `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`, the device structure) with the four reductions in the order
  of the host (`sumByChunks`, `dotByChunks`, `gemvByChunks`, `gemvNewByChunks`) in place of the lanes of a device,
  so on floats its sums differ from those of `tensorRingOpsOfKernels` in the last bits;
* `Host.tensorRingOps32 : TensorRingOps (Buffer Float32) Float32`, over `Host.realCodes32`;
* `Host.tensorRingOps64 : TensorRingOps (Buffer Float64) Float64`, over `Host.realCodes64`.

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
reductions in the order of the host (`Ops.sumByChunksDense`, `dotByChunksDense`, `gemvByChunks`, `gemvNewByChunks`)
and the plain matrix product (`Ops.gemm`, `Ops.gemmNew`). What
`Host.tensorRingOps` is equal to. Not an instance. -/
@[instance_reducible] def tensorRingOpsModel [KernelOps R] : TensorRingOps Rs R :=
  { tensorRingOpsOfKernels with
    tensorSum := fun xs xmap => (KernelLang.Ops.sumByChunksDense xs xmap)[(0 : Fin 1)]
    tensorDot := fun xs xmap ys ymap => (KernelLang.Ops.dotByChunksDense xs xmap ys ymap)[(0 : Fin 1)]
    tensorGemv := fun _ alpha beta A amap x xmap y ymap hymap =>
      KernelLang.Ops.gemvByChunks alpha beta A amap x xmap y ymap hymap
    tensorGemvNew := fun _ alpha A amap x xmap => KernelLang.Ops.gemvNewByChunks alpha A amap x xmap
    tensorGemm := fun _ _ alpha beta A amap B bmap C cmap hcmap =>
      KernelLang.Ops.gemm alpha beta A amap B bmap C cmap hcmap
    tensorGemmNew := fun _ _ alpha A amap B bmap => KernelLang.Ops.gemmNew alpha A amap B bmap }

/-- **The tensor algebra interface of a real scalar, by compiled kernels**: every method a compiled operation
over the codes `K` (the table of the module docstring). Not an instance. -/
@[instance_reducible, inline] def tensorRingOps [Direct R] (K : RealCodes R) : TensorRingOps Rs R :=
  let T := K.gemm
  let C := K.chunk
  let X := K
  let L := T.lib
  { tensorSum := fun xs xmap => (Ops.sumByChunksDirect C xs xmap)[(0 : Fin 1)]
    tensorAxpy := fun a xs xmap ys ymap hymap => Ops.axpyDirect L a xs xmap ys ymap hymap
    tensorAxpySelf := fun a data srcMap dstMap hdst h =>
      Ops.axpySelfDirect X.axpySelfN a data srcMap dstMap hdst h L.team
    tensorScal := fun a xs xmap hxmap => Ops.scalDirect L a xs xmap hxmap
    tensorDot := fun xs xmap ys ymap => (Ops.dotByChunksDirect C xs xmap ys ymap)[(0 : Fin 1)]
    tensorMul := fun xs xmap ys ymap hymap => Ops.mulDirect L xs xmap ys ymap hymap
    tensorGemv := fun _ alpha beta A amap x xmap y ymap hymap =>
      Ops.gemvByChunks X.mat L C alpha beta A amap x xmap y ymap hymap
    tensorGer := fun alpha x xmap y ymap A amap hamap => Ops.gerByRowsDirect X.ger L alpha x xmap y ymap A amap hamap
    tensorGemm := fun _ _ alpha beta A amap B bmap Cm cmap hcmap =>
      gemmByTiles T alpha beta A amap B bmap Cm cmap hcmap
    tensorGemvNew := fun _ alpha A amap x xmap => Ops.gemvNewByChunks X.mat L C alpha A amap x xmap
    tensorGemmNew := fun _ _ alpha A amap B bmap => gemmNewByTiles T alpha A amap B bmap }

/-- **The tensor algebra interface of `Float32` on `Buffer Float32`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps32 : TensorRingOps (Buffer Float32) Float32 :=
  tensorRingOps realCodes32

/-- **The tensor algebra interface of `Float64` on `Buffer Float64`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps64 : TensorRingOps (Buffer Float64) Float64 :=
  tensorRingOps realCodes64

end NumLean.KernelLang.Host
