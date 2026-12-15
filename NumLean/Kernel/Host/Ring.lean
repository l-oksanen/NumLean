/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.Direct
public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Host.Ops.Gemm
public import NumLean.Kernel.Host.Precompiled
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.Direct
public import NumLean.Kernel.Host.Ops.Reduce
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# `TensorRingOps` of the host: the compiled structure `Host.tensorRingOps` and its specification

Two structures `TensorRingOps Rs R` for a real scalar `R` (`NumLean/Interface/TensorAlgebra.lean`), method for
method the two sides of the host:

* `Host.tensorRingOpsSpec`: the specification: every method an operation of `Kernel/Ops/`, a launch through
  `KernelOps` (the interpreter, any backend);
* `Host.tensorRingOps K`: the compiled structure: every method a compiled operation over the codes
  `K : Host.RealCodes R`, with the launches on the operands `[Host.Direct R]` (`Host/Ops/Direct.lean`: for a
  shape of one axis, and for a matrix in `tensorGer`, an operation is the straight-line test of its launch and one
  call of the C, and builds no tuple). It is equal to the specification (`Host.Lemmas.tensorRingOps_eq`).

| method | `Host.tensorRingOpsSpec` | `Host.tensorRingOps K` |
|---|---|---|
| `tensorSum`, `tensorDot` | `Ops.sumByChunksDense`, `Ops.dotByChunksDense`, entry `0` | the same |
| `tensorAxpy`, `tensorAxpySelf`, `tensorScal`, `tensorMul` | `Ops.axpy`, `axpySelf`, `scal`, `mul` | the same |
| `tensorGemvNew`, `tensorGemv` | `Ops.gemvNewByChunks`, `Ops.gemvByChunks` | `Host.Ops.gemvNewByChunks`, `gemvByChunks` |
| `tensorGer` | `Ops.gerByEntry` | `Host.Ops.gerByRowsDirect` (the same tensor: `Ops.Lemmas.gerByEntry_eq_gerByRows`) |
| `tensorGemmNew`, `tensorGemm` | `Ops.gemmNew`, `Ops.gemm` (the plain product) | `Host.gemmNewByTiles`, `Host.gemmByTiles` |

What each operation launches is in the table of `Kernel/Ops.lean`. The specification differs from the device
structure `tensorRingOpsByLanes` (`Ring/TensorRingOps.lean`) in six methods: the four reductions are by chunks,
in the order of the host, so on floats its sums differ from those of a device in the last bits; and the matrix
product is the plain one, which is the same tensor as the product by blocks.

* `Host.tensorRingOps32 : TensorRingOps (Buffer Float32) Float32`, over `Host.realCodes32`;
* `Host.tensorRingOps64 : TensorRingOps (Buffer Float64) Float64`, over `Host.realCodes64`.

They are **definitions, not instances**: the instance of the two scalars is the dispatch of `Host/Auto.lean`.

The theorems are in `Host/RingLemmas.lean`: the compiled structure is the specification through any instance of
`KernelOps` (`Host.Lemmas.tensorRingOps_eq`), over `ℝ` the specification is every lawful `TensorRingOps`
(`Host.Lemmas.tensorRingOpsSpec_real_eq`), and the rounding laws `LawfulRoundingTensorRingOps` hold for the
specification and for the two structures of the host (`Host.Lemmas.lawfulRoundingTensorRingOps32`,
`lawfulRoundingTensorRingOps64`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

-- an instance of a class: the attribute does not see its launches behind the methods
set_option linter.numlean.jitSites false in
/-- **The specification of the tensor algebra of the host**: every method an operation of `Kernel/Ops/`, a launch
through `KernelOps`. The updates and `tensorGer` are those of `tensorRingOpsByLanes` (`Ops.axpy`, `axpySelf`,
`scal`, `mul`, `gerByEntry`); `tensorSum`, `tensorDot`, `tensorGemv` and `tensorGemvNew` are the reductions in
the order of the host (`Ops.sumByChunksDense`, `dotByChunksDense`, `gemvByChunks`, `gemvNewByChunks`); the matrix
product is the plain one (`Ops.gemm`, `Ops.gemmNew`). What `Host.tensorRingOps` is equal to
(`Host.Lemmas.tensorRingOps_eq`). Not an instance. -/
@[instance_reducible] def tensorRingOpsSpec [KernelOps R] : TensorRingOps Rs R :=
  { tensorRingOpsByLanes with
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
@[instance_reducible, inline, jit_unfold] def tensorRingOps [KernelOps R] [Direct R] (K : RealCodes R) : TensorRingOps Rs R :=
  let T := K.gemm
  let C := K.chunk
  let X := K
  let L := T.lib
  { tensorSum := fun xs xmap => (KernelLang.Ops.sumByChunksDense xs xmap)[(0 : Fin 1)]
    tensorAxpy := fun a xs xmap ys ymap hymap => KernelLang.Ops.axpy a xs xmap ys ymap hymap
    tensorAxpySelf := fun a data srcMap dstMap hdst h => KernelLang.Ops.axpySelf a data srcMap dstMap hdst h
    tensorScal := fun a xs xmap hxmap => KernelLang.Ops.scal a xs xmap hxmap
    tensorDot := fun xs xmap ys ymap => (KernelLang.Ops.dotByChunksDense xs xmap ys ymap)[(0 : Fin 1)]
    tensorMul := fun xs xmap ys ymap hymap => KernelLang.Ops.mul xs xmap ys ymap hymap
    tensorGemv := fun _ alpha beta A amap x xmap y ymap hymap =>
      Ops.gemvByChunks X.mat L C alpha beta A amap x xmap y ymap hymap
    tensorGer := fun alpha x xmap y ymap A amap hamap => Ops.gerByRowsDirect X.ger L alpha x xmap y ymap A amap hamap
    tensorGemm := fun _ _ alpha beta A amap B bmap Cm cmap hcmap =>
      gemmByTiles T alpha beta A amap B bmap Cm cmap hcmap
    tensorGemvNew := fun _ alpha A amap x xmap => Ops.gemvNewByChunks X.mat L C alpha A amap x xmap
    tensorGemmNew := fun _ _ alpha A amap B bmap => gemmNewByTiles T alpha A amap B bmap }

-- the kernels that the methods launch are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The tensor algebra interface of `Float32` on `Buffer Float32`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps32 : TensorRingOps (Buffer Float32) Float32 :=
  tensorRingOps realCodes32

-- the kernels that the methods launch are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The tensor algebra interface of `Float64` on `Buffer Float64`, by compiled kernels.** Not an instance. -/
@[instance_reducible] def tensorRingOps64 : TensorRingOps (Buffer Float64) Float64 :=
  tensorRingOps realCodes64

end NumLean.KernelLang.Host
