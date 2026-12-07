/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.Direct
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import NumLean.Kernel.Host.Lib.GemvMat
public import NumLean.Kernel.Host.Lib.GerRows
public import NumLean.Kernel.Host.Lib.ReduceChunk

/-!
# The launches on the operands at `Float32` and `Float64`

The instances `Host.Direct Float32` and `Host.Direct Float64` (`Host/Ops/Direct.lean`): every field is the launch
`X.launch<p>` or `X.launchIn<p>` that `@[kernel_extern]` wrote for its kernel, and its law is the equation
`X.launch<p>_eq` that the attribute proved. (The codes `Host.realCodes32`, `Host.realCodes64` are in `Host/Lib.lean`.)

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The launches on the operands at `Float32`.** -/
instance instDirectFloat32 : Direct Float32 where
  axpyLeaf := updN.axpy.m1.launchIn32
  axpyLeaf_eq := updN.axpy.m1.launchIn32_eq
  scalLeaf := scalN.m1.launchIn32
  scalLeaf_eq := scalN.m1.launchIn32_eq
  mulLeaf := updN.mul.m1.launchIn32
  mulLeaf_eq := updN.mul.m1.launchIn32_eq
  axpySelfLeaf := axpySelfN.m1.launchIn32
  axpySelfLeaf_eq := axpySelfN.m1.launchIn32_eq
  sumLeaf := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch32 N a0 a1 a2 a3 x 1 zero1
  sumLeaf_eq := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch32_eq N a0 a1 a2 a3 x 1 zero1
  dotLeaf := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch32 N a0 a1 a2 a3 a4 a5 x y 1 zero1
  dotLeaf_eq := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch32_eq N a0 a1 a2 a3 a4 a5 x y 1 zero1
  gerRows := gerRowsK.launchIn32
  gerRows_eq := gerRowsK.launchIn32_eq
  gerCols := gerColsK.launchIn32
  gerCols_eq := gerColsK.launchIn32_eq

/-- **The launches on the operands at `Float64`.** -/
instance instDirectFloat64 : Direct Float64 where
  axpyLeaf := updN.axpy.m1.launchIn64
  axpyLeaf_eq := updN.axpy.m1.launchIn64_eq
  scalLeaf := scalN.m1.launchIn64
  scalLeaf_eq := scalN.m1.launchIn64_eq
  mulLeaf := updN.mul.m1.launchIn64
  mulLeaf_eq := updN.mul.m1.launchIn64_eq
  axpySelfLeaf := axpySelfN.m1.launchIn64
  axpySelfLeaf_eq := axpySelfN.m1.launchIn64_eq
  sumLeaf := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch64 N a0 a1 a2 a3 x 1 zero1
  sumLeaf_eq := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch64_eq N a0 a1 a2 a3 x 1 zero1
  dotLeaf := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch64 N a0 a1 a2 a3 a4 a5 x y 1 zero1
  dotLeaf_eq := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch64_eq N a0 a1 a2 a3 a4 a5 x y 1 zero1
  gerRows := gerRowsK.launchIn64
  gerRows_eq := gerRowsK.launchIn64_eq
  gerCols := gerColsK.launchIn64
  gerCols_eq := gerColsK.launchIn64_eq

end NumLean.KernelLang.Host
