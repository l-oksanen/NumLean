module

public import NumLean.Kernel.Host.Direct
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import NumLean.Kernel.Host.Lib.GemvMat
public import NumLean.Kernel.Host.Lib.GerRows
public import NumLean.Kernel.Host.Lib.ReduceChunk

/-!
# The launches on the operands at `Float32` and `Float64`

The instances `Host.Direct Float32` and `Host.Direct Float64` (`Host/Direct.lean`): every field is the launch
`X.launch<p>` or `X.launchIn<p>` that `@[kernel_extern]` wrote for its kernel, and its law is the equation
`X.launch<p>_eq` that the attribute proved. `Host.xcodes32`, `Host.xcodes64`: the codes of `Host.XCodes`.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The launches on the operands at `Float32`.** -/
instance instDirectFloat32 : Direct Float32 where
  axpy1 := axpyN.m1.launchIn32
  axpy1_eq := axpyN.m1.launchIn32_eq
  upd1 := fun op c o s {_ _} C P e =>
    match op with
    | .axpy => scatterOpK.axpy.m1.launchIn32 c o s C P e
    | .mul => scatterOpK.mul.m1.launchIn32 c o s C P e
    | .scal => scatterOpK.scal.m1.launchIn32 c o s C P e
  upd1_eq := fun op c o s {_ _} C P e => by
    cases op
    · exact scatterOpK.axpy.m1.launchIn32_eq c o s C P e
    · exact scatterOpK.mul.m1.launchIn32_eq c o s C P e
    · exact scatterOpK.scal.m1.launchIn32_eq c o s C P e
  mul1 := mulK.m1.launchIn32
  mul1_eq := mulK.m1.launchIn32_eq
  axpySelf1 := axpySelfN.m1.launchIn32
  axpySelf1_eq := axpySelfN.m1.launchIn32_eq
  sum1 := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch32 N a0 a1 a2 a3 x 1 zero1
  sum1_eq := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch32_eq N a0 a1 a2 a3 x 1 zero1
  dot1 := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch32 N a0 a1 a2 a3 a4 a5 x y 1 zero1
  dot1_eq := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch32_eq N a0 a1 a2 a3 a4 a5 x y 1 zero1
  gerRows := gerRowsK.launchIn32
  gerRows_eq := gerRowsK.launchIn32_eq
  gerCols := gerColsK.launchIn32
  gerCols_eq := gerColsK.launchIn32_eq

/-- **The codes of `Host.XCodes` at `Float32`.** -/
def xcodes32 : XCodes Float32 where
  axpySelfN := axpySelfN.host32
  ger := gerCodes32
  mat := matCodes32

/-- **The launches on the operands at `Float64`.** -/
instance instDirectFloat64 : Direct Float64 where
  axpy1 := axpyN.m1.launchIn64
  axpy1_eq := axpyN.m1.launchIn64_eq
  upd1 := fun op c o s {_ _} C P e =>
    match op with
    | .axpy => scatterOpK.axpy.m1.launchIn64 c o s C P e
    | .mul => scatterOpK.mul.m1.launchIn64 c o s C P e
    | .scal => scatterOpK.scal.m1.launchIn64 c o s C P e
  upd1_eq := fun op c o s {_ _} C P e => by
    cases op
    · exact scatterOpK.axpy.m1.launchIn64_eq c o s C P e
    · exact scatterOpK.mul.m1.launchIn64_eq c o s C P e
    · exact scatterOpK.scal.m1.launchIn64_eq c o s C P e
  mul1 := mulK.m1.launchIn64
  mul1_eq := mulK.m1.launchIn64_eq
  axpySelf1 := axpySelfN.m1.launchIn64
  axpySelf1_eq := axpySelfN.m1.launchIn64_eq
  sum1 := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch64 N a0 a1 a2 a3 x 1 zero1
  sum1_eq := fun N a0 a1 a2 a3 {_} x zero1 => sumChunkN4.m1.launch64_eq N a0 a1 a2 a3 x 1 zero1
  dot1 := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch64 N a0 a1 a2 a3 a4 a5 x y 1 zero1
  dot1_eq := fun N a0 a1 a2 a3 a4 a5 {_ _} x y zero1 => dotChunkN4.m1.launch64_eq N a0 a1 a2 a3 a4 a5 x y 1 zero1
  gerRows := gerRowsK.launchIn64
  gerRows_eq := gerRowsK.launchIn64_eq
  gerCols := gerColsK.launchIn64
  gerCols_eq := gerColsK.launchIn64_eq

/-- **The codes of `Host.XCodes` at `Float64`.** -/
def xcodes64 : XCodes Float64 where
  axpySelfN := axpySelfN.host64
  ger := gerCodes64
  mat := matCodes64

end NumLean.KernelLang.Host
