module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Host.GerRows
public import NumLean.Kernel.Lib.GerRows
public meta import NumLean.Kernel.Lib.GerRows

/-!
# The rank-one update by rows and by columns, compiled on the host

`@[kernel_extern]` on the kernels `gerRowsK` and `gerColsK` (`Lib/GerRows.lean`: the kernels of the store kernels
with a prelude `gerRows` and `gerCols`), which `Ops.gerD` launches in place for a matrix: `gerRowsK.host32`,
`gerRowsK.host64`, `gerColsK.host32`, `gerColsK.host64` (`Host/Attr.lean`).

Each has a second build for a CPU with AVX-512 (`wide := "avx512f"`), chosen when the CPU that runs has it: the
package is compiled without `-march=native`, and the loop of the slots is vectorised wider there.

`Host.gerCodes32`, `Host.gerCodes64` are the two as the codes `Host.GerCodes R` that `Host.Ops.gerD` takes
(`Host/GerRows.lean`): `Host.Ops.gerD Host.gerCodes64 Host.codes64 …` is `Ops.gerD` at `Float64`, compiled.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (wide := "avx512f")] gerRowsK gerColsK

/-- **The compiled code of the kernels of the rank-one update of a matrix at `Float32`.** -/
def Host.gerCodes32 : Host.GerCodes Float32 where
  rows := gerRowsK.host32
  cols := gerColsK.host32

/-- **The compiled code of the kernels of the rank-one update of a matrix at `Float64`.** -/
def Host.gerCodes64 : Host.GerCodes Float64 where
  rows := gerRowsK.host64
  cols := gerColsK.host64

end NumLean.KernelLang
