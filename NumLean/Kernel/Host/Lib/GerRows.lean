/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.GerRows
public meta import NumLean.Kernel.Lib.GerRows

/-!
# The rank-one update by rows and by columns, compiled on the host

`@[kernel_extern]` on the kernels `gerRowsK` and `gerColsK` (`Lib/GerRows.lean`: the kernels of the store kernels
with a prelude `gerRows` and `gerCols`), which `Ops.gerByRows` launches in place for a matrix: `gerRowsK.host32`,
`gerRowsK.host64`, `gerColsK.host32`, `gerColsK.host64` (`Host/Extern/Attr.lean`).

Each has a second build for a CPU with AVX-512 (`wide := "avx512f"`), chosen when the CPU that runs has it: the
package is compiled without `-march=native`, and the loop of the slots is vectorised wider there.

`Host.gerCodes32`, `Host.gerCodes64` (`Host/Lib.lean`) are the two as the codes `Host.GerCodes R` that
`Host.Ops.gerByRows` takes (`Host/Ops/Ger.lean`): `Host.Ops.gerByRows Host.gerCodes64 Host.codes64 …` is `Ops.gerByRows` at
`Float64`, compiled.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (wide := "avx512f") (parallel := true)] gerRowsK gerColsK

end NumLean.KernelLang
