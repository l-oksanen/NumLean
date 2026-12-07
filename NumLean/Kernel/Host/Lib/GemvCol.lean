/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Reduce.Col
public meta import NumLean.Kernel.Lib.Reduce.Col

/-!
# The matrix-vector product of a matrix stored by columns, compiled on the host

`@[kernel_extern]` on `gemvCol32` (`Lib/Reduce/Col.lean`): `X.host32`, `X.host64` (`Host/Extern/Attr.lean`). One build: the
rows of a block are consecutive, which the baseline build loads as vectors.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- The rows of a matrix stored by columns, `32` per group: the instance that the host compiles. (`64` rows per
group would be somewhat faster for a large matrix, but the `16 x 64` accumulators, unrolled by `mat%`, are more
than `@[kernel_extern]` elaborates within the default budget; see `Lib/Reduce/Col.lean`.) -/
def gemvCol32 : Kernel := gemvCol 32

attribute [kernel_extern (parallel := true)] gemvCol32

end NumLean.KernelLang
