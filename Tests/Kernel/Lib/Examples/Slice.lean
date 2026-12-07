/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# A contiguous part of a tensor: kernels used by the tests

* `sliceK`: the per-element kernel `out[e] = x[off + e]`: a contiguous part of a row-major tensor;
* `placeS`: the store kernel `y[off + e] := x[e]`: a tensor put at an offset of a larger one (the destination is
  not read).

The analyses of `Tests/Kernel/Machine/` take them as examples of a per-element kernel and a store kernel.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Examples

open NumLean.KernelLang NumLean.Tensor

/-- `out[e] = x[off + e]`. -/
def sliceK : ElemKernel .real := kernel% (off : int) [x] => return x[off + gid]

/-- `y[off + e] := x[e]`. Buffer: `x`. -/
def placeS : StoreKernel where
  sig := { params := [.int], bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret (.ibin .add (.param (.there (.there .here))) .gid)
  val := .ret (.load .here .gid)

end NumLean.Tests.KernelLang.Examples
