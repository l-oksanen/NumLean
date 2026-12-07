/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The kernels of the real action on `Complex64` tensors

The real action of a `Float64` on a tensor stored in `Buffer Complex64` acts on the real and imaginary parts
alike, so it is an operation on the flat storage of `2 n` doubles (`Cx.flatPairs`: the same bytes, no copy). Its
compiled kernels, with `@[kernel_extern]` and a second build for AVX-512:

* `scalFlatS`: `y[i] := a * y[i]`;
* `axpyFlatS`: `y[i] := y[i] + a * x[i]`, **not fused**: the rounding of each entry is the rounding of the logical
  body (`re v + a * re w`), bit for bit.

The launches and the dispatch that runs them for `Complex64.realScal`, `realAxpy` are in `Host/Ops/RealAction.lean`.
There are no theorems here (`Host/Ops/RealActionLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `y[i] := a * y[i]` for the work items `i`. Buffer: `y`. -/
def scalFlatS : StoreKernel where
  sig := { params := [.real], bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret .gid
  val := (kernel% (slot loc : int) (a : real) [y] => return a * y[loc]).body

/-- `y[i] := y[i] + a * x[i]` for the work items `i`, **not fused**. Buffers: `y`, then `x`. -/
def axpyFlatS : StoreKernel where
  sig := { params := [.real], bufs := [.real, .real] }
  count := .ret (.litInt 1)
  dest := .ret .gid
  val := (kernel% (slot loc : int) (a : real) [y, x] => return y[loc] + a * x[gid]).body

attribute [kernel_extern (wide := "avx512f")] scalFlatS axpyFlatS

end NumLean.KernelLang
