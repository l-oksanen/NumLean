module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Host.Tuning
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Interface.Host.Internal.Complex64.RealAction

/-!
# The real action on `Complex64` tensors by compiled kernels

The real action of a `Float64` on a tensor stored in `Buffer Complex64` (`Complex64.realScal`, `realAxpy`,
`Interface/Host/Internal/Complex64/RealAction.lean`, whose logical bodies are NumLean's loops
`Tensor.Internal.realScal`, `realAxpy`) acts on the real and imaginary parts alike, so it is an operation on the
flat storage of `2 n` doubles (`Cx.flatPairs`: the same bytes, no copy). Here are its compiled kernels:

* `scalFlatS`: `y[i] := a * y[i]`; `axpyFlatS`: `y[i] := y[i] + a * x[i]`, **not fused**: the rounding of each
  entry is the rounding of the logical body (`re v + a * re w`), bit for bit. Both compiled with
  `@[kernel_extern]`, with a second build for AVX-512;
* `Complex64.realScalK`, `realAxpyK`: the launch in place of the kernel on the flat storage of the tensor;
* `Complex64.realScalCode`, `realAxpyCode`: NumLean's loop below the floors of the keys `realScal`, `realAxpy`
  of the tuning table `c64` (`Host/Tuning.lean`), the kernel from there on;
* `Complex64.smulRealCode`, `axpyRealCode`: the instances `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64`
  with these as their methods.

That they are the operations is proved (`Complex64.Lemmas.realScalK_eq`, `realAxpyK_eq`, `realScalCode_eq`,
`realAxpyCode_eq`, `Host/Lib/RealActionLemmas.lean`) and checked bit for bit in the test program
(`Tests/Interface/Complex64RealActionKernels.lean`).

**They are the code of `Complex64.realScal`, `realAxpy`** and of the two instances, by the `@[csimp]` theorems of
`Kernel/Host/RealActionCode.lean`. Measured (`Tests/Interface/Complex64RealActionBench.lean`, pinned core, best of
60) against the C that ran before (`ai/notes/kernel_host_benchmarks.md`): from about 20 complex elements on the
kernels are faster (at `1024` elements 0.2 and 0.3 times the time of the C, at `10^6` 0.4 and 0.5); below that
NumLean's loop runs, up to some 20 % slower than the C was at `16` elements.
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

namespace NumLean.Complex64

open NumLean.Tensor NumLean.KernelLang

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex64)] [HasFlatRepr X (Buffer Complex64) nX] [IndexType I nI]

/-- The storage of a tensor as the tensor of its `nI * nX` complex elements. -/
@[inline] def elems (x : Tensor X I) : Tensor Complex64 (Fin (nI * nX)) :=
  { data := x.data, size_data := by rw [x.size_data, Nat.mul_one] }

/-- The tensor whose storage is the tensor of `nI * nX` complex elements `c`. -/
@[inline] def ofElems (c : Tensor Complex64 (Fin (nI * nX))) : Tensor X I :=
  { data := c.data, size_data := by rw [c.size_data, Nat.mul_one] }

/-- `realScal` by the kernel `scalFlatS`, in place on the flat storage of `x` (`Cx.flatPairs`). -/
@[inline] def realScalK (a : Float64) (x : Tensor X I) : Tensor X I :=
  ofElems (Cx.ofFlatPairs (scalFlatS.launchIn64 a (Cx.flatPairs (R := Float64) (elems x)) (nI * nX * 2)))

/-- `realAxpy` by the kernel `axpyFlatS`, in place on the flat storage of `y` (`Cx.flatPairs`). -/
@[inline] def realAxpyK (a : Float64) (x y : Tensor X I) : Tensor X I :=
  ofElems (Cx.ofFlatPairs (axpyFlatS.launchIn64 a (Cx.flatPairs (R := Float64) (elems y))
    (Cx.flatPairs (R := Float64) (elems x)) (nI * nX * 2)))

/-- **The code of `realScal`**: NumLean's loop below the floor of the key `realScal` of the table `c64` of the
tuning of this run (by default 20 complex elements: measured, the kernel is faster than NumLean's loop from 20
on), the kernel `scalFlatS` from there on. -/
@[inline] def realScalCode (a : Float64) (x : Tensor X I) : Tensor X I :=
  if KernelLang.Host.Tuning.current.c64.below .realScal (nI * nX) then Tensor.Internal.realScal a x
  else realScalK a x

/-- **The code of `realAxpy`**: NumLean's loop below the floor of the key `realAxpy` of the table `c64` of the
tuning of this run (by default 16 complex elements), the kernel `axpyFlatS` from there on. -/
@[inline] def realAxpyCode (a : Float64) (x y : Tensor X I) : Tensor X I :=
  if KernelLang.Host.Tuning.current.c64.below .realAxpy (nI * nX) then Tensor.Internal.realAxpy a x y
  else realAxpyK a x y

/-- **The code of the instance `Tensor.instSMulRealComplex64`**: `realScalCode` (`@[csimp]`,
`Kernel/Host/RealActionCode.lean`). -/
@[instance_reducible, inline] def smulRealCode : SMul Float64 (Tensor X I) :=
  ⟨realScalCode⟩

/-- **The code of the instance `Tensor.instAxpyRealComplex64`**: `realAxpyCode` (`@[csimp]`,
`Kernel/Host/RealActionCode.lean`). -/
@[instance_reducible, inline] def axpyRealCode : Axpy Float64 (Tensor X I) :=
  ⟨realAxpyCode⟩

end NumLean.Complex64
