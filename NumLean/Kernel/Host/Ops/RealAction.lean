module

public import NumLean.Interface.Host.Internal.Complex64.RealAction
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Host.Lib.RealAction
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Lib.RealActionLemmas
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Host.Codes

/-!
# The real action on `Complex64` tensors by compiled kernels

The real action of a `Float64` on a tensor stored in `Buffer Complex64` (`Complex64.realScal`, `realAxpy`,
`Interface/Host/Internal/Complex64/RealAction.lean`, whose logical bodies are NumLean's loops
`Tensor.Internal.realScal`, `realAxpy`), run by the kernels `scalFlatS`, `axpyFlatS` of `Host/Lib/RealAction.lean`
on the flat storage of the tensor:

* `Complex64.realScalK`, `realAxpyK`: the launch in place of the kernel on the flat storage of the tensor;
* `Complex64.realScalCode`, `realAxpyCode`: NumLean's loop below the floors of the keys `realScal`, `realAxpy` of
  the tuning table `c64` (`Host/Tuning.lean`; by default 20 and 16 complex elements), the kernel from there on;
* `Complex64.smulRealCode`, `axpyRealCode`: the instances `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64`
  with these as their methods.

That they are the operations is proved (`Complex64.Lemmas.realScalK_eq`, `realAxpyK_eq`, `realScalCode_eq`,
`realAxpyCode_eq`, `Host/Ops/RealActionLemmas.lean`) and checked bit for bit in the test program
(`Tests/Interface/Complex64RealActionKernels.lean`).

**They are the code of `Complex64.realScal`, `realAxpy`** and of the two instances, by the `@[csimp]` theorems of
`Kernel/Host/CsimpSwaps.lean`. Measured (`Tests/Interface/Complex64RealActionBench.lean`, pinned core, best of 60)
against the C that ran before (`ai/notes/kernel_host_benchmarks.md`): from about 20 complex elements on the
kernels are faster (at `1024` elements 0.2 and 0.3 times the time of the C, at `10^6` 0.4 and 0.5); below that
NumLean's loop runs, up to some 20 % slower than the C was at `16` elements.
-/

@[expose] public section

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

/-- **The team word of a launch of the real action on `m` scalars**: `Host.teamPer` with the memory-bound end
point of the schedule `axpy fast` of `Float64` and the threads of this process. -/
@[inline] def realTeam (m : Nat) : Nat :=
  KernelLang.Host.teamPer (KernelLang.Host.Tuning.current.f64.schedOf .axpy .fast).memory.floor
    (KernelLang.Host.Tuning.current.f64.schedOf .axpy .fast).memory.max.word (KernelLang.Host.Par.cap ()).toNat m

/-- `y := a * y` on `m` scalars by `scalFlatS` on the team `realTeam m`: a function of its own, not inlined, so
that the hot path of a small call builds nothing for it (`Tests/Kernel/Host/CallerIR.lean`). -/
@[noinline] def scalFlatPar (a : Float64) {m : Nat} (y : Float64^[m]) : Float64^[m] :=
  scalFlatS.runInPlaceHost scalFlatS.host64 (a, ()) (AnyBuf.ofTensor y, ()) (m : Grid) .here
    (KernelLang.Lemmas.scalFlatS_independent a _ _ _) (KernelLang.Lemmas.scalFlatS_inPlace a _ _ _) (realTeam m)

/-- `y := y + a * x` on `m` scalars by `axpyFlatS` on the team `realTeam m`, as `scalFlatPar`. -/
@[noinline] def axpyFlatPar (a : Float64) {m : Nat} (y x : Float64^[m]) : Float64^[m] :=
  axpyFlatS.runInPlaceHost axpyFlatS.host64 (a, ()) (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) (m : Grid) .here
    (KernelLang.Lemmas.axpyFlatS_independent a _ _ _ _) (KernelLang.Lemmas.axpyFlatS_inPlace a _ _ _ _) (realTeam m)

/-- **`y := a * y` on `m` scalars by `scalFlatS`**: the launch on the operands (`scalFlatS.launchIn64`, the calling
thread), or, when several threads would run it (`realTeam`), the launch through `Host.Code.runInPlace` on that
team. The same tensor (`Complex64.Lemmas.scalFlatAuto_eq`). -/
@[inline] def scalFlatAuto (a : Float64) {m : Nat} (y : Float64^[m]) : Float64^[m] :=
  if 1 < realTeam m then scalFlatPar a y else scalFlatS.launchIn64 a y m

/-- **`y := y + a * x` on `m` scalars by `axpyFlatS`**, as `scalFlatAuto` (`Complex64.Lemmas.axpyFlatAuto_eq`). -/
@[inline] def axpyFlatAuto (a : Float64) {m : Nat} (y x : Float64^[m]) : Float64^[m] :=
  if 1 < realTeam m then axpyFlatPar a y x else axpyFlatS.launchIn64 a y x m

/-- `realScal` by the kernel `scalFlatS`, in place on the flat storage of `x` (`Cx.flatPairs`). -/
@[inline] def realScalK (a : Float64) (x : Tensor X I) : Tensor X I :=
  ofElems (Cx.ofFlatPairs (scalFlatAuto a (Cx.flatPairs (R := Float64) (elems x))))

/-- `realAxpy` by the kernel `axpyFlatS`, in place on the flat storage of `y` (`Cx.flatPairs`). -/
@[inline] def realAxpyK (a : Float64) (x y : Tensor X I) : Tensor X I :=
  ofElems (Cx.ofFlatPairs (axpyFlatAuto a (Cx.flatPairs (R := Float64) (elems y))
    (Cx.flatPairs (R := Float64) (elems x))))

/-- **The code of `realScal`**: NumLean's loop below the floor of the key `realScal` of the table `c64` of the
tuning of this build (by default 20 complex elements: measured, the kernel is faster than NumLean's loop from 20
on), the kernel `scalFlatS` from there on. -/
@[inline] def realScalCode (a : Float64) (x : Tensor X I) : Tensor X I :=
  if KernelLang.Host.Tuning.current.c64.below .realScal (nI * nX) then Tensor.Internal.realScal a x
  else realScalK a x

/-- **The code of `realAxpy`**: NumLean's loop below the floor of the key `realAxpy` of the table `c64` of the
tuning of this build (by default 16 complex elements), the kernel `axpyFlatS` from there on. -/
@[inline] def realAxpyCode (a : Float64) (x y : Tensor X I) : Tensor X I :=
  if KernelLang.Host.Tuning.current.c64.below .realAxpy (nI * nX) then Tensor.Internal.realAxpy a x y
  else realAxpyK a x y

/-- **The code of the instance `Tensor.instSMulRealComplex64`**: `realScalCode` (`@[csimp]`,
`Kernel/Host/CsimpSwaps.lean`). -/
@[instance_reducible, inline] def smulRealCode : SMul Float64 (Tensor X I) :=
  ⟨realScalCode⟩

/-- **The code of the instance `Tensor.instAxpyRealComplex64`**: `realAxpyCode` (`@[csimp]`,
`Kernel/Host/CsimpSwaps.lean`). -/
@[instance_reducible, inline] def axpyRealCode : Axpy Float64 (Tensor X I) :=
  ⟨realAxpyCode⟩

end NumLean.Complex64
