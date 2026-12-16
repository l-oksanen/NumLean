/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.Complex64.RealAction
public import NumLean.Kernel.Complex.Lib.RealActionLemmas
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Host.Precompiled
public import NumLean.Kernel.Host.Tuning.Built

/-!
# The real action on `Complex64` tensors by launches

The real action of a `Float64` on a tensor stored in `Buffer Complex64` (`Complex64.realScal`, `realAxpy`,
`Interface/Host/Internal/Complex64/RealAction.lean`, whose logical bodies are NumLean's loops
`Tensor.Internal.realScal`, `realAxpy`), run by the kernels `scalFlatS`, `axpyFlatS` of `Complex/Lib/RealAction.lean`
on the flat storage of the tensor:

* `Complex64.realScalK`, `realAxpyK`: the launch in place of the kernel on the flat storage of the tensor;
* `Complex64.realScalCode`, `realAxpyCode`: NumLean's loop below the floors of the keys `realScal`, `realAxpy` of
  the tuning table `c64` (`Host/Tuning.lean`; by default 20 and 16 complex elements), the kernel from there on;
* `Complex64.smulRealCode`, `axpyRealCode`: the instances `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64`
  with these as their methods.

That they are the operations is proved (`Complex64.Lemmas.realScalK_eq`, `realAxpyK_eq`, `realScalCode_eq`,
`realAxpyCode_eq`, `Host/Complex/RealActionLemmas.lean`) and checked bit for bit in the test program
(`Tests/Interface/Complex64RealActionKernels.lean`).

**They are the code of `Complex64.realScal`, `realAxpy`** and of the two instances, by the `@[csimp]` theorems of
`Kernel/Host/CsimpSwaps.lean`. The kernels are faster than NumLean's loop from about 20 complex elements on, so
the loop runs below that (`Tests/Interface/Complex64RealActionBench.lean`, `docs/performance/host.md`).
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

/-- **`y := a * y` on `m` scalars**: one launch of `scalFlatS` on the operands, which builds nothing for a small tensor
(`StoreKernel.runOperands`). -/
@[inline, jit_unfold] def scalFlat (a : Float64) {m : Nat} (y : Float64^[m]) : Float64^[m] :=
  scalFlatS.runOperands scalFlatS.built rfl true 0 0 rfl rfl a 0 0 0 0 0 0 0 0 y (Tensor.replicate 0 : Float64^[0])
    (Tensor.replicate 0 : Float64^[0]) true m (KernelLang.Lemmas.scalFlatS_independent a _ _ _)
    (KernelLang.Lemmas.scalFlatS_inPlace a _ _ _)

/-- **`y := y + a * x` on `m` scalars**: one launch of `axpyFlatS` on the operands. -/
@[inline, jit_unfold] def axpyFlat (a : Float64) {m : Nat} (y x : Float64^[m]) : Float64^[m] :=
  axpyFlatS.runOperands axpyFlatS.built rfl true 0 1 rfl rfl a 0 0 0 0 0 0 0 0 y x x true m
    (KernelLang.Lemmas.axpyFlatS_independent a _ _ _ _) (KernelLang.Lemmas.axpyFlatS_inPlace a _ _ _ _)

/-- `realScal` by the kernel `scalFlatS`, in place on the flat storage of `x` (`Cx.flatPairs`). -/
@[inline, jit_unfold] def realScalK (a : Float64) (x : Tensor X I) : Tensor X I :=
  ofElems (Cx.ofFlatPairs (scalFlat a (Cx.flatPairs (R := Float64) (elems x))))

/-- `realAxpy` by the kernel `axpyFlatS`, in place on the flat storage of `y` (`Cx.flatPairs`). -/
@[inline, jit_unfold] def realAxpyK (a : Float64) (x y : Tensor X I) : Tensor X I :=
  ofElems (Cx.ofFlatPairs (axpyFlat a (Cx.flatPairs (R := Float64) (elems y))
    (Cx.flatPairs (R := Float64) (elems x))))

/-- **The code of `realScal`**: NumLean's loop below the floor of the key `realScal` of the table `c64` of the
tuning of this build (by default 20 complex elements: measured, the kernel is faster than NumLean's loop from 20
on), the kernel `scalFlatS` from there on. -/
@[inline, jit_unfold] def realScalCode (a : Float64) (x : Tensor X I) : Tensor X I :=
  if KernelLang.Host.Tuning.current.c64.below .realScal (nI * nX) then Tensor.Internal.realScal a x
  else realScalK a x

/-- **The code of `realAxpy`**: NumLean's loop below the floor of the key `realAxpy` of the table `c64` of the
tuning of this build (by default 16 complex elements), the kernel `axpyFlatS` from there on. -/
@[inline, jit_unfold] def realAxpyCode (a : Float64) (x y : Tensor X I) : Tensor X I :=
  if KernelLang.Host.Tuning.current.c64.below .realAxpy (nI * nX) then Tensor.Internal.realAxpy a x y
  else realAxpyK a x y

-- the kernels that the method launches are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The code of the instance `Tensor.instSMulRealComplex64`**: `realScalCode` (`@[csimp]`,
`Kernel/Host/CsimpSwaps.lean`). -/
@[instance_reducible, inline] def smulRealCode : SMul Float64 (Tensor X I) :=
  ⟨realScalCode⟩

-- the kernels that the method launches are compiled in `Host/Precompiled.lean`
set_option linter.numlean.jitSites false in
/-- **The code of the instance `Tensor.instAxpyRealComplex64`**: `realAxpyCode` (`@[csimp]`,
`Kernel/Host/CsimpSwaps.lean`). -/
@[instance_reducible, inline] def axpyRealCode : Axpy Float64 (Tensor X I) :=
  ⟨realAxpyCode⟩

end NumLean.Complex64
