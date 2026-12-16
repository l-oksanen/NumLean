/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.IR.Examples

/-!
# Functions on tensors that launch a kernel, and theorems about them

`axpyT`, `laplace1DT` and `sumLoopT` are ordinary functions on NumLean tensors, generic in the scalar `R`. Each
is one call of `ElemKernel.run`: interpreted on host tensors and over `ℝ`, one kernel launch on device tensors.

The theorems are stated once, for every `R` with `[KernelOps R]`, and **without a bound on the length** (the
kernel's integers are `Int`; the backend picks a machine width per launch):

* `axpyT_getElem`: `(axpyT a x y)[i] = a * x[i] + y[i]`;
* `laplace1DT_getElem`: at an interior index the entry is `u[i-1] - c * u[i] + u[i+1]` with `c` the model's
  literal `2.0`; `laplace1DT_real` is the statement over `ℝ` with `2`;
* `sumLoopT_real`: over `ℝ` the loop is `m * x[i]`.

The same theorems instantiated at the device scalar `CL Float32`, and the `KernelOps` instances of the device,
are tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang

open NumLean.KernelLang NumLean

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- `a * x + y`, one kernel. -/
def axpyT {n : Nat} (a : R) (x y : R^[n]) : R^[n] :=
  axpy.run (a, ()) (↑x, ↑y, ()) (Fin n)

/-- The second difference of `u` (with `0` beyond both ends), one kernel. -/
def laplace1DT {n : Nat} (u : R^[n]) : R^[n] :=
  laplace1D.run () (↑u, ()) (Fin n)

/-- `x[i]` added `m` times, one kernel. -/
def sumLoopT {n : Nat} (m : Int) (x : R^[n]) : R^[n] :=
  sumLoop.run (m, ()) (↑x, ()) (Fin n)

theorem axpyT_getElem {n : Nat} (a : R) (x y : R^[n]) (i : Fin n) :
    (axpyT a x y)[i] = a * x[i] + y[i] := by
  refine (ElemKernel.Lemmas.getElem_run axpy _ _ (Fin n) i).trans ?_
  refine (axpy_evalAt_get a _ _ i.val i.isLt i.isLt).trans ?_
  show a * (AnyBuf.ofTensor x).view.get i.val + (AnyBuf.ofTensor y).view.get i.val = _
  simp

theorem laplace1DT_getElem {n : Nat} (u : R^[n]) (i : Fin n) (h1 : 1 ≤ i.val) (h2 : i.val + 1 < n) :
    (laplace1DT u)[i] =
      u[(⟨i.val - 1, by omega⟩ : Fin n)] - litSciVal 20 true 1 * u[i] + u[(⟨i.val + 1, h2⟩ : Fin n)] := by
  refine (ElemKernel.Lemmas.getElem_run laplace1D _ _ (Fin n) i).trans ?_
  refine (laplace1D_evalAt_get (AnyBuf.ofTensor u).view i.val h1 h2).trans ?_
  have g (j : Nat) (hj : j < n) : (AnyBuf.ofTensor u).view.get j = u[(⟨j, hj⟩ : Fin n)] :=
    AnyBuf.Lemmas.view_ofTensor_get u ⟨j, hj⟩
  rw [g _ (by omega), g _ i.isLt, g _ h2]

end

/-- Over the reals: the second difference. -/
theorem laplace1DT_real {n : Nat} (u : ℝ^[n]) (i : Fin n) (h1 : 1 ≤ i.val) (h2 : i.val + 1 < n) :
    (laplace1DT u)[i] = u[(⟨i.val - 1, by omega⟩ : Fin n)] - 2 * u[i] + u[(⟨i.val + 1, h2⟩ : Fin n)] := by
  rw [laplace1DT_getElem u i h1 h2]
  norm_num [litSciVal]

/-- Over the reals: `m` times the entry. -/
theorem sumLoopT_real {n : Nat} (m : Nat) (x : ℝ^[n]) (i : Fin n) :
    (sumLoopT (m : Int) x)[i] = m * x[i] := by
  refine (ElemKernel.Lemmas.getElem_run sumLoop _ _ (Fin n) i).trans ?_
  refine (sumLoop_real m (AnyBuf.ofTensor x).view i.val).trans ?_
  rw [BufView.Lemmas.read_natCast (AnyBuf.ofTensor x).view i.val i.isLt]
  simp

/-! The host and `ℝ` launch through the backend of their model, the host's `KernelOps` (`Host.Jit.instKernelOpsHost`,
`Tests/Scalar/ModelKernelOps.lean`): logically the
interpreter; at `Float32` its compiled code runs the kernel compiled by the JIT, at `ℝ` the interpreter. -/

/-- info: RealModelOps.toKernelOps -/
#guard_msgs in #synth KernelOps Float32

/-- info: RealModelOps.toKernelOps -/
#guard_msgs in #synth KernelOps ℝ

end NumLean.Tests.KernelLang
