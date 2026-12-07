/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.IR.Internal.ElemKernel
public import NumLean.Index.HTuple.RangeLemmas

/-!
# The width of an element type; what the kernel of a per-element kernel stores

The number of scalars of an element in the flat storage of an output (`Ty.outWidth`, `IR/ElemKernel.lean`), by
type, in the namespace `Ty.Lemmas`:

* `outWidth_vec` (`@[simp]`): a vector `real[n]` takes `n` scalars. With it and `HTuple.Lemmas.numel_leaf`
  (`@[simp]`: `(h(n)).numel = n`, `Index/HTuple/RangeLemmas.lean`, which this file imports), `simp` turns the
  sizes `axesSize gdims * (Ty.vec n).outWidth` and `(h(n)).numel` of the storage of a launch of small vectors
  (`ElemKernel.runFlat`) into `axesSize gdims * n` and `n`;
* `outWidth_real`, `outWidth_arr`: a real takes one scalar, a small array `s.numel` (not `@[simp]`: proofs unfold
  `Ty.outWidth`).

`ElemKernel.Lemmas.evalGroup_toKernel` (proved in `IR/Internal/ElemKernel.lean`): the group `g` of `k.toKernel`, in
a launch over the axes `gdims`, issues `k.itemStores params bufs gdims g`: the stores of the statements of the
body of `k` and then one store to the output, the element `k.evalAt params bufs g gdims` at the position `g`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- A real takes one scalar. -/
theorem Ty.Lemmas.outWidth_real : Ty.outWidth .real = 1 := rfl

/-- A small array of reals takes as many scalars as it has components. -/
theorem Ty.Lemmas.outWidth_arr {r : Rank} (s : Shape r) : Ty.outWidth (.arr s) = s.numel := rfl

/-- **A vector `real[n]` takes `n` scalars.** -/
@[simp] theorem Ty.Lemmas.outWidth_vec (n : Nat) : Ty.outWidth (.vec n) = n := rfl

section Kernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {out : Ty}

/-- **What a group of the kernel of a per-element kernel stores**: the stores of the statements of the body, and
the element of the work item at its position. -/
theorem ElemKernel.Lemmas.evalGroup_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (g : Nat) :
    k.toKernel.evalGroup params bufs gdims g = k.itemStores params bufs gdims g :=
  ElemKernel.Internal.evalGroup_toKernel (k := k) (params := params) (bufs := bufs) (gdims := gdims) (g := g)

end Kernel

end NumLean.KernelLang
