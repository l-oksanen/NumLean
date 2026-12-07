/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Subst

/-!
# A per-element kernel is a kernel

`ElemKernel.toKernel k` is the kernel (`Kernel`, `IR/Prog.lean`) of the per-element kernel `k`: a work-group of
one work item, no shared array, and one step, which runs the body of `k` and stores its result to the first
output at the position of the work item. The launch of `toKernel` over a grid is the launch of `k` over the same
axes: `Expr.gid`, `Expr.gaxis` and `Expr.odim` mean the same in both.

So a backend, an analysis and a printer are written for `Kernel` only. The specification of a per-element kernel
stays `ElemKernel.evalAt`: `ElemKernel.itemStores` is what a work item stores (its element at its position), and
`ElemKernel.Lemmas.evalGroup_toKernel` (`IR/ElemKernelLemmas.lean`) says that the group `g` of `toKernel` issues
exactly these stores.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {out : Ty}

/-- The signature of the kernel of a per-element kernel: its own, with the output as the first buffer to store
to. -/
@[reducible] def ElemKernel.ksig (k : ElemKernel out) : Sig := { k.sig with outs := out :: k.sig.outs }

/-- The signature of the body as the signature of the one step: the parameters behind the local index, the
buffers as they are, the buffers to store to behind the output. -/
def ElemKernel.stepMap (k : ElemKernel out) : Subst k.sig (stepSig k.ksig [] 0) [] where
  param v := .param (.there v)
  buf b := b
  out o := .there o

/-- **The kernel of a per-element kernel**: one work item per group, and one step that stores the result of the
body at the position of the work item. It is reducible, so that its signature is seen to be the signature of `k`
with the output (`k.toKernel.sig.params` is `k.sig.params`). -/
@[reducible] def ElemKernel.toKernel (k : ElemKernel out) : Kernel where
  sig := k.ksig
  shared := []
  sharedSizes := []
  groupAxes := []
  body := .step (k.body.toStore k.stepMap .here)

/-- The number of scalars an element of the type takes in the flat storage of an output: `1` for a real, the
number of components for a small array of reals, and `0` for a type that has no tensors yet (integers). On reals
and small arrays of reals it is `Ty.width` (`IR/Ty.lean`), the number of scalars in any buffer. It is not the
width of the machine integers of a launch (`IntW`, `Kernel/Machine/Int.lean`). -/
def Ty.outWidth : Ty → Nat
  | .real => 1
  | .arr s => s.numel
  | _ => 0

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The scalar number `c` of a value in the flat storage of an output: the value itself for a real, the component
`c` (row-major) of a small array of reals. -/
def Ty.scalar : (τ : Ty) → τ.denote R → Nat → R
  | .real, v, _ => v
  | .arr s, v, c => if h : c < s.numel then SmallTensor.getFlat v ⟨c, h⟩ else 0
  | _, _, _ => 0

/-- **The stores of the work item `g`** of a launch of a per-element kernel over the axes `gdims`: the stores of
the statements of its body (none for a kernel without buffers to store to), then its element at its position in
the output. -/
@[nospecialize] def ElemKernel.itemStores (k : ElemKernel out) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (g : Nat) : List (Write R k.ksig.outs) :=
  ((k.body.writes { params := params, bufs := bufs, gid := g, odims := gdims } ()).map fun w =>
      { τ := w.τ, target := .there w.target, idx := w.idx, val := w.val }) ++
    [{ τ := out, target := .here, idx := (g : Int), val := k.evalAt params bufs g gdims }]

end Eval

end NumLean.KernelLang
