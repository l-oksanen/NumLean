module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.SigMap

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
def ElemKernel.stepMap (k : ElemKernel out) : SigMap k.sig (wsig k.ksig [] 0) where
  param v := .there v
  buf b := b
  out o := .there o

/-- **The kernel of a per-element kernel**: one work item per group, and one step that stores the result of the
body at the position of the work item. It is reducible, so that its signature is seen to be the signature of `k`
with the output (`k.toKernel.sig.params` is `k.sig.params`). -/
@[reducible] def ElemKernel.toKernel (k : ElemKernel out) : Kernel where
  sig := k.ksig
  shared := []
  ssize := []
  laxes := []
  body := .step (k.body.toStmt k.stepMap .here)

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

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
