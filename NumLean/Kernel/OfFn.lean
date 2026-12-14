/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.ElemKernelLemmas

/-!
# `Tensor.ofFnK`: `Tensor.ofFn` as one kernel launch

`Tensor.ofFnK f` is `Tensor.ofFn f` (`Tensor.Lemmas.ofFnK_eq`, `Kernel/OfFnLemmas.lean`), computed by **one launch
of a per-element kernel** that the tactic `compile_ofFn` (`Kernel/OfFn/Compile.lean`) translates from the body of `f`
when the term is elaborated:

```lean
def cell (input hidden cell : R^[b]) (W : R^[l, 2, 4, b]) (i : Fin l) : R^[b] :=
  Tensor.ofFnK fun j =>
    let f := sigmoid (input[j] * W[i, 0, 0, j] + W[i, 1, 0, j])
    cell[j] * f
```

The translation is a meta-program; it proves what it produces, so `Tensor.ofFnK f` is `Tensor.ofFn f` in every
model, with no trusted step. At `Float32` and `Float64` the kernel is compiled to C
when the term is elaborated (`@[kernel_extern]`, `Kernel/Host/Extern/Attr.lean`) and a launch runs that C; at other
scalars it runs through `KernelOps R` (the interpreter by default, the device on device tensors).

* `OfFnKernel R f`: a per-element kernel with its parameters and input buffers, and the proof that the element of
  the work item `j` is `f j`. `compile_ofFn` builds one from `f`: the captured scalars and numbers become the
  parameters of the kernel, the captured tensors its input buffers, and the work item reads its index from the
  axes of the launch;
* `Tensor.ofFnK f (c := by compile_ofFn)`: the launch.

What the body of `f` may use is listed at `compile_ofFn` (`Kernel/OfFn/Compile.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `compile_ofFn`: proves `OfFnKernel R f` by translating the body of `f` to a per-element kernel. The elaborator
is in `Kernel/OfFn/Compile.lean`; the syntax is declared here so that `Tensor.ofFnK` can name it as its default. -/
syntax (name := compileOfFn) "compile_ofFn" : tactic

/-- **The elements a per-element kernel computes**: the scalar `R` (IR `real`) and the small tensors
`SmallTensor R s` (IR `real[s]`). `out` is the IR type, `toX` reads its value as an `X` (the identity at both
instances), `run` is the launch over the axes of `J` (`ElemKernel.run`, `ElemKernel.runArr`), and `getElem_run`
says that its entry `j` is the element of the work item `j`. -/
class KernelElem (X : Type) (R : outParam Type) {Rs : outParam Type}
    {Rt : outParam ({r : Rank} → Shape r → Type)} [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] where
  /-- The IR type of an element. -/
  out : Ty
  /-- An element of the IR type as an `X`. -/
  toX : out.denote R → X
  /-- The launch over the axes of `J`. -/
  run [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat}
    [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor X J
  /-- The entry `j` of the launch is the element of the work item `j`. -/
  getElem_run [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type)
    {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] (j : J) :
    (run k params ins J)[j] = toX (k.evalAt params (Ins.views k.sig.bufs ins) (IndexType.toFin j).val sh.toList)

attribute [jit_unfold] KernelElem.run

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- Scalars: a kernel of `real`, `ElemKernel.run`. -/
@[jit_unfold]
instance KernelElem.instReal : KernelElem R R where
  out := .real
  toX x := x
  run k params ins J := k.run params ins J
  getElem_run := by intros; exact ElemKernel.Lemmas.getElem_run ..

/-- Small tensors: a kernel of `real[s]`, `ElemKernel.runArr`. -/
@[jit_unfold]
instance KernelElem.instSmall {r : Rank} {s : Shape r} : KernelElem (SmallTensor R s) R where
  out := .arr s
  toX x := x
  run k params ins J := k.runArr params ins J
  getElem_run := by intros; exact ElemKernel.Lemmas.getElem_runArr ..

/-- **A per-element kernel that computes `f`**: the kernel, its parameters and its input buffers, the proof
that the work item at the position of `j : J`, in a launch over the axes of `J`, computes `f j`, and the launch
itself. -/
structure OfFnKernel (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {X : Type} {Ks K : Type} {nX : Nat}
    [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [ke : KernelElem X R] {J : Type} {nJ : Nat}
    [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] (f : J → X) : Type 2 where
  /-- The kernel. -/
  kernel : ElemKernel ke.out
  /-- Its parameters: the captured scalars and numbers. -/
  params : Env R kernel.sig.params
  /-- Its input buffers: the captured tensors. -/
  ins : Ins R kernel.sig.bufs
  /-- The work item `j` computes `f j`. -/
  evalAt_eq : ∀ j : J,
    ke.toX (kernel.evalAt params (Ins.views kernel.sig.bufs ins) (IndexType.toFin j).val sh.toList) = f j
  /-- **The launch**: by default `KernelElem.run` (through `KernelOps R`). At `Float32` and `Float64`,
  `compile_ofFn` writes here the launch of the compiled C (`@[kernel_extern]`). -/
  result : Tensor X J := ke.run kernel params ins J
  /-- The launch is the launch of the kernel. -/
  result_eq : result = ke.run kernel params ins J := by rfl

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **`Tensor.ofFn f` as one kernel launch** (`Tensor.Lemmas.ofFnK_eq`): the kernel is translated from the body of
`f` by `compile_ofFn` when the term is elaborated, and launched over the axes of `J`. Inlined, so that a caller
builds only what the launch reads (the tuples of the parameters and of the buffers are dead code when the launch
is the compiled one). -/
@[inline, jit_unfold] def ofFnK [KernelOps R] {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [KernelElem X R] (f : J → X) (c : OfFnKernel R f := by compile_ofFn) : Tensor X J :=
  c.result

end NumLean.Tensor
