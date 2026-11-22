module

public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Host.Front

/-!
# `Tensor.ofFnK`: `Tensor.ofFn` as one kernel launch

`Tensor.ofFnK f` is `Tensor.ofFn f` (`Tensor.Lemmas.ofFnK_eq`, `Kernel/OfFnLemmas.lean`), computed by **one launch
of a per-element kernel** that the tactic `compile_ofFn` (`Kernel/Compile.lean`) translates from the body of `f`
when the term is elaborated:

```lean
def cell (input hidden cell : R^[b]) (W : R^[l, 2, 4, b]) (i : Fin l) : R^[b] :=
  Tensor.ofFnK fun j =>
    let f := sigmoid (input[j] * W[i, 0, 0, j] + W[i, 1, 0, j])
    cell[j] * f
```

The translation is a meta-program; it proves what it produces, so `Tensor.ofFnK f` is `Tensor.ofFn f` in every
model, with no trusted step. At `Float32` and `Float64` the kernel is compiled to C
when the term is elaborated (`@[kernel_extern]`, `Kernel/Host/Attr.lean`) and a launch runs that C; at other
scalars it runs through `KernelOps R` (the interpreter by default, the device on device tensors).

* `OfFnKernel R f`: a per-element kernel with its parameters and input buffers, and the proof that the element of
  the work item `j` is `f j`. `compile_ofFn` builds one from `f`: the captured scalars and numbers become the
  parameters of the kernel, the captured tensors its input buffers, and the work item reads its index from the
  axes of the launch;
* `Tensor.ofFnK f (c := by compile_ofFn)`: the launch.

What the body of `f` may use is listed at `compile_ofFn` (`Kernel/Compile.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `compile_ofFn`: proves `OfFnKernel R f` by translating the body of `f` to a per-element kernel. The elaborator
is in `Kernel/Compile.lean`; the syntax is declared here so that `Tensor.ofFnK` can name it as its default. -/
syntax (name := compileOfFn) "compile_ofFn" : tactic

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **A per-element kernel that computes `f`**: the kernel, its parameters and its input buffers, and the proof
that the work item at the position of `j : J`, in a launch over the axes of `J`, computes `f j`. -/
structure OfFnKernel (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] (f : J → R) : Type 2 where
  /-- The kernel. -/
  kernel : ElemKernel .real
  /-- Its parameters: the captured scalars and numbers. -/
  params : Env R kernel.sig.params
  /-- Its input buffers: the captured tensors. -/
  ins : Ins R kernel.sig.bufs
  /-- The work item `j` computes `f j`. -/
  evalAt_eq : ∀ j : J,
    kernel.evalAt params (Ins.views kernel.sig.bufs ins) (IndexType.toFin j).val sh.toList = f j
  /-- The kernel compiled to C on the host, when the scalar is `Float32` or `Float64` (`@[kernel_extern]` on a
  constant that `compile_ofFn` declares). -/
  host : Option (Host.Code kernel.toKernel R) := none

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **`Tensor.ofFn f` as one kernel launch** (`Tensor.Lemmas.ofFnK_eq`): the kernel is translated from the body of
`f` by `compile_ofFn` when the term is elaborated, and launched over the axes of `J` through `KernelOps R`. -/
def ofFnK [KernelOps R] (f : J → R) (c : OfFnKernel R f := by compile_ofFn) : Tensor R J :=
  match c.host with
  | some h => c.kernel.runHost h c.params c.ins J
  | none => c.kernel.run c.params c.ins J

end NumLean.Tensor
