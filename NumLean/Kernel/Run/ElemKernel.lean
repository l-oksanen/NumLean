module

public import NumLean.Kernel.Run.Internal.ElemKernel

/-!
# A per-element kernel on tensors: one launch of its kernel

`ElemKernel.runFlat k params ins gdims` launches `k.toKernel` (`IR/ElemKernel.lean`) over the axes `gdims` and
returns the flat storage of the output: `out.outWidth` scalars per work item, the scalars of its element
(`Ty.scalar`). There is no class for per-element kernels: this is `Kernel.run`, so a backend that runs kernels
runs these.

The launch takes no proof from the caller: `ElemKernel.Lemmas.independent_toKernel`
(`Run/Internal/ElemKernel.lean`) is the proof, once for every per-element kernel. The width of an element type
and its scalars (`Ty.outWidth`, `Ty.scalar`) are in `IR/ElemKernel.lean`; the theorems about the result are in
`Run/ElemKernelLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {out : Ty}

/-- **The launch of a per-element kernel**, the flat storage of its output: one launch of `k.toKernel` over the
axes `gdims`, with one work item per position of the axes. The scalars `w g, …, w g + w - 1` of the result are the
element `k.evalAt … g` of the work item `g` (`ElemKernel.Lemmas.getElem_runFlat`). No proof is asked of the
caller. -/
def ElemKernel.runFlat [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  k.toKernel.run params ins gdims (Tensor.ofFn fun _ => 0)
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

end Tensor

end NumLean.KernelLang
