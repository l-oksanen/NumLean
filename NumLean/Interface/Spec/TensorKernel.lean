/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.LayoutMap
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.LayoutLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.ShapeLemmas
public import NumLean.Loop.FoldLemmas

/-!
# `Vector` specifications of the kernel maps

`Vector.tensorMap f xs xmap` applies `f` to the entries of `xs` selected by the injective layout
`xmap` and leaves the others unchanged; `Vector.tensorZip f xs xmap ys ymap` replaces them by
`f xᵢ yᵢ`, where `yᵢ` is the entry of `ys` at the same logical index under `ymap`. They are the
semantics of the kernel-map classes (`NumLean/Interface/TensorKernel.lean`,
`NumLean/Interface/ComplexTensorKernel.lean`), through `Tensor.Layout.map` of
`NumLean/Interface/Spec/LayoutMap.lean`. Their entries are in
`NumLean/Interface/Spec/TensorKernelLemmas.lean`.
-/

@[expose] public section

set_option backward.do.legacy false

namespace NumLean
namespace Vector

open Tensor

variable {K : Type} {m n : Nat} {r : Rank} {shape : Shape r}

/-- Apply `f` to the entries of `xs` selected by the injective layout `xmap`; the other entries are
unchanged. -/
def tensorMap (f : K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => f xi


/-- Replace the entries of `xs` selected by the injective layout `xmap` by `f xᵢ yᵢ`, where `yᵢ` is
the entry of `ys` at the same logical index under `ymap`. The first operand is the destination, as
in `Buffer.zipWithInPlace`. -/
def tensorZip (f : K → K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective)
    (ys : Vector K m) (ymap : Layout shape h(m)) : Vector K n :=
  Layout.map xmap xs fun i xi => f xi (getElem ys (ymap i : Nat) (by
    simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt ymap) i.val i.isLt))

end Vector
end NumLean
