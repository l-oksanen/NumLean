/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.TensorScatter
public import NumLean.Interface.Spec.TensorScatterLemmas
public import NumLean.Tensor.BasicLemmas

/-!
# `TensorScatterAddOps`: ordered scatter-add

`TensorScatterAddOps Ks K` scatter-adds a source tensor `Tensor K (Fin n)` into a destination
`Tensor K (Fin m)` through layouts of a common shape. No injectivity is required of `dstMap`: each
visit adds to the current destination payload, in traversal order. `LawfulTensorScatterAddOps`
states that `Tensor.toVector` of the result is the specification `Vector.tensorScatterAdd` of
`NumLean/Interface/Spec/TensorScatter.lean` (laws in
`NumLean/Interface/Spec/TensorScatterLemmas.lean`); the law is a simp lemma.
-/

@[expose] public section

namespace NumLean

open Tensor

/-- Implementations of ordered scatter-add on tensors of scalars `Tensor K (Fin n)` stored in `Ks`.

No injectivity requirement is imposed on `dstMap`: each logical visit adds to the current
destination payload in traversal order. The specification is `Vector.tensorScatterAdd` in
`NumLean/Interface/Spec/TensorScatter.lean`; the instances are listed in
`NumLean/Interface/Host.lean`. -/
class TensorScatterAddOps (Ks : Type) (K : Type) [Add K] [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] where
  /-- Add the entries of `src` selected by `srcMap` into the entries of `dst` selected by `dstMap`,
  in traversal order of the logical shape. The specification is `Vector.tensorScatterAdd`
  (`Interface/Spec/TensorScatter.lean`); the law is
  `LawfulTensorScatterAddOps.toVector_tensorScatterAdd`. -/
  tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m)

/-- Refinement laws for ordered scatter-add implementations: `tensorScatterAdd` is
`Vector.tensorScatterAdd` (`NumLean/Interface/Spec/TensorScatter.lean`) on the `Vector` views. The
instances are listed in `NumLean/Interface/Host.lean`. -/
class LawfulTensorScatterAddOps (Ks : Type) (K : Type)
    [Add K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorScatterAddOps Ks K] : Prop where
  toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) :
    (TensorScatterAddOps.tensorScatterAdd (Ks := Ks) (K := K) src srcMap dst dstMap).toVector =
      Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap

attribute [simp] LawfulTensorScatterAddOps.toVector_tensorScatterAdd
end NumLean
