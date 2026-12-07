/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.TensorScatter
public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Interface.Host.Internal.LayoutWalk

/-!
# `TensorScatterAddOps` for every `ArrayType`

Ordered scatter-add: the logical definition is the `Vector` fold `Vector.tensorScatterAdd` run
through `Tensor.toVector`/`Tensor.ofVector`. At run time it is an `unsafe` `USize`-stride loop over
`ArrayType.uget`/`uset`: the axes before the last are run by `Tensor.walk2`
(`NumLean/Interface/Host/Internal/LayoutWalk.lean`, outer axes first), the last axis is a count-down
loop advancing both offsets by their strides, so destinations that are visited several times are
updated left to right, in the traversal order of the specification. The run-time body
`tensorScatterAddImpl` is attached by `@[implemented_by]`; it wraps the updated storage by
`tensorOfData`, which trusts that the size of the destination is kept.

Offsets and strides are `USize`, and elements are read with `ArrayType.uget`/`uset` with `lcProof`
bounds: sound because arrays have fewer than `USize.size` elements and the offsets stay in range
by the layout hypotheses of the logical function.

The instance has `low` priority (storage-specific kernels take precedence). The lawful instance is
registered here at the specification storage `Array K`; the ordered accumulation is observable for
floating-point scalars, so a float storage has the exact law only where its implementation keeps the order:
the instances of `Float32`, `Float64`, `Complex32`, `Complex64` (`Interface/Host/Float.lean`),
whose compiled code adds into each destination in the order of the indices (`Kernel/Host/ScatterAdd.lean`).
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

set_option backward.do.legacy false

section Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [Add K]

/-- `dst[dstIdx] := dst[dstIdx] + src[srcIdx]` for `count` strided pairs, left to right. -/
@[specialize] unsafe def scatterStrided (src : Ks) (srcIdx srcStride : USize) (dst : Ks)
    (dstIdx dstStride : USize) (count : USize) : Ks :=
  if count == 0 then
    dst
  else
    let y := ArrayType.uget dst dstIdx lcProof + ArrayType.uget src srcIdx lcProof
    scatterStrided src (srcIdx + srcStride) srcStride (ArrayType.uset dst dstIdx y lcProof)
      (dstIdx + dstStride) dstStride (count - 1)

end Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [Add K]

/-- Run-time body of `ArrayType.tensorScatterAdd` (ordered scatter-add through two layouts).
`tensorOfData` trusts that the size of `dst` is kept. -/
@[inline] unsafe def tensorScatterAddImpl {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  tensorOfData <| walk2
    (fun srcIdx srcStride dstIdx dstStride count dstData =>
      scatterStrided src.data srcIdx srcStride dstData dstIdx dstStride count)
    r shape srcMap.stride dstMap.stride srcMap.offsetUSize
    dstMap.offsetUSize dst.data

/-- Ordered scatter-add through arbitrary layouts: `dst[dstMap i] := dst[dstMap i] + src[srcMap i]`
for `i` in `for_all` traversal order of the shape. Repeated destinations are updated repeatedly. -/
@[implemented_by tensorScatterAddImpl]
def tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  ofVector (Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap)

theorem toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) :
    (tensorScatterAdd src srcMap dst dstMap).toVector =
      Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap :=
  Tensor.Lemmas.toVector_ofVector _

end ArrayType

/-- The construction of the instance `TensorScatterAddOps Ks K` (declared in
`Interface/Host/TensorScatter.lean`). -/
@[instance_reducible] def Internal.instTensorScatterAddOpsOfArrayType {Ks : Type} {K : Type} [Add K]
    [ArrayType Ks K] [HasDefaultFlatRepr K Ks] : TensorScatterAddOps Ks K where
  tensorScatterAdd := ArrayType.tensorScatterAdd

attribute [local instance] Internal.instTensorScatterAddOpsOfArrayType

/-- Lawful at the specification storage `Array K` (`ℝ`, `ℂ`). The `Buffer` storages of the float scalars have
theirs in `Interface/Host/Float.lean`. -/
instance instLawfulTensorScatterAddOpsArray {K : Type} [Add K] [HasDefaultFlatRepr K (Array K)] :
    LawfulTensorScatterAddOps (Array K) K where
  toVector_tensorScatterAdd := ArrayType.toVector_tensorScatterAdd

end NumLean
