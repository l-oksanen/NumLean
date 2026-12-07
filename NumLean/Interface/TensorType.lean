/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.LayoutLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.ShapeLemmas
public import NumLean.Interface.Spec.TensorType
public import NumLean.Interface.Spec.TensorTypeLemmas

/-!
# `TensorType`: moving data around in tensors

`TensorType Ks` collects the operations of tensors of scalars `Tensor K (Fin n)` stored in `Ks`
that copy or swap data: `copyGather` (blocks selected by a lookup map), `copySlice` (a slice of
the source into a slice of the destination), `copySliceSelf` and `swapSliceSelf` (within one
tensor, with disjoint source and destination locations). Each operation comes with a law that
states its `Tensor.toVector` against the specification of `NumLean/Interface/Spec/TensorType.lean`
(laws in `NumLean/Interface/Spec/TensorTypeLemmas.lean`). The algebraic operations are the classes
of `NumLean/Interface/TensorAlgebra.lean`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean

open Tensor in
/-- Tensors of scalars `Tensor K (Fin n)` stored in `Ks` support operations that move data around,
like copying or swapping tensor shaped slices.

The operations take and return `Tensor K (Fin n)`, so the sizes stay in the signatures; the laws
are stated against the `Vector` specifications through `Tensor.toVector`.

The specifications are `Vector.copyGather`, `Vector.copySlice`, `Vector.copySliceSelf` and
`Vector.swapSliceSelf` in `NumLean/Interface/Spec/TensorType.lean`; the instances are listed in
`NumLean/Interface/Host.lean`. For algebraic operations please see the classes in
`NumLean/Interface/TensorAlgebra.lean`. -/
class TensorType (Ks : Type) {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where

  /-- Copy contiguous element blocks selected from a packed, possibly non-affine source map.
  Block `i` of the result is block `srcMap.get i` of `src`; the result is allocated without a
  fill. The table of `srcMap` is an `IndexArray` of any width. The host instance is the gather
  dispatch `Tensor.Internal.gatherBlocks` (`NumLean/Tensor/Internal/Gather/Dispatch.lean`), proved
  code with no `implemented_by`. -/
  copyGather {m n width : Nat}
    (src : Tensor K (Fin (n * width))) (srcMap : Tensor.LookupMap m n) : Tensor K (Fin (m * width))
  toVector_copyGather {m n width : Nat}
    (src : Tensor K (Fin (n * width))) (srcMap : Tensor.LookupMap m n) :
    (copyGather src srcMap).toVector = Vector.copyGather src.toVector srcMap

  /-- Copy slice of `src` and copy it to a slice of `dst`.

  It is required that the source and destination locations are disjoint such that this can be
  executed in parallel without causing data races. -/
  copySlice {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) : Tensor K (Fin m)
  toVector_copySlice {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) :
    (copySlice src srcMap dst dstMap hdst).toVector
    =
    Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst

  /-- Copy slice of `data` and copy it back to `data` somewhere else.

  It is required that the source and destination locations are disjoint such that this can be
  executed in parallel without causing data races. -/
  copySliceSelf {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n)
  toVector_copySliceSelf {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    (copySliceSelf data srcMap dstMap hdst h).toVector
    =
    Vector.copySliceSelf data.toVector srcMap dstMap hdst h

  /-- Swap two slices in `data`. -/
  swapSliceSelf {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (hmap : map.Injective) (hmap' : map'.Injective) (h : Disjoint map.range map'.range) :
    Tensor K (Fin n)
  toVector_swapSliceSelf {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (hmap : map.Injective) (hmap' : map'.Injective) (h : Disjoint map.range map'.range) :
    (swapSliceSelf data map map' hmap hmap' h).toVector
    =
    Vector.swapSliceSelf data.toVector map map' hmap hmap' h

namespace TensorType

open Classical Tensor

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorType Ks]
variable {r : Rank}

@[simp]
theorem getElem_copyGather {m n width : Nat}
    (src : Tensor K (Fin (n * width))) (srcMap : Tensor.LookupMap m n)
    (block : Fin m) (component : Fin width) :
    (copyGather src srcMap)[block.1 * width + component.1]'(
      Nat.mul_add_lt_mul_of_lt_of_lt_right block.2 component.2)
    =
    src[(srcMap.get block).1 * width + component.1]'(
      Nat.mul_add_lt_mul_of_lt_of_lt_right (srcMap.get block).2 component.2) := by
  rw [getElem_nat_eq_getElem_toVector, toVector_copyGather, Vector.getElem_copyGather,
    getElem_nat_eq_getElem_toVector]

@[simp]
theorem getElem_copySlice {m n : Nat} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) (idx : Nat) (hidx : idx < m) :
    (copySlice src srcMap dst dstMap hdst)[idx]'hidx
    =
    if hi : idx ∈ dstMap.rangeNat then
      src[srcMap (dstMap.rangeNatInv idx hi)]
    else
      dst[idx]'hidx := by
  rw [getElem_nat_eq_getElem_toVector, toVector_copySlice, Vector.getElem_copySlice]
  split <;> simp only [getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf]

@[simp]
theorem getElem_copySliceSelf {n : Nat} {shape : Shape r}
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (idx : Nat) (hidx : idx < n) :
    (copySliceSelf data srcMap dstMap hdst h)[idx]'hidx
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[srcMap (dstMap.rangeNatInv idx hi)]
    else
      data[idx]'hidx := by
  rw [getElem_nat_eq_getElem_toVector, toVector_copySliceSelf,
    Vector.getElem_copySliceSelf]
  split <;> simp only [getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf]

@[simp]
theorem getElem_swapSliceSelf {n : Nat} {shape : Shape r}
    (data : Tensor K (Fin n)) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (hmap : map.Injective) (hmap' : map'.Injective) (h : Disjoint map.range map'.range)
    (idx : Nat) (hidx : idx < n) :
    (swapSliceSelf data map map' hmap hmap' h)[idx]'hidx
    =
    if hk : idx ∈ map.rangeNat then
      data[map' (map.rangeNatInv idx hk)]
    else if hk : idx ∈ map'.rangeNat then
      data[map (map'.rangeNatInv idx hk)]
    else
      data[idx]'hidx := by
  rw [getElem_nat_eq_getElem_toVector, toVector_swapSliceSelf, Vector.getElem_swapSliceSelf]
  split
  · simp only [getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf]
  · split <;> simp only [getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf]

end TensorType

end NumLean
