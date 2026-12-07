/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.TensorType
public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Tensor.Internal.Flat
public import NumLean.Tensor.Internal.Gather.Dispatch

/-!
# `TensorType` for every `ArrayType`

The data-moving tensor operations only read and write elements, so one instance serves every
storage `Ks` of scalars `K` (`Buffer Float64`, `Array ℝ`, …) and is lawful for all of them.

* `copyGather` is the gather dispatch `Tensor.Internal.gatherBlocks` (`Tensor/Internal/Gather/Dispatch.lean`):
  one match on the storage of the `IndexArray` table of `srcMap`, then a kernel for its width that builds the
  result block by block with `ArrayType.ofFnBlocks` (no fill), the block base read from the table and the
  components from `src` with `uget`. It is a plain definition whose code is proved equal to its formula
  (`gatherBlocks_eq`), so `toVector_copyGather` is the law of the formula.
* `copySlice`, `copySliceSelf` and `swapSliceSelf` are logically the `for_all` loops of the
  `Vector` specifications (`Vector.copySlice`, …), run on `Tensor.toVector` and turned back with
  `Tensor.ofVector`; their laws are `Tensor.Lemmas.toVector_ofVector`.

The other operations run as `unsafe` `USize` loops over `ArrayType.uget`/`uset`
(`NumLean/Interface/Host/Internal/StridedTensorType.lean`), attached with `@[implemented_by]`. `copySlice` of two
contiguous layouts (every axis of extent `≠ 1` has the product of the later extents as its stride) is
instead one `ArrayType.copyRange`, a single `memcpy` for `Buffer`; the loop is the general case.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean

namespace ArrayType

open Tensor

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- Block `i` of the result is block `srcMap.get i` of `src`: the gather dispatch `Tensor.Internal.gatherBlocks`
(`Tensor/Internal/Gather/Dispatch.lean`), one match on the storage of the table and one `ofFnBlocks` per width
of its entries, nothing filled first. `@[inline]`, so that the caller gets the dispatch, specialised to its
storage, as for every operation of the template. -/
@[inline] def copyGather {m n width : Nat} (src : Tensor K (Fin (n * width)))
    (srcMap : Tensor.LookupMap m n) : Tensor K (Fin (m * width)) :=
  { data := Tensor.Internal.gatherBlocks src.data width (by rw [src.size_data, Nat.mul_one]) srcMap
    size_data := by rw [Tensor.Internal.size_gatherBlocks, Nat.mul_one] }

theorem toVector_copyGather {m n width : Nat} (src : Tensor K (Fin (n * width)))
    (srcMap : Tensor.LookupMap m n) :
    (copyGather src srcMap).toVector = Vector.copyGather src.toVector srcMap := by
  ext k hk
  obtain ⟨b, c, rfl⟩ : ∃ b : Fin m, ∃ c : Fin width, k = b.1 * width + c.1 :=
    ⟨⟨k / width, Nat.div_lt_of_lt_mul_comm hk⟩,
      ⟨k % width, Nat.mod_lt_of_lt_mul hk⟩, (Nat.div_add_mod' k width).symm⟩
  rw [Vector.getElem_copyGather, ← getElem_nat_eq_getElem_toVector,
    ← getElem_nat_eq_getElem_toVector]
  have hd : ↑b * width + ↑c < ArrayType.size (copyGather src srcMap).data := by
    rw [Tensor.size_data]; simpa using hk
  refine (get_data_eq_getElem_flat (copyGather src srcMap) _ hd).symm.trans ?_
  simp only [copyGather, Tensor.Internal.gatherBlocks_eq, Tensor.Internal.gatherFormula]
  exact (ArrayType.get_ofFnBlocks m width srcMap.get _ b c _).trans (get_data_eq_getElem_flat src _ _)

/-- `dst[dstMap i] := src[srcMap i]` for every `i` of the shape: the `for_all` loop of
`Vector.copySlice`. -/
@[implemented_by copySliceImpl]
def copySlice {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) : Tensor K (Fin m) :=
  ofVector (Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst)

/-- `data[dstMap i] := data[srcMap i]` for every `i` of the shape: `Vector.copySliceSelf`. -/
@[implemented_by copySliceSelfImpl]
def copySliceSelf {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n) :=
  ofVector (Vector.copySliceSelf data.toVector srcMap dstMap hdst h)

/-- Swap `data[map i]` and `data[map' i]` for every `i` of the shape: `Vector.swapSliceSelf`. -/
@[implemented_by swapSliceSelfImpl]
def swapSliceSelf {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (hmap : map.Injective) (hmap' : map'.Injective) (h : Disjoint map.range map'.range) :
    Tensor K (Fin n) :=
  ofVector (Vector.swapSliceSelf data.toVector map map' hmap hmap' h)

end ArrayType

/-- The construction of the instance `TensorType Ks` (declared in `Interface/Host/TensorType.lean`).
-/
@[instance_reducible]
def Internal.instTensorTypeKs {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] : TensorType Ks where
  copyGather := ArrayType.copyGather
  toVector_copyGather := ArrayType.toVector_copyGather
  copySlice := ArrayType.copySlice
  toVector_copySlice _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _
  copySliceSelf := ArrayType.copySliceSelf
  toVector_copySliceSelf _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _
  swapSliceSelf := ArrayType.swapSliceSelf
  toVector_swapSliceSelf _ _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _

attribute [local instance] Internal.instTensorTypeKs

end NumLean
