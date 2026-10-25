module

public import NumLean.Interfaces.TensorType
public import NumLean.Data.ArrayType.StridedTensorType

/-!
# `TensorType` for every `ArrayType`

The data-moving tensor operations only read and write elements, so one instance serves every
storage `Ks` of scalars `K` (`Buffer Float64`, `Array ℝ`, …) and is lawful for all of them.

* `copyGather` builds its result block by block with `ArrayType.ofFnBlocks` (no fill): the block
  value is the source block `srcMap.get i`, the components are read from `src`.
* `copySlice`, `copySliceSelf` and `swapSliceSelf` are logically the `for_all` loops of the
  `Vector` specifications (`Vector.copySlice`, …), run on `Tensor.toVector` and turned back with
  `Tensor.ofVector`; their laws are `Tensor.toVector_ofVector`.

Every operation runs as an `unsafe` `USize` loop over `ArrayType.uget`/`uset`
(`NumLean/Data/ArrayType/StridedTensorType.lean`), attached with `@[implemented_by]`. `copySlice` of two
contiguous layouts (every axis of extent `≠ 1` has the product of the later extents as its stride) is
instead one `ArrayType.copyRange`, a single `memcpy` for `Buffer`; the loop is the general case.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- Entry `i` of a tensor of scalars is element `i` of its storage. -/
theorem _root_.NumLean.Tensor.getElem_eq_arrayType_get {n : Nat} (xs : Tensor K (Fin n)) (i : Nat)
    (h : i < n) : xs[i]'h = ArrayType.get xs.data i (by rw [xs.size_data, Nat.mul_one]; exact h) :=
  ArrayType.get_congr xs.data (Nat.mul_one i) _ _

/-- Block `i` of the result is block `srcMap.get i` of `src`: one `ofFnBlocks`, nothing is filled
first. -/
@[implemented_by copyGatherImpl]
def copyGather {m n width : Nat} (src : Tensor K (Fin (n * width)))
    (srcMap : Tensor.LookupMap m n) : Tensor K (Fin (m * width)) :=
  { data := ArrayType.ofFnBlocks m width srcMap.get fun b j =>
      ArrayType.get src.data (b.1 * width + j.1) (by
        rw [src.size_data, Nat.mul_one]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right b.2 j.2)
    size_data := by simp }

theorem toVector_copyGather {m n width : Nat} (src : Tensor K (Fin (n * width)))
    (srcMap : Tensor.LookupMap m n) :
    (copyGather src srcMap).toVector = Vector.copyGather src.toVector srcMap := by
  ext k hk
  have hw : 0 < width := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  obtain ⟨b, c, rfl⟩ : ∃ b : Fin m, ∃ c : Fin width, k = b.1 * width + c.1 :=
    ⟨⟨k / width, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)⟩,
      ⟨k % width, Nat.mod_lt _ hw⟩, (Nat.div_add_mod' k width).symm⟩
  rw [Vector.getElem_copyGather, ← getElem_nat_eq_getElem_toVector,
    ← getElem_nat_eq_getElem_toVector, Tensor.getElem_eq_arrayType_get,
    Tensor.getElem_eq_arrayType_get]
  exact ArrayType.get_ofFnBlocks ..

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

/-- The data-moving tensor operations on every storage of scalars. -/
instance {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] : TensorType Ks where
  copyGather := ArrayType.copyGather
  toVector_copyGather := ArrayType.toVector_copyGather
  copySlice := ArrayType.copySlice
  toVector_copySlice _ _ _ _ _ := Tensor.toVector_ofVector _
  copySliceSelf := ArrayType.copySliceSelf
  toVector_copySliceSelf _ _ _ _ _ := Tensor.toVector_ofVector _
  swapSliceSelf := ArrayType.swapSliceSelf
  toVector_swapSliceSelf _ _ _ _ _ _ := Tensor.toVector_ofVector _

end NumLean
