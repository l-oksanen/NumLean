/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.TensorType
public import NumLean.Interface.Spec.LayoutMapLemmas

/-!
# Lemmas of the `Vector` data-movement specifications

The entries of the results of `NumLean/Interface/Spec/TensorType.lean`: `Vector.getElem_copySlice`,
`Vector.getElem_copySliceSelf`, `Vector.getElem_swapSliceSelf` and `Vector.getElem_copyGather`.
-/

@[expose] public section

set_option backward.do.legacy false

namespace NumLean

open NumLean.Tensor.Layout.Lemmas
namespace Vector

open Tensor

variable {α : Type} {m n : Nat} {r : Rank} {shape : Shape r}

set_option pp.coercions false in
open Classical Fold in
theorem getElem_copySlice
    (src : Vector α n) (srcMap : Layout shape h(n))
    (dst : Vector α m) (dstMap : Layout shape h(m))
    (h : dstMap.Injective) (i : Nat) (hi : i < m) :
    (copySlice src srcMap dst dstMap h)[i]
    =
    if h : i ∈ dstMap.rangeNat then
      src[srcMap (dstMap.rangeNatInv i h)]
    else
      dst[i] := by
  simp [copySlice, Id.run, bind, pure]
  erw[Fold.fold_layout_ext (init := dst) (f := fun i hi _ =>
    getElem src (srcMap i : Nat) (by simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt srcMap) i hi))]
  exact h

open Classical in
/-- The entries of `copySliceSelf`: `data[srcMap (dstMap.rangeNatInv j)]` on the range of `dstMap`
and `data[j]` elsewhere. -/
@[simp]
theorem getElem_copySliceSelf
    (data : Vector α n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (j : Nat) (hj : j < n) :
    (copySliceSelf data srcMap dstMap hdst h)[j]
    =
    if hi : j ∈ dstMap.rangeNat then
      data[srcMap (dstMap.rangeNatInv j hi)]
    else
      data[j] := by
  simpa [copySliceSelf] using
    (Tensor.Layout.Lemmas.getElem_map₂ (layout := dstMap) (layout' := srcMap) (xs := data)
      (f := fun _ _ src => src) hdst h.symm j hj)

open Classical in
/-- The entries of `swapSliceSelf`: the entry at `map i` is `data[map' i]` and the entry at `map' i`
is `data[map i]`; all other entries are unchanged. -/
@[simp]
theorem getElem_swapSliceSelf
    (data : Vector α n) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (hmap : map.Injective) (hmap' : map'.Injective) (h : Disjoint map.range map'.range)
    (j : Nat) (hj : j < n) :
    (swapSliceSelf data map map' hmap hmap' h)[j]
    =
    if hk : j ∈ map.rangeNat then
      data[map' (map.rangeNatInv j hk)]
    else if hk : j ∈ map'.rangeNat then
      data[map (map'.rangeNatInv j hk)]
    else
      data[j] := by
  rw [swapSliceSelf]
  rw [Tensor.Layout.Lemmas.getElem_map₂ (layout := map) (layout' := map')
    (xs := Layout.map₂ map' map data fun _ _ y => y)
    (f := fun i _ _ => data[map' i]) hmap h j hj]
  by_cases hjmap : j ∈ map.rangeNat
  · simp [hjmap]
  · simp [hjmap]
    rw [Tensor.Layout.Lemmas.getElem_map₂ (layout := map') (layout' := map) (xs := data)
      (f := fun _ _ y => y) hmap' h.symm j hj]
    rfl

end Vector
end NumLean

namespace NumLean

open Tensor

namespace Vector

@[simp]
theorem getElem_copyGather {K : Type u} {m n width : Nat}
    (src : Vector K (n * width)) (map : LookupMap m n) (block : Fin m) (component : Fin width) :
    (copyGather src map)[block.1 * width + component.1]'(
      Nat.mul_add_lt_mul_of_lt_of_lt_right block.2 component.2)
      = src[map.get block * width + component.1]'(
        Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get block).2 component.2) := by
  rw [copyGather, Vector.getElem_ofFn]
  dsimp
  have hdiv : (block.1 * width + component.1) / width = block.1 :=
    Nat.mul_add_div_of_lt component.2
  have hmod : (block.1 * width + component.1) % width = component.1 :=
    Nat.mul_add_mod_of_lt component.2
  simp [hdiv, hmod]
  rfl

end Vector

end NumLean
