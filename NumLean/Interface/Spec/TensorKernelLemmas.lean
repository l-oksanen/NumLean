/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.TensorKernel
public import NumLean.Interface.Spec.LayoutMapLemmas
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.TensorIndexTypeLemmas

/-!
# Lemmas of the `Vector` kernel-map specifications

The entries of `Vector.tensorMap` and `Vector.tensorZip` of `NumLean/Interface/Spec/TensorKernel.lean`:
`Vector.getElem_tensorMap` and `Vector.getElem_tensorZip` at a natural index, and
`Vector.getElem_tensorMap_eval` and `Vector.getElem_tensorZip_eval` at a tuple index.
-/

@[expose] public section

namespace NumLean.Vector

open Tensor Classical IndexType

variable {K : Type}
variable {m n : Nat} {r : Rank} {shape : Shape r}

@[simp]
theorem getElem_tensorMap (f : K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorMap f xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      f xs[idx]
    else
      xs[idx] := by
  simp [tensorMap, hxmap]


@[simp]
theorem getElem_tensorZip (f : K → K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective)
    (ys : Vector K m) (ymap : Layout shape h(m))
    (idx : Nat) (hidx : idx < n) :
    (tensorZip f xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then
      f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
    else
      xs[idx] := by
  simp [tensorZip, hxmap]

theorem getElem_tensorMap_eval (f : K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (i : FinHTuple shape) :
    (tensorMap f xs xmap hxmap)[(xmap i : Nat)] = f xs[xmap i] := by
  have hmem : (xmap i : Nat) ∈ xmap.rangeNat := by simp
  rw [getElem_tensorMap]
  simp only [hmem, ↓reduceDIte]
  rfl

theorem getElem_tensorZip_eval (f : K → K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective)
    (ys : Vector K m) (ymap : Layout shape h(m)) (i : FinHTuple shape) :
    (tensorZip f xs xmap hxmap ys ymap)[(xmap i : Nat)] = f xs[xmap i] ys[ymap i] := by
  have hmem : (xmap i : Nat) ∈ xmap.rangeNat := by simp
  rw [getElem_tensorZip]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.Lemmas.rangeNatInv_eval _ _ hxmap]
  rfl

end NumLean.Vector
