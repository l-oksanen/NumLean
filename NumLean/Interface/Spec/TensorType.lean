/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.SetElem
public import NumLean.Interface.Spec.LayoutMap
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.LayoutLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.ShapeLemmas
public import NumLean.Loop.FoldLemmas
public import NumLean.Meta.GetElemSetElemLinter
public import NumLean.Tensor.LookupLemmas

/-!
# `Vector` specifications of the data movement

The reference implementations on `Vector` of the operations of `TensorType`
(`NumLean/Interface/TensorType.lean`), the semantics that the packed implementations are checked
against: `Vector.copySlice` (`dst[dstMap i] := src[srcMap i]`), `Vector.copySliceSelf` and
`Vector.swapSliceSelf` (a copy and a swap of two disjoint slices of one vector, through
`Tensor.Layout.map₂` of `NumLean/Interface/Spec/LayoutMap.lean`) and `Vector.copyGather` (copy of
blocks selected by a `LookupMap`). Their entries are in `NumLean/Interface/Spec/TensorTypeLemmas.lean`.
-/

@[expose] public section

set_option backward.do.legacy false

namespace NumLean
namespace Vector

open Tensor

variable {α : Type} {m n : Nat} {r : Rank} {shape : Shape r}

/-- Copy a slice from `src` to `dst` i.e. dst[dstMap i] := src[srcMap i].

This is the reference implementation of `TensorType.copySlice`. -/
def copySlice
    (src : Vector α n) (srcMap : Layout shape h(n))
    (dst : Vector α m) (dstMap : Layout shape h(m))
    (_h : dstMap.Injective) : Vector α m := Id.run do
  let mut dst := dst
  for_all i in 0...shape do
    dst[dstMap i] := src[srcMap i]
  return dst


/-- Copy a slice of `data` onto another, disjoint slice of the same vector i.e. the result `r` has
`r[dstMap i] = data[srcMap i]`, and `r[j] = data[j]` outside the range of `dstMap`.

This is the reference implementation of `TensorType.copySliceSelf`. -/
def copySliceSelf
    (data : Vector α n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Vector α n :=
  Layout.map₂ dstMap srcMap data fun _ _ src => src


/-- Swap two disjoint slices of the same vector i.e. `data[map i]` and `data[map' i]` exchange
their values for every `i`.

This is the reference implementation of `TensorType.swapSliceSelf`. -/
def swapSliceSelf
    (data : Vector α n) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (_hmap : map.Injective) (_hmap' : map'.Injective) (_h : Disjoint map.range map'.range) :
    Vector α n :=
  let data' := Layout.map₂ map' map data fun _ _ y => y
  Layout.map₂ map map' data' fun i _ _ =>
    data[map' i]

end Vector
end NumLean

namespace NumLean

open Tensor

namespace Vector

/-- Copy contiguous scalar blocks selected by a packed lookup table.

This is the specification-level reference implementation of `TensorType.copyGather`. -/
def copyGather {K : Type u} {m n width : Nat}
    (src : Vector K (n * width)) (map : LookupMap m n) : Vector K (m * width) :=
  Vector.ofFn fun i =>
    let block : Fin m := ⟨i.1 / width, Nat.div_lt_of_lt_mul_comm i.2⟩
    let component : Fin width := ⟨i.1 % width, Nat.mod_lt_of_lt_mul i.2⟩
    getElem src (map.get block * width + component.1)
      (Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get block).2 component.2)

end Vector

end NumLean
