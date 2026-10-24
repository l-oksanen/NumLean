module

public import NumLean.Data.Vector.Basic
public import NumLean.Data.Vector.LayoutMap
public import NumLean.Data.Tensor.Layout
public import NumLean.Interfaces.Fold.Lemmas
public import NumLean.Meta.ForAll
public import NumLean.Meta.GetElemSetElemLinter

@[expose] public section

set_option backward.do.legacy false
namespace NumLean
namespace Vector

open Tensor

/-- Copy a slice from `src` to `dst` i.e. dst[dstMap i] := src[srcMap i].

This is the reference implementation of `TensorType.copySlice`. -/
def copySlice {K n m} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m))
    (_h : dstMap.Injective) : Vector K m := Id.run do
  let mut dst := dst
  for_all i in 0...shape do
    dst[dstMap i] := src[srcMap i]
  return dst


/-- Copy a slice of `data` onto another, disjoint slice of the same vector i.e. the result `r` has
`r[dstMap i] = data[srcMap i]`, and `r[j] = data[j]` outside the range of `dstMap`.

This is the reference implementation of `TensorType.copySliceSelf`. -/
def copySliceSelf {α} {n : Nat} {r : Rank} {shape : Shape r}
    (data : Vector α n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Vector α n :=
  Layout.map₂ dstMap srcMap data fun _ _ src => src


/-- Swap a slice of `xs` with a slice of `ys` i.e. `xs[xmap i]` and `ys[ymap i]` exchange their
values for every `i`.

This is the reference implementation of `TensorType.swapSlice`. -/
def swapSlice {α} {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector α m) (xmap : Layout shape h(m))
    (ys : Vector α n) (ymap : Layout shape h(n))
    (_hxmap : xmap.Injective) (_hymap : ymap.Injective) :
    Vector α m × Vector α n := Id.run do
  let mut xs := xs
  let mut ys := ys
  for_all i in 0...shape do
    let ix := xmap i
    let iy := ymap i
    let x := xs[ix]
    let y := ys[iy]
    xs[ix] := y
    ys[iy] := x
  return (xs, ys)

/-- Swap two disjoint slices of the same vector i.e. `data[map i]` and `data[map' i]` exchange
their values for every `i`.

This is the reference implementation of `TensorType.swapSliceSelf`.

todo: this is not a good implementation as it makes a copy of the data. -/
def swapSliceSelf {α} {n : Nat} {r : Rank} {shape : Shape r}
    (data : Vector α n) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (_hmap : map.Injective) (_hmap' : map'.Injective) (_h : Disjoint map.range map'.range) :
    Vector α n :=
  let data' := Layout.map₂ map' map data fun _ _ y => y
  Layout.map₂ map map' data' fun i _ _ =>
    getElem data (map' i : Nat) (by simpa using map'.eval_toScalar_lt i.val i.isLt)


set_option pp.coercions false in
open Classical Fold in
theorem getElem_copySlice {K n m} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m))
    (h : dstMap.Injective) (i : Nat) (hi : i < m) :
    (copySlice src srcMap dst dstMap h)[i]
    =
    if h : i ∈ dstMap.rangeNat then
      getElem src (srcMap (dstMap.rangeNatInv i h) : Nat) (by
        simpa using srcMap.eval_toScalar_lt (dstMap.rangeNatInv i h).val
          (dstMap.rangeNatInv i h).isLt)
    else
      dst[i] := by
  simp [copySlice, Id.run, bind, pure]
  erw[Fold.fold_layout_ext (init := dst) (f := fun i hi _ =>
    getElem src (srcMap i : Nat) (by simpa using srcMap.eval_toScalar_lt i hi))]
  exact h


open Classical in
/-- The entries of `copySliceSelf`: `data[srcMap (dstMap.rangeNatInv j)]` on the range of `dstMap`
and `data[j]` elsewhere. -/
@[simp]
theorem getElem_copySliceSelf {α} {n : Nat} {r : Rank} {shape : Shape r}
    (data : Vector α n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (j : Nat) (hj : j < n) :
    (copySliceSelf data srcMap dstMap hdst h)[j]
    =
    if hi : j ∈ dstMap.rangeNat then
      getElem data (srcMap (dstMap.rangeNatInv j hi) : Nat) (by
        simpa using srcMap.eval_toScalar_lt (dstMap.rangeNatInv j hi).val
          (dstMap.rangeNatInv j hi).isLt)
    else
      data[j] := by
  simpa [copySliceSelf] using
    (Tensor.Layout.getElem_map₂ (layout := dstMap) (layout' := srcMap) (xs := data)
      (f := fun _ _ src => src) hdst h.symm j hj)


open Classical in
/-- The entries of `swapSliceSelf`: the entry at `map i` is `data[map' i]` and the entry at `map' i`
is `data[map i]`; all other entries are unchanged. -/
@[simp]
theorem getElem_swapSliceSelf {α} {n : Nat} {r : Rank} {shape : Shape r}
    (data : Vector α n) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (hmap : map.Injective) (hmap' : map'.Injective) (h : Disjoint map.range map'.range)
    (j : Nat) (hj : j < n) :
    (swapSliceSelf data map map' hmap hmap' h)[j]
    =
    if hk : j ∈ map.rangeNat then
      getElem data (map' (map.rangeNatInv j hk) : Nat) (by
        simpa using map'.eval_toScalar_lt (map.rangeNatInv j hk).val
          (map.rangeNatInv j hk).isLt)
    else if hk : j ∈ map'.rangeNat then
      getElem data (map (map'.rangeNatInv j hk) : Nat) (by
        simpa using map.eval_toScalar_lt (map'.rangeNatInv j hk).val
          (map'.rangeNatInv j hk).isLt)
    else
      data[j] := by
  rw [swapSliceSelf]
  rw [Tensor.Layout.getElem_map₂ (layout := map) (layout' := map')
    (xs := Layout.map₂ map' map data fun _ _ y => y)
    (f := fun i _ _ => getElem data (map' i : Nat) (by
      simpa using map'.eval_toScalar_lt i.val i.isLt)) hmap h j hj]
  by_cases hjmap : j ∈ map.rangeNat
  · simp [hjmap]
  · simp [hjmap]
    rw [Tensor.Layout.getElem_map₂ (layout := map') (layout' := map) (xs := data)
      (f := fun _ _ y => y) hmap' h.symm j hj]
