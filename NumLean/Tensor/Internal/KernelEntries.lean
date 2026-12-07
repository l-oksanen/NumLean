/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Interface.Spec.TensorAlgebraFoldl

/-!
# Entries of the element-wise kernels, for every kernel class

The facts for `Tensor/OperationsLemmas.lean` that the real (`TensorKernelOps`, `Tensor.map`, `mapSum`, …)
and the complex (`ComplexTensorKernelOps`, `Tensor.cmap`, `cmapSum`, …) kernel files both need,
stated without a class: a tensor whose `toVector` is `Vector.tensorMap`/`Vector.tensorZip` has the entries of that
vector (`getElem_of_toVector_eq_tensorMap`, `getElem_of_toVector_eq_tensorZip`), and the sum of the
mapped vector at the identity layout of a reindexed tensor is a left fold over `Fin nI`
(`tensorSum_map_reindex_eq_foldl`).
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open Tensor

/-- A tensor `y` with `y.toVector = Vector.tensorMap f xs.toVector xmap hxmap` has `f xs[idx]` at
the positions of the layout `xmap` and `xs[idx]` elsewhere. -/
theorem Lemmas.getElem_of_toVector_eq_tensorMap {Ks K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] {r : Rank} {n : Nat} {shape : Shape r}
    {f : K → K} {xs y : Tensor K (Fin n)} {xmap : Layout shape h(n)} {hxmap : xmap.Injective}
    (h : y.toVector = Vector.tensorMap f xs.toVector xmap hxmap) (idx : Nat) (hidx : idx < n) :
    y[idx] = open Classical in if _hi : idx ∈ xmap.rangeNat then f xs[idx] else xs[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, h]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorMap (f := f) (xs := xs.toVector) (xmap := xmap)
      (hxmap := hxmap) idx hidx)

/-- A tensor `y` with `y.toVector = Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap` has
`f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]` at the positions of the layout `xmap` and `xs[idx]`
elsewhere. -/
theorem Lemmas.getElem_of_toVector_eq_tensorZip {Ks K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] {r : Rank} {m n : Nat} {shape : Shape r}
    {f : K → K → K} {xs y : Tensor K (Fin n)} {ys : Tensor K (Fin m)}
    {xmap : Layout shape h(n)} {hxmap : xmap.Injective} {ymap : Layout shape h(m)}
    (h : y.toVector = Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap)
    (idx : Nat) (hidx : idx < n) :
    y[idx] = open Classical in
      if hi : idx ∈ xmap.rangeNat then f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
      else xs[idx] := by
  rw [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, h]
  simpa only [Tensor.Lemmas.getElem_nat_eq_getElem_toVector, HTuple.Lemmas.getElem_leaf] using
    (Vector.getElem_tensorZip (f := f) (xs := xs.toVector) (xmap := xmap)
      (hxmap := hxmap) (ys := ys.toVector) (ymap := ymap) idx hidx)

/-- The sum, from `0`, of `f` over the entries of `x` read through `Fin nI` (the layout
`Layout.id h(nI)` of the reindexed tensor) is the left fold over `Fin nI` of `f` of the entries in
the order of `IndexType.fromFin`. -/
theorem Lemmas.tensorSum_map_reindex_eq_foldl {Ks X R I : Type} {nI : Nat} [ArrayType Ks X]
    [HasDefaultFlatRepr X Ks] [IndexType I nI] [Add R] [Zero R] (f : X → R) (x : Tensor X I) :
    Vector.tensorSum ((x.reindex (J := Fin nI) rfl).toVector.map f) (Layout.id h(nI))
    =
    Fin.foldl nI (fun s j => s + f x[(IndexType.fromFin j : I)]) 0 := by
  rw [Vector.tensorSum_id_eq_foldl]
  congr 1
  funext s j
  rw [Fin.getElem_fin, Vector.getElem_map, Tensor.Lemmas.getElem_toVector]
  exact congrArg (s + f ·) (getElem_reindex_to_fin x j)

end NumLean.Tensor
