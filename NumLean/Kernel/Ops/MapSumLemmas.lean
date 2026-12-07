/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.MapSum

/-!
# The sum of an element-wise map on a device: what it computes

The theorems about `mapSumPartials` and `mapSumByLanes` (`Ops/MapSum.lean`), in the namespace `Ops.Lemmas`, proved
in `Ops/Internal/MapSum.lean`, each in every model and on every backend:

* `getElem_mapSumPartials`: the entry `g` is the halving tree over the lanes of the group, every lane the sum of
  the tree at the entries of the layout at its row-major positions;
* `mapSumPartials_eq`, **`mapSumByLanes_eq`**: the partial sums and the sum are those of the gathered tree
  (`sumPartialsByLanes`, `sumByLanes` of `gatherMap k params xs xmap` through the identity layout): the same tensors.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the partial sums of the tree at the loads**: the halving tree over the lanes of the group,
every lane the sum of the tree at the entries of the layout at its row-major positions. -/
theorem getElem_mapSumPartials (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) (g : Fin G) :
    (mapSumPartials G k params xs xmap)[g]
      = Reduce.tree 8 (fun v => MapExpr.laneMapSumF k params (AnyBuf.ofTensor xs).view
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 :=
  Internal.getElem_mapSumPartials G k params xs xmap g

/-- **The partial sums of the tree at the loads are the partial sums of the gathered tree.** -/
theorem mapSumPartials_eq (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) :
    mapSumPartials G k params xs xmap = sumPartialsByLanes G (gatherMap k params xs xmap) (Layout.id h(shape.numel)) :=
  Internal.mapSumPartials_eq G k params xs xmap

/-- **The sum of the tree at the loads is `sumByLanes` of the gathered tree**: the same tensor, in every model and
on every backend. -/
theorem mapSumByLanes_eq (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) :
    mapSumByLanes G k params xs xmap = sumByLanes G (gatherMap k params xs xmap) (Layout.id h(shape.numel)) :=
  Internal.mapSumByLanes_eq G k params xs xmap

end NumLean.KernelLang.Ops.Lemmas
