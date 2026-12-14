/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.MapSumLemmas
public import NumLean.Kernel.Ops.MapReduce
public import NumLean.Kernel.Ops.Reduce

/-!
# The sum of an element-wise map by lanes: `mapSumByLanes`

* `mapSumPartials G k params xs xmap`: **the partial sums of the tree `k` at the entries of a layout over `G`
  groups of `256` lanes, into a fresh output**: one launch of `MapExpr.sumLanesN k 8` on the normalised axes of
  the layout, the tree evaluated where a lane loads its entry;
* `mapSumByLanes G k params xs xmap`: **the sum of the tree at the entries of a layout**: for one group that
  launch alone, else the partial sums and their sum by one group (`sumPartialsNew`), as `sumByLanes`.

**It is `sumByLanes` of the gathered tree** (`Ops.Lemmas.mapSumByLanes_eq`: the same tensor, in every model): the
lanes add the same values in the same order as the lanes of `sumByLanes G (gatherMap k params xs xmap) (Layout.id _)`,
without the fresh tensor of the gather. A device that computes `tensorMapSum` as the device's sum of the gather
(NumLeanOpenCL) runs this, with the same value.

The kernel object is the one of a table built once (`MapExpr.sumLanesFamCached`). The theorems are in
`Ops/MapSumLemmas.lean`, proved in `Ops/Internal/MapSum.lean`. There are no theorems here.

No compiled counterpart on the host: a device backend runs it.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The partial sums of the tree `k` at the entries of a layout over `G` groups of `256` lanes, into a fresh
output**: every group stores its entry. -/
@[inline, jit_unfold] def mapSumPartials (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) : R^[G] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  let l := Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0)
  (Kernel.built (k.sumLanesN 8 d.length) (k.sumLanesFamCached d.length) (LazyCached.Lemmas.get_table _ _ _)).runNew
    (k.sumParams d.length (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) (fun j => l.getD j 0) params)
    (AnyBuf.ofTensor xs, ()) [G] G (MapExpr.Lemmas.sumLanesN_independent k _ _ _ _ params 8 _ G G)

/-- **The sum of the tree `k` at the entries of a layout of any shape**, into fresh outputs: one launch for one
group; else the partial sums of `G` groups, then their sum by one group. The result is the entry `0`. It is
`sumByLanes G (gatherMap k params xs xmap) (Layout.id _)` (`Ops.Lemmas.mapSumByLanes_eq`). -/
@[inline, jit_unfold] def mapSumByLanes (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  if G = 1 then mapSumPartials 1 k params xs xmap else sumPartialsNew 1 (mapSumPartials G k params xs xmap)

end NumLean.KernelLang.Ops
