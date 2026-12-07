/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.MapSum
public import NumLean.Kernel.Ops.Internal.MapReduce
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Ops.Internal.Gemv

/-!
# The sum of an element-wise map on a device: it is the device's sum of the gather

The proofs of the theorems of `Ops/MapSumLemmas.lean`: the entries of `mapSumPartials` (the halving trees over the
lanes of the tree at the loads, `getElem_mapSumPartials`), the lane of the tree at the loads is the lane of the
gathered tensor read through the identity layout (`MapExpr.Lemmas.laneMapSumF_eq`, with `read_pos` and
`getElem_gatherMap`), so the partial sums are those of `sumPartialsByLanes` of the gather (`mapSumPartials_eq`) and the
sum is `sumByLanes` of the gather (`mapSumByLanes_eq`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the partial sums of the tree at the loads, in every model**: the halving tree over the lanes
of the group, every lane the sum of the tree at the entries of the layout at its row-major positions. -/
theorem getElem_mapSumPartials (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) (g : Fin G) :
    (mapSumPartials G k params xs xmap)[g]
      = Reduce.tree 8 (fun v => MapExpr.laneMapSumF k params (AnyBuf.ofTensor xs).view
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  unfold mapSumPartials
  refine Kernel.Lemmas.getElem_runNew_of_store (k.sumLanesN 8 (Layout.dims1 xmap).length) _ _ _ _ _ g.val _
    g.isLt ?_
  show _ ∈ (k.sumLanesN 8 (Layout.dims1 xmap).length).outStores
    (k.sumParams (Layout.dims1 xmap).length (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) (Layout.ints1 xmap) params)
    ((AnyBuf.ofTensor xs).view, ()) [G] 0
  rw [MapExpr.Lemmas.outStores_sumLanesN]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- The gathered tensor, read where the lanes of the identity layout read it, is the tree at the entry of the
layout. -/
theorem read_gatherMap_pos {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (e : Nat) (he : e < shape.numel) :
    (AnyBuf.ofTensor (gatherMap k params xs xmap)).view.read
        (Axes.posZ (Layout.ints1 (Layout.id h(shape.numel))) (Layout.dims1 (Layout.id h(shape.numel))).length 0
          (2 * (Layout.dims1 (Layout.id h(shape.numel))).length) (e : Int))
      = k.eval (fun _ => (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (e : Int)))
          params := by
  rw [read_pos (gatherMap k params xs xmap) (Layout.id h(shape.numel)) e he, read_pos xs xmap e he]
  show (gatherMap k params xs xmap).atLayout (Layout.id h(shape.numel)) (FinHTuple.ofFin ⟨e, he⟩)
    = k.eval (fun _ => xs.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩)) params
  rw [Tensor.Lemmas.atLayout_id_ofFin]
  exact getElem_gatherMap k params xs xmap ⟨e, he⟩

/-- **The partial sums of the tree at the loads are the partial sums of the gathered tree**, in every model: the
same additions in the same order. -/
theorem mapSumPartials_eq (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) :
    mapSumPartials G k params xs xmap = sumPartialsByLanes G (gatherMap k params xs xmap) (Layout.id h(shape.numel)) := by
  refine Tensor.Lemmas.ext fun g => ?_
  rw [getElem_mapSumPartials, sumPartialsByLanes_eq G _ _ (Tensor.replicate 0), getElem_sumPartialsRef]
  refine tree_congrD 8 fun v hv8 => ?_
  have hv : ((g.val : Int) * 2 ^ 8 + (v : Int)) = ((g.val * 2 ^ 8 + v : Nat) : Int) := by push_cast; ring
  rw [hv]
  have hp : g.val * 2 ^ 8 + v < G * 2 ^ 8 := by
    have := g.isLt
    calc g.val * 2 ^ 8 + v < g.val * 2 ^ 8 + 2 ^ 8 := by omega
      _ = (g.val + 1) * 2 ^ 8 := by ring
      _ ≤ G * 2 ^ 8 := Nat.mul_le_mul_right _ this
  exact MapExpr.Lemmas.laneMapSumF_eq k params _ _ _ _ shape.numel (G * 2 ^ 8) _ hp
    (fun e he => (read_gatherMap_pos k params xs xmap e he))

/-- **The sum of the tree at the loads is `sumByLanes` of the gathered tree**, in every model. -/
theorem mapSumByLanes_eq (G : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) :
    mapSumByLanes G k params xs xmap = sumByLanes G (gatherMap k params xs xmap) (Layout.id h(shape.numel)) := by
  unfold mapSumByLanes sumByLanes
  split
  · exact mapSumPartials_eq 1 k params xs xmap
  · rw [mapSumPartials_eq]

end NumLean.KernelLang.Ops.Internal
