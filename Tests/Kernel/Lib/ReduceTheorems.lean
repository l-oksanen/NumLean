/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# The reduction is the sum

* `getElem_sumPartials`: **in every model**, the entry `g` of the first launch is the halving tree over the lane
  sums of the group `g` (`Reduce.tree`, `Reduce.laneSum`): on the floats this fixes the bits.
* `sumTwice_eq_sum`: **over `ℝ`**, the two launches of a sum (`sumPartials G`, then `sumPartials 1` on the partial
  sums) give NumLean's `x.sum`.

For every number of groups `G > 0` and every length.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Reduce

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane sums, in every model**: the halving tree over the lane sums of the group. -/
theorem getElem_sumPartials (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) (g : Fin G) :
    (sumPartials G x zero)[g] = Reduce.tree 8 (fun v => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int)
      ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (sumLanes 8) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (sumLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ()) [G] 0
  rw [Reduce.Lemmas.outStores_sum]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- Over `ℝ` the sum of the entries of the partial sums of one group: the sum of the entries. -/
theorem sumPartials_one {G : Nat} (part : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumPartials 1 part zero1)[(0 : Fin 1)] = ∑ g : Fin G, part[g] := by
  rw [getElem_sumPartials 1 part zero1 0, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_laneSum (AnyBuf.ofTensor part).view G (2 ^ 8) (by norm_num) rfl
  rw [Finset.sum_range (fun i => (AnyBuf.ofTensor part).view.get i)] at h
  simp only [AnyBuf.Lemmas.view_ofTensor_get] at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  norm_num

/-- **Over `ℝ` the two launches of a sum are the sum**: NumLean's `x.sum`, for every number of groups and every
length. -/
theorem sumTwice_eq_sum (G : Nat) (hG : 0 < G) {n : Nat} (x : ℝ^[n]) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumPartials 1 (sumPartials G x zero) zero1)[(0 : Fin 1)] = x.sum := by
  rw [sumPartials_one, Tensor.Lemmas.sum_eq_sum]
  simp only [getElem_sumPartials]
  rw [← Finset.sum_range (fun g => Reduce.tree 8 (fun v => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int)
    ((G * 2 ^ 8 : Nat) : Int) ((g : Int) * 2 ^ 8 + (v : Int))) 8 0),
    Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int) ((G * 2 ^ 8 : Nat) : Int) p) G,
    Reduce.Lemmas.sum_laneSum (AnyBuf.ofTensor x).view n (G * 2 ^ 8) (by positivity) rfl,
    Finset.sum_range (fun i => (AnyBuf.ofTensor x).view.get i)]
  simp only [AnyBuf.Lemmas.view_ofTensor_get]

/--
info: 'NumLean.Tests.KernelLang.Reduce.sumTwice_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms sumTwice_eq_sum

end NumLean.Tests.KernelLang.Reduce
