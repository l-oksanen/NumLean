/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.ReduceLemmas
public import NumLean.Kernel.Lib.Reduce.RealLemmas
public import NumLean.Kernel.Lib.Reduce.Run
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# The sum on tensors: the entries of the launches

The theorems about the launch `sumPartials` of `Lib/Reduce/Run.lean`, in the namespace `Reduce.Internal`;
`Lib/Reduce/RunLemmas.lean` lists them.

* `getElem_sumPartials`: in every model, the entry `g` of the lane sums is the halving tree over the lanes of the
  group `g`;
* `sumPartials_one'`: over `ℝ` the sum by one group of the partial sums is their sum.
-/

@[expose] public section

namespace NumLean.KernelLang.Reduce.Internal

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane sums, in every model**: the halving tree over the lane sums of the group. -/
theorem getElem_sumPartials (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) (g : Fin G) :
    (sumPartials G x zero)[g] = Reduce.tree 8 (fun v => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int)
      ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (sumLanes 8) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (sumLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ()) [G] 0
  rw [Reduce.Internal.outStores_sum]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- Over `ℝ` the sum by one group of the partial sums is their sum, for every storage of the tensors. -/
theorem sumPartials_one' {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] {G : Nat} (part : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumPartials 1 part zero1)[(0 : Fin 1)] = ∑ g : Fin G, part[g] := by
  rw [getElem_sumPartials 1 part zero1 0, Reduce.Internal.tree_eq_sum]
  have h := Reduce.Internal.sum_laneSum (AnyBuf.ofTensor part).view G (2 ^ 8) (by norm_num) rfl
  rw [Finset.sum_range (fun i => (AnyBuf.ofTensor part).view.get i)] at h
  simp only [AnyBuf.Lemmas.view_ofTensor_get] at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  norm_num

end NumLean.KernelLang.Reduce.Internal
