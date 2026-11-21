module

public import NumLean.Kernel.Lib.ReduceLemmas
public import NumLean.Kernel.Lib.ReduceRealLemmas
public import NumLean.Kernel.Lib.ReduceRun
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.TensorLemmas

/-!
# The sum and the dot product on tensors: the entries of the launches

The theorems about the launches `sumPartials` and `dotPartials` of `Lib/ReduceRun.lean`, in the namespace `Lemmas`;
`Lib/ReduceRunLemmas.lean` lists them.

* `getElem_sumPartials`, `getElem_dotPartials`: in every model, the entry `g` of the lane sums (lane dot products)
  is the halving tree over the lanes of the group `g`;
* `sumPartials_one'`: over `ℝ` the sum by one group of the partial sums is their sum.
-/

@[expose] public section

namespace NumLean.KernelLang.Lemmas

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
  rw [Reduce.Lemmas.outStores_sum]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **The entries of the lane dot products, in every model.** -/
theorem getElem_dotPartials (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) (g : Fin G) :
    (dotPartials G x y zero)[g] = Reduce.tree 8 (fun v => Reduce.laneDot (AnyBuf.ofTensor x).view
      (AnyBuf.ofTensor y).view (n : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (dotLanes 8) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (dotLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())) [G] 0
  rw [Reduce.Lemmas.outStores_dot]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- Over `ℝ` the sum by one group of the partial sums is their sum, for every storage of the tensors. -/
theorem sumPartials_one' {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] {G : Nat} (part : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumPartials 1 part zero1)[(0 : Fin 1)] = ∑ g : Fin G, part[g] := by
  rw [getElem_sumPartials 1 part zero1 0, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_laneSum (AnyBuf.ofTensor part).view G (2 ^ 8) (by norm_num) rfl
  rw [Finset.sum_range (fun i => (AnyBuf.ofTensor part).view.get i)] at h
  simp only [AnyBuf.Lemmas.view_ofTensor_get] at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  norm_num

end NumLean.KernelLang.Lemmas
