module

public import NumLean

/-!
# The reductions are the sum and the dot product

* `getElem_sumPartials`, `getElem_dotPartials`: **in every model**, the entry `g` of the first launch is the
  halving tree over the lane values of the group `g` (`Reduce.tree`, `Reduce.laneSum`, `Reduce.laneDot`): on the
  floats this fixes the bits.
* `sumT_eq_sum`: **over `ℝ`**, the two launches of `sumT` give NumLean's `x.sum`;
  `dotT_eq_sum`: the two launches of `dotT` give `∑ i, x[i] * y[i]`.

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

/-- **The entries of the lane dot products, in every model.** -/
theorem getElem_dotPartials (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) (g : Fin G) :
    (dotPartials G x y zero)[g] = Reduce.tree 8 (fun v => Reduce.laneDot (AnyBuf.ofTensor x).view
      (AnyBuf.ofTensor y).view (n : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (dotLanes 8) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (dotLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())) [G] 0
  rw [Reduce.Lemmas.outStores_dot]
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

/-- **Over `ℝ` the two launches of `sumT` are the sum**: NumLean's `x.sum`, for every number of groups and every
length. -/
theorem sumT_eq_sum (G : Nat) (hG : 0 < G) {n : Nat} (x : ℝ^[n]) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumT G x zero zero1)[(0 : Fin 1)] = x.sum := by
  unfold sumT
  rw [sumPartials_one, Tensor.Lemmas.sum_eq_sum]
  simp only [getElem_sumPartials]
  rw [← Finset.sum_range (fun g => Reduce.tree 8 (fun v => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int)
    ((G * 2 ^ 8 : Nat) : Int) ((g : Int) * 2 ^ 8 + (v : Int))) 8 0),
    Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int) ((G * 2 ^ 8 : Nat) : Int) p) G,
    Reduce.Lemmas.sum_laneSum (AnyBuf.ofTensor x).view n (G * 2 ^ 8) (by positivity) rfl,
    Finset.sum_range (fun i => (AnyBuf.ofTensor x).view.get i)]
  simp only [AnyBuf.Lemmas.view_ofTensor_get]

/-- **Over `ℝ` the two launches of `dotT` are the dot product.** -/
theorem dotT_eq_sum (G : Nat) (hG : 0 < G) {n : Nat} (x y : ℝ^[n]) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (dotT G x y zero zero1)[(0 : Fin 1)] = ∑ i : Fin n, x[i] * y[i] := by
  unfold dotT
  rw [sumPartials_one]
  simp only [getElem_dotPartials]
  rw [← Finset.sum_range (fun g => Reduce.tree 8 (fun v => Reduce.laneDot (AnyBuf.ofTensor x).view
    (AnyBuf.ofTensor y).view (n : Int) ((G * 2 ^ 8 : Nat) : Int) ((g : Int) * 2 ^ 8 + (v : Int))) 8 0),
    Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneDot (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view (n : Int)
      ((G * 2 ^ 8 : Nat) : Int) p) G,
    Reduce.Lemmas.sum_laneDot (AnyBuf.ofTensor x).view (AnyBuf.ofTensor y).view n (G * 2 ^ 8) (by positivity) rfl rfl,
    Finset.sum_range (fun i => (AnyBuf.ofTensor x).view.get i * (AnyBuf.ofTensor y).view.get i)]
  simp only [AnyBuf.Lemmas.view_ofTensor_get]

/--
info: 'NumLean.Tests.KernelLang.Reduce.sumT_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms sumT_eq_sum

/--
info: 'NumLean.Tests.KernelLang.Reduce.dotT_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms dotT_eq_sum

end NumLean.Tests.KernelLang.Reduce
