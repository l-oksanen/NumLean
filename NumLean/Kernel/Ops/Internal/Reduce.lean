module

public import NumLean.Kernel.Lib.ReduceLemmas
public import NumLean.Kernel.Lib.ReduceNLemmas
public import NumLean.Kernel.Lib.ReduceRealLemmas
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# The sum through NumLean's layouts of any rank: the proofs

The theorems about `sumPartialsR` and `sumR` (`Ops/Reduce.lean`) and about the launches `sumPartials`,
`dotPartials` of `Lib/ReduceRun.lean`, in the namespace `Ops.Lemmas`; `Ops/ReduceLemmas.lean` lists the ones to use.

* `getElem_sumPartials`, `getElem_dotPartials`: in every model, the entry `g` of the lane sums (lane dot products)
  is the halving tree over the lanes of the group `g`;
* `getElem_sumPartialsR`: the same for the lane sums of a layout (`Reduce.laneSumF`);
* `read_pos` (with `Axes.Lemmas.posZ_ints1`): the entry a lane reads for the row-major position `e` is
  `xs[xmap (fromFin e)]`;
* `sumPartials_one'`: over `ℝ` the sum by one group of the partial sums is their sum;
* `sumR_eq_tensorSum`: over `ℝ`, `sumR` is NumLean's `tensorSum`, for every number of groups `G > 0`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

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


variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane sums of a layout, in every model**: the halving tree over the lane sums of the
group. -/
theorem getElem_sumPartialsR (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) (g : Fin G) :
    (sumPartialsR G xs xmap zero)[g] = Reduce.tree 8 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (sumLanesN 8 (Layout.dims1 xmap).length) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (sumLanesN 8 (Layout.dims1 xmap).length).outStores _ ((AnyBuf.ofTensor xs).view, ()) [G] 0
  rw [Reduce.Lemmas.outStores_sumN]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

omit [KernelOps R] in
/-- The entry a lane reads for the row-major position `e`: the entry of `xs` the layout sends `fromFin e` to. -/
theorem read_pos {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (e : Nat) (he : e < shape.numel) :
    (AnyBuf.ofTensor xs).view.read (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (e : Int))
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
          (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt) := by
  rw [Axes.Lemmas.posZ_ints1 xmap e he]
  exact AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
    (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt⟩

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

/-- **Over `ℝ`, `sumR` is NumLean's `tensorSum`**, for layouts of any shape and every number of groups. -/
theorem sumR_eq_tensorSum {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    (G : Nat) (hG : 0 < G) {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumR G xs xmap zero zero1)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  unfold sumR
  rw [sumPartials_one']
  simp only [getElem_sumPartialsR]
  rw [← Finset.sum_range (fun g => Reduce.tree 8 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((G * 2 ^ 8 : Nat) : Int) ((g : Int) * 2 ^ 8 + (v : Int))) 8 0),
    Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((G * 2 ^ 8 : Nat) : Int) p) G,
    Reduce.Lemmas.sum_laneSumF _ _ shape.numel (G * 2 ^ 8) (by positivity),
    Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (i : Int)))]
  rw [Finset.sum_congr rfl fun (i : Fin shape.numel) _ => read_pos xs xmap i.val i.isLt]
  rw [TensorRingOps.tensorSum_eq_sum]
  exact FinHTuple.Lemmas.sum_fromFin shape
    (fun t => xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt))

end NumLean.KernelLang.Ops.Lemmas
