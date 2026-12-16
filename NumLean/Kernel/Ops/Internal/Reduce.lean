/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.ReduceLemmas
public import NumLean.Kernel.Lib.Reduce.LanesLemmas
public import NumLean.Kernel.Lib.Reduce.RealLemmas
public import NumLean.Kernel.Lib.Reduce.RunLemmas
public import NumLean.Kernel.Lib.Reduce.ChunkLemmas
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# The sum and the dot product: the proofs

The proofs of the theorems of `Ops/ReduceLemmas.lean`, in the namespace `Ops.Internal`, and the forms `…Ref` they
go through. A form `…Ref` is not an operation that a structure calls: it has the tensors of zeros as extra
arguments, so that a proof can rewrite a launch.

* `Ops.sumPartialsRef G xs xmap zero`, `Ops.sumRef G xs xmap zero zero1`, `Ops.dotPartialsRef`, `Ops.dotRef`:
  **the forms `…Ref` of the reductions by lanes**: the launches into given tensors of zeros, on the integers named
  by the functions of the layouts, and always two launches;
* `getElem_sumPartialsRef`, `getElem_dotPartialsRef`: in every model, the entry `g` of the first launch is the
  halving tree over the lane sums of the group `g` (`Reduce.laneSumF`, `Reduce.laneDotF`); `read_pos`, `dot_posX`,
  `dot_posY`: the entries a lane reads for the row-major position `e` are those the layouts send `fromFin e` to;
  `sumRef_eq_tensorSum`, `dotRef_eq_tensorDot`: over `ℝ` they are NumLean's, for every number of groups `G > 0`;
* `sumPartialsByLanes_eq`, `dotPartialsByLanes_eq`: the launches into fresh outputs are the launches `…Ref` for
  any tensor of zeros; `sumByLanes_one`, `dotByLanes_one`: with one group `sumByLanes` and `dotByLanes` are that one
  launch, whose value is the halving tree over the `2 ^ 8` lanes of all the entries
  (`getElem_sumPartialsRef_one`, `getElem_dotPartialsRef_one`); `sumByLanes_eq_sumRef`, `dotByLanes_eq_dotRef`:
  with another number of groups they are `sumRef`, `dotRef` (with one group the second launch of `sumRef` would add
  the one partial sum to `255` zeros: not bit for bit the same in every model, an addition of a zero may change the
  sign of a zero); `sumByLanes_eq_tensorSum`, `dotByLanes_eq_tensorDot`;
* `getElem_sumByChunks`, `getElem_dotByChunks`: in every model the result is the halving tree over the `16` lane
  values; `sumByChunks_eq_tensorSum`, `dotByChunks_eq_tensorDot`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The partial sums of the entries of a layout over `G` groups of `256` lanes, into `zero`. -/
@[jit_unfold]
def sumPartialsRef (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) : R^[G] :=
  (sumLanesN8 (Layout.dims1 xmap).length).run ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
    (AnyBuf.ofTensor xs, ()) [G] zero (Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- **The sum of the entries of a layout of any shape**: what NumLean's `tensorSum` takes. The partial sums of `G`
groups, then their sum by one group; `zero` and `zero1` are tensors of zeros the launches store into. -/
@[jit_unfold]
def sumRef (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials 1 (sumPartialsRef G xs xmap zero) zero1

/-- The partial dot products of the entries of two layouts over `G` groups of `256` lanes, into `zero`. -/
@[jit_unfold]
def dotPartialsRef (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) : R^[G] :=
  (dotLanesN8 (Layout.dims2 xmap ymap).length).run
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] zero (Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- **The dot product of the entries of two layouts of any shape**: what NumLean's `tensorDot` takes. The partial
products of `G` groups, then their sum by one group. -/
@[jit_unfold]
def dotRef (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials 1 (dotPartialsRef G xs xmap ys ymap zero) zero1

end NumLean.KernelLang.Ops

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

variable {q : Rank} {shape : Shape q}

/-! ### By lanes: the forms `…Ref` -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane sums of a layout, in every model**: the halving tree over the lane sums of the
group. -/
theorem getElem_sumPartialsRef (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) (g : Fin G) :
    (sumPartialsRef G xs xmap zero)[g] = Reduce.tree 8 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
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

/-- **Over `ℝ`, `sumRef` is NumLean's `tensorSum`**, for layouts of any shape and every number of groups. -/
theorem sumRef_eq_tensorSum {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    (G : Nat) (hG : 0 < G) {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumRef G xs xmap zero zero1)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  unfold sumRef
  rw [Reduce.Lemmas.sumPartials_one']
  simp only [getElem_sumPartialsRef]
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

/-- The position `dotLanesN` computes in the layout of `x` for the row-major position `e`. -/
theorem dot_posX {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (e : Nat) (he : e < shape.numel) :
    Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (e : Int)
      = (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Axes.Lemmas.posZ_axesInts (Layout.dims2 xmap ymap) [] (Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1)
    (Layout.offZ xmap) (Axes.strides (Layout.axes2 xmap ymap) 0) (by simp [Axes.strides, Layout.dims2]) e
  rw [List.length_nil, Nat.add_zero] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 0 (by simp)
    (Axes.Lemmas.length_strsZ xmap) e (by rw [← HTuple.Lemmas.numel_eq_prod]; exact he)
  exact h.trans (congrArg (Layout.offZ xmap + ·) hd)

/-- The position `dotLanesN` computes in the layout of `y` for the row-major position `e`. -/
theorem dot_posY {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (e : Nat) (he : e < shape.numel) :
    Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (e : Int)
      = (((ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Axes.Lemmas.posZ_axesInts (Layout.dims2 xmap ymap) (Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0) []
    (Layout.offZ ymap) (Axes.strides (Layout.axes2 xmap ymap) 1) (by simp [Axes.strides, Layout.dims2]) e
  rw [List.append_nil] at h
  have el : 2 * (Layout.dims2 xmap ymap).length + (Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0).length
      = 3 * (Layout.dims2 xmap ymap).length + 1 := by
    simp [Axes.strides, Layout.dims2]; omega
  rw [el] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 1 (by simp)
    (Axes.Lemmas.length_strsZ ymap) e (by rw [← HTuple.Lemmas.numel_eq_prod]; exact he)
  exact h.trans (congrArg (Layout.offZ ymap + ·) hd)

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane dot products of two layouts, in every model**: the halving tree over the lane dot
products of the group. -/
theorem getElem_dotPartialsRef (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (g : Fin G) :
    (dotPartialsRef G xs xmap ys ymap zero)[g]
      = Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (dotLanesN 8 (Layout.dims2 xmap ymap).length) _ _ _ _ _ g.val _ g.isLt ?_
  show _ ∈ (dotLanesN 8 (Layout.dims2 xmap ymap).length).outStores _
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) [G] 0
  rw [Reduce.Lemmas.outStores_dotN]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ`, `dotRef` is NumLean's `tensorDot`**, for layouts of any shape and every number of groups (`star` is
the identity on a real scalar). -/
theorem dotRef_eq_tensorDot {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] (hstar : ∀ x : ℝ, star x = x)
    (G : Nat) (hG : 0 < G) {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m])
    (ymap : Layout shape h(m)) (zero : ℝ^[G]) (zero1 : ℝ^[1]) :
    (dotRef G xs xmap ys ymap zero zero1)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  unfold dotRef
  rw [Reduce.Lemmas.sumPartials_one']
  simp only [getElem_dotPartialsRef]
  rw [← Finset.sum_range (fun g => Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view
      (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
      (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g : Int) * 2 ^ 8 + (v : Int))) 8 0),
    Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
      (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) p) G,
    Reduce.Lemmas.sum_laneDotF _ _ _ _ shape.numel (G * 2 ^ 8) (by positivity),
    Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (i : Int)) *
      (AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (i : Int)))]
  have hterm : ∀ i : Fin shape.numel,
      (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (i.val : Int)) *
        (AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (i.val : Int))
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) *
          ys[ymap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) := by
    intro i
    rw [dot_posX xmap ymap i.val i.isLt, dot_posY xmap ymap i.val i.isLt]
    exact congrArg₂ (· * ·)
      (AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
      (AnyBuf.Lemmas.read_ofTensor ys ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
  rw [Finset.sum_congr rfl fun i _ => hterm i, TensorRingOps.tensorDot_eq_sum]
  simp only [hstar]
  exact FinHTuple.Lemmas.sum_fromFin shape (fun t =>
    xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt) *
      ys[ymap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ t.isLt))

/-! ### By lanes -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- A launch into a fresh output on equal parameters. -/
theorem runNew_congrD (k : Kernel) {p p' : Env R k.sig.params} (hp : p = p') (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent p (Ins.views k.sig.bufs ins) gdims m)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew p ins gdims m h = k.runNew p' ins gdims m h' := by
  subst hp
  rfl

/-- **The partial sums do not depend on the tensor they are stored into**: `sumPartialsRef` is the launch into a
fresh output. -/
theorem sumPartialsByLanes_eq (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) :
    sumPartialsByLanes G xs xmap = sumPartialsRef G xs xmap zero := by
  have h1 : sumPartialsRef G xs xmap zero
      = (sumLanesN 8 (Layout.dims1 xmap).length).runNew
          ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
          (AnyBuf.ofTensor xs, ()) [G] G (Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G) := by
    refine Kernel.Lemmas.run_eq_runNew_of_covers (sumLanesN 8 (Layout.dims1 xmap).length) _ _ _ _ _ fun g => ?_
    constructor
    show _ ∈ (sumLanesN 8 (Layout.dims1 xmap).length).outStores _ ((AnyBuf.ofTensor xs).view, ()) [G] 0
    rw [Reduce.Lemmas.outStores_sumN]
    exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  rw [h1]
  unfold sumPartialsByLanes sumPartialsByLanesWith
  exact runNew_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, Layout.Lemmas.ints1List_ints1]; rfl) _ _ _ _ _

/-- **The partial dot products do not depend on the tensor they are stored into**: `dotPartialsRef` is the launch
into a fresh output. -/
theorem dotPartialsByLanes_eq (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) :
    dotPartialsByLanes G xs xmap ys ymap = dotPartialsRef G xs xmap ys ymap zero := by
  have h1 : dotPartialsRef G xs xmap ys ymap zero
      = (dotLanesN 8 (Layout.dims2 xmap ymap).length).runNew
          ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
          (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] G
          (Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G) := by
    refine Kernel.Lemmas.run_eq_runNew_of_covers (dotLanesN 8 (Layout.dims2 xmap ymap).length) _ _ _ _ _ fun g => ?_
    constructor
    show _ ∈ (dotLanesN 8 (Layout.dims2 xmap ymap).length).outStores _
      ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) [G] 0
    rw [Reduce.Lemmas.outStores_dotN]
    exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  rw [h1]
  unfold dotPartialsByLanes dotPartialsByLanesWith
  exact runNew_congrD _ (by rw [KernelLang.Lemmas.ofList_eq]; rfl) _ _ _ _ _

/-- **`sumByLanes` with one group is the first launch of `sumRef`** with one group, for any tensor of zeros. -/
theorem sumByLanes_one {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[1]) :
    sumByLanes 1 xs xmap = sumPartialsRef 1 xs xmap zero := by
  unfold sumByLanes
  simp only [↓reduceIte]
  exact sumPartialsByLanes_eq 1 xs xmap zero

/-- **`sumByLanes` with a number of groups other than one is `sumRef`**, for any tensors of zeros. -/
theorem sumByLanes_eq_sumRef (G : Nat) (hG : G ≠ 1) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (zero1 : R^[1]) : sumByLanes G xs xmap = sumRef G xs xmap zero zero1 := by
  unfold sumByLanes sumRef
  simp only [hG, ↓reduceIte]
  rw [sumPartialsByLanes_eq G xs xmap zero, KernelLang.Reduce.Lemmas.sumPartials_eq_new]

/-- **`dotByLanes` with one group is the first launch of `dotRef`** with one group, for any tensor of zeros. -/
theorem dotByLanes_one {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (zero : R^[1]) : dotByLanes 1 xs xmap ys ymap = dotPartialsRef 1 xs xmap ys ymap zero := by
  unfold dotByLanes
  simp only [↓reduceIte]
  exact dotPartialsByLanes_eq 1 xs xmap ys ymap zero

/-- **`dotByLanes` with a number of groups other than one is `dotRef`**, for any tensors of zeros. -/
theorem dotByLanes_eq_dotRef (G : Nat) (hG : G ≠ 1) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) :
    dotByLanes G xs xmap ys ymap = dotRef G xs xmap ys ymap zero zero1 := by
  unfold dotByLanes dotRef
  simp only [hG, ↓reduceIte]
  rw [dotPartialsByLanes_eq G xs xmap ys ymap zero, KernelLang.Reduce.Lemmas.sumPartials_eq_new]

/-- **The value of the one group of the sum, in every model**: the halving tree over the `2 ^ 8` lanes
`v, v + 2 ^ 8, …` of all the entries. -/
theorem getElem_sumPartialsRef_one {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[1]) :
    (sumPartialsRef 1 xs xmap zero)[(0 : Fin 1)] = Reduce.tree 8 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0 := by
  rw [getElem_sumPartialsRef]
  have e1 : (((1 * 2 ^ 8 : ℕ)) : Int) = ((2 ^ 8 : ℕ) : Int) := by norm_num
  have e2 : ∀ v : ℕ, (((0 : Fin 1).val : Int)) * 2 ^ 8 + (v : Int) = (v : Int) := fun v => by simp
  simp only [e1, e2]

/-- **The value of the one group of the dot product, in every model**: the halving tree over the `2 ^ 8` lanes
of all the entries. -/
theorem getElem_dotPartialsRef_one {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[1]) :
    (dotPartialsRef 1 xs xmap ys ymap zero)[(0 : Fin 1)]
      = Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
          (shape.numel : Int) ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0 := by
  rw [getElem_dotPartialsRef]
  have e1 : (((1 * 2 ^ 8 : ℕ)) : Int) = ((2 ^ 8 : ℕ) : Int) := by norm_num
  have e2 : ∀ v : ℕ, (((0 : Fin 1).val : Int)) * 2 ^ 8 + (v : Int) = (v : Int) := fun v => by simp
  simp only [e1, e2]

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- Over `ℝ`, the value of the one group of the sum is NumLean's `tensorSum`. -/
theorem sumPartialsRef_one_eq_tensorSum {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (zero : ℝ^[1]) :
    (sumPartialsRef 1 xs xmap zero)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  rw [getElem_sumPartialsRef_one]
  have hg := Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((2 ^ 8 : Nat) : Int) p) 1
  rw [Finset.sum_range_one] at hg
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.one_mul] at hg
  rw [hg, Reduce.Lemmas.sum_laneSumF _ _ shape.numel (2 ^ 8) (by positivity),
    Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (i : Int)))]
  rw [Finset.sum_congr rfl fun (i : Fin shape.numel) _ => read_pos xs xmap i.val i.isLt]
  rw [TensorRingOps.tensorSum_eq_sum]
  exact FinHTuple.Lemmas.sum_fromFin shape
    (fun t => xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt))

/-- **Over `ℝ`, `sumByLanes` is NumLean's `tensorSum`**, for layouts of any shape and every number of groups. -/
theorem sumByLanes_eq_tensorSum (G : Nat) (hG : 0 < G) {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) :
    (sumByLanes G xs xmap)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  by_cases h1 : G = 1
  · subst h1
    rw [sumByLanes_one xs xmap (Tensor.replicate 0)]
    exact sumPartialsRef_one_eq_tensorSum xs xmap _
  · rw [sumByLanes_eq_sumRef G h1 xs xmap (Tensor.replicate 0) (Tensor.replicate 0)]
    exact sumRef_eq_tensorSum G hG xs xmap _ _

/-- Over `ℝ`, the value of the one group of the dot product is NumLean's `tensorDot`. -/
theorem dotPartialsRef_one_eq_tensorDot (hstar : ∀ x : ℝ, star x = x) {n m : Nat} (xs : ℝ^[n])
    (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) (zero : ℝ^[1]) :
    (dotPartialsRef 1 xs xmap ys ymap zero)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  rw [getElem_dotPartialsRef_one]
  have hg := Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
      (shape.numel : Int) ((2 ^ 8 : Nat) : Int) p) 1
  rw [Finset.sum_range_one] at hg
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.one_mul] at hg
  rw [hg, Reduce.Lemmas.sum_laneDotF _ _ _ _ shape.numel (2 ^ 8) (by positivity),
    Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (i : Int)) *
      (AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (i : Int)))]
  have hterm : ∀ i : Fin shape.numel,
      (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (i.val : Int)) *
        (AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (i.val : Int))
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) *
          ys[ymap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) := by
    intro i
    rw [dot_posX xmap ymap i.val i.isLt, dot_posY xmap ymap i.val i.isLt]
    exact congrArg₂ (· * ·)
      (AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
      (AnyBuf.Lemmas.read_ofTensor ys ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
  rw [Finset.sum_congr rfl fun i _ => hterm i, TensorRingOps.tensorDot_eq_sum]
  simp only [hstar]
  exact FinHTuple.Lemmas.sum_fromFin shape (fun t =>
    xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt) *
      ys[ymap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ t.isLt))

/-- **Over `ℝ`, `dotByLanes` is NumLean's `tensorDot`**, for layouts of any shape and every number of groups (`star`
is the identity on a real scalar). -/
theorem dotByLanes_eq_tensorDot (hstar : ∀ x : ℝ, star x = x) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : ℝ^[n])
    (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) :
    (dotByLanes G xs xmap ys ymap)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  by_cases h1 : G = 1
  · subst h1
    rw [dotByLanes_one xs xmap ys ymap (Tensor.replicate 0)]
    exact dotPartialsRef_one_eq_tensorDot hstar xs xmap ys ymap _
  · rw [dotByLanes_eq_dotRef G h1 xs xmap ys ymap (Tensor.replicate 0) (Tensor.replicate 0)]
    exact dotRef_eq_tensorDot hstar G hG xs xmap ys ymap _ _

end Real

/-! ### By chunks -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The sum in the order of the host, in every model**: the halving tree over the `16` lane sums; the lane `v`
adds the entries of the layout at the row-major positions `v, v + 16, …`, from `0`. -/
theorem getElem_sumByChunks {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    (sumByChunks xs xmap)[(0 : Fin 1)] = Reduce.tree 4 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
      (shape.numel : Int) (2 ^ 4) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (sumChunkN 4 (Layout.dims1 xmap).length) _ _ _ _ _ 0 _ (by omega) ?_
  show _ ∈ (sumChunkN 4 (Layout.dims1 xmap).length).outStores _ ((AnyBuf.ofTensor xs).view, ()) [1] 0
  rw [Reduce.Lemmas.outStores_sumChunkN]
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **The dot product in the order of the host, in every model**: the halving tree over the `16` lane dot
products; the lane `v` adds the products of the entries of the two layouts at the row-major positions
`v, v + 16, …`, each by one fused multiply-add, from `0`. -/
theorem getElem_dotByChunks {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    (dotByChunks xs xmap ys ymap)[(0 : Fin 1)]
      = Reduce.tree 4 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
          (shape.numel : Int) (2 ^ 4) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (dotChunkN 4 (Layout.dims2 xmap ymap).length) _ _ _ _ _ 0 _ (by omega) ?_
  show _ ∈ (dotChunkN 4 (Layout.dims2 xmap ymap).length).outStores _
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) [1] 0
  rw [Reduce.Lemmas.outStores_dotChunkN]
  exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

end

/-- **Over `ℝ`, `sumByChunks` is NumLean's `tensorSum`**, for layouts of any shape. -/
theorem sumByChunks_eq_tensorSum {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) :
    (sumByChunks xs xmap)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  rw [getElem_sumByChunks, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_laneSumF (AnyBuf.ofTensor xs).view
    (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) shape.numel
    (2 ^ 4) (by norm_num)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [hL] at h
  rw [h, Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (i : Int)))]
  rw [Finset.sum_congr rfl fun (i : Fin shape.numel) _ => read_pos xs xmap i.val i.isLt]
  rw [TensorRingOps.tensorSum_eq_sum]
  exact FinHTuple.Lemmas.sum_fromFin shape
    (fun t => xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt))

/-- **Over `ℝ`, `dotByChunks` is NumLean's `tensorDot`**, for layouts of any shape (`star` is the identity on a real
scalar). -/
theorem dotByChunks_eq_tensorDot {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] (hstar : ∀ x : ℝ, star x = x)
    {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) :
    (dotByChunks xs xmap ys ymap)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  rw [getElem_dotByChunks, Reduce.Lemmas.tree_eq_sum]
  have h := Reduce.Lemmas.sum_laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
    (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
    (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1)) shape.numel
    (2 ^ 4) (by norm_num)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [hL] at h
  rw [h, Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (i : Int)) *
      (AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (i : Int)))]
  have hterm : ∀ i : Fin shape.numel,
      (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (i.val : Int)) *
        (AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1)
            (i.val : Int))
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) *
          ys[ymap (IndexType.fromFin (I := FinHTuple shape) i).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
            (IndexType.fromFin (I := FinHTuple shape) i).isLt) := by
    intro i
    rw [dot_posX xmap ymap i.val i.isLt, dot_posY xmap ymap i.val i.isLt]
    exact congrArg₂ (· * ·)
      (AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
      (AnyBuf.Lemmas.read_ofTensor ys ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
        (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩)
  rw [Finset.sum_congr rfl fun i _ => hterm i, TensorRingOps.tensorDot_eq_sum]
  simp only [hstar]
  exact FinHTuple.Lemmas.sum_fromFin shape (fun t =>
    xs[xmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ t.isLt) *
      ys[ymap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ t.isLt))

end NumLean.KernelLang.Ops.Internal
