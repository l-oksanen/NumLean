module

public import NumLean.Kernel.Ops.ReduceD
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ops.Internal.Reduce

/-!
# The sum and the dot product into fresh outputs, with one launch for one group: the proofs

The theorems about `sumPartialsD`, `sumD`, `dotPartialsD`, `dotD` (`Ops/ReduceD.lean`), in the namespace
`Ops.Lemmas`; `Ops/ReduceDLemmas.lean` lists the ones to use.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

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

/-- **The partial sums do not depend on the tensor they are stored into**: `sumPartialsR` is the launch into a
fresh output. -/
theorem sumPartialsD_eq (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) :
    sumPartialsD G xs xmap = sumPartialsR G xs xmap zero := by
  have h1 : sumPartialsR G xs xmap zero
      = (sumLanesN 8 (Layout.dims1 xmap).length).runNew
          ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
          (AnyBuf.ofTensor xs, ()) [G] G (Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G) := by
    refine Kernel.Lemmas.run_eq_runNew_of_covers (sumLanesN 8 (Layout.dims1 xmap).length) _ _ _ _ _ fun g => ?_
    constructor
    show _ ∈ (sumLanesN 8 (Layout.dims1 xmap).length).outStores _ ((AnyBuf.ofTensor xs).view, ()) [G] 0
    rw [Reduce.Lemmas.outStores_sumN]
    exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  rw [h1]
  unfold sumPartialsD sumPartialsWithD
  exact runNew_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, layoutListD_ints1]; rfl) _ _ _ _ _

/-- **The partial dot products do not depend on the tensor they are stored into**: `dotPartialsR` is the launch
into a fresh output. -/
theorem dotPartialsD_eq (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) :
    dotPartialsD G xs xmap ys ymap = dotPartialsR G xs xmap ys ymap zero := by
  have h1 : dotPartialsR G xs xmap ys ymap zero
      = (dotLanesN 8 (dotDims xmap ymap).length).runNew
          ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
          (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] G
          (Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G) := by
    refine Kernel.Lemmas.run_eq_runNew_of_covers (dotLanesN 8 (dotDims xmap ymap).length) _ _ _ _ _ fun g => ?_
    constructor
    show _ ∈ (dotLanesN 8 (dotDims xmap ymap).length).outStores _
      ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) [G] 0
    rw [Reduce.Lemmas.outStores_dotN]
    exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  rw [h1]
  unfold dotPartialsD dotPartialsWithD
  exact runNew_congrD _ (by rw [KernelLang.Lemmas.ofList_eq]; rfl) _ _ _ _ _

/-- **`sumD` with one group is the first launch of `sumR`** with one group, for any tensor of zeros. -/
theorem sumD_one {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[1]) :
    sumD 1 xs xmap = sumPartialsR 1 xs xmap zero := by
  unfold sumD
  simp only [↓reduceIte]
  exact sumPartialsD_eq 1 xs xmap zero

/-- **`sumD` with a number of groups other than one is `sumR`**, for any tensors of zeros. -/
theorem sumD_eq_sumR (G : Nat) (hG : G ≠ 1) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (zero1 : R^[1]) : sumD G xs xmap = sumR G xs xmap zero zero1 := by
  unfold sumD sumR
  simp only [hG, ↓reduceIte]
  rw [sumPartialsD_eq G xs xmap zero, KernelLang.Lemmas.sumPartials_eq_new]

/-- **`dotD` with one group is the first launch of `dotR`** with one group, for any tensor of zeros. -/
theorem dotD_one {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (zero : R^[1]) : dotD 1 xs xmap ys ymap = dotPartialsR 1 xs xmap ys ymap zero := by
  unfold dotD
  simp only [↓reduceIte]
  exact dotPartialsD_eq 1 xs xmap ys ymap zero

/-- **`dotD` with a number of groups other than one is `dotR`**, for any tensors of zeros. -/
theorem dotD_eq_dotR (G : Nat) (hG : G ≠ 1) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) :
    dotD G xs xmap ys ymap = dotR G xs xmap ys ymap zero zero1 := by
  unfold dotD dotR
  simp only [hG, ↓reduceIte]
  rw [dotPartialsD_eq G xs xmap ys ymap zero, KernelLang.Lemmas.sumPartials_eq_new]

/-- **The value of the one group of the sum, in every model**: the halving tree over the `2 ^ 8` lanes
`v, v + 2 ^ 8, …` of all the entries. -/
theorem getElem_sumPartialsR_one {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[1]) :
    (sumPartialsR 1 xs xmap zero)[(0 : Fin 1)] = Reduce.tree 8 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0 := by
  rw [getElem_sumPartialsR]
  have e1 : (((1 * 2 ^ 8 : ℕ)) : Int) = ((2 ^ 8 : ℕ) : Int) := by norm_num
  have e2 : ∀ v : ℕ, (((0 : Fin 1).val : Int)) * 2 ^ 8 + (v : Int) = (v : Int) := fun v => by simp
  simp only [e1, e2]

/-- **The value of the one group of the dot product, in every model**: the halving tree over the `2 ^ 8` lanes
of all the entries. -/
theorem getElem_dotPartialsR_one {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[1]) :
    (dotPartialsR 1 xs xmap ys ymap zero)[(0 : Fin 1)]
      = Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
          (shape.numel : Int) ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0 := by
  rw [getElem_dotPartialsR]
  have e1 : (((1 * 2 ^ 8 : ℕ)) : Int) = ((2 ^ 8 : ℕ) : Int) := by norm_num
  have e2 : ∀ v : ℕ, (((0 : Fin 1).val : Int)) * 2 ^ 8 + (v : Int) = (v : Int) := fun v => by simp
  simp only [e1, e2]

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- Over `ℝ`, the value of the one group of the sum is NumLean's `tensorSum`. -/
theorem sumPartialsR_one_eq_tensorSum {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) (zero : ℝ^[1]) :
    (sumPartialsR 1 xs xmap zero)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  rw [getElem_sumPartialsR_one]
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

/-- **Over `ℝ`, `sumD` is NumLean's `tensorSum`**, for layouts of any shape and every number of groups. -/
theorem sumD_eq_tensorSum (G : Nat) (hG : 0 < G) {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) :
    (sumD G xs xmap)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap := by
  by_cases h1 : G = 1
  · subst h1
    rw [sumD_one xs xmap (Tensor.replicate 0)]
    exact sumPartialsR_one_eq_tensorSum xs xmap _
  · rw [sumD_eq_sumR G h1 xs xmap (Tensor.replicate 0) (Tensor.replicate 0)]
    exact sumR_eq_tensorSum G hG xs xmap _ _

/-- Over `ℝ`, the value of the one group of the dot product is NumLean's `tensorDot`. -/
theorem dotPartialsR_one_eq_tensorDot (hstar : ∀ x : ℝ, star x = x) {n m : Nat} (xs : ℝ^[n])
    (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) (zero : ℝ^[1]) :
    (dotPartialsR 1 xs xmap ys ymap zero)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  rw [getElem_dotPartialsR_one]
  have hg := Reduce.Lemmas.sum_groups 8 (fun p => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
      (shape.numel : Int) ((2 ^ 8 : Nat) : Int) p) 1
  rw [Finset.sum_range_one] at hg
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.one_mul] at hg
  rw [hg, Reduce.Lemmas.sum_laneDotF _ _ _ _ shape.numel (2 ^ 8) (by positivity),
    Finset.sum_range (fun i => (AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (i : Int)) *
      (AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (i : Int)))]
  have hterm : ∀ i : Fin shape.numel,
      (AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (i.val : Int)) *
        (AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (i.val : Int))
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

/-- **Over `ℝ`, `dotD` is NumLean's `tensorDot`**, for layouts of any shape and every number of groups (`star`
is the identity on a real scalar). -/
theorem dotD_eq_tensorDot (hstar : ∀ x : ℝ, star x = x) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : ℝ^[n])
    (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) :
    (dotD G xs xmap ys ymap)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap := by
  by_cases h1 : G = 1
  · subst h1
    rw [dotD_one xs xmap ys ymap (Tensor.replicate 0)]
    exact dotPartialsR_one_eq_tensorDot hstar xs xmap ys ymap _
  · rw [dotD_eq_dotR G h1 xs xmap ys ymap (Tensor.replicate 0) (Tensor.replicate 0)]
    exact dotR_eq_tensorDot hstar G hG xs xmap ys ymap _ _

end Real

end NumLean.KernelLang.Ops.Lemmas
