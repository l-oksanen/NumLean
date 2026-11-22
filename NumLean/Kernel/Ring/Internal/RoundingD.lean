module

public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ring.Internal.RoundingReduce

/-!
# The rounding errors of the reductions with one launch for one group

The bounds of `LawfulRoundingTensorRingOps` for `sumByLanes` and `dotByLanes` (`Ops/Reduce.lean`), for a real scalar with
`LawfulRoundingROps` where adding a zero is exact (`AddZeroExact`), for every number of groups:

* with one group the result is the halving tree over the `2 ^ 8` lanes of all the entries
  (`Reduce.Internal.lanes_tree_bound`): `sumPartialsRef_one_error_le`, `dotPartialsRef_one_error_le`;
* with another number of groups it is `sumRef`, `dotRef` (`sumRef_error_le`, `dotRef_error_le`).

`sumByLanes_error_le`, `dotByLanes_error_le` are the two cases together, each with the statement of the field of the class.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas NumLean.Rounding NumLean.LawfulRoundingROps
  NumLean.KernelLang.Reduce.Internal

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

/-- The value of the one group of the sum: `|fl(Σ xⱼ) - Σ xⱼ| ≤ γ (N - 1) Σ |xⱼ|`, `N` the number of entries. -/
theorem sumPartialsRef_one_error_le (h0 : AddZeroExact R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (zero : R^[1]) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := (sumPartialsRef 1 xs xmap zero)[(0 : Fin 1)]
    let x := fun j : FinHTuple shape => toReal (xs.atLayout xmap j)
    ROps.IsFinite s → Rounding.GammaValid u (N - 1) →
    |toReal s - ∑ j : FinHTuple shape, x j| ≤ γ (N - 1) * ∑ j : FinHTuple shape, |x j| := by
  intro N u γ s x hfin hn
  have hs : s = Reduce.tree 8 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length)) (shape.numel : Int)
      ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0 := getElem_sumPartialsRef_one xs xmap zero
  rw [hs] at hfin ⊢
  have key := lanes_tree_bound h0 (SumBound.addClosed (unitRoundoff_nonneg (R := R))) shape.numel 8 _ (fun _ => 1)
    (fun e => toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e)))
    (fun e => |toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))|)
    (fun v hv hf => laneSumF_bound h0 (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
      shape.numel (2 ^ 8) v hv hf) hfin
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at key
  have hS := sum_range_numel shape (fun k => toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))) x
    (fun k hk => by rw [read_pos xs xmap k hk]; rfl)
  have hT := sum_range_numel shape (fun k => |toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))|)
    (fun j => |x j|) (fun k hk => by rw [read_pos xs xmap k hk]; rfl)
  rw [hS, hT] at key
  exact key.2.2 hn

/-- **`sumByLanes`, for every number of groups**: the bound of `LawfulRoundingTensorRingOps.tensorSum_error_le`,
`|fl(Σ xⱼ) - Σ xⱼ| ≤ γ (N - 1) Σ |xⱼ|`, `N` the number of entries. -/
theorem sumByLanes_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n : Nat} (xs : R^[n])
    (xmap : Layout shape h(n)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := (sumByLanes G xs xmap)[(0 : Fin 1)]
    let x := fun j : FinHTuple shape => toReal (xs.atLayout xmap j)
    ROps.IsFinite s → Rounding.GammaValid u (N - 1) →
    |toReal s - ∑ j : FinHTuple shape, x j| ≤ γ (N - 1) * ∑ j : FinHTuple shape, |x j| := by
  by_cases h1 : G = 1
  · subst h1
    rw [sumByLanes_one xs xmap (Tensor.replicate 0)]
    exact sumPartialsRef_one_error_le h0 xs xmap _
  · rw [sumByLanes_eq_sumRef G h1 xs xmap (Tensor.replicate 0) (Tensor.replicate 0)]
    exact sumRef_error_le h0 G hG xs xmap _ _

/-- The value of the one group of the dot product (every product added by one fused multiply-add):
`|fl(Σ xⱼ yⱼ) - Σ xⱼ yⱼ| ≤ γ N Σ |xⱼ yⱼ| + loopUnderflow u η N`. -/
theorem dotPartialsRef_one_error_le (h0 : AddZeroExact R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (zero : R^[1]) :
    let N := shape.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := (dotPartialsRef 1 xs xmap ys ymap zero)[(0 : Fin 1)]
    let p := fun j : FinHTuple shape => toReal (xs.atLayout xmap j) * toReal (ys.atLayout ymap j)
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ j : FinHTuple shape, p j| ≤
      γ N * ∑ j : FinHTuple shape, |p j| + Rounding.loopUnderflow u η N := by
  intro N u η γ s p hfin hn
  have hs : s = Reduce.tree 8 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
      (shape.numel : Int) ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0 := getElem_dotPartialsRef_one xs xmap ys ymap zero
  rw [hs] at hfin ⊢
  have key := lanes_tree_bound h0
    (DotBound.addClosed (unitRoundoff_nonneg (R := R)) (underflowBound_nonneg (R := R))) shape.numel 8 _ (fun _ => 1)
    (fun e => toReal ((AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) e)) *
      toReal ((AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) e)))
    (fun e => |toReal ((AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) e)) *
      toReal ((AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) e))|)
    (fun v _ hf => laneDotF_bound (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
      (shape.numel : Int) ((2 ^ 8 : ℕ) : Int) (v : Int) hf) hfin
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at key
  have hterm : ∀ (k : ℕ) (hk : k < shape.numel),
      toReal ((AnyBuf.ofTensor xs).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) (k : Int))) *
        toReal ((AnyBuf.ofTensor ys).view.read
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) (k : Int)))
      = p (IndexType.fromFin ⟨k, hk⟩) := by
    intro k hk
    rw [dot_posX xmap ymap k hk, dot_posY xmap ymap k hk]
    exact congrArg₂ (fun a b => toReal a * toReal b)
      (AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
        (IndexType.fromFin (I := FinHTuple shape) ⟨k, hk⟩).isLt⟩)
      (AnyBuf.Lemmas.read_ofTensor ys ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
        (IndexType.fromFin (I := FinHTuple shape) ⟨k, hk⟩).isLt⟩)
  have hS := sum_range_numel shape _ p hterm
  have hT := sum_range_numel shape _ (fun j => |p j|) (fun k hk => congrArg abs (hterm k hk))
  rw [hS, hT] at key
  exact key.2.2 hn

/-- **`dotByLanes`, for every number of groups**: the bound of `LawfulRoundingTensorRingOps.tensorDot_error_le`,
`|fl(Σ xⱼ yⱼ) - Σ xⱼ yⱼ| ≤ γ N Σ |xⱼ yⱼ| + loopUnderflow u η N`, `N` the number of entries. -/
theorem dotByLanes_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : R^[n])
    (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    let N := shape.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := (dotByLanes G xs xmap ys ymap)[(0 : Fin 1)]
    let p := fun j : FinHTuple shape => toReal (xs.atLayout xmap j) * toReal (ys.atLayout ymap j)
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ j : FinHTuple shape, p j| ≤
      γ N * ∑ j : FinHTuple shape, |p j| + Rounding.loopUnderflow u η N := by
  by_cases h1 : G = 1
  · subst h1
    rw [dotByLanes_one xs xmap ys ymap (Tensor.replicate 0)]
    exact dotPartialsRef_one_error_le h0 xs xmap ys ymap _
  · rw [dotByLanes_eq_dotRef G h1 xs xmap ys ymap (Tensor.replicate 0) (Tensor.replicate 0)]
    exact dotRef_error_le h0 G hG xs xmap ys ymap _ _

end NumLean.KernelLang.Ops.Internal
