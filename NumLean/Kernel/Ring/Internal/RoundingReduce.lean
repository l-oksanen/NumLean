module

public import NumLean.Kernel.Ring.Internal.Reduce
public import NumLean.Kernel.Ring.Internal.Rounding

/-!
# The rounding errors of the kernel operations: the reductions and the matrix-vector product

For a real scalar with `LawfulRoundingROps` where adding a zero is exact (`AddZeroExact`: the floats, the exact
models), the bounds of `LawfulRoundingTensorRingOps` for the operations of `NumLean/Kernel/Ops/` that add lanes by
the halving tree: `sumRef`, `dotRef`, `gemvNewRef`, `gemvRef`. The lanes and the tree keep the invariants `SumBound` and
`DotBound` (`Ring/Internal/Reduce.lean`), and the lanes partition the entries, so the result has the invariant of
all the entries: the bound of the class, for every number of groups.
`Ring/TensorRingOpsLemmas.lean` lists the theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas NumLean.Rounding NumLean.LawfulRoundingROps
  NumLean.KernelLang.Reduce.Internal

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- A lane of the sum through a layout has the invariant of a sum of its entries. -/
theorem laneSumF_bound (h0 : AddZeroExact R) (X : BufView R .real) (F : Int → Int) (n PP p : ℕ) (hp : p < PP)
    (hf : ROps.IsFinite (Reduce.laneSumF X F (n : Int) (PP : Int) (p : Int))) :
    Reduce.SumBound (unitRoundoff R)
      (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) (PP : Int) (p : Int)), (fun _ : Int => 1) ((p : Int) + (k : Int) * (PP : Int)))
      (toReal (Reduce.laneSumF X F (n : Int) (PP : Int) (p : Int)))
      (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) (PP : Int) (p : Int)),
        (fun e : Int => toReal (X.read (F e))) ((p : Int) + (k : Int) * (PP : Int)))
      (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) (PP : Int) (p : Int)),
        (fun e : Int => |toReal (X.read (F e))|) ((p : Int) + (k : Int) * (PP : Int))) := by
  unfold Reduce.laneSumF at hf ⊢
  exact laneLoop_bound h0 (SumBound.addClosed (unitRoundoff_nonneg (R := R))) n PP p hp (fun e => X.read (F e))
    (fun _ => 1) (fun e : Int => toReal (X.read (F e))) (fun e : Int => |toReal (X.read (F e))|)
    (fun e _ _ => SumBound.leaf _) hf

/-- `sumRef`, for every number of groups: `|fl(Σ xⱼ) - Σ xⱼ| ≤ γ (N - 1) Σ |xⱼ|`, `N` the number of entries. -/
theorem sumRef_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n : Nat} (xs : R^[n])
    (xmap : Layout shape h(n)) (zero : R^[G]) (zero1 : R^[1]) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := (sumRef G xs xmap zero zero1)[(0 : Fin 1)]
    let x := fun j : FinHTuple shape => toReal (xs.atLayout xmap j)
    ROps.IsFinite s → Rounding.GammaValid u (N - 1) →
    |toReal s - ∑ j : FinHTuple shape, x j| ≤ γ (N - 1) * ∑ j : FinHTuple shape, |x j| := by
  intro N u γ s x hfin hn
  have hpart : ∀ g : Fin G, (sumPartialsRef G xs xmap zero)[g]
      = Reduce.tree 8 (fun v => (fun p : ℕ => Reduce.laneSumF (AnyBuf.ofTensor xs).view
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
          (shape.numel : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)) (g.val * 2 ^ 8 + v)) 8 0 := by
    intro g
    rw [getElem_sumPartialsRef]
    congr 1
  have key := groups_bound h0 (SumBound.addClosed (unitRoundoff_nonneg (R := R))) hG shape.numel _ (fun _ => 1)
    (fun e => toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e)))
    (fun e => |toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))|)
    (fun p hp hf => laneSumF_bound h0 (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
      shape.numel (G * 2 ^ 8) p hp hf)
    (sumPartialsRef G xs xmap zero) hpart zero1 hfin
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at key
  have hS := sum_range_numel shape (fun k => toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))) x
    (fun k hk => by rw [read_pos xs xmap k hk]; rfl)
  have hT := sum_range_numel shape (fun k => |toReal ((AnyBuf.ofTensor xs).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))|)
    (fun j => |x j|) (fun k hk => by rw [read_pos xs xmap k hk]; rfl)
  rw [hS, hT] at key
  exact key.2.2 hn

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- A lane of the dot product through two layouts has the invariant of a fused sum of its products. -/
theorem laneDotF_bound (X Y : BufView R .real) (Fx Fy : Int → Int) (n PP p : Int)
    (hf : ROps.IsFinite (Reduce.laneDotF X Y Fx Fy n PP p)) :
    Reduce.DotBound (unitRoundoff R) (underflowBound R)
      (∑ k ∈ Finset.range (Reduce.laneCount n PP p), (fun _ : Int => 1) (p + (k : Int) * PP))
      (toReal (Reduce.laneDotF X Y Fx Fy n PP p))
      (∑ k ∈ Finset.range (Reduce.laneCount n PP p),
        (fun e : Int => toReal (X.read (Fx e)) * toReal (Y.read (Fy e))) (p + (k : Int) * PP))
      (∑ k ∈ Finset.range (Reduce.laneCount n PP p),
        (fun e : Int => |toReal (X.read (Fx e)) * toReal (Y.read (Fy e))|) (p + (k : Int) * PP)) := by
  have e : Reduce.laneDotF X Y Fx Fy n PP p
      = Rounding.fmaSum (fun k : ℕ => X.read (Fx (p + (k : Int) * PP))) (fun k : ℕ => Y.read (Fy (p + (k : Int) * PP))) 0
          (Reduce.laneCount n PP p) := by
    unfold Reduce.laneDotF
    rw [Update.Lemmas.forLoop_fmaSum (fun i => X.read (Fx (p + i * PP))) (fun i => Y.read (Fy (p + i * PP))), fmaSum_eq]
  rw [e] at hf ⊢
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact fmaSum_dotBound _ _ _ hf

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- A lane of a row of the matrix-vector product has the invariant of a fused sum of its products. -/
theorem rowLane_bound (A X : BufView R .real) (F : Int → Int) (K L row v : Int)
    (hf : ROps.IsFinite (Reduce.rowLane A X F K L row v)) :
    Reduce.DotBound (unitRoundoff R) (underflowBound R)
      (∑ k ∈ Finset.range (Reduce.laneCount K L v), (fun _ : Int => 1) (v + (k : Int) * L))
      (toReal (Reduce.rowLane A X F K L row v))
      (∑ k ∈ Finset.range (Reduce.laneCount K L v),
        (fun e : Int => toReal (A.read (F (row * K + e))) * toReal (X.read e)) (v + (k : Int) * L))
      (∑ k ∈ Finset.range (Reduce.laneCount K L v),
        (fun e : Int => |toReal (A.read (F (row * K + e))) * toReal (X.read e)|) (v + (k : Int) * L)) := by
  have e : Reduce.rowLane A X F K L row v
      = Rounding.fmaSum (fun k : ℕ => A.read (F (row * K + (v + (k : Int) * L)))) (fun k : ℕ => X.read (v + (k : Int) * L)) 0
          (Reduce.laneCount K L v) := by
    unfold Reduce.rowLane
    rw [Update.Lemmas.forLoop_fmaSum (fun i => A.read (F (row * K + (v + i * L)))) (fun i => X.read (v + i * L)), fmaSum_eq]
  rw [e] at hf ⊢
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact fmaSum_dotBound _ _ _ hf

/-- `dotRef`, for every number of groups (every product added by one fused multiply-add):
`|fl(Σ xⱼ yⱼ) - Σ xⱼ yⱼ| ≤ γ N Σ |xⱼ yⱼ| + loopUnderflow u η N`, `N` the number of entries. -/
theorem dotRef_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : R^[n])
    (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) :
    let N := shape.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := (dotRef G xs xmap ys ymap zero zero1)[(0 : Fin 1)]
    let p := fun j : FinHTuple shape => toReal (xs.atLayout xmap j) * toReal (ys.atLayout ymap j)
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ j : FinHTuple shape, p j| ≤
      γ N * ∑ j : FinHTuple shape, |p j| + Rounding.loopUnderflow u η N := by
  intro N u η γ s p hfin hn
  have hpart : ∀ g : Fin G, (dotPartialsRef G xs xmap ys ymap zero)[g]
      = Reduce.tree 8 (fun v => (fun p : ℕ => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
          (shape.numel : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)) (g.val * 2 ^ 8 + v)) 8 0 := by
    intro g
    rw [getElem_dotPartialsRef]
    congr 1
  have key := groups_bound h0
    (DotBound.addClosed (unitRoundoff_nonneg (R := R)) (underflowBound_nonneg (R := R))) hG shape.numel _ (fun _ => 1)
    (fun e => toReal ((AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) e)) *
      toReal ((AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) e)))
    (fun e => |toReal ((AnyBuf.ofTensor xs).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length) e)) *
      toReal ((AnyBuf.ofTensor ys).view.read
        (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1) e))|)
    (fun p _ hf => laneDotF_bound (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (2 * (dotDims xmap ymap).length))
      (Axes.posZ (dotInts xmap ymap) (dotDims xmap ymap).length 0 (3 * (dotDims xmap ymap).length + 1))
      (shape.numel : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int) hf)
    (dotPartialsRef G xs xmap ys ymap zero) hpart zero1 hfin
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

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **A row of `gemvRowsRef` has the invariant of a fused sum of its `cols.numel` products**
`A[amap (i, j)] * x[xmap j]`: `|row - S| ≤ γ N T + loopUnderflow u η N`. -/
theorem gemvRowsRef_dotBound (h0 : AddZeroExact R) {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) (ti : FinHTuple rows)
    (hfin : ROps.IsFinite (gemvRowsRef A amap x xmap zero)[IndexType.toFin ti]) :
    Reduce.DotBound (unitRoundoff R) (underflowBound R) cols.numel
      (toReal (gemvRowsRef A amap x xmap zero)[IndexType.toFin ti])
      (∑ j : FinHTuple cols, toReal (A.atLayout amap (ti.prod j)) * toReal (x.atLayout xmap j))
      (∑ j : FinHTuple cols, |toReal (A.atLayout amap (ti.prod j)) * toReal (x.atLayout xmap j)|) := by
  rw [getElem_gemvRowsRef] at hfin ⊢
  have hL : (2 : Int) ^ 8 = ((2 ^ 8 : ℕ) : Int) := by norm_num
  rw [hL] at hfin ⊢
  have key := lanes_tree_bound h0
    (DotBound.addClosed (unitRoundoff_nonneg (R := R)) (underflowBound_nonneg (R := R))) cols.numel 8 _ (fun _ => 1)
    (fun e => toReal ((AnyBuf.ofTensor A).view.read (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0
        (2 * (Layout.dims1 amap).length) (((IndexType.toFin ti).val : Int) * (cols.numel : Int) + e))) *
      toReal ((AnyBuf.ofTensor (Layout.gather x xmap)).view.read e))
    (fun e => |toReal ((AnyBuf.ofTensor A).view.read (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0
        (2 * (Layout.dims1 amap).length) (((IndexType.toFin ti).val : Int) * (cols.numel : Int) + e))) *
      toReal ((AnyBuf.ofTensor (Layout.gather x xmap)).view.read e)|)
    (fun v _ hf => rowLane_bound (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
      (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
      (cols.numel : Int) ((2 ^ 8 : ℕ) : Int) ((IndexType.toFin ti).val : Int) (v : Int) hf) hfin
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at key
  have hterm : ∀ (k : ℕ) (hk : k < cols.numel),
      toReal ((AnyBuf.ofTensor A).view.read (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0
          (2 * (Layout.dims1 amap).length) (((IndexType.toFin ti).val : Int) * (cols.numel : Int) + (k : Int)))) *
        toReal ((AnyBuf.ofTensor (Layout.gather x xmap)).view.read (k : Int))
      = toReal (A.atLayout amap (ti.prod (IndexType.fromFin ⟨k, hk⟩))) *
          toReal (x.atLayout xmap (IndexType.fromFin ⟨k, hk⟩)) := by
    intro k hk
    have hkk : (IndexType.toFin (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩)).val = k := by
      rw [IndexType.toFin_fromFin]
    have pa : ((IndexType.toFin ti).val : Int) * (cols.numel : Int) + (k : Int)
        = (((IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩))).val : Nat) : Int) := by
      rw [Axes.Lemmas.toFin_prod, hkk]; push_cast; ring
    have hlt := (IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩))).isLt
    rw [pa, Axes.Lemmas.posZ_ints1 amap _ hlt]
    have hft : IndexType.fromFin (I := FinHTuple (rows.prod cols))
        ⟨(IndexType.toFin (ti.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩))).val, hlt⟩
        = ti.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩) := IndexType.fromFin_toFin _
    rw [hft]
    have hx : (AnyBuf.ofTensor (Layout.gather x xmap)).view.read ((k : Nat) : Int)
        = x[xmap (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
            (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩).isLt) := by
      have h0 := Layout.Lemmas.read_gather x xmap (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩)
      simp only [IndexType.toFin_fromFin] at h0
      exact h0
    refine congrArg₂ (fun a b => toReal a * toReal b) ?_ hx
    exact AnyBuf.Lemmas.read_ofTensor A ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt amap _
      (ti.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩)).isLt⟩
  have hS := sum_range_numel cols _ (fun j : FinHTuple cols =>
    toReal (A.atLayout amap (ti.prod j)) * toReal (x.atLayout xmap j)) hterm
  have hT := sum_range_numel cols _ (fun j : FinHTuple cols =>
    |toReal (A.atLayout amap (ti.prod j)) * toReal (x.atLayout xmap j)|) (fun k hk => congrArg abs (hterm k hk))
  rw [hS, hT] at key
  exact key

/-- The value `scatterOpt` gives a destination from the row `i` of `gemvNewRef`: the bound of
`LawfulRoundingTensorRingOps.tensorGemv_error_le`, with `N = cols.numel`. (For `gemvRef_error_le` and
`gemvNewRef_error_le`.) -/
theorem newVal_gemvNewRef_error_le (h0 : AddZeroExact R) {an xn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel])
    (c : R) (i : FinHTuple rows) :
    let N := cols.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := newVal beta (gemvNewRef alpha A amap x xmap zero)[IndexType.toFin i] c
    let p := fun j : FinHTuple cols => toReal (A.atLayout amap (i.prod j)) * toReal (x.atLayout xmap j)
    let βc := (beta.map toReal).getD 0 * toReal c
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ j : FinHTuple cols, p j + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ j : FinHTuple cols, |p j| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p βc hfin hn
  have e : out = newVal beta (alpha * (gemvRowsRef A amap x xmap zero)[IndexType.toFin i]) c :=
    congrArg (fun v => newVal beta v c) (getElem_scalAll alpha _ _)
  rw [e] at hfin ⊢
  exact newVal_mul_error_le beta
    (S := ∑ j : FinHTuple cols, p j) (T := ∑ j : FinHTuple cols, |p j|) (Finset.abs_sum_le_sum_abs _ _)
    (fun hf => (gemvRowsRef_dotBound h0 A amap x xmap zero i hf).2.2 (hn.mono unitRoundoff_nonneg (by omega))) hfin hn

/-- `gemvNewRef`: the bound of `LawfulRoundingTensorRingOps.tensorGemvNew_error_le` at the row-major position of
the index `i`, with `N = cols.numel`. -/
theorem gemvNewRef_error_le (h0 : AddZeroExact R) {an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel])
    (i : FinHTuple rows) :
    let N := cols.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemvNewRef alpha A amap x xmap zero)[IndexType.toFin i]
    let p := fun j : FinHTuple cols => toReal (A.atLayout amap (i.prod j)) * toReal (x.atLayout xmap j)
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - toReal alpha * ∑ j : FinHTuple cols, p j| ≤
      γ (N + 2) * (|toReal alpha| * ∑ j : FinHTuple cols, |p j|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p hfin hn
  have key := newVal_gemvNewRef_error_le h0 alpha none A amap x xmap zero (0 : R) i hfin hn
  simpa only [newVal, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key

/-- `gemvRef`: the bound of `LawfulRoundingTensorRingOps.tensorGemv_error_le` at the entry `i` of the destination
layout, with `N = cols.numel`; `beta = none` is the value `β = 0`. -/
theorem gemvRef_error_le (h0 : AddZeroExact R) {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) (i : FinHTuple rows) :
    let N := cols.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemvRef alpha beta A amap x xmap y ymap hy zero).atLayout ymap i
    let p := fun j : FinHTuple cols => toReal (A.atLayout amap (i.prod j)) * toReal (x.atLayout xmap j)
    let β := (beta.map toReal).getD 0
    let βy := β * toReal (y.atLayout ymap i)
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ j : FinHTuple cols, p j + βy)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ j : FinHTuple cols, |p j| + |βy|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p β βy hfin hn
  have e : out = newVal beta (gemvNewRef alpha A amap x xmap zero)[IndexType.toFin i] (y.atLayout ymap i) := by
    show (scatterOpt beta (gemvNewRef alpha A amap x xmap zero) y ymap hy).atLayout ymap i = _
    rw [atLayout_scatterOpt]
  rw [e] at hfin ⊢
  exact newVal_gemvNewRef_error_le h0 alpha beta A amap x xmap zero _ i hfin hn

end NumLean.KernelLang.Ops.Internal
