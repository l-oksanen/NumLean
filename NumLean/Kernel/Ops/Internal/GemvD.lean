module

public import NumLean.Kernel.Ops.GemvD
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ops.Internal.ReduceD

/-!
# The matrix-vector product through layouts as one launch: the proofs

The theorems about `gemvNewD` and `gemvD` (`Ops/GemvD.lean`), in the namespace `Ops.Lemmas`;
`Ops/GemvDLemmas.lean` lists the ones to use.

* `posZ_shift`, `posZ_congr`: the position `Axes.posZ` read from integers that start at an offset, and from
  integers that agree on the `3 r + 1` it reads;
* `tree_congrD`: the halving tree depends on its `2 ^ lg` lanes only;
* `gemvNewD_eq`, `gemvD_eq`: **`gemvNewD` and `gemvD` are `gemvNewR` and `gemvR`** in every model, for any tensor
  of zeros.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

/-- **The position from integers that start at the offset `s`** is the position from the shifted integers. -/
theorem posZ_shift (f : Nat → Int) (r s D B : Nat) (E : Int) :
    Axes.posZ f r (s + D) (s + B) E = Axes.posZ (fun j => f (s + j)) r D B E := by
  unfold Axes.posZ Axes.digitZ
  simp only [Nat.add_assoc]

/-- **The position of a layout over `r` axes reads the integers below `3 r + 1` only.** -/
theorem posZ_congr {f g : Nat → Int} (r : Nat) (h : ∀ j, j < 3 * r + 1 → f j = g j) (E : Int) :
    Axes.posZ f r 0 (2 * r) E = Axes.posZ g r 0 (2 * r) E := by
  unfold Axes.posZ Axes.digitZ
  rw [h (2 * r) (by omega)]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  have hk := k.isLt
  simp only [Nat.zero_add]
  rw [h (2 * r + 1 + k.val) (by omega), h k.val (by omega), h (r + k.val) (by omega)]

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The tree depends on the values of its `2 ^ lg` lanes only, level by level. -/
theorem tree_congrD_aux (lg : Nat) {f f' : Nat → R} (h : ∀ v, v < 2 ^ lg → f v = f' v) :
    ∀ (k : Nat), k ≤ lg → ∀ v, v < 2 ^ (lg - k) → Reduce.tree lg f k v = Reduce.tree lg f' k v
  | 0, _, v, hv => h v (by simpa using hv)
  | k + 1, hk, v, hv => by
    have hs : lg - (k + 1) = lg - 1 - k := by omega
    have h2 : 2 ^ (lg - k) = 2 * 2 ^ (lg - 1 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [hs] at hv
    show (if v < 2 ^ (lg - 1 - k) then Reduce.tree lg f k v + Reduce.tree lg f k (v + 2 ^ (lg - 1 - k))
        else Reduce.tree lg f k v)
      = (if v < 2 ^ (lg - 1 - k) then Reduce.tree lg f' k v + Reduce.tree lg f' k (v + 2 ^ (lg - 1 - k))
        else Reduce.tree lg f' k v)
    rw [ite_eq_left hv, ite_eq_left hv, tree_congrD_aux lg h k (by omega) v (by omega),
      tree_congrD_aux lg h k (by omega) (v + 2 ^ (lg - 1 - k)) (by omega)]

/-- **The halving tree depends on the values of its `2 ^ lg` lanes only.** -/
theorem tree_congrD (lg : Nat) {f f' : Nat → R} (h : ∀ v, v < 2 ^ lg → f v = f' v) :
    Reduce.tree lg f lg 0 = Reduce.tree lg f' lg 0 :=
  tree_congrD_aux lg h lg (Nat.le_refl _) 0 (by simp)

end

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`gemvNewD` is `gemvNewR`**, in every model, for any tensor of zeros: the same lanes, the same tree, the same
product with `alpha`. -/
theorem gemvNewD_eq {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvNewD alpha A amap x xmap = gemvNewR alpha A amap x xmap zero := by
  have hrun : gemvNewD alpha A amap x xmap
      = (gemvLanesAN 8 (Layout.dims1 amap).length (Layout.dims1 xmap).length).runNew
          ((cols.numel : Int), (alpha, Env.ints (gemvIntsD amap xmap) _))
          (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [rows.numel] rows.numel
          (Reduce.Lemmas.gemvAN_independent 8 _ _ _ _ _ _ _ rows.numel rows.numel) := by
    unfold gemvNewD gemvNewWithD
    exact runNew_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, gemvListD_ints]; rfl) _ _ _ _ _
  rw [hrun]
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  unfold gemvNewR
  rw [← Tensor.Lemmas.getElem_fin_eq_getElem_nat (scalAll alpha _), getElem_scalAll, getElem_gemvRows]
  have hst := Reduce.Lemmas.outStores_gemvAN 8 (Layout.dims1 amap).length (Layout.dims1 xmap).length
    (cols.numel : Int) alpha (gemvIntsD amap xmap) (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view rows.numel
  refine (Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ i.val
    (alpha * Reduce.tree 8 (fun v => Reduce.rowLaneX (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view
      (Axes.posZ (gemvIntsD amap xmap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
      (Axes.posZ (gemvIntsD amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1)
        (3 * (Layout.dims1 amap).length + 1 + 2 * (Layout.dims1 xmap).length))
      (cols.numel : Int) (2 ^ 8) (i.val : Int) (v : Int)) 8 0) i.isLt ?_).trans ?_
  · show _ ∈ (gemvLanesAN 8 (Layout.dims1 amap).length (Layout.dims1 xmap).length).outStores _
      ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [rows.numel] 0
    rw [hst]
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
  · refine congrArg (fun t => alpha * t) (tree_congrD 8 fun v hv => ?_)
    -- the layout of `A`: the integers below `3 ra + 1` are those of `A`
    have hA : Axes.posZ (gemvIntsD amap xmap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
        = Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length) :=
      funext fun E => posZ_congr _ (fun j hj => by unfold gemvIntsD; rw [ite_eq_left hj]) E
    -- the layout of `x`: the integers from `3 ra + 1` on are those of `x`
    have hX : Axes.posZ (gemvIntsD amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1)
          (3 * (Layout.dims1 amap).length + 1 + 2 * (Layout.dims1 xmap).length)
        = Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) := by
      funext E
      have e1 := posZ_shift (gemvIntsD amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1) 0
        (2 * (Layout.dims1 xmap).length) E
      rw [Nat.add_zero] at e1
      rw [e1]
      congr 1
      funext j
      unfold gemvIntsD
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [hA, hX]
    have hL : ((2 : Int) ^ 8) = (((2 ^ 8 : Nat)) : Int) := by norm_num
    rw [hL]
    refine Reduce.Lemmas.rowLaneX_eq _ _ _ _ _ cols.numel (2 ^ 8) _ v hv fun k hk => ?_
    rw [Axes.Lemmas.posZ_ints1 xmap k hk]
    refine (AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
      (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩).isLt⟩).trans ?_
    refine Eq.trans ?_ (AnyBuf.Lemmas.read_ofTensor (Layout.gather x xmap) ⟨k, hk⟩).symm
    rw [Layout.Lemmas.getElem_gather]
    rfl

/-- **`gemvD` is `gemvR`**, in every model, for any tensor of zeros. -/
theorem gemvD_eq {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) :
    gemvD alpha beta A amap x xmap y ymap hy = gemvR alpha beta A amap x xmap y ymap hy zero := by
  unfold gemvD gemvR
  rw [gemvNewD_eq alpha A amap x xmap zero]

end NumLean.KernelLang.Ops.Lemmas
