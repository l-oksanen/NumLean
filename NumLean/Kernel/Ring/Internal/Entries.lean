module

public import NumLean.Kernel.Ring.TensorRingOps
public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.UpdateLemmas
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ops.ScatterLemmas
public import NumLean.Rounding.Fused

/-!
# The entries of the kernel operations at the indices of their layouts

The entries of the operations of `NumLean/Kernel/Ops/` in every model, in the form the rounding laws read them
(`Tensor.atLayout` at an index of the destination layout, `getElem` at the row-major position of an index):

* `atLayout_scalRef`, `atLayout_mulRef`, `atLayout_axpyRef`, `atLayout_axpySelfRef`, `atLayout_gerGathered`,
  `atLayout_scatterOpt`: one expression per entry;
* `getElem_gemmNewRef_idx`: `alpha` times `Rounding.fmaSum` of the products `A[amap (b, i, k)] * B[bmap (b, k, j)]`
  in the row-major order of `k`;
* `fmaSum_eq`, `entry_eq`: the fused folds of the kernels (`Update.fmaSum`, `Gemm.entry`) are
  `Rounding.fmaSum … 0`;
* `sum_range_numel`: a sum over the row-major positions of a shape is the sum over its indices;
* `KernelLang.Internal.reduceGroups_pos`: the number of groups of the reductions is positive.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- There is at least one group. -/
theorem _root_.NumLean.KernelLang.Internal.reduceGroups_pos (n : Nat) : 0 < reduceGroups n := by
  unfold reduceGroups
  split
  · exact Nat.one_pos
  · exact Nat.lt_min.mpr ⟨by decide, Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)⟩

/-- The fused fold of the kernels is the fused fold of the rounding theory, from `0`. -/
theorem fmaSum_eq (f g : Nat → R) : ∀ n : Nat, Update.fmaSum f g n = Rounding.fmaSum f g 0 n
  | 0 => rfl
  | n + 1 => by
    show ROps.fma (f n) (g n) (Update.fmaSum f g n) = ROps.fma (f n) (g n) (Rounding.fmaSum f g 0 n)
    rw [fmaSum_eq f g n]

/-- The entry of a matrix kernel is the fused fold of the rounding theory, from `0`. -/
theorem entry_eq (A B : BufView R .real) (J K i j n : Nat) :
    Gemm.entry A B J K i j n
      = Rounding.fmaSum (fun k => A.read (((i * K + k : Nat) : Int))) (fun k => B.read (((k * J + j : Nat) : Int))) 0 n := by
  rw [entry_eq_fmaSum, fmaSum_eq]

/-- **The scaled entries of `scalRef`**: `a * xs[xmap i]`. -/
theorem atLayout_scalRef {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : FinHTuple shape) :
    (scalRef a xs xmap hx).atLayout xmap i = a * xs.atLayout xmap i := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def]
  unfold scalRef
  exact getElem_scatterOp_dest .scal a _ xs xmap hx (IndexType.toFin i) ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩
    (by rw [IndexType.fromFin_toFin])

/-- **The destination entries of `mulRef`**: `ys[ymap i] * xs[xmap i]`. -/
theorem atLayout_mulRef {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    (mulRef xs xmap ys ymap hymap).atLayout ymap i = ys.atLayout ymap i * xs.atLayout xmap i := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def]
  exact getElem_mulRef_dest xs xmap ys ymap hymap (IndexType.toFin i).val (IndexType.toFin i).isLt
    ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩ ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩
    (by rw [IndexType.fromFin_toFin]) (by rw [IndexType.fromFin_toFin])

/-- **The destination entries of `axpyRef`**: the fused `a * xs[xmap i] + ys[ymap i]`. -/
theorem atLayout_axpyRef {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    (axpyRef a xs xmap ys ymap hymap).atLayout ymap i = ROps.fma a (xs.atLayout xmap i) (ys.atLayout ymap i) := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def]
  exact getElem_axpyRef_dest a xs xmap ys ymap hymap (IndexType.toFin i).val (IndexType.toFin i).isLt
    ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩ ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩
    (by rw [IndexType.fromFin_toFin]) (by rw [IndexType.fromFin_toFin])

/-- **The destination entries of `axpySelfRef`**: the fused `a * data[srcMap i] + data[dstMap i]`, both read in the
tensor before the update. -/
theorem atLayout_axpySelfRef {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (i : FinHTuple shape) :
    (axpySelfRef a data srcMap dstMap hd).atLayout dstMap i
      = ROps.fma a (data.atLayout srcMap i) (data.atLayout dstMap i) := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def]
  unfold axpySelfRef
  refine (getElem_scatterOp_dest .axpy a _ data dstMap hd (IndexType.toFin i)
    ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩ (by rw [IndexType.fromFin_toFin])).trans ?_
  show ROps.fma a _ _ = _
  rw [Layout.Lemmas.read_gather]
  rfl

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The entries of `gerGathered` at the indices of the layout of `A`**: the fused
`(alpha * x[xmap i]) * y[ymap j] + A[amap (i, j)]`. -/
theorem atLayout_gerGathered {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (i : FinHTuple rows) (j : FinHTuple cols) :
    (gerGathered alpha x xmap y ymap A amap ha).atLayout amap (i.prod j)
      = ROps.fma (alpha * x.atLayout xmap i) (y.atLayout ymap j) (A.atLayout amap (i.prod j)) := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def]
  exact getElem_gerGathered_dest alpha x xmap y ymap A amap ha i j ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩ rfl

/-- **The entries of `scatterOpt` at the indices of the layout**: the new value from the entry of `P` at the
row-major position of the index. -/
theorem atLayout_scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : FinHTuple shape) :
    (scatterOpt beta P C cmap hc).atLayout cmap i = newVal beta P[IndexType.toFin i] (C.atLayout cmap i) := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def]
  exact getElem_scatterOpt_dest beta P C cmap hc (IndexType.toFin i) ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _⟩
    (by rw [IndexType.fromFin_toFin])

/-- A sum over the row-major positions of a shape is the sum over its indices. -/
theorem sum_range_numel {p : Rank} (s : Shape p) (g : Nat → ℝ) (f : FinHTuple s → ℝ)
    (h : ∀ (k : Nat) (hk : k < s.numel), g k = f (IndexType.fromFin ⟨k, hk⟩)) :
    ∑ k ∈ Finset.range s.numel, g k = ∑ t : FinHTuple s, f t := by
  rw [Finset.sum_range, ← FinHTuple.Lemmas.sum_fromFin s]
  exact Finset.sum_congr rfl fun k _ => h k.val k.isLt

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The entries of `gemmNewRef` at the indices of the product, in every model**: `alpha` times the fused fold, in
the row-major order of the indices `k` of `ks`, of the products `A[amap (b, i, k)] * B[bmap (b, k, j)]`. -/
theorem getElem_gemmNewRef_idx {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tb : FinHTuple bs) (ti : FinHTuple is)
    (tj : FinHTuple js) :
    (gemmNewRef alpha A amap B bmap)[IndexType.toFin (tb.prod (ti.prod tj))]
      = alpha * Rounding.fmaSum
          (fun k => if h : k < ks.numel then A.atLayout amap (tb.prod (ti.prod (IndexType.fromFin ⟨k, h⟩))) else 0)
          (fun k => if h : k < ks.numel then B.atLayout bmap (tb.prod ((IndexType.fromFin ⟨k, h⟩ : FinHTuple ks).prod tj)) else 0)
          0 ks.numel := by
  rw [getElem_gemmNewRef, ← fmaSum_eq]
  have hi' := (IndexType.toFin ti).isLt
  have hj' := (IndexType.toFin tj).isLt
  have hg : (IndexType.toFin (tb.prod (ti.prod tj))).val
      = (IndexType.toFin tj).val + js.numel * ((IndexType.toFin ti).val + is.numel * (IndexType.toFin tb).val) := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod]
    show _ + is.numel * js.numel * _ = _
    ring
  have hJ : 0 < js.numel := by omega
  have hI : 0 < is.numel := by omega
  have d3 : (IndexType.toFin (tb.prod (ti.prod tj))).val % js.numel = (IndexType.toFin tj).val := by
    rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
  have dq : (IndexType.toFin (tb.prod (ti.prod tj))).val / js.numel
      = (IndexType.toFin ti).val + is.numel * (IndexType.toFin tb).val := by
    rw [hg, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hj', Nat.zero_add]
  have d2 : (IndexType.toFin (tb.prod (ti.prod tj))).val / js.numel % is.numel = (IndexType.toFin ti).val := by
    rw [dq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  have d1 : (IndexType.toFin (tb.prod (ti.prod tj))).val / (is.numel * js.numel) = (IndexType.toFin tb).val := by
    rw [Nat.mul_comm is.numel, ← Nat.div_div_eq_div_mul, dq, Nat.add_mul_div_left _ _ hI, Nat.div_eq_of_lt hi',
      Nat.zero_add]
  rw [d1, d2, d3]
  congr 1
  refine fmaSum_congr ks.numel fun k hk => ?_
  have hkk : (IndexType.toFin (IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩)).val = k := by
    rw [IndexType.toFin_fromFin]
  have pa : (IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k
      = (IndexType.toFin (tb.prod (ti.prod (IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩)))).val := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod, hkk]
    show _ = _ + is.numel * ks.numel * _
    ring
  have pb : (IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val
      = (IndexType.toFin (tb.prod ((IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩).prod tj))).val := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod, hkk]
    show _ = _ + ks.numel * js.numel * _
    ring
  rw [dite_eq_left hk, dite_eq_left hk, pa, pb, Layout.Lemmas.read_gather, Layout.Lemmas.read_gather]
  exact ⟨rfl, rfl⟩

end NumLean.KernelLang.Ops.Internal
