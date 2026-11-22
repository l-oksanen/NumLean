module

public import NumLean.Kernel.Ops.GemmD
public import NumLean.Kernel.Ops.Internal.Gemm
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# The batched matrix product through layouts as one launch: the proofs

The theorems about `gemmNewD` and `gemmD` (`Ops/GemmD.lean`), in the namespace `Ops.Lemmas`;
`Ops/GemmDLemmas.lean` lists the ones to use.

* `getElem_gemmLaunchD`, `getElem_gemmRunD`: the entry `b (I J) + i J + j` of the launch is `alpha` times the fold
  over `k` of the matrices of the batch element `b` (`GemmB.Lemmas.regB_store_mem`), for every tile;
* `dot_rowStridesD`, `pos_plainD`, `read_operandD`: a plain layout sends the index at the row-major position `e`
  to the entry `e`, so inside the shape an operand passed as it is reads as its gathered tensor;
* `gemmNewD_eq_gemmNewR`, `gemmNewD_eq`, `gemmD_eq`: **`gemmNewD` and `gemmD` are `gemmNewR`, `gemmNew` and
  `gemmR`** in every model, for any tensor of zeros.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

/-! ### Plain layouts -/

/-- With the row-major strides, the position of indices is their row-major position. -/
theorem dot_rowStridesD : ∀ (es ds : List Nat), Axes.dot ds (rowStridesD es) = (Axes.flat es ds : Int)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: es, d :: ds => by
    simp only [rowStridesD, Axes.dot, Axes.flat, dot_rowStridesD es ds]
    push_cast
    rfl

/-- **A plain layout sends the index at the row-major position `e` to the entry `e`.** -/
theorem pos_plainD {q : Rank} {shape : Shape q} {n : Nat} (l : Layout shape h(n)) (h : plainD l = true)
    (e : Fin shape.numel) :
    (l.eval (IndexType.fromFin (I := FinHTuple shape) e).val).toScalar = e.val := by
  simp only [plainD, Bool.and_eq_true, beq_iff_eq] at h
  have hi' : e.val < shape.toList.prod := by rw [← Axes.Lemmas.numel_eq_prod]; exact e.isLt
  have := Axes.Lemmas.layout_pos_fromFin l e.val e.isLt
  rw [h.1, h.2, Axes.Lemmas.digits_eq_dig _ _ hi', dot_rowStridesD, Axes.Lemmas.flat_dig _ _ hi', Int.zero_add]
    at this
  exact_mod_cast this.symm

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **Inside the shape, an operand passed to the product is read as its gathered tensor**: a plain layout selects
the entry `e` at the position `e`. -/
theorem read_operandD {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (e : Nat)
    (he : e < shape.numel) :
    (operandD xs xmap).view.read (e : Int) = (AnyBuf.ofTensor (Layout.gather xs xmap)).view.read (e : Int) := by
  unfold operandD
  split
  · rename_i h
    have hlt : e < n := by
      have := FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt
      rw [pos_plainD xmap h ⟨e, he⟩] at this
      exact this
    rw [AnyBuf.Lemmas.read_ofTensor _ ⟨e, he⟩, AnyBuf.Lemmas.read_ofTensor _ ⟨e, hlt⟩,
      Layout.Lemmas.getElem_gather, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
    symm
    apply Tensor.Lemmas.getElem_nat_congr
    exact pos_plainD xmap h ⟨e, he⟩
  · rfl

/-! ### The launch -/

/-- **The entry `b (I J) + i J + j` of the launch of `gemmRegB`**, on a grid of `NB * GY` rows of groups: `alpha`
times the fold over `k` of the matrices of the batch element `b`, for `b < NB` and `(i, j)` inside the product and
inside the grid. -/
theorem getElem_gemmLaunchD (k : Kernel) (wy wx gm gn kv v : Nat) (al : Bool)
    (hk : k = gemmRegB wy wx gm gn kv v al) (hv : 0 < v) (hkv : 0 < kv) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0) (alpha : R) (bA bB : AnyBuf R .real) (m : Nat)
    (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J) (hgi : i < GY * (wy * (gm * v)))
    (hgj : j < gxn * (wx * (gn * v))) (hd : b * (I * J) + i * J + j < m) :
    (gemmLaunchD k wy wx gm gn kv v al hk hv hkv I J K GY (NB * GY) gxn hal alpha bA bB m)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (GemmB.drop bA.view (b * (I * K))) (GemmB.drop bB.view (b * (K * J))) J K i j K := by
  subst hk
  have hs := GemmB.Lemmas.regB_store_mem wy wx gm gn kv v al hv hkv I J K GY NB gxn hal alpha bA.view bB.view b i j
    hb hi hj hgi hgj
  by_cases hc : gemmCoversD wy wx gm gn v I J GY (NB * GY) gxn m
  · simp only [gemmLaunchD, hc, ↓reduceDIte]
    exact (congrArg (fun t : R^[m] => t[(⟨_, hd⟩ : Fin m)])
      (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _)).trans
      (Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ _ _ hd hs)
  · simp only [gemmLaunchD, hc, ↓reduceDIte]
    exact Kernel.Lemmas.getElem_runNew_of_store _ _ _ _ _ _ _ _ hd hs

/-- **The entry `b (I J) + i J + j` of the product of `nb` matrices by any tile**: `alpha` times the fold over `k`
of the matrices of the batch element `b`. -/
theorem getElem_gemmRunD (t : GemmTileD) (al : Bool) (I J K nb : Nat) (hal : al = true → K % 4 = 0 ∧ J % 4 = 0)
    (alpha : R) (bA bB : AnyBuf R .real) (m : Nat) (b i j : Nat) (hb : b < nb) (hi : i < I) (hj : j < J)
    (hd : b * (I * J) + i * J + j < m) :
    (gemmRunD t al I J K nb hal alpha bA bB m)[(⟨_, hd⟩ : Fin m)]
      = alpha * Gemm.entry (GemmB.drop bA.view (b * (I * K))) (GemmB.drop bB.view (b * (K * J))) J K i j K := by
  cases t <;> cases al <;>
    exact getElem_gemmLaunchD _ _ _ _ _ _ _ _ rfl (by decide) (by decide) I J K _ nb _
      (by intro h; first | exact absurd h Bool.false_ne_true | exact hal h | (have := hal h; omega))
      alpha bA bB m b i j hb hi hj (lt_grid (by decide) hi) (lt_grid (by decide) hj) hd

/-! ### The product -/

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **`gemmNewD` is `gemmNewR`**, in every model, entry by entry: both are `alpha` times the same fused fold over
`k` of the gathered entries. -/
theorem gemmNewD_eq_gemmNewR {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (wide : Bool) :
    gemmNewD alpha A amap B bmap wide = gemmNewR alpha A amap B bmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  have hg : g.val < bs.numel * (is.numel * js.numel) := g.isLt
  have hIJ : 0 < is.numel * js.numel := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hg; omega
  have hI : 0 < is.numel := Nat.pos_of_mul_pos_right hIJ
  have hJ : 0 < js.numel := Nat.pos_of_mul_pos_left hIJ
  have hb : g.val / (is.numel * js.numel) < bs.numel := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hi : g.val / js.numel % is.numel < is.numel := Nat.mod_lt _ hI
  have hj : g.val % js.numel < js.numel := Nat.mod_lt _ hJ
  have hpos : g.val / (is.numel * js.numel) * (is.numel * js.numel) + g.val / js.numel % is.numel * js.numel
      + g.val % js.numel = g.val := by
    have h1 := Nat.div_add_mod g.val js.numel
    have h2 := Nat.div_add_mod (g.val / js.numel) is.numel
    have h3 : g.val / (is.numel * js.numel) = g.val / js.numel / is.numel := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h3]
    calc g.val / js.numel / is.numel * (is.numel * js.numel) + g.val / js.numel % is.numel * js.numel
          + g.val % js.numel
        = js.numel * (is.numel * (g.val / js.numel / is.numel) + g.val / js.numel % is.numel)
          + g.val % js.numel := by ring
      _ = g.val := by rw [h2, h1]
  have hd : g.val / (is.numel * js.numel) * (is.numel * js.numel) + g.val / js.numel % is.numel * js.numel
      + g.val % js.numel < (bs.prod (is.prod js)).numel := by rw [hpos]; exact g.isLt
  have key : (gemmNewD alpha A amap B bmap wide)[g]
      = alpha * Gemm.entry (GemmB.drop (operandD A amap).view (g.val / (is.numel * js.numel) * (is.numel * ks.numel)))
          (GemmB.drop (operandD B bmap).view (g.val / (is.numel * js.numel) * (ks.numel * js.numel)))
          js.numel ks.numel (g.val / js.numel % is.numel) (g.val % js.numel) ks.numel := by
    have hgd : g = ⟨_, hd⟩ := Fin.ext hpos.symm
    refine (congrArg (fun x : Fin _ => (gemmNewD alpha A amap B bmap wide)[x]) hgd).trans ?_
    unfold gemmNewD
    split
    · exact getElem_gemmRunD _ true _ _ _ _ _ alpha _ _ _ _ _ _ hb hi hj hd
    · exact getElem_gemmRunD _ false _ _ _ _ _ alpha _ _ _ _ _ _ hb hi hj hd
  rw [key, getElem_gemmNewR, entry_eq_fmaSum]
  congr 1
  refine fmaSum_congr ks.numel fun k hk => ⟨?_, ?_⟩
  · rw [GemmB.Lemmas.read_drop, read_operandD _ _ _ (Gemm.Lemmas.slot_lt hb (Gemm.Lemmas.slot_lt hi hk)),
      Nat.add_assoc]
  · rw [GemmB.Lemmas.read_drop, read_operandD _ _ _ (Gemm.Lemmas.slot_lt hb (Gemm.Lemmas.slot_lt hk hj)),
      Nat.add_assoc]

/-- **`gemmNewD` is `gemmNew`**, in every model, for any tensor of zeros. -/
theorem gemmNewD_eq {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel])
    (wide : Bool := false) :
    gemmNewD alpha A amap B bmap wide = gemmNew alpha A amap B bmap zero := by
  rw [gemmNewD_eq_gemmNewR, gemmNew_eq]

/-- **`gemmD` is `gemmR`**, in every model, for any tensor of zeros. -/
theorem gemmD_eq {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) (wide : Bool := false) :
    gemmD alpha beta A amap B bmap C cmap hc wide = gemmR alpha beta A amap B bmap C cmap hc zero := by
  unfold gemmD gemmR
  rw [gemmNewD_eq alpha A amap B bmap zero wide]

end

end NumLean.KernelLang.Ops.Lemmas
