module

public import NumLean.Tensor.Operations
public import NumLean.Tensor.HasFlatReprLemmas
public import NumLean.Tensor.ViewLemmas
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Mathlib.Analysis.SpecialFunctions.ExpLog

/-!
# Lemmas of the operations on tensors

The theorems about `Tensor/Operations.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* `getElem_curry` (`x.curry[i][j] = x[(i, j)]`), `getElem_uncurry`, and the `rfl` simp lemmas
  `curry_uncurry`, `uncurry_curry`;
* `getElem_push_castSucc`, `getElem_push_last`, `getElem_append_castAdd`, `getElem_append_natAdd`,
  `getElem_appendRows_castAdd`, `getElem_appendRows_natAdd`: the old entries keep their indices
  and the new ones are at `Fin.last`, `Fin.natAdd`;
* `getElem_transpose`, `transpose_transpose`;
* the maps: `getElem_map`, `map_eq_ofFn`, `getElem_zipWith`, `zipWith_eq_ofFn` and the reductions
  as folds, `mapMax_eq_foldl`, `mapSum_eq_foldl`, `mapSum_eq_foldl_fin`; the same for `cmap`,
  `czipWith`, `cmapMax`, `cmapSum`;
* `maxEntry_eq_foldl`, `minEntry_eq_foldl`, `minEntry_eq_neg_foldl`, `mapMax_eq_maxEntry_map`;
* `getElem_ofReal`, `getElem_re`, `getElem_im`;
* `sumExpSub_eq_foldl`, `getElem_softmax`, `logSumExp_eq`, `softmax_eq`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

/-! ## Tensors of tensors -/

section Curry

variable {X : Type u} {I : Type v} {J : Type w}
    {Ks : Type} {K nX nI nJ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

@[simp] theorem data_curry [IndexType I nI] [IndexType J nJ] (x : Tensor X (I × J)) :
    x.curry.data = x.data := rfl

@[simp] theorem data_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I) :
    x.uncurry.data = x.data := rfl

@[simp] theorem curry_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I) :
    x.uncurry.curry = x := rfl

@[simp] theorem uncurry_curry [IndexType I nI] [IndexType J nJ] (x : Tensor X (I × J)) :
    x.curry.uncurry = x := rfl

/-- Entry `j` of row `i` of `x.curry` is the entry `(i, j)` of `x`. -/
@[simp] theorem getElem_curry [IndexType I nI] [IndexType J nJ] (x : Tensor X (I × J)) (i : I)
    (j : J) : x.curry[i][j] = x[(i, j)] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  simp only [getElem_eq_get, Tensor.get, HasFlatRepr.get, readBlock]
  rw [ArrayType.get_ofFn]
  refine ArrayType.get_congr _ ?_ _ _
  simp only [offset, flatLength_eq_mul, IndexType.toFin_prod, finProdFinEquiv_apply_val]
  ring

/-- Entry `(i, j)` of `x.uncurry` is entry `j` of the entry `i` of `x`. -/
@[simp] theorem getElem_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I)
    (i : I) (j : J) : x.uncurry[(i, j)] = x[i][j] := by
  rw [← getElem_curry, curry_uncurry]

end Curry

/-! ## Growing a tensor along its leading axis -/

section Append

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

variable {m n nJ : Nat} {J : Type v'} [IndexType J nJ]

@[simp]
theorem data_push (xs : Tensor X (Fin n)) (x : X) :
    (xs.push x).data = HasFlatRepr.push xs.data x := rfl

@[simp]
theorem data_append (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) :
    (xs.append ys).data = ArrayType.append xs.data ys.data := rfl

@[simp]
theorem data_appendRows (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J)) :
    (xs.appendRows ys).data = ArrayType.append xs.data ys.data := rfl

omit [HasDefaultFlatRepr X Ks] in
/-- `HasFlatRepr.get` at the offset `size xs.data + off` of an appended storage reads `ys` at
`off`. -/
private theorem get_append_offset (xs ys : Ks) (off off' : Nat)
    (h : off = ArrayType.size xs + off') (hoff : off + nX ≤ ArrayType.size (ArrayType.append xs ys))
    (hoff' : off' + nX ≤ ArrayType.size ys) :
    HasFlatRepr.get (X := X) (ArrayType.append xs ys) off hoff =
      HasFlatRepr.get (X := X) ys off' hoff' := by
  subst h
  have hs : ArrayType.size xs ≤ ArrayType.size xs + off' := Nat.le_add_right _ _
  rw [HasFlatRepr.get_append_right _ _ _ hs (by rw [ArrayType.size_append] at hoff; exact hoff)]
  simp only [Nat.add_sub_cancel_left]

theorem getElem_push_castSucc (xs : Tensor X (Fin n)) (x : X) (i : Fin n) :
    (xs.push x)[i.castSucc] = xs[i] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  exact HasFlatRepr.get_push_lt _ _ _ _

theorem getElem_push_last (xs : Tensor X (Fin n)) (x : X) :
    (xs.push x)[Fin.last n] = x := by
  rw [getElem_eq_get, get]
  simp only [offset, data_push, IndexType.toFin]
  have key : ∀ (off : Nat) (h : off = ArrayType.size xs.data) hh,
      HasFlatRepr.get (HasFlatRepr.push xs.data x) off hh = x := by
    intro off h hh; subst h; exact HasFlatRepr.get_push_eq _ _
  exact key _ (by simp [xs.size_data]) _

theorem getElem_append_castAdd (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) (i : Fin m) :
    (xs.append ys)[i.castAdd n] = xs[i] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [offset, data_append, IndexType.toFin]
  exact HasFlatRepr.get_append_left _ _ _ _

theorem getElem_append_natAdd (xs : Tensor X (Fin m)) (ys : Tensor X (Fin n)) (j : Fin n) :
    (xs.append ys)[j.natAdd m] = ys[j] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [offset, data_append, IndexType.toFin]
  refine get_append_offset _ _ _ _ ?_ _ _
  rw [xs.size_data]
  simp [Fin.natAdd, Nat.add_mul]

theorem getElem_appendRows_castAdd (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J))
    (i : Fin m) (j : J) :
    (xs.appendRows ys)[(i.castAdd n, j)] = xs[(i, j)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [data_appendRows]
  exact HasFlatRepr.get_append_left _ _ _ (offset_add_width_le_size xs (i, j))

theorem getElem_appendRows_natAdd (xs : Tensor X (Fin m × J)) (ys : Tensor X (Fin n × J))
    (i : Fin n) (j : J) :
    (xs.appendRows ys)[(i.natAdd m, j)] = ys[(i, j)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get]
  simp only [data_appendRows]
  refine get_append_offset _ _ _ _ ?_ _ _
  rw [xs.size_data]
  simp only [offset, IndexType.toFin, Fin.natAdd]
  ring

end Append

/-! ## The transpose of a matrix -/

section Transpose

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type*} {nI : ℕ} [IndexType I nI] {J : Type*} {nJ : ℕ} [IndexType J nJ]

section Lemmas

omit [HasDefaultFlatRepr R Rs] in
/-- Entry `(a, b)` of the swap view of `B` reads `B` at `(b, a)`. -/
@[simp]
theorem index_mkView_swapLayout {X : Type*} {nX : ℕ} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {m n : ℕ} (B : Tensor X (Fin m × Fin n)) (a : Fin n) (b : Fin m) :
    (B.mkView (Layout.swap h(n) h(m)) (J := Fin n × Fin m)).index (a, b) = (b, a) := by
  simp only [View.index, Tensor.mkView, TensorIndexType.fromFinHTuple, Equiv.symm_apply_eq]
  apply FinHTuple.Lemmas.ext
  simp [FinHTupleMap.Lemmas.evalFin_val, TensorIndexType.toFinHTuple, TensorIndexTypeOfRank.tensorEquiv,
    FinHTuple.prodEquiv, FinHTuple.equivFin, IndexType.equivFin]

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transpose (A : Tensor R (I × J)) (i : I) (j : J) : A.transpose[j, i] = A[i, j] := by
  have hji : (fromFin (Fin.cast rfl (toFin (j, i))) : Fin nJ × Fin nI) = (toFin j, toFin i) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨rfl, rfl⟩
  have hij : (fromFin (Fin.cast rfl (toFin (toFin i, toFin j))) : I × J) = (i, j) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨IndexType.fromFin_toFin i, IndexType.fromFin_toFin j⟩
  rw [transpose, getElem_reindex, hji, View.getElem_extract, index_mkView_swapLayout, Tensor.mkView,
    getElem_reindex, hij]

@[simp]
theorem transpose_transpose (A : Tensor R (I × J)) : A.transpose.transpose = A := by
  ext ⟨i, j⟩
  rw [getElem_transpose, getElem_transpose]

section TransposeBlocks

universe u

variable {X : Type u} {Ks K : Type} {nX : ℕ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transposeBlocks (A : Tensor X (I × J)) (i : I) (j : J) :
    A.transposeBlocks[j, i] = A[i, j] := by
  simp only [transposeBlocks, getElem_ofFn]

/-- At a scalar entry `transposeBlocks` is `transpose`. -/
theorem transposeBlocks_eq_transpose (A : Tensor R (I × J)) : A.transposeBlocks = A.transpose := by
  ext ⟨j, i⟩
  rw [getElem_transposeBlocks, getElem_transpose]

end TransposeBlocks

end Lemmas

end Transpose

/-! ## Element-wise maps and map-reductions

The laws of the maps and reductions of `Tensor/Operations.lean`: the entries of `Tensor.map`, `zipWith` and of the complex `cmap`, `czipWith` (`getElem_map`,
`getElem_zipWith`, `getElem_cmap`, `getElem_czipWith`), their equalities with `Tensor.ofFn`
(`map_eq_ofFn`, …) and the `Fin.foldl` loops of the reductions (`mapMax_eq_foldl`,
`mapSum_eq_foldl`, `mapSum_eq_foldl_fin` and the `cmapMax`/`cmapSum` twins), for storages with
lawful kernels (`LawfulTensorKernelOps`, `LawfulComplexTensorKernelOps`). -/

section Map

section Real

variable {K Ks I : Type} {nI : Nat} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [IndexType I nI] [TensorKernelOps Ks K]

variable [LawfulTensorKernelOps Ks K] {nparam : Nat}

section Unary

variable {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)

@[simp]
theorem getElem_map (x : Tensor K I) (hk : IsKernel₁ k params f) (i : I) :
    (x.map f hk)[i] = f x[i] := by
  unfold map
  rw [getElem_reindex_of_fin, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    TensorKernelOps.getElem_tensorMap_id]
  rfl

/-- `map` is `Tensor.ofFn` of the function applied to the entries. -/
theorem map_eq_ofFn (x : Tensor K I) (hk : IsKernel₁ k params f) :
    x.map f hk = Tensor.ofFn fun i => f x[i] :=
  Tensor.Lemmas.ext fun i => by simp

/-- `mapMax` is the left fold of `ROps.max` over `f` of the entries, starting at the first
entry. -/
theorem mapMax_eq_foldl {n : Nat} (x : Tensor K (Fin (n + 1))) (hk : IsKernel₁ k params f) :
    x.mapMax f hk = Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[(0 : Fin (n + 1))]) := by
  unfold mapMax
  rw [LawfulTensorKernelOps.tensorMapMax_eq_foldl]
  simp only [Tensor.Lemmas.atLayout_id_ofFin]

/-- `mapSum` is the left fold of `+` over `f` of the entries, from `0`, in the order of
`IndexType.fromFin`. -/
theorem mapSum_eq_foldl (x : Tensor K I) (hk : IsKernel₁ k params f) :
    x.mapSum f hk = Fin.foldl nI (fun s j => s + f x[(IndexType.fromFin j : I)]) 0 := by
  unfold mapSum
  rw [LawfulTensorKernelOps.tensorMapSum_eq_vector_tensorSum]
  exact tensorSum_map_reindex_eq_foldl f x

/-- `mapSum` over `Fin n` is the left fold of `+` over `f` of the entries, from `0`. -/
theorem mapSum_eq_foldl_fin {n : Nat} (x : Tensor K (Fin n)) (hk : IsKernel₁ k params f) :
    x.mapSum f hk = Fin.foldl n (fun s i => s + f x[i]) 0 :=
  mapSum_eq_foldl f x hk

end Unary

section Binary

variable {k : KernelExpr K 2 nparam} {params : Fin nparam → K} (f : K → K → K)

@[simp]
theorem getElem_zipWith (x y : Tensor K I) (hk : IsKernel₂ k params f) (i : I) :
    (x.zipWith f y hk)[i] = f x[i] y[i] := by
  unfold zipWith
  rw [getElem_reindex_of_fin, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    TensorKernelOps.getElem_tensorZip_id]
  rfl

/-- `zipWith` is `Tensor.ofFn` of the function applied to the entries. -/
theorem zipWith_eq_ofFn (x y : Tensor K I) (hk : IsKernel₂ k params f) :
    x.zipWith f y hk = Tensor.ofFn fun i => f x[i] y[i] :=
  Tensor.Lemmas.ext fun i => by simp

end Binary

end Real

section Complex

variable {R K Ks I : Type} {nI : Nat} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [IndexType I nI] [ComplexTensorKernelOps Ks K]

variable [LawfulComplexTensorKernelOps Ks K] {nrparam ncparam : Nat}

section Unary

variable {k : ComplexKernelExpr R K 1 nrparam ncparam}
  {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → K)

@[simp]
theorem getElem_cmap (x : Tensor K I)
    (hk : IsComplexKernel₁ k rparams cparams f) (i : I) :
    (x.cmap f hk)[i] = f x[i] := by
  unfold cmap
  rw [getElem_reindex_of_fin, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    ComplexTensorKernelOps.getElem_tensorMap_id]
  rfl

/-- `cmap` is `Tensor.ofFn` of the function applied to the entries. -/
theorem cmap_eq_ofFn (x : Tensor K I)
    (hk : IsComplexKernel₁ k rparams cparams f) :
    x.cmap f hk = Tensor.ofFn fun i => f x[i] :=
  Tensor.Lemmas.ext fun i => by simp

end Unary

section Binary

variable {k : ComplexKernelExpr R K 2 nrparam ncparam}
  {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → K → K)

@[simp]
theorem getElem_czipWith (x y : Tensor K I) (hk : IsComplexKernel₂ k rparams cparams f) (i : I) :
    (x.czipWith f y hk)[i] = f x[i] y[i] := by
  unfold czipWith
  rw [getElem_reindex_of_fin, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    ComplexTensorKernelOps.getElem_tensorZip_id]
  rfl

/-- `czipWith` is `Tensor.ofFn` of the function applied to the entries. -/
theorem czipWith_eq_ofFn (x y : Tensor K I) (hk : IsComplexKernel₂ k rparams cparams f) :
    x.czipWith f y hk = Tensor.ofFn fun i => f x[i] y[i] :=
  Tensor.Lemmas.ext fun i => by simp

end Binary

section RealValued

variable {k : RealKernelExpr R K 1 nrparam ncparam}
  {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → R)

/-- `cmapMax` is the left fold of `ROps.max` over `f` of the entries, starting at the first
entry. -/
theorem cmapMax_eq_foldl {n : Nat} (x : Tensor K (Fin (n + 1)))
    (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapMax f hk = Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[(0 : Fin (n + 1))]) := by
  unfold cmapMax
  rw [LawfulComplexTensorKernelOps.tensorMapMax_eq_foldl]
  simp only [Tensor.Lemmas.atLayout_id_ofFin]

/-- `cmapSum` is the left fold of `+` over `f` of the entries, from `0`, in the order of
`IndexType.fromFin`. -/
theorem cmapSum_eq_foldl (x : Tensor K I)
    (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapSum f hk = Fin.foldl nI (fun s j => s + f x[(IndexType.fromFin j : I)]) 0 := by
  unfold cmapSum
  rw [LawfulComplexTensorKernelOps.tensorMapSum_eq_vector_tensorSum]
  exact tensorSum_map_reindex_eq_foldl f x

/-- `cmapSum` over `Fin n` is the left fold of `+` over `f` of the entries, from `0`. -/
theorem cmapSum_eq_foldl_fin {n : Nat}
    (x : Tensor K (Fin n)) (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapSum f hk = Fin.foldl n (fun s i => s + f x[i]) 0 :=
  cmapSum_eq_foldl f x hk

end RealValued

end Complex

end Map

/-! ## The max and min reductions of a nonempty vector -/

section MaxEntry

section Spec

variable {K Ks : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorKernelOps Ks K] [LawfulTensorKernelOps Ks K] {n : ℕ} (x : Tensor K (Fin (n + 1)))

/-- `maxEntry` is the left fold of `ROps.max` over the entries, starting at the first entry. -/
theorem maxEntry_eq_foldl :
    x.maxEntry = Fin.foldl n (fun m i => ROps.max m x[i.succ]) x[(0 : Fin (n + 1))] :=
  mapMax_eq_foldl _ x _

/-- `minEntry` is the negated left fold of `ROps.max` over the negated entries, starting at the
negated first entry. -/
theorem minEntry_eq_neg_foldl :
    x.minEntry = -Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[(0 : Fin (n + 1))]) := by
  unfold minEntry
  rw [mapMax_eq_foldl _ x _]

/-- `mapMax f` is `maxEntry` of the mapped tensor, so the bounds of `maxEntry` apply to it. -/
theorem mapMax_eq_maxEntry_map (f : K → K) {nparam : ℕ} {k : KernelExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsKernel₁ k params f) :
    x.mapMax f hk = (x.map f hk).maxEntry := by
  rw [maxEntry_eq_foldl, mapMax_eq_foldl]
  simp only [getElem_map]

section Exact

variable [ToReal K] [LawfulROps K]

open scoped Bridge in
/-- The fold of `ROps.min` is the negated fold of `ROps.max` on negated entries and start. -/
private theorem foldl_min_eq_neg_foldl_max {m : ℕ} (y : Fin m → K) (m₀ : K) :
    Fin.foldl m (fun s i => ROps.min s (y i)) m₀ =
      -Fin.foldl m (fun s i => ROps.max s (-y i)) (-m₀) := by
  induction m generalizing m₀ with
  | zero => simp [Fin.foldl_zero, neg_neg]
  | succ m ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ih, LawfulROps.min_eq_neg_max_neg, neg_neg]

/-- `minEntry` is the left fold of `ROps.min` over the entries, starting at the first entry
(the same shape as `maxEntry_eq_foldl`). -/
theorem minEntry_eq_foldl :
    x.minEntry = Fin.foldl n (fun m i => ROps.min m x[i.succ]) x[(0 : Fin (n + 1))] := by
  rw [minEntry_eq_neg_foldl, foldl_min_eq_neg_foldl_max]

end Exact

end Spec

end MaxEntry

/-! ## Real embedding, real and imaginary parts -/

section RealImag

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
  {I : Type v} {nI : Nat} [IndexType I nI]

@[simp] theorem getElem_ofReal (x : Tensor R I) (i : I) :
    (ofReal (K := K) x)[i] = RCOps.make x[i] 0 := by
  simp [getElem_eq_get, get, ofReal, offset, HasFlatRepr.get]

@[simp] theorem getElem_re (z : Tensor K I) (i : I) : (re z)[i] = RCOps.re z[i] := by
  simp [getElem_eq_get, get, re, offset, HasFlatRepr.get]

@[simp] theorem getElem_im (z : Tensor K I) (i : I) : (im z)[i] = RCOps.im z[i] := by
  simp [getElem_eq_get, get, im, offset, HasFlatRepr.get]

end RealImag

end NumLean.Tensor.Lemmas

/-! ## `logsumexp` and `softmax`

`sumExpSub_eq_foldl`, `getElem_softmax`, and at exact arithmetic `logSumExp_eq` (Mathlib-style
`Real.logSumExp` of the real image) and `softmax_eq`. -/

namespace NumLean.Tensor

open NumLean.Tensor.Lemmas NumLean.Rounding

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

section Kernel

variable [TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R]

section Spec

variable {n : ℕ} (x : R^[n + 1])

/-- `sumExpSub` is the left-to-right loop from `0` over the shifted exponentials. -/
theorem Lemmas.sumExpSub_eq_foldl (m : R) :
    x.sumExpSub m = Fin.foldl (n + 1) (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  mapSum_eq_foldl_fin _ x _

open NumLean.Tensor.Lemmas

/-- The entries of `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. -/
theorem Lemmas.getElem_softmax (i : Fin (n + 1)) :
    x.softmax[i] = ROps.exp (x[i] - x.maxEntry) / x.sumExpSub x.maxEntry := by
  simp only [softmax, getElem_map]

end Spec

section Exact

variable [ToReal R] [LawfulROps R] {n : ℕ} (x : R^[n + 1])

/-- `toReal` of a left-to-right sum is the sum of the `toReal`s: `toReal` is additive. -/
private theorem Lemmas.toReal_foldl_add {k : ℕ} (f : Fin k → R) (a : R) :
    toReal (Fin.foldl k (fun s i => s + f i) a) = toReal a + ∑ i, toReal (f i) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ, ih, LawfulRCOps.toReal_add (K := R), Fin.sum_univ_succ]
    ring

/-- The exact value of the shifted sum: `sumExpSub x m` is `∑ i, exp (xᵢ - m)` for any shift `m`. -/
theorem Lemmas.toReal_sumExpSub (m : R) :
    toReal (x.sumExpSub m) = ∑ i, Real.exp (toRealVec x i - toReal m) := by
  rw [sumExpSub_eq_foldl, toReal_foldl_add, LawfulRCOps.toReal_zero (K := R), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LawfulROps.exp_eq_ofReal, LawfulROps.toReal_ofReal, LawfulROps.toReal_sub, toRealVec_apply]

/-- `logSumExp` is exact at an exact `R`: `toReal x.logSumExp = log (Σ exp xᵢ)`. The shift
`m = x.maxEntry` cancels for every `m`, so nothing is known about `maxEntry`. -/
theorem Lemmas.logSumExp_eq : toReal x.logSumExp = Real.logSumExp (toRealVec x) := by
  rw [logSumExp, LawfulRCOps.toReal_add (K := R), LawfulROps.log_eq_ofReal,
    LawfulROps.toReal_ofReal, toReal_sumExpSub]
  have h := Real.logSumExp_sub_const (toRealVec x) (toReal x.maxEntry)
  simp only [Real.logSumExp] at h ⊢
  linarith

/-- `softmax` is exact at an exact `R`: `toReal x.softmax[i] = exp xᵢ / Σ exp xⱼ`. -/
theorem Lemmas.softmax_eq (i : Fin (n + 1)) :
    toReal (x.softmax[i]) = Real.softmax (toRealVec x) i := by
  rw [getElem_softmax, LawfulROps.toReal_div, LawfulROps.exp_eq_ofReal,
    LawfulROps.toReal_ofReal, LawfulROps.toReal_sub, toReal_sumExpSub,
    ← Real.softmax_sub_const (toRealVec x) (toReal x.maxEntry) i]
  simp [Real.softmax]

end Exact

end Kernel

end NumLean.Tensor
