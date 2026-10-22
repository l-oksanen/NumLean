module

public import NumLean.Data.Vector.TensorAlgebra.Core
public import NumLean.Data.Vector.TensorType
public import NumLean.Interfaces.TensorIndexType

@[expose] public section

namespace NumLean.Vector

open Tensor Classical IndexType


theorem tensorSum_eq_sum [AddCommMonoid K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n)) :
    tensorSum xs xmap
    =
    ∑ i ∈ (NumLean.entries (0...shape)).toFinset, xs[xmap i] := by
  rw [tensorSum]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + xs[xmap i]) = _
  simpa using
    (Fold.fold_eq_sum
      (range := ((0 : Shape r)...shape))
      (f := fun i _hi => xs[xmap i])
      (init := (0 : K)))


theorem tensorSum_eq_sum' [AddCommMonoid K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n)) :
    tensorSum xs xmap
    =
    ∑ i : Fin shape.numel,
      let i := fromFin (I:=FinHTuple shape) i
      xs[xmap i] := by
  rw [tensorSum_eq_sum]
  rw [FinHTuple.sum_zeroRange_eq_fin]
  rfl


@[simp]
theorem getElem_tensorAxpy [Add K] [Mul K] {m n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorAxpy a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] + a * xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
  simp [tensorAxpy, hymap]


@[simp]
theorem getElem_tensorAxpySelf [Add K] [Mul K] {n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (data : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (idx : Nat) (hidx : idx < n) :
    (tensorAxpySelf a data srcMap dstMap hdst h)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[idx] + a * data[srcMap (dstMap.rangeNatInv idx hi)]
    else
      data[idx] := by
  simpa [tensorAxpySelf] using
    (Tensor.Layout.getElem_map₂ (layout := dstMap) (layout' := srcMap) (xs := data)
      (f := fun _ x y => x + a * y) hdst h.symm idx hidx)


@[simp]
theorem getElem_tensorScal [Mul K] {n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorScal a xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      a * xs[idx]
    else
      xs[idx] := by
  simp [tensorScal, hxmap]


theorem tensorDot_eq_sum [AddCommMonoid K] [Mul K] [Star K] {m n : Nat} {r : Rank}
    {shape : Shape r} (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap
    =
    ∑ i ∈ (NumLean.entries (0...shape)).toFinset, star xs[xmap i] * ys[ymap i] := by
  rw [tensorDot]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + star xs[xmap i] * ys[ymap i]) = _
  simpa using
    (Fold.fold_eq_sum
      (range := ((0 : Shape r)...shape))
      (f := fun i _hi => star xs[xmap i] * ys[ymap i])
      (init := (0 : K)))


open IndexType in
theorem tensorDot_eq_sum' [AddCommMonoid K] [Mul K] [Star K] {m n : Nat} {r : Rank}
    {shape : Shape r} (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap
    =
    ∑ i : Fin shape.numel,
      let i := fromFin (I:=FinHTuple shape) i
      star xs[xmap i] * ys[ymap i] := by
  rw [tensorDot_eq_sum]
  rw [FinHTuple.sum_zeroRange_eq_fin]
  rfl


@[simp]
theorem getElem_tensorMul [Mul K] {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorMul xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
  simp [tensorMul, hymap]


-- todo: we need variant of Fold.fold_eq_sum
-- theorem tensorProd_eq_prod [CommMonoid K] {n : Nat} {r : Rank} {shape : Shape r}
--     (xs : Vector K n) (xmap : Layout shape h(n)) :
--     tensorProd xs xmap
--     =
--     ∏ i ∈ (NumLean.entries (0...shape)).toFinset, xs[xmap i] := sorry


@[simp]
theorem getElem_tensorDiv [Div K] {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorDiv xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] / xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
  simp [tensorDiv, hymap]


@[simp]
theorem getElem_tensorInv [Inv K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorInv xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      (xs[idx])⁻¹
    else
      xs[idx] := by
  simp [tensorInv, hxmap]


@[simp]
theorem getElem_tensorGemv [CommRing K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (tensorGemv alpha beta A amap x xmap y ymap hymap)[idx]
    =
    if h : idx ∈ ymap.rangeNat then
      let ⟨i, hi⟩ := ymap.rangeNatInv idx h
      alpha * (∑ ⟨j,hj⟩ ∈ (NumLean.entries (0...cols)).toFinset,
        getElem A (amap (i.prod j) : Nat) (by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hi, (HTuple.Range.mem_iff_le_lt.mp hj).2⟩) * x[xmap j])
      +
      beta * y[idx]
    else
      y[idx] := by
  by_cases h : idx ∈ ymap.rangeNat
  · simp [tensorGemv, hymap, h, Fold.fold_eq_sum]
  · simp [tensorGemv, hymap, h]


theorem getElem_tensorGemv' [CommRing K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (tensorGemv alpha beta A amap x xmap y ymap hymap)[idx]
    =
    if h : idx ∈ ymap.rangeNat then
      let ⟨i, hi⟩ := ymap.rangeNatInv idx h
      alpha * (∑ j : Fin cols.numel,
        let j := fromFin (I:=FinHTuple cols) j
        getElem A (amap (i.prod j) : Nat) (by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hi, j.isLt⟩) * x[xmap j])
      +
      beta * y[idx]
    else
      y[idx] := by
  rw [getElem_tensorGemv]
  by_cases h : idx ∈ ymap.rangeNat
  · simp only [h, dite_eq_left]
    cases ymap.rangeNatInv idx h with
    | mk i hi =>
      rw [FinHTuple.sum_zeroRange_eq_fin]
      rfl
  · simp [h]


@[simp]
theorem getElem_tensorGer [Add K] [Mul K] {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Vector K xn) (xmap : Layout rows h(xn))
    (y : Vector K yn) (ymap : Layout cols h(yn))
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (tensorGer alpha x xmap y ymap A amap hamap)[idx]
    =
    if h : idx ∈ amap.rangeNat then
      let ⟨.prod i j, hij⟩ := amap.rangeNatInv idx h
      A[idx] + alpha *
        getElem x (xmap i : Nat) (by
          apply xmap.eval_toScalar_lt
          exact hij.1) *
        getElem y (ymap j : Nat) (by
          apply ymap.eval_toScalar_lt
          exact hij.2)
    else
      A[idx]
    := by
  by_cases h : idx ∈ amap.rangeNat
  · simp [tensorGer, hamap, h]
    cases amap.rangeNatInv idx h with
    | mk ij hij =>
      cases ij
      rfl
  · simp [tensorGer, hamap, h]


@[simp]
theorem getElem_tensorGemm [CommRing K]  {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod is ks) h(an))
    (B : Vector K bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (tensorGemm alpha beta A amap B bmap C cmap hcmap)[idx]
    =
    if h : idx ∈ cmap.rangeNat then
      let ⟨.prod i j, hij⟩ := cmap.rangeNatInv idx h
      alpha * (∑ ⟨k,hk⟩ ∈ (NumLean.entries (0...ks)).toFinset,
                 getElem A (amap (i.prod k) : Nat) (by
                   apply amap.eval_toScalar_lt
                   rw [HTuple.elementwiseLT_prod]
                   exact ⟨hij.1,
                     (HTuple.Range.mem_iff_le_lt.mp hk).2⟩) *
                 getElem B (bmap (k.prod j) : Nat) (by
                   apply bmap.eval_toScalar_lt
                   rw [HTuple.elementwiseLT_prod]
                   exact ⟨(HTuple.Range.mem_iff_le_lt.mp hk).2,
                     hij.2⟩))
      +
      beta * C[idx]
    else
      C[idx]
    := by
  by_cases h : idx ∈ cmap.rangeNat
  · simp [tensorGemm, hcmap, h, Fold.fold_eq_sum]
    cases cmap.rangeNatInv idx h with
    | mk ij hij =>
      cases ij
      rfl
  · simp [tensorGemm, hcmap, h]

theorem getElem_tensorGemm' [CommRing K] {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod is ks) h(an))
    (B : Vector K bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (tensorGemm alpha beta A amap B bmap C cmap hcmap)[idx]
    =
    if h : idx ∈ cmap.rangeNat then
      let ⟨.prod i j, hij⟩ := cmap.rangeNatInv idx h
      alpha * (∑ k : Fin ks.numel,
        let k := fromFin (I := FinHTuple ks) k
        getElem A (amap (i.prod k.val) : Nat) (by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hij.1, k.isLt⟩) *
        getElem B (bmap (k.val.prod j) : Nat) (by
          apply bmap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨k.isLt, hij.2⟩))
      +
      beta * C[idx]
    else
      C[idx] := by
  rw [getElem_tensorGemm]
  by_cases h : idx ∈ cmap.rangeNat
  · simp only [h, dite_eq_left]
    cases cmap.rangeNatInv idx h with
    | mk ij hij =>
      cases ij with
      | prod i j =>
        simp [FinHTuple.sum_zeroRange_eq_fin]
        rfl
  · simp [h]

/-! ## Elementwise kernels at tuple indices -/

theorem getElem_tensorAxpy_eval [Add K] [Mul K] {m n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (i : FinHTuple shape) :
    (tensorAxpy a xs xmap ys ymap hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      + a * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (ymap i : Nat) ∈ ymap.rangeNat := by simp
  rw [getElem_tensorAxpy]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.rangeNatInv_eval _ _ hymap]
  rfl

theorem getElem_tensorAxpySelf_eval [Add K] [Mul K] {n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (data : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (i : FinHTuple shape) :
    (tensorAxpySelf a data srcMap dstMap hdst h)[(dstMap i : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      + a * data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (dstMap i : Nat) ∈ dstMap.rangeNat := by simp
  rw [getElem_tensorAxpySelf]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.rangeNatInv_eval _ _ hdst]
  rfl

theorem getElem_tensorScal_eval [Mul K] {n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (i : FinHTuple shape) :
    (tensorScal a xs xmap hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    a * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (xmap i : Nat) ∈ xmap.rangeNat := by simp
  rw [getElem_tensorScal]
  simp only [hmem, ↓reduceDIte]

theorem getElem_tensorMul_eval [Mul K] {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (i : FinHTuple shape) :
    (tensorMul xs xmap ys ymap hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (ymap i : Nat) ∈ ymap.rangeNat := by simp
  rw [getElem_tensorMul]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.rangeNatInv_eval _ _ hymap]
  rfl

theorem getElem_tensorGer_eval [Add K] [Mul K] {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Vector K xn) (xmap : Layout rows h(xn))
    (y : Vector K yn) (ymap : Layout cols h(yn))
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols) :
    (tensorGer alpha x xmap y ymap A amap hamap)[(amap (i.prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      + alpha * x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        * y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (amap (i.prod j) : Nat) ∈ amap.rangeNat := by simp
  rw [getElem_tensorGer]
  simp only [hmem, ↓reduceDIte]
  rw [FinHTupleMap.rangeNatInv_eval _ _ hamap]
  rfl
