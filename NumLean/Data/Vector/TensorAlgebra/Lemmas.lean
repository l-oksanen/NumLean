module

public import NumLean.Data.Vector.TensorAlgebra.Core
public import NumLean.Data.Vector.TensorType
public import NumLean.Interfaces.TensorIndexType

@[expose] public section

namespace NumLean.Vector

open Tensor Classical IndexType

variable {K : Type}
variable {m n : Nat} {r : Rank} {shape : Shape r}


theorem tensorSum_eq_sum [AddCommMonoid K] (xs : Vector K n) (xmap : Layout shape h(n)) :
    tensorSum xs xmap
    =
    ∑ i : FinHTuple shape, xs[xmap i] := by
  rw [tensorSum]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + xs[xmap i]) = _
  rw [Fold.fold_eq_sum (f := fun i _hi => xs[xmap i]), zero_add]
  exact FinHTuple.sum_entries_zeroRange shape (fun i => xs[xmap i])


@[simp]
theorem getElem_tensorAxpy [Add K] [Mul K] (a : K)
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
theorem getElem_tensorAxpySelf [Add K] [Mul K] (a : K)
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
theorem getElem_tensorScal [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorScal a xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      a * xs[idx]
    else
      xs[idx] := by
  simp [tensorScal, hxmap]


@[simp]
theorem getElem_tensorMap (f : K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorMap f xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      f xs[idx]
    else
      xs[idx] := by
  simp [tensorMap, hxmap]


@[simp]
theorem getElem_tensorZip (f : K → K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective)
    (ys : Vector K m) (ymap : Layout shape h(m))
    (idx : Nat) (hidx : idx < n) :
    (tensorZip f xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then
      f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
    else
      xs[idx] := by
  simp [tensorZip, hxmap]


theorem tensorDot_eq_sum [AddCommMonoid K] [Mul K] [Star K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap
    =
    ∑ i : FinHTuple shape, star xs[xmap i] * ys[ymap i] := by
  rw [tensorDot]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + star xs[xmap i] * ys[ymap i]) = _
  rw [Fold.fold_eq_sum (f := fun i _hi => star xs[xmap i] * ys[ymap i]), zero_add]
  exact FinHTuple.sum_entries_zeroRange shape (fun i => star xs[xmap i] * ys[ymap i])


@[simp]
theorem getElem_tensorMul [Mul K]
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


@[simp]
theorem getElem_tensorDiv [Div K]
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
theorem getElem_tensorInv [Inv K]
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
theorem getElem_tensorGemv [AddCommMonoid K] [Mul K] [Star K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (tensorGemv conjA alpha beta A amap x xmap y ymap hymap)[idx]
    =
    if h : idx ∈ ymap.rangeNat then
      let i := ymap.rangeNatInv idx h
      let s := alpha * ∑ j : FinHTuple cols, starIf conjA A[amap (i.prod j)] * x[xmap j]
      match beta with
      | some β => s + β * y[idx]
      | none => s
    else
      y[idx] := by
  rw [tensorGemv, Tensor.Layout.getElem_map _ _ _ hymap]
  by_cases h : idx ∈ ymap.rangeNat
  · simp only [h, ↓reduceDIte]
    rw [Fold.fold_eq_sum, zero_add]
    have hs := FinHTuple.sum_entries_zeroRange cols
        (fun j => starIf conjA A[amap ((ymap.rangeNatInv idx h).prod j)] * x[xmap j])
    cases beta with
    | none => exact congrArg (alpha * ·) hs
    | some β => exact congrArg (fun s => alpha * s + β * y[idx]) hs
  · simp only [h, ↓reduceDIte]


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
      let (i, j) := FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)
      A[idx] + alpha * x[xmap i] * y[ymap j]
    else
      A[idx] := by
  rw [tensorGer, Tensor.Layout.getElem_map _ _ _ hamap]
  by_cases h : idx ∈ amap.rangeNat
  · simp only [h, ↓reduceDIte]
    generalize amap.rangeNatInv idx h = ij
    rcases ij with ⟨val, hij⟩
    cases val with | prod i j =>
    rfl
  · simp only [h, ↓reduceDIte]


@[simp]
theorem getElem_tensorGemm [AddCommMonoid K] [Mul K] [Star K] {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap)[idx]
    =
    if h : idx ∈ cmap.rangeNat then
      let (b, ij) := FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)
      let (i, j) := FinHTuple.prodEquiv is js ij
      let s := alpha * ∑ k : FinHTuple ks,
        starIf conjA A[amap (b.prod (i.prod k))] * starIf conjB B[bmap (b.prod (k.prod j))]
      match beta with
      | some β => s + β * C[idx]
      | none => s
    else
      C[idx] := by
  rw [tensorGemm, Tensor.Layout.getElem_map _ _ _ hcmap]
  by_cases h : idx ∈ cmap.rangeNat
  · simp only [h, ↓reduceDIte]
    generalize cmap.rangeNatInv idx h = bij
    rcases bij with ⟨val, hij⟩
    cases val with | prod b ij =>
    cases ij with | prod i j =>
    have hs := FinHTuple.sum_entries_zeroRange ks
        (fun k => starIf conjA A[amap ((⟨b, hij.1⟩ : FinHTuple bs).prod
            ((⟨i, hij.2.1⟩ : FinHTuple is).prod k))] *
          starIf conjB B[bmap ((⟨b, hij.1⟩ : FinHTuple bs).prod
            (k.prod (⟨j, hij.2.2⟩ : FinHTuple js)))])
    simp only []
    cases beta with
    | none => rw [Fold.fold_eq_sum, zero_add]; exact congrArg (alpha * ·) hs
    | some β => rw [Fold.fold_eq_sum, zero_add]; exact congrArg (fun s => alpha * s + β * C[idx]) hs
  · simp only [h, ↓reduceDIte]

/-- At a scalar with `star x = x` the conjugation flag of `tensorGemv` changes nothing. -/
theorem tensorGemv_conj_eq [Add K] [Mul K] [Zero K] [Star K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (hstar : ∀ x : K, star x = x) (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) :
    tensorGemv conjA alpha beta A amap x xmap y ymap hymap
    =
    tensorGemv false alpha beta A amap x xmap y ymap hymap := by
  simp only [tensorGemv, starIf, hstar, ite_self, Bool.false_eq_true]

/-- At a scalar with `star x = x` the conjugation flags of `tensorGemm` change nothing. -/
theorem tensorGemm_conj_eq [Add K] [Mul K] [Zero K] [Star K] {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (hstar : ∀ x : K, star x = x) (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) :
    tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
    =
    tensorGemm false false alpha beta A amap B bmap C cmap hcmap := by
  simp only [tensorGemm, starIf, hstar, ite_self, Bool.false_eq_true]

/-- The fresh-output `tensorGemv` equals `tensorGemv` at `none` into any destination `y` with the
row-major layout: the destination is never read and the layout covers every entry. -/
theorem tensorGemvNew_eq_tensorGemv [Add K] [Mul K] [Zero K] [Star K] {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn)) (y : Vector K rows.numel) :
    tensorGemvNew conjA alpha A amap x xmap
    =
    tensorGemv conjA alpha none A amap x xmap y
      (FinHTupleMap.rowMajorMap rows) (FinHTupleMap.injective_rowMajorMap rows) := by
  apply Vector.ext
  intro idx hidx
  have h := FinHTupleMap.mem_rangeNat_rowMajorMap rows hidx
  unfold tensorGemvNew tensorGemv
  rw [Tensor.Layout.getElem_map _ _ _ (FinHTupleMap.injective_rowMajorMap rows),
    Tensor.Layout.getElem_map _ _ _ (FinHTupleMap.injective_rowMajorMap rows)]
  simp only [h, ↓reduceDIte]

/-- The fresh-output `tensorGemm` equals `tensorGemm` at `none` into any destination `C` with the
row-major layout: the destination is never read and the layout covers every entry. -/
theorem tensorGemmNew_eq_tensorGemm [Add K] [Mul K] [Zero K] [Star K] {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Vector K (bs.prod (is.prod js)).numel) :
    tensorGemmNew conjA conjB alpha A amap B bmap
    =
    tensorGemm conjA conjB alpha none A amap B bmap C
      (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
      (FinHTupleMap.injective_rowMajorMap _) := by
  apply Vector.ext
  intro idx hidx
  have h := FinHTupleMap.mem_rangeNat_rowMajorMap (bs.prod (is.prod js)) hidx
  unfold tensorGemmNew tensorGemm
  rw [Tensor.Layout.getElem_map _ _ _ (FinHTupleMap.injective_rowMajorMap _),
    Tensor.Layout.getElem_map _ _ _ (FinHTupleMap.injective_rowMajorMap _)]
  simp only [h, ↓reduceDIte]

/-- Entry `i` of `tensorGemvNew`, at the flat row-major index of `i`. -/
theorem getElem_tensorGemvNew [AddCommMonoid K] [Mul K] [Star K] {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn)) (i : FinHTuple rows) :
    (tensorGemvNew conjA alpha A amap x xmap)[(FinHTupleMap.rowMajorMap rows i : Nat)]
    =
    alpha * ∑ j : FinHTuple cols, starIf conjA A[amap (i.prod j)] * x[xmap j] := by
  unfold tensorGemvNew
  rw [getElem_tensorGemv]
  simp only [FinHTupleMap.mem_rangeNat_eval, ↓reduceDIte,
    FinHTupleMap.rangeNatInv_eval _ _ (FinHTupleMap.injective_rowMajorMap rows)]

/-- Entry `(b, i, j)` of `tensorGemmNew`, at the flat row-major index of `(b, i, j)`. -/
theorem getElem_tensorGemmNew [AddCommMonoid K] [Mul K] [Star K] {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemmNew conjA conjB alpha A amap B bmap)[(FinHTupleMap.rowMajorMap
      (bs.prod (is.prod js)) (b.prod (i.prod j)) : Nat)]
    =
    alpha * ∑ k : FinHTuple ks,
      starIf conjA A[amap (b.prod (i.prod k))] * starIf conjB B[bmap (b.prod (k.prod j))] := by
  unfold tensorGemmNew
  rw [getElem_tensorGemm]
  simp only [FinHTupleMap.mem_rangeNat_eval, ↓reduceDIte,
    FinHTupleMap.rangeNatInv_eval _ _ (FinHTupleMap.injective_rowMajorMap _)]
  rfl

/-- At a scalar with `star x = x` the conjugation flag of `tensorGemvNew` changes nothing. -/
theorem tensorGemvNew_conj_eq [Add K] [Mul K] [Zero K] [Star K] {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (hstar : ∀ x : K, star x = x) (conjA : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn)) :
    tensorGemvNew conjA alpha A amap x xmap
    =
    tensorGemvNew false alpha A amap x xmap := by
  simp only [tensorGemvNew, tensorGemv_conj_eq hstar conjA]

/-- At a scalar with `star x = x` the conjugation flags of `tensorGemmNew` change nothing. -/
theorem tensorGemmNew_conj_eq [Add K] [Mul K] [Zero K] [Star K] {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (hstar : ∀ x : K, star x = x) (conjA conjB : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    tensorGemmNew conjA conjB alpha A amap B bmap
    =
    tensorGemmNew false false alpha A amap B bmap := by
  simp only [tensorGemmNew, tensorGemm_conj_eq hstar conjA conjB]

/-! ## Elementwise kernels at tuple indices

`getElem_tensor*_eval` read a kernel's output at `ymap i`, the application
(`FinHTupleMap.eval`) of the output layout at a tuple index `i`. -/

theorem getElem_tensorAxpy_eval [Add K] [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (i : FinHTuple shape) :
    (tensorAxpy a xs xmap ys ymap hymap)[(ymap i : Nat)] = ys[ymap i] + a * xs[xmap i] := by
  have hmem : (ymap i : Nat) ∈ ymap.rangeNat := by simp
  rw [getElem_tensorAxpy]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.rangeNatInv_eval _ _ hymap]
  rfl

theorem getElem_tensorAxpySelf_eval [Add K] [Mul K] (a : K)
    (data : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (i : FinHTuple shape) :
    (tensorAxpySelf a data srcMap dstMap hdst h)[(dstMap i : Nat)]
    =
    data[dstMap i] + a * data[srcMap i] := by
  have hmem : (dstMap i : Nat) ∈ dstMap.rangeNat := by simp
  rw [getElem_tensorAxpySelf]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.rangeNatInv_eval _ _ hdst]
  rfl

theorem getElem_tensorScal_eval [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (i : FinHTuple shape) :
    (tensorScal a xs xmap hxmap)[(xmap i : Nat)] = a * xs[xmap i] := by
  have hmem : (xmap i : Nat) ∈ xmap.rangeNat := by simp
  rw [getElem_tensorScal]
  simp only [hmem, ↓reduceDIte]
  rfl

theorem getElem_tensorMap_eval (f : K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (i : FinHTuple shape) :
    (tensorMap f xs xmap hxmap)[(xmap i : Nat)] = f xs[xmap i] := by
  have hmem : (xmap i : Nat) ∈ xmap.rangeNat := by simp
  rw [getElem_tensorMap]
  simp only [hmem, ↓reduceDIte]
  rfl

theorem getElem_tensorZip_eval (f : K → K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective)
    (ys : Vector K m) (ymap : Layout shape h(m)) (i : FinHTuple shape) :
    (tensorZip f xs xmap hxmap ys ymap)[(xmap i : Nat)] = f xs[xmap i] ys[ymap i] := by
  have hmem : (xmap i : Nat) ∈ xmap.rangeNat := by simp
  rw [getElem_tensorZip]
  simp only [hmem, ↓reduceDIte]
  simp only [FinHTupleMap.rangeNatInv_eval _ _ hxmap]
  rfl

theorem getElem_tensorMul_eval [Mul K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (i : FinHTuple shape) :
    (tensorMul xs xmap ys ymap hymap)[(ymap i : Nat)] = ys[ymap i] * xs[xmap i] := by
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
    (tensorGer alpha x xmap y ymap A amap hamap)[(amap (i.prod j) : Nat)]
    =
    A[amap (i.prod j)] + alpha * x[xmap i] * y[ymap j] := by
  have hmem : (amap (i.prod j) : Nat) ∈ amap.rangeNat := by simp
  rw [getElem_tensorGer]
  simp only [hmem, ↓reduceDIte]
  rw [FinHTupleMap.rangeNatInv_eval _ _ hamap]
  rfl
