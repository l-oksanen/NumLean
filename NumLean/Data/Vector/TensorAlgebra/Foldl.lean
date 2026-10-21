module

public import NumLean.Data.Vector.TensorAlgebra.Lemmas

@[expose] public section

/-!
# Loop shapes of the `Vector` tensor kernels

The reference bodies `for_all i in 0...shape do acc := acc + …` of `Vector.tensorSum`,
`tensorDot`, `tensorGemv` and `tensorGemm` are left folds over the row-major enumeration
`NumLean.entries (0...shape)`. These lemmas state that, needing only the scalar operations the
specifications use (no `CommRing`), so that rounding bounds for a left-to-right loop apply.

They also give the entries of the elementwise kernels at tuple indices
(`getElem_tensor*_eval`: `ys[ymap i]` rather than a flat index with `rangeNatInv`), and the
bridges between sums over the enumeration and sums over `Fin shape.numel`.
-/

namespace NumLean

namespace FinHTuple

open Classical

/-- An entry of the enumeration `entries (0...ns)` as a bounded tuple. -/
@[inline]
def ofEntry {p : HTuple.Profile} {ns : HTuple Nat p}
    (j : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)}) : FinHTuple ns :=
  ⟨j.1, (HTuple.Range.mem_iff_le_lt.mp j.2).2⟩

theorem sum_map_entries_zeroRange {p : HTuple.Profile} {M : Type*} [AddCommMonoid M]
    (ns : HTuple Nat p) (g : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} → M) :
    ((NumLean.entries ((0 : HTuple Nat p)...ns)).map g).sum =
      ∑ i : Fin ns.numel,
        let idx := (equivFin ns).symm i
        g ⟨idx, val_mem_zero_shape idx⟩ := by
  rw [← sum_zeroRange_eq_fin,
    ← List.sum_toFinset _ (LawfulFold.entries_nodup.{0, 0, 0} ((0 : HTuple Nat p)...ns))]

theorem length_entries_zeroRange {p : HTuple.Profile} (ns : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).length = ns.numel := by
  have h := sum_map_entries_zeroRange ns (fun _ => (1 : ℕ))
  simpa using h

end FinHTuple

namespace Vector

open Tensor Classical IndexType

theorem tensorSum_eq_foldl [Add K] [Zero K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n)) :
    tensorSum xs xmap
    =
    (NumLean.entries (0...shape)).foldl (fun acc i => acc + xs[xmap i.1]) 0 := by
  rw [tensorSum]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + xs[xmap i]) = _
  rw [LawfulFold.fold_eq_foldl]

theorem tensorDot_eq_foldl [Add K] [Mul K] [Zero K] [Star K] {m n : Nat} {r : Rank}
    {shape : Shape r} (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap
    =
    (NumLean.entries (0...shape)).foldl
      (fun acc i => acc + star xs[xmap i.1] * ys[ymap i.1]) 0 := by
  rw [tensorDot]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + star xs[xmap i] * ys[ymap i]) = _
  rw [LawfulFold.fold_eq_foldl]

theorem getElem_tensorGemv_eq_foldl [Add K] [Mul K] [Zero K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows) :
    (tensorGemv alpha beta A amap x xmap y ymap hymap)[(ymap i : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    alpha * (NumLean.entries (0...cols)).foldl
      (fun acc j =>
        acc + A[(amap (i.prod (FinHTuple.ofEntry j)) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
          * x[(xmap (FinHTuple.ofEntry j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) 0
    + beta * y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (ymap i : Nat) ∈ ymap.rangeNat := by simp
  rw [tensorGemv, Tensor.Layout.getElem_map _ _ _ hymap]
  simp only [hmem, ↓reduceDIte]
  rw [FinHTupleMap.rangeNatInv_eval _ _ hymap]
  rw [LawfulFold.fold_eq_foldl]
  rfl

theorem getElem_tensorGemm_eq_foldl [Add K] [Mul K] [Zero K] {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod is ks) h(an))
    (B : Vector K bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemm alpha beta A amap B bmap C cmap hcmap)[(cmap (i.prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)
    =
    alpha * (NumLean.entries (0...ks)).foldl
      (fun acc k =>
        acc + A[(amap (i.prod (FinHTuple.ofEntry k)) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
          * B[(bmap ((FinHTuple.ofEntry k).prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) 0
    + beta * C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  have hmem : (cmap (i.prod j) : Nat) ∈ cmap.rangeNat := by simp
  rw [tensorGemm, Tensor.Layout.getElem_map _ _ _ hcmap]
  simp only [hmem, ↓reduceDIte]
  rw [FinHTupleMap.rangeNatInv_eval _ _ hcmap]
  dsimp only [FinHTuple.prod]
  simp only [LawfulFold.fold_eq_foldl]
  rfl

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

end Vector

end NumLean
