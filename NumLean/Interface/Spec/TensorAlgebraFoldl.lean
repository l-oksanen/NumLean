module

public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

@[expose] public section

/-!
# Loop shapes of the `Vector` tensor kernels

The reference bodies `for_all i in 0...shape do acc := acc + …` of `Vector.tensorSum`,
`tensorDot`, `tensorGemv` and `tensorGemm` are left folds over the row-major enumeration
`NumLean.entries (0...shape)`. These lemmas state that, needing only the scalar operations the
specifications use (no `CommRing`), so that rounding bounds for a left-to-right loop apply.

The bridges between sums over the enumeration and sums over the index type `FinHTuple shape` are
`FinHTuple.sum_map_entries_ofEntry` and `FinHTuple.length_entries_zeroRange`
(`Loop/HTupleRangeLemmas.lean`); the entries of the elementwise kernels at tuple indices are
`getElem_tensor*_eval` (`NumLean/Interface/Spec/TensorAlgebraLemmas.lean` and
`NumLean/Interface/Spec/TensorKernelLemmas.lean`). The definitions are in
`NumLean/Interface/Spec/TensorAlgebra.lean`.
-/

namespace NumLean

namespace Vector

open Tensor Classical IndexType

variable {K : Type}
variable {m n : Nat} {r : Rank} {shape : Shape r}

theorem tensorSum_eq_foldl [Add K] [Zero K]
    (xs : Vector K n) (xmap : Layout shape h(n)) :
    tensorSum xs xmap
    =
    (NumLean.entries (0...shape)).foldl (fun acc i => acc + xs[xmap i.1]) 0 := by
  rw [tensorSum]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + xs[xmap i]) = _
  rw [LawfulFold.fold_eq_foldl]

/-- At the identity layout of `h(n)`, `tensorSum` is the left fold over `Fin n` of the entries. -/
theorem tensorSum_id_eq_foldl [Add K] [Zero K] (xs : Vector K n) :
    tensorSum xs (Layout.id h(n)) = Fin.foldl n (fun acc i => acc + xs[i]) 0 := by
  rw [tensorSum]
  change Fold.fold (0...n : Std.Rco Nat) 0 _ = _
  rw [Fold.fold_nat_eq_fin_foldl.{0, 0}]
  show Fin.foldl n _ 0 = _
  congr 1
  funext acc i
  simp [Fold.FinRangeView.fromFin, Fold.finViewNat]
  rfl

theorem tensorDot_eq_foldl [Add K] [Mul K] [Zero K] [Star K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap
    =
    (NumLean.entries (0...shape)).foldl
      (fun acc i => acc + star xs[xmap i.1] * ys[ymap i.1]) 0 := by
  rw [tensorDot]
  change Fold.fold (0...shape) 0 (fun i _hi acc => acc + star xs[xmap i] * ys[ymap i]) = _
  rw [LawfulFold.fold_eq_foldl]

theorem getElem_tensorGemv_eq_foldl [Add K] [Mul K] [Zero K] [Star K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows) :
    (tensorGemv conjA alpha beta A amap x xmap y ymap hymap)[(ymap i : Nat)]
    =
    let s := alpha * (NumLean.entries (0...cols)).foldl
      (fun acc j =>
        acc + starIf conjA A[amap (i.prod (FinHTuple.ofEntry j))] * x[xmap (FinHTuple.ofEntry j)]) 0
    match beta with
    | some β => s + β * y[ymap i]
    | none => s := by
  have hmem : (ymap i : Nat) ∈ ymap.rangeNat := by simp
  rw [tensorGemv, Tensor.Layout.getElem_map _ _ _ hymap]
  simp only [hmem, ↓reduceDIte]
  rw [FinHTupleMap.rangeNatInv_eval _ _ hymap]
  rw [LawfulFold.fold_eq_foldl]
  rfl

theorem getElem_tensorGemm_eq_foldl [Add K] [Mul K] [Zero K] [Star K] {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap)[(cmap (b.prod (i.prod j)) : Nat)]
    =
    let s := alpha * (NumLean.entries (0...ks)).foldl
      (fun acc k =>
        acc + starIf conjA A[amap (b.prod (i.prod (FinHTuple.ofEntry k)))] *
          starIf conjB B[bmap (b.prod ((FinHTuple.ofEntry k).prod j))]) 0
    match beta with
    | some β => s + β * C[cmap (b.prod (i.prod j))]
    | none => s := by
  have hmem : (cmap (b.prod (i.prod j)) : Nat) ∈ cmap.rangeNat := by simp
  rw [tensorGemm, Tensor.Layout.getElem_map _ _ _ hcmap]
  simp only [hmem, ↓reduceDIte]
  rw [FinHTupleMap.rangeNatInv_eval _ _ hcmap]
  dsimp only [FinHTuple.prod]
  simp only [LawfulFold.fold_eq_foldl]
  rfl

theorem getElem_tensorGemvNew_eq_foldl [Add K] [Mul K] [Zero K] [Star K] {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn)) (i : FinHTuple rows) :
    (tensorGemvNew conjA alpha A amap x xmap)[(FinHTupleMap.rowMajorMap rows i : Nat)]
    =
    alpha * (NumLean.entries (0...cols)).foldl
      (fun acc j =>
        acc + starIf conjA A[amap (i.prod (FinHTuple.ofEntry j))] * x[xmap (FinHTuple.ofEntry j)]) 0 :=
  getElem_tensorGemv_eq_foldl conjA alpha none A amap x xmap _ _
    (FinHTupleMap.injective_rowMajorMap rows) i

theorem getElem_tensorGemmNew_eq_foldl [Add K] [Mul K] [Zero K] [Star K] {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemmNew conjA conjB alpha A amap B bmap)[(FinHTupleMap.rowMajorMap
      (bs.prod (is.prod js)) (b.prod (i.prod j)) : Nat)]
    =
    alpha * (NumLean.entries (0...ks)).foldl
      (fun acc k =>
        acc + starIf conjA A[amap (b.prod (i.prod (FinHTuple.ofEntry k)))] *
          starIf conjB B[bmap (b.prod ((FinHTuple.ofEntry k).prod j))]) 0 :=
  getElem_tensorGemm_eq_foldl conjA conjB alpha none A amap B bmap _ _
    (FinHTupleMap.injective_rowMajorMap _) b i j

end Vector

end NumLean
