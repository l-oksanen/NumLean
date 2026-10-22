module

public import NumLean.Data.Vector.TensorAlgebra.Lemmas

@[expose] public section

/-!
# Loop shapes of the `Vector` tensor kernels

The reference bodies `for_all i in 0...shape do acc := acc + …` of `Vector.tensorSum`,
`tensorDot`, `tensorGemv` and `tensorGemm` are left folds over the row-major enumeration
`NumLean.entries (0...shape)`. These lemmas state that, needing only the scalar operations the
specifications use (no `CommRing`), so that rounding bounds for a left-to-right loop apply.

The bridges between sums over the enumeration and sums over `Fin shape.numel` are
`FinHTuple.sum_map_entries_zeroRange` and `FinHTuple.length_entries_zeroRange`
(`FinHTuple/Fold.lean`); the entries of the elementwise kernels at tuple indices are
`getElem_tensor*_eval` (`Lemmas.lean`).
-/

namespace NumLean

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

end Vector

end NumLean
