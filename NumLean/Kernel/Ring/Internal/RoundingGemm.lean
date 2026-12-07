/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ring.Internal.RoundingUpdate

/-!
# The rounding errors of the matrix product

For a real scalar with `LawfulRoundingROps`, the bounds of `LawfulRoundingTensorRingOps` for the plain batched
matrix product `Ops.gemmNew`, `Ops.gemm` (`Ops/Gemm.lean`): `gemmNew_error_le`, `gemm_error_le` (and
`scatterOptValue_gemmNew_error_le`, the
value `scatterOpt` stores). An entry is `alpha` times one fused fold of its products (`getElem_gemmNew_idx`,
`Ring/Internal/Entries.lean`), so `scatterOptValue_mul_error_le` with the bound of a fused sum gives it.

The bounds of the product by blocks, `Ops.gemmByBlocks`, `Ops.gemmNewByBlocks`, are in `Ring/RoundingLemmas.lean`:
it is equal to the plain product.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas NumLean.Rounding NumLean.LawfulRoundingROps

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The value `scatterOpt` gives a destination from the entry `(b, i, j)` of the batched product: the bound of
`LawfulRoundingTensorRingOps.tensorGemm_error_le`, with `N = ks.numel`. (For `gemm_error_le` and
`gemmNew_error_le`.) -/
theorem scatterOptValue_gemmNew_error_le {an bn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (c : R) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := scatterOptValue beta (gemmNew alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))] c
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    let βc := (beta.map toReal).getD 0 * toReal c
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ k : FinHTuple ks, p k + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p βc hfin hn
  have e : out = _ := congrArg (fun v => scatterOptValue beta v c) (getElem_gemmNew_idx alpha A amap B bmap b i j)
  rw [e] at hfin ⊢
  have key := scatterOptValue_mul_error_le beta (Finset.abs_sum_le_sum_abs _ _)
    (Rounding.Lemmas.fmaSum_zero_approx _ _ ks.numel (hn.mono unitRoundoff_nonneg (by omega))) hfin hn
  have hS := FinHTuple.Lemmas.sum_range_numel ks (fun k => toReal (if h : k < ks.numel then
      A.atLayout amap (b.prod (i.prod (IndexType.fromFin ⟨k, h⟩))) else 0) * toReal (if h : k < ks.numel then
      B.atLayout bmap (b.prod ((IndexType.fromFin ⟨k, h⟩ : FinHTuple ks).prod j)) else 0)) p
    (fun k hk => by simp only [hk, ↓reduceDIte, p])
  have hT := FinHTuple.Lemmas.sum_range_numel ks (fun k => |toReal (if h : k < ks.numel then
      A.atLayout amap (b.prod (i.prod (IndexType.fromFin ⟨k, h⟩))) else 0) * toReal (if h : k < ks.numel then
      B.atLayout bmap (b.prod ((IndexType.fromFin ⟨k, h⟩ : FinHTuple ks).prod j)) else 0)|) (fun k => |p k|)
    (fun k hk => by simp only [hk, ↓reduceDIte, p])
  rw [hS, hT] at key
  exact key

/-- `gemmNew`: the bound of `LawfulRoundingTensorRingOps.tensorGemmNew_error_le` at the row-major position of the
index `(b, i, j)`, with `N = ks.numel`. -/
theorem gemmNew_error_le {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemmNew alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))]
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - toReal alpha * ∑ k : FinHTuple ks, p k| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p hfin hn
  have key := scatterOptValue_gemmNew_error_le alpha none A amap B bmap (0 : R) b i j hfin hn
  simpa only [scatterOptValue, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key

/-- `gemm`: the bound of `LawfulRoundingTensorRingOps.tensorGemm_error_le` at the entry `(b, i, j)` of the
destination layout, with `N = ks.numel`; `beta = none` is the value `β = 0`. -/
theorem gemm_error_le {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemm alpha beta A amap B bmap C cmap hc).atLayout cmap (b.prod (i.prod j))
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    let β := (beta.map toReal).getD 0
    let βc := β * toReal (C.atLayout cmap (b.prod (i.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ k : FinHTuple ks, p k + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p β βc hfin hn
  have e : out = scatterOptValue beta (gemmNew alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))]
      (C.atLayout cmap (b.prod (i.prod j))) := by
    show (scatterOpt beta (gemmNew alpha A amap B bmap) C cmap hc).atLayout cmap (b.prod (i.prod j)) = _
    rw [atLayout_scatterOpt]
  rw [e] at hfin ⊢
  exact scatterOptValue_gemmNew_error_le alpha beta A amap B bmap _ b i j hfin hn

end NumLean.KernelLang.Ops.Internal
