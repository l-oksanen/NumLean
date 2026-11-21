module

public import NumLean.Kernel.Ring.Internal.Entries
public import NumLean.Rounding.FusedLemmas
public import NumLean.Rounding.Interface

/-!
# The rounding errors of the kernel operations: the updates and the matrix product

For a real scalar with `LawfulRoundingROps` (the floats, and the exact models with `u = η = 0`), the bounds of
`LawfulRoundingTensorRingOps` for the operations of `NumLean/Kernel/Ops/` whose entries are one expression or one
fused fold: `scalR`, `mulR`, `axpyR`, `axpySelfR`, `gerR`, `gemmNewR`, `gemmNew`, `gemmR`. Each is the entry of
the operation in every model (`Ring/Internal/Entries.lean`) and a bound of `NumLean/Rounding/FusedLemmas.lean`.
`Ring/TensorRingOpsLemmas.lean` lists the theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas NumLean.Rounding NumLean.LawfulRoundingROps

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

/-- `scalR`: `|fl(a xᵢ) - a xᵢ| ≤ u |a xᵢ| + η` at the scaled entries. -/
theorem scalR_error_le {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let out := (scalR a xs xmap hx).atLayout xmap i
    let exact := toReal a * toReal (xs.atLayout xmap i)
    ROps.IsFinite out → |toReal out - exact| ≤ u * |exact| + η := by
  intro u η out exact hfin
  have e : out = _ := atLayout_scalR a xs xmap hx i
  rw [e] at hfin ⊢
  exact mul_error_le hfin

/-- `mulR`: `|fl(yᵢ xᵢ) - yᵢ xᵢ| ≤ u |yᵢ xᵢ| + η` at the destination entries. -/
theorem mulR_error_le {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let out := (mulR xs xmap ys ymap hymap).atLayout ymap i
    let exact := toReal (ys.atLayout ymap i) * toReal (xs.atLayout xmap i)
    ROps.IsFinite out → |toReal out - exact| ≤ u * |exact| + η := by
  intro u η out exact hfin
  have e : out = _ := atLayout_mulR xs xmap ys ymap hymap i
  rw [e] at hfin ⊢
  exact mul_error_le hfin

/-- `axpyR` (one fused multiply-add per entry):
`|fl(yᵢ + a xᵢ) - (yᵢ + a xᵢ)| ≤ γ₂ (|a xᵢ| + |yᵢ|) + (1 + u) η`. -/
theorem axpyR_error_le {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (axpyR a xs xmap ys ymap hymap).atLayout ymap i
    let ax := toReal a * toReal (xs.atLayout xmap i)
    let y := toReal (ys.atLayout ymap i)
    ROps.IsFinite out → Rounding.GammaValid u 2 →
    |toReal out - (y + ax)| ≤ γ 2 * (|ax| + |y|) + (1 + u) * η := by
  intro u η γ out ax y hfin hu
  have e : out = _ := atLayout_axpyR a xs xmap ys ymap hymap i
  rw [e] at hfin ⊢
  exact Rounding.Lemmas.fma_axpy_error_le hfin hu

/-- `axpySelfR`: the bound of `axpyR_error_le`, with `x` read at `srcMap i` and `y` at `dstMap i` of the same
tensor. -/
theorem axpySelfR_error_le {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (axpySelfR a data srcMap dstMap hd).atLayout dstMap i
    let ax := toReal a * toReal (data.atLayout srcMap i)
    let y := toReal (data.atLayout dstMap i)
    ROps.IsFinite out → Rounding.GammaValid u 2 →
    |toReal out - (y + ax)| ≤ γ 2 * (|ax| + |y|) + (1 + u) * η := by
  intro u η γ out ax y hfin hu
  have e : out = _ := atLayout_axpySelfR a data srcMap dstMap hd i
  rw [e] at hfin ⊢
  exact Rounding.Lemmas.fma_axpy_error_le hfin hu

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `gerR` (the entry is `fma (α * xᵢ) yⱼ Aᵢⱼ`):
`|fl(Aᵢⱼ + α xᵢ yⱼ) - (Aᵢⱼ + α xᵢ yⱼ)| ≤ γ₃ (|α xᵢ yⱼ| + |Aᵢⱼ|) + (1 + u) ((1 + u) |yⱼ| + 1) η`. -/
theorem gerR_error_le {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (i : FinHTuple rows) (j : FinHTuple cols) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gerR alpha x xmap y ymap A amap ha).atLayout amap (i.prod j)
    let αxy := toReal alpha * toReal (x.atLayout xmap i) * toReal (y.atLayout ymap j)
    let a := toReal (A.atLayout amap (i.prod j))
    ROps.IsFinite out → Rounding.GammaValid u 3 →
    |toReal out - (a + αxy)| ≤
      γ 3 * (|αxy| + |a|) + (1 + u) * ((1 + u) * |toReal (y.atLayout ymap j)| + 1) * η := by
  intro u η γ out αxy a hfin hu
  have e : out = _ := atLayout_gerR alpha x xmap y ymap A amap ha i j
  rw [e] at hfin ⊢
  exact Rounding.Lemmas.fma_ger_error_le hfin hu

omit [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- **The entry a product stores at a destination**, `newVal beta (α * acc) c` (`α * acc` for `beta = none`, the
fused `β * c + α * acc` for `beta = some β`), for an accumulator `acc` with the bound of a fused sum of `N` terms
(`|acc - S| ≤ γ_N T + loopUnderflow u η N`, `|S| ≤ T`):
`|fl(α S + β c) - (α S + β c)| ≤ γ_{N+2} (|α| T + |β c|) + gemvUnderflow u η N |α|`, with `β = 0` for `none`. -/
theorem newVal_mul_error_le {al acc c : R} (beta : Option R) {N : ℕ} {S T : ℝ} (hST : |S| ≤ T)
    (hacc : ROps.IsFinite acc → |toReal acc - S|
      ≤ gamma (unitRoundoff R) N * T + loopUnderflow (unitRoundoff R) (underflowBound R) N)
    (hfin : ROps.IsFinite (newVal beta (al * acc) c))
    (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let βc := (beta.map toReal).getD 0 * toReal c
    |toReal (newVal beta (al * acc) c) - (toReal al * S + βc)|
      ≤ gamma u (N + 2) * (|toReal al| * T + |βc|) + gemvUnderflow u η N |toReal al| := by
  cases beta with
  | none =>
    have key := Rounding.Lemmas.mul_fused_error_le_of_approx hST hacc hfin hn
    simpa only [newVal, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key
  | some be =>
    exact Rounding.Lemmas.fma_mul_fused_error_le_of_approx hST hacc hfin hn

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The value `scatterOpt` gives a destination from the entry `(b, i, j)` of the batched product: the bound of
`LawfulRoundingTensorRingOps.tensorGemm_error_le`, with `N = ks.numel`. (For `gemmR_error_le` and
`gemmNew_error_le`.) -/
theorem newVal_gemmNewR_error_le {an bn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (c : R) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := newVal beta (gemmNewR alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))] c
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    let βc := (beta.map toReal).getD 0 * toReal c
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ k : FinHTuple ks, p k + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p βc hfin hn
  have e : out = _ := congrArg (fun v => newVal beta v c) (getElem_gemmNewR_idx alpha A amap B bmap b i j)
  rw [e] at hfin ⊢
  have key := newVal_mul_error_le beta (Finset.abs_sum_le_sum_abs _ _)
    (Rounding.Lemmas.fmaSum_zero_approx _ _ ks.numel (hn.mono unitRoundoff_nonneg (by omega))) hfin hn
  have hS := sum_range_numel ks (fun k => toReal (if h : k < ks.numel then
      A.atLayout amap (b.prod (i.prod (IndexType.fromFin ⟨k, h⟩))) else 0) * toReal (if h : k < ks.numel then
      B.atLayout bmap (b.prod ((IndexType.fromFin ⟨k, h⟩ : FinHTuple ks).prod j)) else 0)) p
    (fun k hk => by simp only [hk, ↓reduceDIte, p])
  have hT := sum_range_numel ks (fun k => |toReal (if h : k < ks.numel then
      A.atLayout amap (b.prod (i.prod (IndexType.fromFin ⟨k, h⟩))) else 0) * toReal (if h : k < ks.numel then
      B.atLayout bmap (b.prod ((IndexType.fromFin ⟨k, h⟩ : FinHTuple ks).prod j)) else 0)|) (fun k => |p k|)
    (fun k hk => by simp only [hk, ↓reduceDIte, p])
  rw [hS, hT] at key
  exact key

/-- `gemmNewR`: the bound of `LawfulRoundingTensorRingOps.tensorGemmNew_error_le` at the row-major position of the
index `(b, i, j)`, with `N = ks.numel`. -/
theorem gemmNewR_error_le {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemmNewR alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))]
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - toReal alpha * ∑ k : FinHTuple ks, p k| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p hfin hn
  have key := newVal_gemmNewR_error_le alpha none A amap B bmap (0 : R) b i j hfin hn
  simpa only [newVal, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key

/-- `gemmNew` (the register-blocked kernel or the batched one: the same entries): the bound of
`gemmNewR_error_le`. -/
theorem gemmNew_error_le {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel])
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemmNew alpha A amap B bmap zero)[IndexType.toFin (b.prod (i.prod j))]
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - toReal alpha * ∑ k : FinHTuple ks, p k| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  rw [gemmNew_eq]
  exact gemmNewR_error_le alpha A amap B bmap b i j

/-- `gemmR`: the bound of `LawfulRoundingTensorRingOps.tensorGemm_error_le` at the entry `(b, i, j)` of the
destination layout, with `N = ks.numel`; `beta = none` is the value `β = 0`. -/
theorem gemmR_error_le {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (gemmR alpha beta A amap B bmap C cmap hc zero).atLayout cmap (b.prod (i.prod j))
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    let β := (beta.map toReal).getD 0
    let βc := β * toReal (C.atLayout cmap (b.prod (i.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ k : FinHTuple ks, p k + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ out p β βc hfin hn
  have e : out = newVal beta (gemmNewR alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))]
      (C.atLayout cmap (b.prod (i.prod j))) := by
    show (scatterOpt beta (gemmNew alpha A amap B bmap zero) C cmap hc).atLayout cmap (b.prod (i.prod j)) = _
    rw [atLayout_scatterOpt, gemmNew_eq]
  rw [e] at hfin ⊢
  exact newVal_gemmNewR_error_le alpha beta A amap B bmap _ b i j hfin hn

end NumLean.KernelLang.Ops.Internal
