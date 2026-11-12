module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Gamma
public import NumLean.Mathlib.Rounding.Kernels

@[expose] public section

/-!
# Kernel bounds for `TensorRingOps` on real scalars

`LawfulRoundingTensorRingOps Ks R` states, for the `TensorRingOps Ks R` kernels over a real scalar
`R` (`ROps R`, read through `toReal`), componentwise bounds of the computed result against the exact
real result, as in the prototype `LeanRounding/BLAS.lean`.

Each field names its constants with `let`: `N` the number of summed terms, `u := unitRoundoff R`,
`η := underflowBound R`, `γ := Rounding.gamma u`. Operands are read through their layouts with
`Tensor.atLayout` (`xs.atLayout xmap j` is `xs[xmap j]`), and exact sums run over the index tuples
`j : FinHTuple shape`, as in `TensorRingOps.tensorSum_eq_sum`. Outputs are stated at the positions of
the output layout (`ymap i`, `amap (i.prod j)`, `cmap (b.prod (i.prod j))` with the batch index
`b`); entries outside the layout are not stated. Every field assumes that the **computed value is finite**
(`ROps.IsFinite`) and, where `γ k` appears, `Rounding.GammaValid u k`. The underflow terms are
`Rounding.loopUnderflow u η N = (1 + γ(N-1)) N η` for the dot product and
`Rounding.gemvUnderflow u η N |α| = ((1+u)² (1+γ(N-1)) |α| N + 2 (1+u)) η` for `gemv`/`gemm`.

The laws hold for **every IEEE evaluation** of the kernels: a binary summation tree with `N` leaves
has depth at most `N - 1`, so the bounds with `γ (N - 1)` hold for every summation order (rule 5 of
the plan), with and without FMA, provided the C kernels are compiled with `-ffp-contract=off`.
At `ℝ` the instance is exact (`u = η = 0`).

The sesquilinear `tensorDot` and the conjugation flags of `tensorGemv`/`tensorGemm` are stated
without `star`: on real scalars `star` is the identity (`LawfulRoundingROps.star_eq`). A `beta = none`
call has the value `β = 0`. Complex scalars are covered by `LawfulRoundingComplexTensorRingOps`, in norm form,
since a complex product is not one rounding.
-/

namespace NumLean

open Tensor Interfaces Algebra IndexType

/-- Componentwise error bounds of the `TensorRingOps` kernels over a real scalar `R`, against the
exact real results; see the module docstring. -/
@[hierarchy_graph algebra_lawful]
class LawfulRoundingTensorRingOps (Ks : Type) (R : Type) [ROps R] [ToReal R]
    [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [TensorRingOps Ks R] : Prop where

  /-- `|fl(Σ xⱼ) - Σ xⱼ| ≤ γ(N-1) Σ |xⱼ|`. -/
  tensorSum_error_le {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorSum (Ks := Ks) xs xmap
    let x := fun j : FinHTuple shape => toReal (xs.atLayout xmap j)
    ROps.IsFinite s → Rounding.GammaValid u (N - 1) →
    |toReal s - ∑ j : FinHTuple shape, x j| ≤ γ (N - 1) * ∑ j : FinHTuple shape, |x j|

  /-- `|fl(Σ xⱼ yⱼ) - Σ xⱼ yⱼ| ≤ γ N Σ |xⱼ yⱼ| + loopUnderflow u η N`. -/
  tensorDot_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) :
    let N := shape.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs xmap ys ymap
    let p := fun j : FinHTuple shape => toReal (xs.atLayout xmap j) * toReal (ys.atLayout ymap j)
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ j : FinHTuple shape, p j| ≤
      γ N * ∑ j : FinHTuple shape, |p j| + Rounding.loopUnderflow u η N

  /-- `|fl(a xᵢ) - a xᵢ| ≤ u |a xᵢ| + η` at the scaled entries. -/
  tensorScal_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : R)
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let out := (TensorRingOps.tensorScal (Ks := Ks) a xs xmap hxmap).atLayout xmap i
    let exact := toReal a * toReal (xs.atLayout xmap i)
    ROps.IsFinite out →
    |toReal out - exact| ≤ u * |exact| + η

  /-- `|fl(yᵢ xᵢ) - yᵢ xᵢ| ≤ u |yᵢ xᵢ| + η` at the destination entries. -/
  tensorMul_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let out := (TensorRingOps.tensorMul (Ks := Ks) xs xmap ys ymap hymap).atLayout ymap i
    let exact := toReal (ys.atLayout ymap i) * toReal (xs.atLayout xmap i)
    ROps.IsFinite out →
    |toReal out - exact| ≤ u * |exact| + η

  /-- `|fl(yᵢ + a xᵢ) - (yᵢ + a xᵢ)| ≤ γ 2 (|a xᵢ| + |yᵢ|) + (1 + u) η`. -/
  tensorAxpy_error_le {r : Rank} {m n : Nat} {shape : Shape r} (a : R)
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorAxpy (Ks := Ks) a xs xmap ys ymap hymap).atLayout ymap i
    let ax := toReal a * toReal (xs.atLayout xmap i)
    let y := toReal (ys.atLayout ymap i)
    ROps.IsFinite out → Rounding.GammaValid u 2 →
    |toReal out - (y + ax)| ≤ γ 2 * (|ax| + |y|) + (1 + u) * η

  /-- The same as `tensorAxpy_error_le`, with `x` read at `srcMap i` and `y` at `dstMap i` of the
  same tensor. -/
  tensorAxpySelf_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : R)
    (data : Tensor R (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (i : FinHTuple shape) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorAxpySelf (Ks := Ks) a data srcMap dstMap hdst h).atLayout
      dstMap i
    let ax := toReal a * toReal (data.atLayout srcMap i)
    let y := toReal (data.atLayout dstMap i)
    ROps.IsFinite out → Rounding.GammaValid u 2 →
    |toReal out - (y + ax)| ≤ γ 2 * (|ax| + |y|) + (1 + u) * η

  /-- `|fl(Aᵢⱼ + α xᵢ yⱼ) - (Aᵢⱼ + α xᵢ yⱼ)| ≤ γ 3 (|α xᵢ yⱼ| + |Aᵢⱼ|) + (1 + u)((1 + u)|yⱼ| + 1) η`. -/
  tensorGer_error_le {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : R)
    (x : Tensor R (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorGer (Ks := Ks) alpha x xmap y ymap A amap hamap).atLayout amap
      (i.prod j)
    let αxy := toReal alpha * toReal (x.atLayout xmap i) * toReal (y.atLayout ymap j)
    let a := toReal (A.atLayout amap (i.prod j))
    ROps.IsFinite out → Rounding.GammaValid u 3 →
    |toReal out - (a + αxy)| ≤
      γ 3 * (|αxy| + |a|) + (1 + u) * ((1 + u) * |toReal (y.atLayout ymap j)| + 1) * η

  /-- `|fl(α Σⱼ Aᵢⱼ xⱼ + β yᵢ) - (α Σⱼ Aᵢⱼ xⱼ + β yᵢ)|
  ≤ γ(N+2) (|α| Σⱼ |Aᵢⱼ xⱼ| + |β yᵢ|) + gemvUnderflow u η N |α|`, `N = cols.numel`.

  The conjugation flag changes nothing on a real scalar (`star = id`), so the exact value carries no
  `star`. `beta = none` is the value `β = 0`: `y` is not read and the `β yᵢ` term is absent. -/
  tensorGemv_error_le {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : R) (beta : Option R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows) :
    let N := cols.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap
      hymap).atLayout ymap i
    let p := fun j : FinHTuple cols => toReal (A.atLayout amap (i.prod j)) * toReal (x.atLayout xmap j)
    let β := (beta.map toReal).getD 0
    let βy := β * toReal (y.atLayout ymap i)
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ j : FinHTuple cols, p j + βy)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ j : FinHTuple cols, |p j| + |βy|) +
        Rounding.gemvUnderflow u η N |toReal alpha|

  /-- The `tensorGemv_error_le` bound entrywise for the batched
  `C[b] ← α A[b] B[b] + β C[b]`, with `N = ks.numel`, at the batch index `b`.

  The batch entries are independent: the entry at `b` involves only the operands at `b`. The
  conjugation flags change nothing on a real scalar (`star = id`), so the exact value carries no
  `star`. `beta = none` is the value `β = 0`: `C` is not read. -/
  tensorGemm_error_le {an bn cn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri}
    {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R) (beta : Option R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor R (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap
      hcmap).atLayout cmap (b.prod (i.prod j))
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    let β := (beta.map toReal).getD 0
    let βc := β * toReal (C.atLayout cmap (b.prod (i.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ k : FinHTuple ks, p k + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha|

  /-- `tensorGemv_error_le` for the fresh-output `tensorGemvNew`, at the row-major position
  `toFin i` of the output: `β = 0`, no destination. -/
  tensorGemvNew_error_le {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows) :
    let N := cols.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap)[toFin i]
    let p := fun j : FinHTuple cols => toReal (A.atLayout amap (i.prod j)) * toReal (x.atLayout xmap j)
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - toReal alpha * ∑ j : FinHTuple cols, p j| ≤
      γ (N + 2) * (|toReal alpha| * ∑ j : FinHTuple cols, |p j|) +
        Rounding.gemvUnderflow u η N |toReal alpha|

  /-- `tensorGemm_error_le` for the fresh-output `tensorGemmNew`, at the row-major position
  `toFin (b.prod (i.prod j))` of the output: `β = 0`, no destination. -/
  tensorGemmNew_error_le {an bn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri}
    {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let out := (TensorRingOps.tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap)[
      toFin (b.prod (i.prod j))]
    let p := fun k : FinHTuple ks =>
      toReal (A.atLayout amap (b.prod (i.prod k))) * toReal (B.atLayout bmap (b.prod (k.prod j)))
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - toReal alpha * ∑ k : FinHTuple ks, p k| ≤
      γ (N + 2) * (|toReal alpha| * ∑ k : FinHTuple ks, |p k|) +
        Rounding.gemvUnderflow u η N |toReal alpha|

namespace LawfulRoundingTensorRingOps

variable {Ks : Type} {R : Type} [ROps R] [ToReal R] [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
  [TensorRingOps Ks R] [LawfulRoundingTensorRingOps Ks R]

/-- `tensorDot_error_le` at the identity layouts of two vectors `Tensor R (Fin N)`, with sums over
`Fin N` of the entries:
`|fl(Σ xₖ yₖ) - Σ xₖ yₖ| ≤ γ N Σ |xₖ yₖ| + loopUnderflow u η N`. -/
theorem tensorDot_id_error_le {N : Nat} (xs ys : Tensor R (Fin N)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    let p := fun k : Fin N => toReal xs[k] * toReal ys[k]
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ k : Fin N, p k| ≤ γ N * ∑ k : Fin N, |p k| + Rounding.loopUnderflow u η N := by
  intro u η γ s p hfin hn
  have hnum : (h(N) : Shape _).numel = N := by simp
  have hd := tensorDot_error_le (Ks := Ks) (R := R) xs (Layout.id h(N)) ys (Layout.id h(N))
    hfin (by rwa [hnum])
  simp only at hd
  rw [Tensor.sum_id_atLayout xs ys fun a b => toReal a * toReal b,
    Tensor.sum_id_atLayout xs ys fun a b => |toReal a * toReal b|, hnum] at hd
  exact hd

end LawfulRoundingTensorRingOps

end NumLean
