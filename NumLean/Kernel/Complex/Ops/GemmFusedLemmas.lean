/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.GemmFusedOps

/-!
# The batched complex product with fused sums: its entries and its rounding errors

The theorems about the operations of `Complex/Ops/GemmFused.lean`, proved in `Complex/Internal/GemmFusedOps.lean`
(the entries in every model and on every backend, the bounds for a complex scalar that computes on pairs over a
real scalar with `LawfulRoundingROps`):

* `Cx.Lemmas.getElem_regBFused`: **the entry `e` of the fused launch** is `alpha` times `Cx.Fused.entry` of the entry
  `(e / (I J), e / J % I, e % J)` of the batched product;
* `Ops.Lemmas.getElem_cgemmNewFusedPairs`: the entry of the fresh product at the row-major position of `(b, i, j)` reads
  the operands gathered through their layouts;
* `Ops.Lemmas.cgemmNewFused_error_le`, `cgemmFused_error_le`: **the bounds of
  `LawfulRoundingComplexTensorRingOps.tensorGemmNew_error_le` and `tensorGemm_error_le`**, every term as the class
  states it: four fused chains per entry stay within `√2 γ (N + 1) Σ ‖A'‖ ‖B'‖ + cdotAbsErr R N` of the exact sum
  (`Cx.Internal.fusedDot_error_le`), then `alpha` and `beta` as for any sum of products.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor NumLean.Rounding

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the fused launch**: the entry `e` is `alpha` times `Cx.Fused.entry` of the entry
`(e / (I J), e / J % I, e % J)` of the batched product, for `N ≤ nb I J`, in every model and on every backend. -/
theorem Cx.Lemmas.getElem_regBFused (t : Nat) (ht : 0 < t) (conjA conjB : Bool) (nb I J K : Nat)
    (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) (e : Fin N) :
    (Cx.regBFused t ht conjA conjB nb I J K alpha A B N)[e]
      = Cx.mul alpha (Cx.Fused.entry conjA conjB A.view B.view I J K (e.val / (I * J)) (e.val / J % I) (e.val % J)
          K) :=
  Cx.RegBF.Internal.getElem_regBFused t ht conjA conjB nb I J K alpha A B hN e

end Pairs

namespace Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The entries of the fresh product with fused sums**: at the row-major position of `(b, i, j)`, `alpha` times
the fused sums of the terms read from the operands gathered through their layouts. -/
theorem getElem_cgemmNewFusedPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune) (tb : FinHTuple bs) (ti : FinHTuple is)
    (tj : FinHTuple js) :
    (cgemmNewFusedPairs (R := R) conjA conjB alpha A amap B bmap tune)[IndexType.toFin (tb.prod (ti.prod tj))]
      = Cx.mul (Cx.toPair alpha) (Cx.Fused.entry conjA conjB (Internal.gview (R := R) A amap)
          (Internal.gview (R := R) B bmap) is.numel js.numel ks.numel (IndexType.toFin tb).val
          (IndexType.toFin ti).val (IndexType.toFin tj).val ks.numel) :=
  Internal.getElem_cgemmNewFusedPairs conjA conjB alpha A amap B bmap tune tb ti tj

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

/-- **`cgemmNewFused`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemmNew_error_le` at the row-major
position of `(b, i, j)`, with `N = ks.numel`. -/
theorem cgemmNewFused_error_le {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js)
    (tune : DeviceTune := {}) :
    let N := ks.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemmNewFused (R := R) conjA conjB alpha A amap B bmap tune)[IndexType.toFin (b.prod (i.prod j))]
    let α' := RCOps.toComplex alpha
    let A' := fun k : FinHTuple ks =>
      starIf conjA (RCOps.toComplex (A.atLayout amap (b.prod (i.prod k))))
    let B' := fun k : FinHTuple ks =>
      starIf conjB (RCOps.toComplex (B.atLayout bmap (b.prod (k.prod j))))
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - α' * ∑ k : FinHTuple ks, A' k * B' k‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ k : FinHTuple ks, ‖A' k‖ * ‖B' k‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) :=
  Internal.cgemmNewFused_error_le conjA conjB alpha A amap B bmap b i j tune

/-- **`cgemmFused`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemm_error_le` at the entry `(b, i, j)`
of the destination layout, with `N = ks.numel`; `beta = none` is the value `β = 0`. -/
theorem cgemmFused_error_le {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hcmap : cmap.Injective) (b : FinHTuple bs) (i : FinHTuple is)
    (j : FinHTuple js) (tune : DeviceTune := {}) :
    let N := ks.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemmFused (R := R) conjA conjB alpha beta A amap B bmap C cmap hcmap tune).atLayout cmap
      (b.prod (i.prod j))
    let α' := RCOps.toComplex alpha
    let β' := (beta.map RCOps.toComplex).getD 0
    let A' := fun k : FinHTuple ks =>
      starIf conjA (RCOps.toComplex (A.atLayout amap (b.prod (i.prod k))))
    let B' := fun k : FinHTuple ks =>
      starIf conjB (RCOps.toComplex (B.atLayout bmap (b.prod (k.prod j))))
    let C' := RCOps.toComplex (C.atLayout cmap (b.prod (i.prod j)))
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - (α' * ∑ k : FinHTuple ks, A' k * B' k + β' * C')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ k : FinHTuple ks, ‖A' k‖ * ‖B' k‖ +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖C'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) :=
  Internal.cgemmFused_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j tune

end Ops.Lemmas

end NumLean.KernelLang
