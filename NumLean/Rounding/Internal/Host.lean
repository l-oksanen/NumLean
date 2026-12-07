/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Rounding.Interface
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Every `ArrayType` storage satisfies `LawfulRoundingTensorRingOps`

`ArrayType.lawfulRoundingTensorRingOps` proves `LawfulRoundingTensorRingOps Ks R` for the generic
`TensorRingOps` instance `instTensorRingOpsOfArrayType`, at every storage `Ks` of a real scalar `R`
with `LawfulRoundingROps R`. It serves `Rounding/Instances.lean`: the `Float64`, `Float32` and `ℝ`
instances are this proof.

The reductions `tensorSum` and `tensorDot` are left folds from `0` over the entries of `0...shape`
(`ArrayType.tensorSum_eq_foldl`, `ArrayType.tensorDot_eq_foldl`), bounded by the loop toolkit
`NumLean/Mathlib/Rounding/Loop.lean`; `tensorDot` uses `star x = x`
(`LawfulRoundingROps.star_eq`). The loop sums over entries become the `FinHTuple` sums of the laws
by `FinHTuple.Lemmas.sum_map_entries_ofEntry`. The elementwise kernels are one expression at each output
position (`ArrayType.atLayout_tensor*`), bounded by the single-step bounds of
`NumLean/Mathlib/Rounding/Kernels.lean`; `gemv` and `gemm` are an affine loop
(`Rounding.affine_foldl_mul_error_le`), or the scaled loop `Rounding.scaled_foldl_mul_error_le` for
`beta = none`, both in the one private helper `gemvEntry_error_le` that the four `gemv`/`gemm`
fields call. The conjugation flags are rewritten away with
`simp only [starIf, LawfulRoundingROps.star_eq, ite_self]`.
-/

namespace NumLean

namespace ArrayType

open Tensor IndexType

variable {Ks R : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [ROps R] [ToReal R]
  [LawfulRoundingROps R]

/-- The entry bound behind the four `gemv`/`gemm` fields of `lawfulRoundingTensorRingOps`: the output
`out = alpha * (left fold over the entries of `0...ks` of `starIf cA (p j) * starIf cB (q j)`) +
β * c` (`beta = none` is `β = 0`, `c` unused) has the componentwise error of
`LawfulRoundingTensorRingOps.tensorGemv_error_le` at `N = ks.numel`, with `p j * q j` the products
(`toReal`) and `βc = β * toReal c`. It is `Rounding.affine_foldl_mul_error_le` (`some`) or
`Rounding.scaled_foldl_mul_error_le` (`none`); the conjugation flags vanish by
`star = id` (`LawfulRoundingROps.star_eq`). -/
private theorem gemvEntry_error_le {rk : Rank} {ks : Shape rk} (cA cB : Bool)
    (p q : FinHTuple ks → R) (alpha : R) (beta : Option R) (c out : R)
    (hout : out =
      let s := alpha * (NumLean.entries ((0 : Shape rk)...ks)).foldl
        (fun acc a => acc + starIf cA (p (FinHTuple.ofEntry a)) *
          starIf cB (q (FinHTuple.ofEntry a))) 0
      match beta with
      | some β => s + β * c
      | none => s) :
    let N := ks.numel
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let P := fun j : FinHTuple ks => toReal (p j) * toReal (q j)
    let β := (beta.map toReal).getD 0
    let βc := β * toReal c
    ROps.IsFinite out → Rounding.GammaValid u (N + 2) →
    |toReal out - (toReal alpha * ∑ j : FinHTuple ks, P j + βc)| ≤
      γ (N + 2) * (|toReal alpha| * ∑ j : FinHTuple ks, |P j| + |βc|) +
        Rounding.gemvUnderflow u η N |toReal alpha| := by
  intro N u η γ P β βc hfin hn
  subst hout
  simp only [starIf, LawfulRoundingROps.star_eq, ite_self] at hfin ⊢
  have hn' : Rounding.GammaValid u ((NumLean.entries ((0 : Shape rk)...ks)).length + 2) := by
    rwa [FinHTuple.Lemmas.length_entries_zeroRange]
  cases beta with
  | none =>
    have key := Rounding.scaled_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape rk)...ks)) (fun a => p (FinHTuple.ofEntry a))
      (fun a => q (FinHTuple.ofEntry a)) alpha hfin hn'
    dsimp only at key
    simp only [β, βc, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero]
    rwa [FinHTuple.Lemmas.length_entries_zeroRange, FinHTuple.Lemmas.sum_map_entries_ofEntry ks P,
      FinHTuple.Lemmas.sum_map_entries_ofEntry ks (fun j => |P j|)] at key
  | some be =>
    have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape rk)...ks)) (fun a => p (FinHTuple.ofEntry a))
      (fun a => q (FinHTuple.ofEntry a)) alpha be c hfin hn'
    dsimp only at key
    simp only [β, βc, Option.map_some, Option.getD_some]
    rwa [FinHTuple.Lemmas.length_entries_zeroRange, FinHTuple.Lemmas.sum_map_entries_ofEntry ks P,
      FinHTuple.Lemmas.sum_map_entries_ofEntry ks (fun j => |P j|)] at key

-- The generic structure is not an instance: the laws below are about it, so it is one here.
attribute [local instance] instTensorRingOpsOfArrayType in
/-- The rounding laws of the generic `ArrayType` kernels over a real scalar. -/
theorem lawfulRoundingTensorRingOps : LawfulRoundingTensorRingOps Ks R where
  tensorSum_error_le {r _ shape} xs xmap := by
    intro N u γ s x hfin hn
    have e : s = _ := tensorSum_eq_foldl xs xmap
    rw [e] at hfin ⊢
    have key := Rounding.foldl_zero_add_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      hfin (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    rwa [FinHTuple.Lemmas.length_entries_zeroRange, FinHTuple.Lemmas.sum_map_entries_ofEntry shape x,
      FinHTuple.Lemmas.sum_map_entries_ofEntry shape (fun j => |x j|)] at key
  tensorDot_error_le {r _ _ shape} xs xmap ys ymap := by
    intro N u η γ s p hfin hn
    have e : s = _ := tensorDot_eq_foldl xs xmap ys ymap
    simp only [e, LawfulRoundingROps.star_eq] at hfin ⊢
    have key := Rounding.dotLoop_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      (fun a => ys.atLayout ymap (FinHTuple.ofEntry a)) hfin
      (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange, FinHTuple.Lemmas.sum_map_entries_ofEntry shape p,
      FinHTuple.Lemmas.sum_map_entries_ofEntry shape (fun j => |p j|)] at key
  tensorScal_error_le a xs xmap hxmap i := by
    intro u η out exact hfin
    have e : out = _ := atLayout_tensorScal a xs xmap hxmap i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.mul_error_le hfin
  tensorMul_error_le xs xmap ys ymap hymap i := by
    intro u η out exact hfin
    have e : out = _ := atLayout_tensorMul xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.mul_error_le hfin
  tensorAxpy_error_le a xs xmap ys ymap hymap i := by
    intro u η γ out ax y hfin hu
    have e : out = _ := atLayout_tensorAxpy a xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.isRoundingModel.add_mul_error_le hfin hu
  tensorAxpySelf_error_le a data srcMap dstMap hdst h i := by
    intro u η γ out ax y hfin hu
    have e : out = _ := atLayout_tensorAxpySelf a data srcMap dstMap hdst h i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.isRoundingModel.add_mul_error_le hfin hu
  tensorGer_error_le alpha x xmap y ymap A amap hamap i j := by
    intro u η γ out αxy a hfin hu
    have e : out = _ := atLayout_tensorGer alpha x xmap y ymap A amap hamap i j
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.isRoundingModel.add_mul_mul_error_le hfin hu
  tensorGemv_error_le {_ _ _ _ rc _ cols} conjA alpha beta A amap x xmap y ymap hymap i := by
    intro N u η γ out p β βy hfin hn
    exact gemvEntry_error_le conjA false (fun j => A.atLayout amap (i.prod j))
      (fun j => x.atLayout xmap j) alpha beta (y.atLayout ymap i) out
      (atLayout_tensorGemv conjA alpha beta A amap x xmap y ymap hymap i) hfin hn
  tensorGemm_error_le {_ _ _ _ _ _ rk _ _ _ ks} conjA conjB alpha beta A amap B bmap C cmap hcmap
      b i j := by
    intro N u η γ out p β βc hfin hn
    exact gemvEntry_error_le conjA conjB (fun k => A.atLayout amap (b.prod (i.prod k)))
      (fun k => B.atLayout bmap (b.prod (k.prod j))) alpha beta (C.atLayout cmap (b.prod (i.prod j)))
      out (atLayout_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap b i j) hfin hn
  tensorGemvNew_error_le {_ _ _ rc _ cols} conjA alpha A amap x xmap i := by
    intro N u η γ out p hfin hn
    have key := gemvEntry_error_le conjA false (fun j => A.atLayout amap (i.prod j))
      (fun j => x.atLayout xmap j) alpha none 0 out
      (getElem_tensorGemvNew_eq_foldl conjA alpha A amap x xmap i) hfin hn
    simpa only [Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key
  tensorGemmNew_error_le {_ _ _ _ _ rk _ _ _ ks} conjA conjB alpha A amap B bmap b i j := by
    intro N u η γ out p hfin hn
    have key := gemvEntry_error_le conjA conjB (fun k => A.atLayout amap (b.prod (i.prod k)))
      (fun k => B.atLayout bmap (b.prod (k.prod j))) alpha none 0 out
      (getElem_tensorGemmNew_eq_foldl conjA conjB alpha A amap B bmap b i j) hfin hn
    simpa only [Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero] using key

end ArrayType

end NumLean
