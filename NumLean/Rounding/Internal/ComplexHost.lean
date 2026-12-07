/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Rounding.ComplexInterface
public import NumLean.Rounding.Internal.ComplexLoopBounds

@[expose] public section

/-!
# Every `ArrayType` storage satisfies `LawfulRoundingComplexTensorRingOps`

`ArrayType.lawfulRoundingComplexTensorRingOps` proves `LawfulRoundingComplexTensorRingOps Ks K` for
the generic `TensorRingOps` instance `instTensorRingOpsOfArrayType`, at every storage `Ks` of a
complex scalar `K` (`LawfulRoundingRCOps K`). It serves `Rounding/Instances.lean`: the `Complex32`
and `ℂ` instances are this proof, and the native `Complex64` instance fills each field from it,
since its kernels have the generic `ArrayType` bodies as logical definitions.

The sum and dot are left folds (`ArrayType.tensorSum_eq_foldl`, `ArrayType.tensorDot_eq_foldl`)
bounded by the complex loop lemmas of `Rounding/Internal/ComplexLoopBounds.lean`; the elementwise
kernels are one expression at each output position (`ArrayType.atLayout_tensor*`), bounded by the
scalar norm lemmas of `Rounding/Internal/ComplexScalarBounds.lean`; the gemv/gemm entries are
`ArrayType.atLayout_tensorGemv`/`atLayout_tensorGemm` and
`LawfulRoundingRCOps.norm_affine_foldl_mul_error_le` (`beta = some β`) or
`LawfulRoundingRCOps.norm_scaled_foldl_mul_error_le` (`beta = none`), applied to the conjugated
operands `starIf conjA ∘ A`, `starIf conjB ∘ B`; the represented sums are rewritten with
`LawfulRoundingRCOps.toComplex_starIf`, whose finiteness hypotheses follow from the finite output
(`LawfulRoundingRCOps.isFinite_im_of_isFinite_dotLoop_starIf`). `tensorDot` is sesquilinear, with
exact value `∑ conj x̃ⱼ ỹⱼ`.
-/

namespace NumLean

namespace ArrayType

open Tensor IndexType

variable {Ks : Type} {K : Type} {R : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ROps R]
  [ToReal R] [RCOps R K] [LawfulRoundingROps R] [LawfulRoundingRCOps K]

/-- The value at one output position of `tensorGemv`/`tensorGemm` (`ArrayType.atLayout_tensorGemv`,
`ArrayType.atLayout_tensorGemm`): `α * (Σ op(pₐ) op(qₐ))` from the loop over `l`, plus `β * c` when
`beta = some β`, with `op = starIf` of the flag. Its norm-form bound, against the conjugated exact
value, from `norm_affine_foldl_mul_error_le` (`some`) or `norm_scaled_foldl_mul_error_le` (`none`,
where `β' = 0`); the conjugation is exact since the finite output makes every imaginary part
finite. -/
private theorem norm_starIf_entry_error_le {α : Type} (l : List α) (cA cB : Bool) (p q : α → K)
    (alpha : K) (beta : Option K) (c out : K)
    (hout : out =
      let s := alpha * l.foldl (fun acc a => acc + starIf cA (p a) * starIf cB (q a)) 0
      match beta with
      | some β => s + β * c
      | none => s)
    (hfin : RCOps.IsFinite out) (hn : Rounding.GammaValid (unitRoundoff R) (l.length + 2)) :
    let N := l.length
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let α' := RCOps.toComplex alpha
    let β' := (beta.map RCOps.toComplex).getD 0
    let p' := fun a => starIf cA (RCOps.toComplex (p a))
    let q' := fun a => starIf cB (RCOps.toComplex (q a))
    let c' := RCOps.toComplex c
    ‖RCOps.toComplex out - (α' * (l.map fun a => p' a * q' a).sum + β' * c')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          (l.map fun a => ‖p' a‖ * ‖q' a‖).sum +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖c'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) := by
  intro N u γ μ κ α' β' p' q' c'
  have hsums :
      RCOps.IsFinite (Rounding.dotLoop l (fun a => starIf cA (p a)) (fun a => starIf cB (q a))) →
      (l.map fun a => RCOps.toComplex (starIf cA (p a)) * RCOps.toComplex (starIf cB (q a))).sum =
          (l.map fun a => p' a * q' a).sum ∧
        (l.map fun a =>
            ‖RCOps.toComplex (starIf cA (p a))‖ * ‖RCOps.toComplex (starIf cB (q a))‖).sum =
          (l.map fun a => ‖p' a‖ * ‖q' a‖).sum := by
    intro hloop
    have hf := LawfulRoundingRCOps.isFinite_im_of_isFinite_dotLoop_starIf l cA cB p q hloop
    constructor <;> refine congrArg List.sum (List.map_congr_left fun a ha => ?_) <;>
      rw [LawfulRoundingRCOps.toComplex_starIf _ _ (hf a ha).1,
        LawfulRoundingRCOps.toComplex_starIf _ _ (hf a ha).2]
  subst hout
  cases beta with
  | some β =>
    have hloop : RCOps.IsFinite
        (Rounding.dotLoop l (fun a => starIf cA (p a)) (fun a => starIf cB (q a))) := by
      have hre := hfin.1
      dsimp only at hre
      rw [LawfulRoundingRCOps.re_add] at hre
      exact (LawfulRoundingRCOps.isFinite_of_isFinite_re_mul _ _
        (LawfulRoundingROps.isFinite_add hre).1).2
    have key := LawfulRoundingRCOps.norm_affine_foldl_mul_error_le l (fun a => starIf cA (p a))
      (fun a => starIf cB (q a)) alpha β c hfin hn
    dsimp only at key
    obtain ⟨e1, e2⟩ := hsums hloop
    rw [e1, e2] at key
    exact key
  | none =>
    have hloop := (LawfulRoundingRCOps.isFinite_of_isFinite_re_mul alpha
      (Rounding.dotLoop l (fun a => starIf cA (p a)) (fun a => starIf cB (q a))) hfin.1).2
    have key := LawfulRoundingRCOps.norm_scaled_foldl_mul_error_le l (fun a => starIf cA (p a))
      (fun a => starIf cB (q a)) alpha hfin hn
    dsimp only at key
    obtain ⟨e1, e2⟩ := hsums hloop
    rw [e1, e2] at key
    have hβ : β' = 0 := rfl
    simp only [hβ, zero_mul, mul_zero, _root_.norm_zero, add_zero]
    exact key

-- The generic structure is not an instance: the laws below are about it, so it is one here.
attribute [local instance] instTensorRingOpsOfArrayType in
/-- The norm-form rounding laws of the generic `ArrayType` kernels over a complex scalar. -/
theorem lawfulRoundingComplexTensorRingOps : LawfulRoundingComplexTensorRingOps Ks K where
  tensorSum_error_le {r _ shape} xs xmap := by
    intro N u γ s x' hfin hn
    have e : s = _ := tensorSum_eq_foldl xs xmap
    rw [e] at hfin ⊢
    have key := LawfulRoundingRCOps.norm_foldl_zero_add_error_le
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      hfin (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange, FinHTuple.Lemmas.sum_map_entries_ofEntry shape x',
      FinHTuple.Lemmas.sum_map_entries_ofEntry shape (fun j => ‖x' j‖)] at key
  tensorDot_error_le {r _ _ shape} xs xmap ys ymap := by
    intro N u γ s x' y' hfin hn
    have e : s = _ := tensorDot_eq_foldl xs xmap ys ymap
    rw [e] at hfin ⊢
    have key := LawfulRoundingRCOps.norm_foldl_zero_add_star_mul_error_le
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      (fun a => ys.atLayout ymap (FinHTuple.ofEntry a)) hfin
      (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange,
      FinHTuple.Lemmas.sum_map_entries_ofEntry shape (fun j => (starRingEnd ℂ) (x' j) * y' j),
      FinHTuple.Lemmas.sum_map_entries_ofEntry shape (fun j => ‖x' j‖ * ‖y' j‖)] at key
  tensorScal_error_le a xs xmap hxmap i := by
    intro μ κ out a' x' hfin hu2
    have e : out = _ := atLayout_tensorScal a xs xmap hxmap i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_mul_error_le _ _ hfin hu2
  tensorMul_error_le xs xmap ys ymap hymap i := by
    intro μ κ out x' y' hfin hu2
    have e : out = _ := atLayout_tensorMul xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_mul_error_le _ _ hfin hu2
  tensorAxpy_error_le a xs xmap ys ymap hymap i := by
    intro u μ κ out a' x' y' hfin hu2
    have e : out = _ := atLayout_tensorAxpy a xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_add_mul_error_le hfin hu2
  tensorAxpySelf_error_le a data srcMap dstMap hdst h i := by
    intro u μ κ out a' x' y' hfin hu2
    have e : out = _ := atLayout_tensorAxpySelf a data srcMap dstMap hdst h i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_add_mul_error_le hfin hu2
  tensorGer_error_le alpha x xmap y ymap A amap hamap i j := by
    intro u μ κ out α' x' y' A' hfin hu2
    have e : out = _ := atLayout_tensorGer alpha x xmap y ymap A amap hamap i j
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_add_mul_mul_error_le hfin hu2
  tensorGemv_error_le {_ _ _ _ rc _ cols} conjA alpha beta A amap x xmap y ymap hymap i := by
    intro N u γ μ κ out α' β' A' x' y' hfin hn
    have key := norm_starIf_entry_error_le (NumLean.entries ((0 : Shape rc)...cols)) conjA false
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha beta (y.atLayout ymap i) out
      (atLayout_tensorGemv conjA alpha beta A amap x xmap y ymap hymap i) hfin
      (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    simp only [starIf_false] at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange,
      FinHTuple.Lemmas.sum_map_entries_ofEntry cols (fun j => A' j * x' j),
      FinHTuple.Lemmas.sum_map_entries_ofEntry cols (fun j => ‖A' j‖ * ‖x' j‖)] at key
  tensorGemm_error_le {_ _ _ _ _ _ rk _ _ _ ks} conjA conjB alpha beta A amap B bmap C cmap hcmap
      b i j := by
    intro N u γ μ κ out α' β' A' B' C' hfin hn
    have key := norm_starIf_entry_error_le (NumLean.entries ((0 : Shape rk)...ks)) conjA conjB
      (fun a => A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a))))
      (fun a => B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j))) alpha beta
      (C.atLayout cmap (b.prod (i.prod j))) out
      (atLayout_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap b i j) hfin
      (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange,
      FinHTuple.Lemmas.sum_map_entries_ofEntry ks (fun k => A' k * B' k),
      FinHTuple.Lemmas.sum_map_entries_ofEntry ks (fun k => ‖A' k‖ * ‖B' k‖)] at key
  tensorGemvNew_error_le {_ _ _ rc _ cols} conjA alpha A amap x xmap i := by
    intro N u γ μ κ out α' A' x' hfin hn
    have key := norm_starIf_entry_error_le (NumLean.entries ((0 : Shape rc)...cols)) conjA false
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha none 0 out
      (getElem_tensorGemvNew_eq_foldl conjA alpha A amap x xmap i) hfin
      (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    simp only [starIf_false] at key
    simp only [Option.map_none, Option.getD_none, zero_mul, add_zero, _root_.norm_zero,
      mul_zero] at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange,
      FinHTuple.Lemmas.sum_map_entries_ofEntry cols (fun j => A' j * x' j),
      FinHTuple.Lemmas.sum_map_entries_ofEntry cols (fun j => ‖A' j‖ * ‖x' j‖)] at key
  tensorGemmNew_error_le {_ _ _ _ _ rk _ _ _ ks} conjA conjB alpha A amap B bmap b i j := by
    intro N u γ μ κ out α' A' B' hfin hn
    have key := norm_starIf_entry_error_le (NumLean.entries ((0 : Shape rk)...ks)) conjA conjB
      (fun a => A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a))))
      (fun a => B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j))) alpha none 0 out
      (getElem_tensorGemmNew_eq_foldl conjA conjB alpha A amap B bmap b i j) hfin
      (by rwa [FinHTuple.Lemmas.length_entries_zeroRange])
    dsimp only at key
    simp only [Option.map_none, Option.getD_none, zero_mul, add_zero, _root_.norm_zero,
      mul_zero] at key
    rwa [FinHTuple.Lemmas.length_entries_zeroRange,
      FinHTuple.Lemmas.sum_map_entries_ofEntry ks (fun k => A' k * B' k),
      FinHTuple.Lemmas.sum_map_entries_ofEntry ks (fun k => ‖A' k‖ * ‖B' k‖)] at key

end ArrayType

end NumLean
