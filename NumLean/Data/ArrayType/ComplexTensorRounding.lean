module

public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl
public import NumLean.Interfaces.Rounding.ComplexTensorRingOps
public import NumLean.Interfaces.Rounding.RCOpsLoop

@[expose] public section

/-!
# Complex kernel bounds of the generic `ArrayType` kernels (norm form)

`ArrayType.lawfulRoundingComplexTensorRingOps` proves `LawfulRoundingComplexTensorRingOps Ks K` for
the generic `TensorRingOps` instance `instTensorRingOpsOfArrayType`, at every storage `Ks` of a
complex scalar `K` (`ComplexPairOps R K`, `LawfulRoundingRCOps K`). The `Complex32` and `ℂ`
instances are this proof; the native `Complex64` instance fills each field from it, since its
kernels have the generic `ArrayType` bodies as logical definitions.

The sum and dot are left folds (`ArrayType.tensorSum_eq_foldl`, `ArrayType.tensorDot_eq_foldl`)
bounded by the complex loop lemmas of `RCOpsLoop`; the elementwise kernels are one expression at
each output position (`ArrayType.getElem_tensor*_eval`), bounded by the scalar norm lemmas of
`RCOpsNorm`; the gemv/gemm entries are `ArrayType.getElem_tensorGemv_eval`/`getElem_tensorGemm_eval`
and `LawfulRoundingRCOps.norm_affine_foldl_mul_error_le`. `tensorDot` is sesquilinear, with exact
value `∑ conj x̃ⱼ ỹⱼ`.
-/

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra IndexType

variable {Ks : Type} {K : Type} {R : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ROps R]
  [ToReal R] [RCOps R K] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairOps R K]

/-- The norm-form rounding laws of the generic `ArrayType` kernels over a complex scalar. -/
theorem lawfulRoundingComplexTensorRingOps : LawfulRoundingComplexTensorRingOps Ks K where
  tensorSum_error_le {r _ shape} xs xmap := by
    intro N u γ s x' hfin hn
    have e : s = _ := tensorSum_eq_foldl xs xmap
    rw [e] at hfin ⊢
    have key := LawfulRoundingRCOps.norm_foldl_zero_add_error_le
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      hfin (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry shape x',
      FinHTuple.sum_map_entries_ofEntry shape (fun j => ‖x' j‖)] at key
  tensorDot_error_le {r _ _ shape} xs xmap ys ymap := by
    intro N u γ s x' y' hfin hn
    have e : s = _ := tensorDot_eq_foldl xs xmap ys ymap
    rw [e] at hfin ⊢
    have key := LawfulRoundingRCOps.norm_foldl_zero_add_star_mul_error_le
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      (fun a => ys.atLayout ymap (FinHTuple.ofEntry a)) hfin
      (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange,
      FinHTuple.sum_map_entries_ofEntry shape (fun j => (starRingEnd ℂ) (x' j) * y' j),
      FinHTuple.sum_map_entries_ofEntry shape (fun j => ‖x' j‖ * ‖y' j‖)] at key
  tensorScal_error_le a xs xmap hxmap i := by
    intro μ κ out a' x' hfin hu2
    have e : out = _ := getElem_tensorScal_eval a xs xmap hxmap i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_mul_error_le _ _ hfin hu2
  tensorMul_error_le xs xmap ys ymap hymap i := by
    intro μ κ out x' y' hfin hu2
    have e : out = _ := getElem_tensorMul_eval xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_mul_error_le _ _ hfin hu2
  tensorAxpy_error_le a xs xmap ys ymap hymap i := by
    intro u μ κ out a' x' y' hfin hu2
    have e : out = _ := getElem_tensorAxpy_eval a xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_add_mul_error_le hfin hu2
  tensorAxpySelf_error_le a data srcMap dstMap hdst h i := by
    intro u μ κ out a' x' y' hfin hu2
    have e : out = _ := getElem_tensorAxpySelf_eval a data srcMap dstMap hdst h i
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_add_mul_error_le hfin hu2
  tensorGer_error_le alpha x xmap y ymap A amap hamap i j := by
    intro u μ κ out α' x' y' A' hfin hu2
    have e : out = _ := getElem_tensorGer_eval alpha x xmap y ymap A amap hamap i j
    rw [e] at hfin ⊢
    exact LawfulRoundingRCOps.norm_add_mul_mul_error_le hfin hu2
  tensorGemv_error_le {_ _ _ _ rc _ cols} alpha beta A amap x xmap y ymap hymap i := by
    intro N u γ μ κ out α' β' A' x' y' hfin hn
    have e : out = _ := getElem_tensorGemv_eval alpha beta A amap x xmap y ymap hymap i
    rw [e] at hfin ⊢
    have key := LawfulRoundingRCOps.norm_affine_foldl_mul_error_le
      (NumLean.entries ((0 : Shape rc)...cols))
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha beta (y.atLayout ymap i)
      hfin (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange,
      FinHTuple.sum_map_entries_ofEntry cols (fun j => A' j * x' j),
      FinHTuple.sum_map_entries_ofEntry cols (fun j => ‖A' j‖ * ‖x' j‖)] at key
  tensorGemm_error_le {_ _ _ _ _ rk _ _ ks} alpha beta A amap B bmap C cmap hcmap i j := by
    intro N u γ μ κ out α' β' A' B' C' hfin hn
    have e : out = _ := getElem_tensorGemm_eval alpha beta A amap B bmap C cmap hcmap i j
    rw [e] at hfin ⊢
    have key := LawfulRoundingRCOps.norm_affine_foldl_mul_error_le
      (NumLean.entries ((0 : Shape rk)...ks))
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => B.atLayout bmap ((FinHTuple.ofEntry a).prod j)) alpha beta
      (C.atLayout cmap (i.prod j)) hfin (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange,
      FinHTuple.sum_map_entries_ofEntry ks (fun k => A' k * B' k),
      FinHTuple.sum_map_entries_ofEntry ks (fun k => ‖A' k‖ * ‖B' k‖)] at key

end ArrayType

end NumLean
