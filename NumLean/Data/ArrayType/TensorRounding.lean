module

public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl
public import NumLean.Interfaces.Rounding.TensorRingOps
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Rounding bounds of the generic `ArrayType` kernels

`ArrayType.lawfulRoundingTensorRingOps` proves `LawfulRoundingTensorRingOps Ks R` for the generic
`TensorRingOps` instance `instTensorRingOpsOfArrayType`, at every storage `Ks` of a real scalar `R`
with `LawfulRoundingROps R`. The `Float64`, `Float32` and `ℝ` instances are this proof.

The reductions `tensorSum` and `tensorDot` are left folds from `0` over the entries of `0...shape`
(`ArrayType.tensorSum_eq_foldl`, `ArrayType.tensorDot_eq_foldl`), bounded by the loop toolkit
`NumLean/Mathlib/Rounding/Loop.lean`; `tensorDot` uses `star x = x` (`LawfulRoundingROps.star_eq`). The loop sums
over entries become the `FinHTuple` sums of the laws by `FinHTuple.sum_map_entries_ofEntry`. The
elementwise kernels are one expression at each output position (`ArrayType.atLayout_tensor*`),
bounded by the single-step bounds of `NumLean/Mathlib/Rounding/Kernels.lean`; `gemv` and `gemm` are
an affine loop (`Rounding.affine_foldl_mul_error_le`).
-/

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra IndexType

variable {Ks R : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [ROps R] [ToReal R]
  [LawfulRoundingROps R]

/-- The rounding laws of the generic `ArrayType` kernels over a real scalar. -/
theorem lawfulRoundingTensorRingOps : LawfulRoundingTensorRingOps Ks R where
  tensorSum_error_le {r _ shape} xs xmap := by
    intro N u γ s x hfin hn
    have e : s = _ := tensorSum_eq_foldl xs xmap
    rw [e] at hfin ⊢
    have key := Rounding.foldl_zero_add_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      hfin (by rwa [FinHTuple.length_entries_zeroRange])
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry shape x,
      FinHTuple.sum_map_entries_ofEntry shape (fun j => |x j|)] at key
  tensorDot_error_le {r _ _ shape} xs xmap ys ymap := by
    intro N u η γ s p hfin hn
    have e : s = _ := tensorDot_eq_foldl xs xmap ys ymap
    simp only [e, LawfulRoundingROps.star_eq] at hfin ⊢
    have key := Rounding.dotLoop_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      (fun a => ys.atLayout ymap (FinHTuple.ofEntry a)) hfin
      (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry shape p,
      FinHTuple.sum_map_entries_ofEntry shape (fun j => |p j|)] at key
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
  tensorGemv_error_le {_ _ _ _ rc _ cols} alpha beta A amap x xmap y ymap hymap i := by
    intro N u η γ out p βy hfin hn
    have e : out = _ := atLayout_tensorGemv alpha beta A amap x xmap y ymap hymap i
    rw [e] at hfin ⊢
    have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape rc)...cols))
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha beta (y.atLayout ymap i)
      hfin (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry cols p,
      FinHTuple.sum_map_entries_ofEntry cols (fun j => |p j|)] at key
  tensorGemm_error_le {_ _ _ _ _ rk _ _ ks} alpha beta A amap B bmap C cmap hcmap i j := by
    intro N u η γ out p βc hfin hn
    have e : out = _ := atLayout_tensorGemm alpha beta A amap B bmap C cmap hcmap i j
    rw [e] at hfin ⊢
    have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape rk)...ks))
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => B.atLayout bmap ((FinHTuple.ofEntry a).prod j)) alpha beta (C.atLayout cmap (i.prod j))
      hfin (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry ks p,
      FinHTuple.sum_map_entries_ofEntry ks (fun j => |p j|)] at key

end ArrayType

end NumLean
