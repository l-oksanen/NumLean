module

public import NumLean
public import Tests.InstanceSearchBoundary

@[expose] public section

/-!
Diamond tests for the vector-space operations (Phase 1).
-/

namespace NumLean.Tests.VectorSpaceDiamonds

/-! ## `RNorm` is not derived from Mathlib's `Norm` -/

section NoNormBridge

variable {A B : Type} [Norm A] [Norm B]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance RNorm A ℝ
#assert_no_instance RNorm (A × B) ℝ

end NoNormBridge

/-! ## The scalar and array norms still resolve -/

#synth RNorm ℝ ℝ
#synth RNorm ℂ ℝ
#synth RNorm (ℝ^[3]) ℝ
#synth RNorm (ℂ^[3]) ℝ

example (x : ℝ) : (RNorm.ofNorm ℝ).rnorm x = ‖x‖ := rfl

/-! ## The product norm is one L2 `RNorm` over any real scalar -/

section ProdRNorm

#synth RNorm (Float^[3] × Float^[2]) Float
#synth RNorm (ℝ^[3] × ℝ^[2]) ℝ
#synth RNorm ((ℝ^[3] × ℝ^[2]) × ℝ) ℝ
#synth RNorm (Complex64^[3] × Complex64^[2]) Float

example : (inferInstance : RNorm (Float^[3] × Float^[2]) Float) =
    @instRNormProd Float _ _ _ _ _ := by with_reducible_and_instances rfl
example : (inferInstance : RNorm (ℝ^[3] × ℝ^[2]) ℝ) = @instRNormProd ℝ _ _ _ _ _ := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ((ℝ^[3] × ℝ^[2]) × ℝ) ℝ) = @instRNormProd ℝ _ _ _ _ _ := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (Complex64^[3] × Complex64^[2]) Float) =
    @instRNormProd Float _ _ _ _ _ := by with_reducible_and_instances rfl

end ProdRNorm

/-! ## The paths to `RNorm` on a product agree -/

section ProdRNormPaths

example : (inferInstance : RNorm (Float^[3] × Float^[2]) Float) =
    (inferInstance : NormedAddMonoidOps Float (Float^[3] × Float^[2])).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (Float^[3] × Float^[2]) Float) =
    (inferInstance : NormedAddGroupOps Float (Float^[3] × Float^[2])).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (ℝ^[3] × ℝ^[2]) ℝ) =
    (inferInstance : NormedAddMonoidOps ℝ (ℝ^[3] × ℝ^[2])).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (ℝ^[3] × ℝ^[2]) ℝ) =
    (inferInstance : NormedAddGroupOps ℝ (ℝ^[3] × ℝ^[2])).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ((ℝ^[3] × ℝ^[2]) × ℝ) ℝ) =
    (inferInstance : NormedAddMonoidOps ℝ ((ℝ^[3] × ℝ^[2]) × ℝ)).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ((ℝ^[3] × ℝ^[2]) × ℝ) ℝ) =
    (inferInstance : NormedAddGroupOps ℝ ((ℝ^[3] × ℝ^[2]) × ℝ)).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (Complex64^[3] × Complex64^[2]) Float) =
    (inferInstance : NormedAddMonoidOps Float (Complex64^[3] × Complex64^[2])).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (Complex64^[3] × Complex64^[2]) Float) =
    (inferInstance : NormedAddGroupOps Float (Complex64^[3] × Complex64^[2])).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm (ℝ × ℝ) ℝ) =
    (inferInstance : NormedRingOps ℝ (ℝ × ℝ)).toRNorm := by
  with_reducible_and_instances rfl

end ProdRNormPaths

/-! ## At `ℝ` the product's `rnorm` is L2 while `‖·‖` is the max -/

example : RNorm.rnorm ((3 : ℝ), (4 : ℝ)) = 5 := by
  rw [rnorm_prod_def]
  have h3 : RNorm.rnorm (3 : ℝ) = 3 := by
    show ‖(3 : ℝ)‖ = 3
    norm_num
  have h4 : RNorm.rnorm (4 : ℝ) = 4 := by
    show ‖(4 : ℝ)‖ = 4
    norm_num
  simp only [h3, h4]
  show Real.sqrt (3 * 3 + 4 * 4) = 5
  rw [show (3 * 3 + 4 * 4 : ℝ) = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example : ‖((3 : ℝ), (4 : ℝ))‖ = 4 := by
  rw [Prod.norm_def]
  norm_num

/-! ## The max route through the Mathlib bridge is hidden -/

section HiddenBridge

example : (inferInstance : NormedAddGroupOps ℝ (ℝ × ℝ)) =
    @instNormedAddGroupOpsProd ℝ ℝ ℝ _ _ _ := by with_reducible_and_instances rfl

example : @RNorm.rnorm (ℝ × ℝ) ℝ
    (instNormedAddGroupOpsOfNormedAddCommGroup (E := ℝ × ℝ)).toRNorm ((3 : ℝ), (4 : ℝ)) = 4 := by
  show ‖((3 : ℝ), (4 : ℝ))‖ = 4
  rw [Prod.norm_def]
  norm_num

end HiddenBridge

/-! ## Norm values are read through the real scalar's own `requiv` -/

#synth LawfulRNormOver ℝ ℝ
#synth LawfulRNormOver ℝ ℂ
#synth LawfulRNormOver ℝ (ℝ^[3])
#synth LawfulRNormOver ℝ (ℂ^[3])
#synth LawfulRNormOver ℝ (Fin 3 → ℝ)

/-! ## The L2 norm on a product is lawful -/

section ProdLawful

#synth LawfulNormedAddGroupOps (ℝ^[3] × ℝ^[2])
#synth LawfulNormedAddGroupOps ((ℝ^[3] × ℝ^[2]) × ℝ)
#synth LawfulNormedAddGroupOps (ℝ × ℝ)
#synth LawfulNormedAddGroupOps ((Fin 3 → ℝ) × ℝ^[2])

example : (inferInstance : LawfulDataNormedAddGroupOps (ℝ × ℝ)) =
    @instLawfulDataNormedAddGroupOpsProd ℝ ℝ ℝ _ _ _ _ := by with_reducible_and_instances rfl
example : (inferInstance : LawfulDataNormedAddGroupOps ((Fin 3 → ℝ) × ℝ^[2])) =
    @instLawfulDataNormedAddGroupOpsProd ℝ _ _ _ _ _ _ := by with_reducible_and_instances rfl

example : (inferInstance : LawfulDataRNorm (ℝ^[3] × ℝ^[2])) =
    (inferInstance : LawfulDataNormedAddGroupOps (ℝ^[3] × ℝ^[2])).toLawfulDataRNorm := by
  with_reducible_and_instances rfl

end ProdLawful

/-! ## The product `Inner` -/

#synth Inner Float (Float^[3] × Float^[2])
#synth Inner ℝ (ℝ^[3] × ℝ^[2])
#synth Inner ℝ ((ℝ^[3] × ℝ^[2]) × ℝ)
#synth Inner Complex64 (Complex64^[3] × Complex64^[2])

section ProdInnerNorm

theorem tensor_requiv_rnorm_sq_real (a : ℝ^[3]) :
    LawfulDataRNorm.requiv (E := ℝ^[3]) (RNorm.rnorm a) ^ 2 = RCLike.re (inner ℝ a a) := by
  exact Tensor.norm_sq_eq_reHom_inner (K := ℝ) a

theorem tensor_requiv_rnorm_sq_real' (a : ℝ^[2]) :
    LawfulDataRNorm.requiv (E := ℝ^[2]) (RNorm.rnorm a) ^ 2 = RCLike.re (inner ℝ a a) := by
  exact Tensor.norm_sq_eq_reHom_inner (K := ℝ) a

theorem tensor_requiv_rnorm_sq_complex (a : ℂ^[3]) :
    LawfulDataRNorm.requiv (E := ℂ^[3]) (RNorm.rnorm a) ^ 2 = RCLike.re (inner ℂ a a) := by
  exact Tensor.norm_sq_eq_reHom_inner (K := ℂ) a

theorem tensor_requiv_rnorm_sq_complex' (a : ℂ^[2]) :
    LawfulDataRNorm.requiv (E := ℂ^[2]) (RNorm.rnorm a) ^ 2 = RCLike.re (inner ℂ a a) := by
  exact Tensor.norm_sq_eq_reHom_inner (K := ℂ) a

example (x : ℝ^[3] × ℝ^[2]) :
    LawfulDataRNorm.requiv (E := ℝ^[3] × ℝ^[2]) (RNorm.rnorm x) ^ 2 =
      RCLike.re (inner ℝ x x) :=
  requiv_rnorm_prod_sq (𝕜 := ℝ) tensor_requiv_rnorm_sq_real tensor_requiv_rnorm_sq_real' x

example (x : ℂ^[3] × ℂ^[2]) :
    LawfulDataRNorm.requiv (E := ℂ^[3] × ℂ^[2]) (RNorm.rnorm x) ^ 2 =
      RCLike.re (inner ℂ x x) :=
  requiv_rnorm_prod_sq (𝕜 := ℂ) tensor_requiv_rnorm_sq_complex tensor_requiv_rnorm_sq_complex' x

end ProdInnerNorm

end NumLean.Tests.VectorSpaceDiamonds
