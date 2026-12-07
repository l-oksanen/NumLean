/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Algebra.InstanceSearchBoundary

@[expose] public section

/-!
Diamond tests for the vector-space operations.
-/

namespace NumLean.Tests.VectorSpaceDiamonds

/-! ## `RNorm (A × B) ℝ` has no second instance

No `RNorm` is derived from Mathlib's `Norm`, and the max route of the Mathlib→Ops bridge is hidden
by the product instances. -/

section NoNormBridge

variable {A B : Type} [Norm A] [Norm B]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance RNorm A ℝ
#assert_no_instance RNorm (A × B) ℝ

end NoNormBridge

section HiddenBridge

example : (inferInstance : NormedAddGroupOps ℝ (ℝ × ℝ)) =
    @instNormedAddGroupOpsProd ℝ ℝ ℝ _ _ _ := by with_reducible_and_instances rfl

example : @RNorm.rnorm (ℝ × ℝ) ℝ
    (instNormedAddGroupOpsOfNormedAddCommGroup (E := ℝ × ℝ)).toRNorm ((3 : ℝ), (4 : ℝ)) = 4 := by
  show ‖((3 : ℝ), (4 : ℝ))‖ = 4
  rw [Prod.norm_def]
  norm_num

end HiddenBridge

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
example : (inferInstance : RNorm (ℝ × ℝ) ℝ) = instRNormProd := by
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

/-! ## Norm values are read through the one `toReal` of the real scalar

There is no per-type copy of the identification with `ℝ`, so the only instance to agree on is
`ToReal ℝ`. -/

example : (inferInstance : ToReal ℝ) = instToRealReal := rfl

/-! ## The L2 norm on a product is lawful -/

section ProdLawful

#synth LawfulNormedAddGroupOps (ℝ^[3] × ℝ^[2])
#synth LawfulNormedAddGroupOps ((ℝ^[3] × ℝ^[2]) × ℝ)
#synth LawfulNormedAddGroupOps (ℝ × ℝ)
#synth LawfulNormedAddGroupOps ((Fin 3 → ℝ) × ℝ^[2])

#synth LawfulNormedRingOps (ℝ × ℝ)
#synth LawfulNormedRingOps ((ℝ × ℝ) × ℝ)

example : (inferInstance : RNorm (ℝ × ℝ) ℝ) = instRNormProd := by with_reducible_and_instances rfl

-- the ring ops under the ring-tier norm laws are the `Prod` ones, not Mathlib's `CommRing` ones
example : (inferInstance : RingOps (ℝ × ℝ)).toAdd = (inferInstance : Add (ℝ × ℝ)) := by
  with_reducible_and_instances rfl

end ProdLawful

/-! ## The product `Inner` -/

#synth Inner Float (Float^[3] × Float^[2])
#synth Inner ℝ (ℝ^[3] × ℝ^[2])
#synth Inner ℝ ((ℝ^[3] × ℝ^[2]) × ℝ)
#synth Inner Complex64 (Complex64^[3] × Complex64^[2])

section ProdInnerNorm

example (x : ℝ^[3] × ℝ^[2]) : RNorm.rnorm x = norm₂ ℝ x :=
  LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ) x

example (x : ℂ^[3] × ℂ^[2]) : RNorm.rnorm x = norm₂ ℂ x :=
  LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℂ) x

end ProdInnerNorm

/-! ## The matrix of routes

For each product `P` (scalar `K`, real scalar `R`) every operation found by instance search has
one route, and the other paths to it agree with it at instance transparency. The `RNorm` and
`Inner` routes are checked above; here are `Add`, `Zero`, `Neg`, `SMul K`, `SMul ℕ`, `SMul ℤ` and
`Axpy K`. -/

local macro "prod_routes " P:term " : " K:term ", " R:term : command => `(
  section
  #synth Add $P
  #synth Zero $P
  #synth Neg $P
  #synth SMul $K $P
  #synth SMul ℕ $P
  #synth SMul ℤ $P
  #synth Axpy $K $P
  example : (inferInstance : Add $P) = (inferInstance : AddMonoidOps $P).toAdd := by
    with_reducible_and_instances rfl
  example : (inferInstance : Add $P) =
      (inferInstance : AddGroupOps $P).toAddMonoidOps.toAdd := by
    with_reducible_and_instances rfl
  example : (inferInstance : Add $P) =
      (inferInstance : NormedAddGroupOps $R $P).toAddGroupOps.toAddMonoidOps.toAdd := by
    with_reducible_and_instances rfl
  example : (inferInstance : Zero $P) = (inferInstance : AddMonoidOps $P).toZero := by
    with_reducible_and_instances rfl
  example : (inferInstance : Zero $P) =
      (inferInstance : AddGroupOps $P).toAddMonoidOps.toZero := by
    with_reducible_and_instances rfl
  example : (inferInstance : Zero $P) =
      (inferInstance : NormedAddGroupOps $R $P).toAddGroupOps.toAddMonoidOps.toZero := by
    with_reducible_and_instances rfl
  example : (inferInstance : Neg $P) = (inferInstance : AddGroupOps $P).toNeg := by
    with_reducible_and_instances rfl
  example : (inferInstance : Neg $P) =
      (inferInstance : NormedAddGroupOps $R $P).toAddGroupOps.toNeg := by
    with_reducible_and_instances rfl
  example : (inferInstance : SMul $K $P) = @Prod.instSMul $K _ _ _ _ := by
    with_reducible_and_instances rfl
  example : (inferInstance : SMul ℕ $P) = ⟨(inferInstance : AddMonoidOps $P).nsmul⟩ := by
    with_reducible_and_instances rfl
  example : (inferInstance : SMul ℤ $P) = ⟨(inferInstance : AddGroupOps $P).zsmul⟩ := by
    with_reducible_and_instances rfl
  example : (inferInstance : Axpy $K $P) = @instAxpyProd $K _ _ _ _ := by
    with_reducible_and_instances rfl
  end)

/- The same operations through Mathlib's `AddCommGroup` and `Module ℝ` (at `ℝ`, where Mathlib has
instances on the arrays). -/
local macro "prod_mathlib_routes " P:term : command => `(
  section
  example : (inferInstance : Add $P) =
      (inferInstance : AddCommGroup $P).toAddGroup.toSubNegMonoid.toAddMonoid.toAddSemigroup.toAdd
      := by
    with_reducible_and_instances rfl
  example : (inferInstance : Zero $P) =
      (inferInstance : AddCommGroup $P).toAddGroup.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
      := by
    with_reducible_and_instances rfl
  example : (inferInstance : Neg $P) =
      (inferInstance : AddCommGroup $P).toAddGroup.toSubNegMonoid.toNeg := by
    with_reducible_and_instances rfl
  example : (inferInstance : SMul ℝ $P) =
      (inferInstance : Module ℝ $P).toDistribMulAction.toMulAction.toSMul := by
    with_reducible_and_instances rfl
  example : (inferInstance : SMul ℕ $P) =
      @NSMul.toSMul $P
        (inferInstance : AddCommGroup $P).toAddGroup.toSubNegMonoid.toAddMonoid.toNSMul := by
    with_reducible_and_instances rfl
  example : (inferInstance : SMul ℤ $P) =
      @ZSMul.toSMul $P (inferInstance : AddCommGroup $P).toAddGroup.toSubNegMonoid.toZSMul := by
    with_reducible_and_instances rfl
  end)

prod_routes (Float^[3] × Float^[2]) : Float, Float
prod_routes (ℝ^[3] × ℝ^[2]) : ℝ, ℝ
prod_routes ((ℝ^[3] × ℝ^[2]) × ℝ) : ℝ, ℝ
prod_routes (Complex64^[3] × Complex64^[2]) : Complex64, Float

prod_mathlib_routes (ℝ^[3] × ℝ^[2])
prod_mathlib_routes ((ℝ^[3] × ℝ^[2]) × ℝ)

/-! ### `Inner` and `Axpy` against the component instances

At `ℝ` the component `Inner` is also Mathlib's `InnerProductSpace.toInner`, and the product `Inner`
is `instInnerProd` of the component ones. -/

example : (inferInstance : Inner ℝ (ℝ^[3])) =
    (inferInstance : InnerProductSpace ℝ (ℝ^[3])).toInner := by with_reducible_and_instances rfl

example : (inferInstance : Inner ℝ (ℝ^[3] × ℝ^[2])) =
    @instInnerProd ℝ _ _ (inferInstance : InnerProductSpace ℝ (ℝ^[3])).toInner
      (inferInstance : InnerProductSpace ℝ (ℝ^[2])).toInner _ := by
  with_reducible_and_instances rfl

example : (inferInstance : Inner ℝ ((ℝ^[3] × ℝ^[2]) × ℝ)) =
    @instInnerProd ℝ _ _ (inferInstance : Inner ℝ (ℝ^[3] × ℝ^[2]))
      (inferInstance : InnerProductSpace ℝ ℝ).toInner _ := by
  with_reducible_and_instances rfl

example : (inferInstance : Inner Float (Float^[3] × Float^[2])) =
    @instInnerProd Float _ _ _ _ _ := by with_reducible_and_instances rfl

example : (inferInstance : Inner Complex64 (Complex64^[3] × Complex64^[2])) =
    @instInnerProd Complex64 _ _ _ _ _ := by with_reducible_and_instances rfl

example : (inferInstance : Inner ℝ (ℝ^[3] × ℝ^[2])) =
    @instInnerProd ℝ _ _ _ _ _ := by with_reducible_and_instances rfl

/-! ## Real-on-complex scalar operations -/

section RealOnComplexScalars

#synth Axpy Float Complex64
#synth Inner Float Complex64
#synth Axpy Float32 Complex32
#synth Inner Float32 Complex32

example : (inferInstance : RCOps Float Complex64).toAlgebraOps.toSMul =
    instSMulFloat64Complex64 := by with_reducible_and_instances rfl

example : (inferInstance : RCOps Float32 Complex32).toAlgebraOps.toSMul =
    instSMulFloat32Complex32 := by with_reducible_and_instances rfl

example : (inferInstance : RCOps ℝ ℂ).toAlgebraOps.toSMul =
    (Algebra.toSMul : SMul ℝ ℂ) := by with_reducible_and_instances rfl

example : AlgebraOps.algebraMap (R := ℝ) (A := ℂ) = ⇑(algebraMap ℝ ℂ) := by
  with_reducible_and_instances rfl

end RealOnComplexScalars

/-! ### Real action on `Complex64` tensors

`Complex64^[3]` has one `SMul Float` and one `SMul Complex64`, the real action
(`Tensor/Internal/RealAction.lean`, run by the `Complex64` instances of `Tensor/Algebra/Ops.lean`, whose code is
the dispatch to the compiled kernels, `Kernel/Host/CsimpSwaps.lean`) and the storage instance. On `Float^[3]` the real action does not
apply: the storage is not `Buffer Complex64`. -/

section RealOnComplexTensors

#synth SMul Float (Complex64^[3])
#synth Axpy Float (Complex64^[3])
#synth Inner Float (Complex64^[3])
#synth SMul Complex64 (Complex64^[3])

example : (inferInstance : SMul Float (Complex64^[3])) = Tensor.instSMulRealComplex64 := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy Float (Complex64^[3])) = Tensor.instAxpyRealComplex64 := by
  with_reducible_and_instances rfl
example : (inferInstance : Inner Float (Complex64^[3])) = Tensor.instInnerRealComplex64 := by
  with_reducible_and_instances rfl
-- The `Complex64` instances are the generic ones, definitionally.
example : (Tensor.instSMulRealComplex64 : SMul Float (Complex64^[3])) = Tensor.instSMulReal := rfl
example : (Tensor.instAxpyRealComplex64 : Axpy Float (Complex64^[3])) = Tensor.instAxpyReal := rfl
example : (Tensor.instInnerRealComplex64 : Inner Float (Complex64^[3])) = Tensor.instInnerReal :=
  rfl
example : (inferInstance : SMul Complex64 (Complex64^[3])) = Tensor.instSMul := by
  with_reducible_and_instances rfl
example : (inferInstance : Inner Complex64 (Complex64^[3])) = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl

example : (inferInstance : SMul Float (Float^[3])) = Tensor.instSMul := by
  with_reducible_and_instances rfl
example : (inferInstance : Inner Float (Float^[3])) = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy Float (Float^[3])) = Tensor.instAxpy := by
  with_reducible_and_instances rfl

-- The real action needs `Buffer Complex64` storage, which `Float` does not have.
#assert_no_instance HasDefaultFlatRepr Float (Buffer Complex64)
-- The generic real action needs a complex pair, which a real scalar is not.
#assert_no_instance ComplexPairOps Float Float
#assert_no_instance ComplexPairOps Float32 Float32
-- `im` of a real scalar is the constant `+0`, and `-(+0) = -0`, so `im_star` is false there.
#assert_no_instance LawfulRoundingRCOps (R := Float) Float
#assert_no_instance LawfulRoundingRCOps (R := Float32) Float32

-- Through the products.
#synth SMul Float (Complex64^[3] × Complex64^[2])
#synth Axpy Float (Complex64^[3] × Complex64^[2])
#synth Inner Float (Complex64^[3] × Complex64^[2])

/-! ### Real action on `Complex32` tensors

`Complex32^[3]` has one `SMul Float32` (the generic real action of
`Tensor/Internal/RealAction.lean`) and one `SMul Complex32` (the storage-generic tensor
instance), as `Complex64^[3]` above. -/

#synth SMul Float32 (Complex32^[3])
#synth Axpy Float32 (Complex32^[3])
#synth Inner Float32 (Complex32^[3])
#synth SMul Complex32 (Complex32^[3])

example : (inferInstance : SMul Float32 (Complex32^[3])) = Tensor.instSMulReal := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy Float32 (Complex32^[3])) = Tensor.instAxpyReal := by
  with_reducible_and_instances rfl
example : (inferInstance : Inner Float32 (Complex32^[3])) = Tensor.instInnerReal := by
  with_reducible_and_instances rfl
example : (inferInstance : SMul Complex32 (Complex32^[3])) = Tensor.instSMul := by
  with_reducible_and_instances rfl
example : (inferInstance : Inner Complex32 (Complex32^[3])) = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl

-- The real action needs `Buffer Complex32` storage, which `Float32` does not have.
#assert_no_instance HasDefaultFlatRepr Float32 (Buffer Complex32)

end RealOnComplexTensors

/-! ## The ℂ level

`SMul ℝ (ℂ^[3])` comes from Mathlib's restriction of scalars (`NormedSpace.complexToReal`).
`Inner ℝ (ℂ^[3])` does not resolve: Mathlib makes `InnerProductSpace.complexToReal` a deliberate
`def` (it would be a diamond with `PiLp.innerProductSpace`), and NumLean adds no instance.
The inner-product relation is proved with the restriction as a local instance. -/

section ComplexLevel

#synth SMul ℝ (ℂ^[3])

set_option synthInstance.maxHeartbeats 2000 in
#assert_no_instance Inner ℝ (ℂ^[3])

theorem complexTensor_real_smul_eq (r : ℝ) (x : ℂ^[3]) : r • x = (algebraMap ℝ ℂ r) • x :=
  (algebraMap_smul ℂ r x).symm

section LocalRestriction

attribute [local instance] InnerProductSpace.complexToReal

theorem complexTensor_real_inner_eq_re (x y : ℂ^[3]) :
    inner ℝ x y = RCLike.re (inner ℂ x y) :=
  real_inner_eq_re_inner ℂ x y

end LocalRestriction

end ComplexLevel

/-! ## `HTuple` regression checks -/

section HTupleRegression

universe u

open HTuple

-- Regression test: the inherited integer scalar action on `HTuple` is definitionally the
-- pointwise action supplied by its additive group structure.
example {α : Type u} [AddCommGroup α] {p : Profile} :
    (inferInstance : SMul Int (HTuple α p)) = ZSMul.toSMul := rfl

-- Regression test: powers on `HTuple` use the shared pointwise `map` implementation.
example {α : Type u} [Monoid α] {p : Profile} :
    ((fun n (a : HTuple α p) => a ^ n) : Nat → HTuple α p → HTuple α p) = HTuple.npow := rfl

end HTupleRegression

/-! ## Scalar instance paths at `ℝ` and `ℂ`

Every path to one operation on a Mathlib scalar agrees at instance transparency: the ops-derived
instances (`ROps`, `RCOps`, `AddMonoidOps`, …) and Mathlib's own. -/

section ScalarPaths


-- `RNorm ℂ ℝ`
example : (inferInstance : RNorm ℂ ℝ) = (inferInstance : RCOps ℝ ℂ).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ℂ ℝ) = (instRCOpsOfRCLike (K := ℂ)).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ℂ ℝ) =
    (instNormedAddMonoidOpsOfNormedAddCommGroup (E := ℂ)).toRNorm := by
  with_reducible_and_instances rfl

-- `RNorm ℝ ℝ` and `FieldOps ℝ` (the two paths that a bundled normed field combines)
example : (inferInstance : RNorm ℝ ℝ) = (inferInstance : ROps ℝ).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ℝ ℝ) = (instRCOpsOfRCLike (K := ℝ)).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : RNorm ℝ ℝ) =
    (instNormedAddMonoidOpsOfNormedAddCommGroup (E := ℝ)).toRNorm := by
  with_reducible_and_instances rfl
example : (inferInstance : FieldOps ℝ) = (inferInstance : ROps ℝ).toFieldOps := by
  with_reducible_and_instances rfl
example : (inferInstance : FieldOps ℝ) = (instRCOpsOfRCLike (K := ℝ)).toFieldOps := by
  with_reducible_and_instances rfl
example : (inferInstance : FieldOps ℝ) = instFieldOpsOfField := by
  with_reducible_and_instances rfl

-- `LE ℝ`, `LT ℝ`: `#synth LE ℝ` finds `Real.instLE` first; it and `ROps.instLE` agree at instance
-- transparency
example : (inferInstance : LE ℝ) = ROps.instLE (R := ℝ) := by
  with_reducible_and_instances rfl
example : (inferInstance : LE ℝ) = Real.instLE := by
  with_reducible_and_instances rfl
example : (inferInstance : LT ℝ) = ROps.instLT (R := ℝ) := by
  with_reducible_and_instances rfl
example : (inferInstance : LT ℝ) = Real.instLT := by
  with_reducible_and_instances rfl

-- `NatPow ℝ`, `Pow ℝ ℤ`, `SMul ℕ ℝ`, `SMul ℤ ℝ`
example : (@instPowNat ℝ instNatPowOfMonoidOps : Pow ℝ ℕ) = NPow.toPow := by
  with_reducible_and_instances rfl
example : (inferInstance : Pow ℝ ℕ) = NPow.toPow := by
  with_reducible_and_instances rfl
example : (instPowIntOfGroupOps : Pow ℝ ℤ) = ZPow.toPow := by
  with_reducible_and_instances rfl
example : (inferInstance : Pow ℝ ℤ) = ZPow.toPow := by
  with_reducible_and_instances rfl
example : (instSMulNatOfAddMonoidOps : SMul ℕ ℝ) = NSMul.toSMul := by
  with_reducible_and_instances rfl
example : (inferInstance : SMul ℕ ℝ) = NSMul.toSMul := by
  with_reducible_and_instances rfl
example : (instSMulIntOfAddGroupOps : SMul ℤ ℝ) = ZSMul.toSMul := by
  with_reducible_and_instances rfl
example : (inferInstance : SMul ℤ ℝ) = ZSMul.toSMul := by
  with_reducible_and_instances rfl

-- `HasFlatRepr.LawfulAddMonoidOps`, `HasFlatRepr.LawfulAddGroupOps` at `Float64` with
-- `Buffer Float64` (the scalar instances of `Storage/HasFlatRepr/Lawful.lean`)
example : HasFlatRepr.LawfulAddMonoidOps Float64 (Buffer Float64) := inferInstance
example : HasFlatRepr.LawfulAddGroupOps Float64 (Buffer Float64) := inferInstance

end ScalarPaths

/-! ## `UInt8` takes `OfNat` and `NatCast` from core -/

section UInt8Core

example : (inferInstance : OfNat UInt8 3) = UInt8.instOfNat := rfl

open UInt8.CommRing in
example : (inferInstance : NatCast UInt8) = (CommRing.toRing : Ring UInt8).toNatCast := by
  with_reducible_and_instances rfl

end UInt8Core

end NumLean.Tests.VectorSpaceDiamonds

/-! ### The parents of the real model that are not algebra

The model carries the element-wise kernels (`TensorKernelOps`) and the small tensors (`SmallTensorOps`) of its
scalar; at a concrete scalar both are the scalar's own instances (one path), at the transparency of instance
unification. -/

section RealModelParents

open NumLean

example : (RealModelOps.toTensorKernelOps : TensorKernelOps (Buffer Float64) Float64) =
    (inferInstance : TensorKernelOps (Buffer Float64) Float64) := by with_reducible_and_instances rfl
example : (RealModelOps.toTensorKernelOps : TensorKernelOps (Buffer Float32) Float32) =
    (inferInstance : TensorKernelOps (Buffer Float32) Float32) := by with_reducible_and_instances rfl
example : (RealModelOps.toTensorKernelOps : TensorKernelOps (Array ℝ) ℝ) =
    (inferInstance : TensorKernelOps (Array ℝ) ℝ) := by with_reducible_and_instances rfl
example : (RealModelOps.toSmallTensorOps (R := Float64) : SmallTensorOps Float64 @SmallTensor.Float64.Rep) =
    SmallTensor.instSmallTensorOpsFloat64 := by with_reducible_and_instances rfl
example : (RealModelOps.toSmallTensorOps (R := Float32) : SmallTensorOps Float32 @SmallTensor.Float32.Rep) =
    SmallTensor.instSmallTensorOpsFloat32 := by with_reducible_and_instances rfl
example : (RealModelOps.toSmallTensorOps (R := ℝ) : SmallTensorOps ℝ (fun s => FinHTuple s → ℝ)) =
    SmallTensor.instSmallTensorOpsReal := by with_reducible_and_instances rfl

-- generic code finds both from the model alone, under a low limit of instance search
set_option synthInstance.maxHeartbeats 2000 in
example {R Rs : Type} [RealModelOps R Rs] : TensorKernelOps Rs R := inferInstance
set_option synthInstance.maxHeartbeats 2000 in
example {R Rs : Type} [RealModelOps R Rs] : SmallTensorOps R (RealModelOps.SmallRep R) := inferInstance
-- and the platform (the first parent), under the same limit; at a concrete scalar the scalar's own instance
set_option synthInstance.maxHeartbeats 2000 in
example {R Rs : Type} [RealModelOps R Rs] : HasPlatform R := inferInstance
example : (RealModelOps.toHasPlatform : HasPlatform Float64) = instHasPlatformFloat64 := by
  with_reducible_and_instances rfl
example : (RealModelOps.toHasPlatform : HasPlatform Float32) = instHasPlatformFloat32 := by
  with_reducible_and_instances rfl
-- and one path to `ROps R`
set_option synthInstance.maxHeartbeats 2000 in
example {R Rs : Type} [RealModelOps R Rs] : (inferInstance : ROps R) = RealModelOps.toROps := by
  with_reducible_and_instances rfl

end RealModelParents
