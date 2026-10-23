module

public import NumLean

@[expose] public section

/-!
Tests for `RealScalarOf` and `ComplexScalarOf` (`NumLean/Interfaces/Algebra/RCLike/Basic.lean`,
`NumLean/Data/Tensor/Algebra/ScalarOf.lean`): the scalar is inferred from the space, a real space
has no complex scalar, and the two scalars of a complex space agree (`ComplexOf R C`).
-/

namespace NumLean.Tests.ScalarOfTests

/-! ## `RealScalarOf` -/

example : RealScalarOf (Float^[3]) Float := inferInstance
example : RealScalarOf (Complex64^[3]) Float := inferInstance
example : RealScalarOf (Float32^[3]) Float32 := inferInstance
example : RealScalarOf (Complex32^[2, 2]) Float32 := inferInstance
example : RealScalarOf (ℝ^[3]) ℝ := inferInstance
example : RealScalarOf (ℂ^[3]) ℝ := inferInstance

example : RealScalarOf Float Float := inferInstance
example : RealScalarOf Complex64 Float := inferInstance
example : RealScalarOf Float32 Float32 := inferInstance
example : RealScalarOf Complex32 Float32 := inferInstance
example : RealScalarOf ℝ ℝ := inferInstance
example : RealScalarOf ℂ ℝ := inferInstance

example : RealScalarOf (Tensor (Complex64^[2]) (Fin 3)) Float := inferInstance
example : RealScalarOf (Float^[3] × Complex64^[2]) Float := inferInstance
example : RealScalarOf (Float^[3] × (Complex64^[2] × Float)) Float := inferInstance

noncomputable example {R Rs : Type} [RealModelOps R Rs] (n : Nat) : RealScalarOf (R^[n]) R :=
  inferInstance

/-! ## `ComplexScalarOf` -/

example : ComplexScalarOf (Complex64^[3]) Complex64 := inferInstance
example : ComplexScalarOf (Complex32^[3]) Complex32 := inferInstance
example : ComplexScalarOf (ℂ^[3]) ℂ := inferInstance

example : ComplexScalarOf Complex64 Complex64 := inferInstance
example : ComplexScalarOf Complex32 Complex32 := inferInstance
example : ComplexScalarOf ℂ ℂ := inferInstance

example : ComplexScalarOf (Tensor (Complex64^[2]) (Fin 3)) Complex64 := inferInstance
example : ComplexScalarOf (Complex64^[3] × Complex64^[2]) Complex64 := inferInstance

/-! ## Negative checks

`#guard_msgs (drop error)` drops the failure of `#synth`; if the search succeeded, the `#synth`
info message would stay and the check would fail. -/

-- a real space has no complex scalar
#guard_msgs (drop error) in
#synth ComplexScalarOf (Float^[3]) _
#guard_msgs (drop error) in
#synth ComplexScalarOf Float _
#guard_msgs (drop error) in
#synth ComplexScalarOf (ℝ^[3]) _
#guard_msgs (drop error) in
#synth ComplexScalarOf ℝ _
#guard_msgs (drop error) in
#synth ComplexScalarOf (Float^[3] × Complex64^[2]) _

-- the components must agree
#guard_msgs (drop error) in
#synth RealScalarOf (Float^[3] × Float32^[3]) _
#guard_msgs (drop error) in
#synth ComplexScalarOf (Complex64^[3] × Complex32^[3]) _

/-! ## Consistency: the real and the complex scalar of a complex space are `ComplexOf R C` -/

def scalarsAgree (X : Type) {R C : Type} [RealScalarOf X R] [ComplexScalarOf X C]
    [ComplexOf R C] : Unit := ()

example : Unit := scalarsAgree (Complex64^[3])
example : Unit := scalarsAgree (Complex32^[2, 2])
example : Unit := scalarsAgree (ℂ^[3])
example : Unit := scalarsAgree (Tensor (Complex64^[2]) (Fin 3))
example : Unit := scalarsAgree (Complex64^[3] × Complex64^[2])

end NumLean.Tests.ScalarOfTests
