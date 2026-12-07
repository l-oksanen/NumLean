/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public meta import NumLean.Scalar.Internal.FastLiterals
public meta import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Complex64

@[expose] public section

/-!
Tests for `RealScalarOf` and `ComplexScalarOf` (`NumLean/Scalar/ScalarOf.lean`,
`NumLean/Tensor/Instances/ScalarOf.lean`): the scalar is inferred from the space, a real space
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

/-! ## Gate: a real and a complex one-step minimal-residual solver infer their scalar from `X`

Both are GMRES(1) from `x₀ = 0`: `x = α b` with `α = ⟪A b, b⟫ / ⟪A b, A b⟫`. The scalar is
inferred from `X` alone, by the class the solver names. On `Complex64^[n]` an operator may be only
real-linear: the real solver then works over `Float` with the real inner product and the real
action, the complex one over `Complex64`. -/

def gmresStep {X R : Type} [RealScalarOf X R] [ROps R] [Inner R X] [SMul R X]
    (A : X → X) (b : X) : X :=
  let Ab := A b
  (inner R Ab b / inner R Ab Ab) • b

def gmrescStep {X C : Type} [ComplexScalarOf X C] [Div C] [Inner C X] [SMul C X]
    (A : X → X) (b : X) : X :=
  let Ab := A b
  (inner C Ab b / inner C Ab Ab) • b

def bF : Float^[3] := Tensor.ofVector (I := Fin 3) #v[1.0, 2.0, 4.0]
def bC : Complex64^[3] :=
  Tensor.ofVector (I := Fin 3) #v[⟨1.0, 0.0⟩, ⟨2.0, 0.0⟩, ⟨4.0, 0.0⟩]

/-- Multiplication by `2i`: complex-linear. -/
def mulTwoI (x : Complex64^[3]) : Complex64^[3] := (⟨0.0, 2.0⟩ : Complex64) • x

-- real solver at `Float^[3]`: `A = 2 • ·`, the solution is `b / 2`
#guard (gmresStep (fun x : Float^[3] => (2.0 : Float) • x) bF).toVector.toArray ==
  #[0.5, 1.0, 2.0]

-- complex solver at `Complex64^[3]`: `-(i/2) • b`, and `A` of it is `b`
#guard (gmrescStep mulTwoI bC).toVector.toArray.map (·.re) == #[0.0, 0.0, 0.0]
#guard (gmrescStep mulTwoI bC).toVector.toArray.map (·.im) == #[-0.5, -1.0, -2.0]
#guard (mulTwoI (gmrescStep mulTwoI bC)).toVector.toArray.map (·.re) == #[1.0, 2.0, 4.0]
#guard (mulTwoI (gmrescStep mulTwoI bC)).toVector.toArray.map (·.im) == #[0.0, 0.0, 0.0]

-- real solver at `Complex64^[3]` with the same complex-linear `A`: `⟨A b, b⟩_ℝ = 0`, so `x = 0`
-- (the documented semantic difference: the real step cannot represent multiplication by `i`)
#guard (gmresStep mulTwoI bC).toVector.toArray.map (·.re) == #[0.0, 0.0, 0.0]
#guard (gmresStep mulTwoI bC).toVector.toArray.map (·.im) == #[0.0, 0.0, 0.0]

-- the complex solver does not apply to a real space
example : True := by
  fail_if_success exact (let _ := gmrescStep (fun x : Float^[3] => x) bF; trivial)
  trivial

end NumLean.Tests.ScalarOfTests
