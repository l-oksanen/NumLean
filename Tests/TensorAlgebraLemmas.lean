module

public import NumLean

@[expose] public section

/-!
# Zero laws of the tensor products, `dot` and `axpy`

Each lemma is used once at `ℝ`, by `simp`, so that tagging it `@[simp]` is pinned.
-/

namespace NumLean.Tests.TensorAlgebraLemmas

open NumLean

example (A : ℝ^[2, 3]) : A *ᵥ (0 : ℝ^[3]) = 0 := by simp
example (x : ℝ^[3]) : (0 : ℝ^[2, 3]) *ᵥ x = 0 := by simp
example (x : ℝ^[2]) : x *ᵥ (0 : ℝ^[2, 3]) = 0 := by simp
example (A : ℝ^[2, 3]) : (0 : ℝ^[2]) *ᵥ A = 0 := by simp
example (A : ℝ^[2, 3]) : A *ᵥ (0 : ℝ^[3, 4]) = 0 := by simp
example (B : ℝ^[3, 4]) : (0 : ℝ^[2, 3]) *ᵥ B = 0 := by simp
example (x : ℝ^[3]) : x.dot (0 : ℝ^[3]) = 0 := by simp
example (y : ℝ^[3]) : (0 : ℝ^[3]).dot y = 0 := by simp
example (a : ℝ) (x : ℝ^[3]) : Axpy.axpy a x (0 : ℝ^[3]) = a • x := by simp

example : FiniteDimensional ℝ (ℝ^[3, 4]) := inferInstance

example {I : Type} {nI : Nat} [IndexType I nI] : Module.finrank ℝ (ℝ^[I]) = nI := by simp

example {I : Type} {nI : Nat} [IndexType I nI] :
    Module.finrank ℝ (Tensor ℝ I) = nI * Module.finrank ℝ ℝ :=
  Tensor.finrank_eq

example {I : Type} {nI : Nat} [IndexType I nI] :
    Continuous (Tensor.linearEquivFun : ℝ^[I] ≃ₗ[ℝ] (I → ℝ)).toLinearMap :=
  LinearMap.continuous_of_finiteDimensional _

end NumLean.Tests.TensorAlgebraLemmas
