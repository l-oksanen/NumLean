/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
# Zero laws and entry formulas of the tensor products, `dot` and `axpy`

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

example (A : ℝ^[2, 3]) (x : ℝ^[3]) (i : Fin 2) : (A *ᵥ x)[i] = ∑ j : Fin 3, A[i, j] * x[j] := by
  simp
example (x : ℝ^[2]) (A : ℝ^[2, 3]) (j : Fin 3) : (x *ᵥ A)[j] = ∑ i : Fin 2, x[i] * A[i, j] := by
  simp
example (A : ℝ^[2, 3]) (B : ℝ^[3, 4]) (i : Fin 2) (l : Fin 4) :
    (A *ᵥ B)[i, l] = ∑ j : Fin 3, A[i, j] * B[j, l] := by simp
example (x : ℝ^[2]) (y : ℝ^[3]) (i : Fin 2) (j : Fin 3) : (x.outer y)[i, j] = x[i] * y[j] := by
  simp

example : FiniteDimensional ℝ (ℝ^[3, 4]) := inferInstance

example {I : Type} {nI : Nat} [IndexType I nI] : Module.finrank ℝ (ℝ^[I]) = nI := by simp

example {I : Type} {nI : Nat} [IndexType I nI] :
    Module.finrank ℝ (Tensor ℝ I) = nI * Module.finrank ℝ ℝ :=
  Tensor.Lemmas.finrank_eq

example {I : Type} {nI : Nat} [IndexType I nI] :
    Continuous (Tensor.linearEquivFun : ℝ^[I] ≃ₗ[ℝ] (I → ℝ)).toLinearMap :=
  LinearMap.continuous_of_finiteDimensional _

end NumLean.Tests.TensorAlgebraLemmas
