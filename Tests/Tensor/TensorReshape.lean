/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.OperationsLemmas

@[expose] public section

open NumLean

namespace Tests.TensorReshape

instance : HasDefaultFlatRepr Float (Array Float) where

example (x : Tensor Float (Fin 6)) : Tensor Float (Fin 2 × Fin 3) :=
  x.reindex (J := Fin 2 × Fin 3)

example (x : Tensor Float (Fin 6)) : Tensor Float (Fin 2 × Fin 3) :=
  x.reshape h(2, 3)

example (x : Tensor Float (Fin 2 × Fin 3)) : Tensor (Tensor Float (Fin 3)) (Fin 2) :=
  x.curry

example (x : Tensor (Tensor Float (Fin 3)) (Fin 2)) : Tensor Float (Fin 2 × Fin 3) :=
  x.uncurry

example (x : Tensor Float (Fin 2 × Fin 3)) : x.curry.uncurry = x := by
  rfl

example (x : Tensor (Tensor Float (Fin 3)) (Fin 2)) : x.uncurry.curry = x := by
  rfl

/-! ## Entry lemmas -/

example (x : Tensor Float (Fin 2 × Fin 3)) (i : Fin 2) (j : Fin 3) : x.curry[i][j] = x[(i, j)] := by
  simp

example (x : Tensor Float (Fin 2 × Fin 3)) (i : Fin 2) (j : Fin 3) : x.curry[i][j] = x[(i, j)] :=
  Tensor.Lemmas.getElem_curry x i j

example (x : Tensor (Tensor Float (Fin 3)) (Fin 2)) (i : Fin 2) (j : Fin 3) :
    x.uncurry[(i, j)] = x[i][j] := by
  simp

example (x : Tensor (Tensor Float (Fin 3)) (Fin 2)) (i : Fin 2) (j : Fin 3) :
    x.uncurry[(i, j)] = x[i][j] :=
  Tensor.Lemmas.getElem_uncurry x i j

example (x : Tensor Float (Fin 2 × Fin 3)) : x.curry.uncurry = x := by simp

example (x : Tensor (Tensor Float (Fin 3)) (Fin 2)) : x.uncurry.curry = x := by simp

section Generic

variable {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

example (x : Tensor Float (I × J)) (i : I) (j : J) : x.curry[i][j] = x[(i, j)] := by simp

example (x : Tensor (Tensor Float J) I) (i : I) (j : J) : x.uncurry[(i, j)] = x[i][j] := by simp

/-- A nested element type: a tensor of tensors of tensors. -/
example (x : Tensor (Tensor Float (Fin 2)) (I × J)) (i : I) (j : J) :
    x.curry[i][j] = x[(i, j)] := by simp

end Generic

end Tests.TensorReshape
