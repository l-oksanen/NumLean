/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
The flat length of tensors is normalized: `HasFlatRepr` gives `nI` at `Float^[I]`,
`nI * nJ` at `Float^[I, J]` and `nI + nJ` at `Float^[I] × Float^[J]`, not `nI * 1`,
`nI * nJ * 1`, `nI * 1 + nJ * 1`; numerals evaluate. A nested `Tensor (Float^[J]) I` has length
`Tensor.flatLength nI nJ`, equal to `nI * nJ` by `Tensor.Lemmas.flatLength_eq_mul`.
-/

namespace NumLean.Tests.FlatLength

open NumLean

/-! ## Numerals -/

example : HasFlatRepr (Float^[3]) (Buffer Float) 3 := inferInstance
example : HasFlatRepr (Float^[3, 4]) (Buffer Float) 12 := inferInstance
example : HasFlatRepr (Float^[3] × Float^[4]) (Buffer Float) 7 := inferInstance

/-! ## Generic index types -/

/-- The flat length `n` of `X`, read off its `HasFlatRepr` instance. -/
def lenOf (X : Type) {n : Nat} [HasFlatRepr X (Buffer Float) n] : Nat := n

section Generic

variable {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

example : HasFlatRepr (Float^[I]) (Buffer Float) nI := inferInstance
example : HasFlatRepr (Float^[I, J]) (Buffer Float) (nI * nJ) := inferInstance
example : HasFlatRepr (Float^[I] × Float^[J]) (Buffer Float) (nI + nJ) := inferInstance

example : lenOf (Float^[I]) = nI := rfl
example : lenOf (Float^[I, J]) = nI * nJ := rfl
example : lenOf (Float^[I] × Float^[J]) = nI + nJ := rfl
example : lenOf (Float^[3, 4]) = 12 := rfl

/-- The residue: a nested tensor has length `flatLength nI nJ`, `nI * nJ` by a lemma. -/
example : lenOf (Tensor (Float^[J]) I) = nI * nJ := Tensor.Lemmas.flatLength_eq_mul nI nJ

/-! ## A SciLean-style Jacobian signature -/

/-- The shape of a SciLean Jacobian: an `n × n` matrix for `f : X → Float^[n, n]`, `n` the flat
length of `X`. -/
def jac {X : Type} {n : Nat} [HasFlatRepr X (Buffer Float) n] (f : X → Float^[n, n]) (x : X) :
    Float^[n, n] :=
  f x

example (f : Float^[I] → Float^[nI, nI]) (x : Float^[I]) : Float^[nI, nI] := jac f x

example (f : (Float^[I] × Float^[J]) → Float^[nI + nJ, nI + nJ]) (x : Float^[I] × Float^[J]) :
    Float^[nI + nJ, nI + nJ] :=
  jac f x

end Generic

/-! ## Entries of tensors of tensors

`flatLength_one` is not `[simp]`, so `simp` does not rewrite the instance index
`flatLength nJ 1` and `Tensor.Lemmas.getElem_ofFn` still matches. -/

section Nested

variable {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

example (f : I → ℝ^[J]) (i : I) : (Tensor.ofFn f : Tensor (ℝ^[J]) I)[i] = f i := by simp

example (f : Fin 4 → Float^[2]) (i : Fin 4) :
    (Tensor.ofFn f : Tensor (Float^[2]) (Fin 4))[i] = f i := by simp

/-- An entry of an entry. -/
example (f : I → ℝ^[J]) (i : I) (j : J) :
    (Tensor.ofFn f : Tensor (ℝ^[J]) I)[i][j] = (f i)[j] := by simp

example (f : Fin 4 → Float^[2]) (i : Fin 4) (j : Fin 2) :
    (Tensor.ofFn f : Tensor (Float^[2]) (Fin 4))[i][j] = (f i)[j] := by simp

end Nested

end NumLean.Tests.FlatLength
