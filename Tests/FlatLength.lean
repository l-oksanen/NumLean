module

public import NumLean

@[expose] public section

/-!
The flat length of tensors is normalized (Phase 2, N25): `HasFlatRepr` gives `nI` at `Float^[I]`,
`nI * nJ` at `Float^[I, J]` and `nI + nJ` at `Float^[I] × Float^[J]`, not `nI * 1`,
`nI * nJ * 1`, `nI * 1 + nJ * 1`; numerals evaluate. A nested `Tensor (Float^[J]) I` has length
`Tensor.flatLength nI nJ`, equal to `nI * nJ` by `Tensor.flatLength_eq_mul`.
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
example : lenOf (Tensor (Float^[J]) I) = nI * nJ := Tensor.flatLength_eq_mul nI nJ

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

end NumLean.Tests.FlatLength
