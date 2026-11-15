module

public import NumLean
public import Mathlib.Basic.Real.Basic
public meta import NumLean

@[expose] public section

/-!
Checks of the equivalences `SmallTensor.equivFun`, `vecEquiv`, `matrixEquiv` and the exact laws of the
contractions (`NumLean/SmallTensor/LinAlgLemmas.lean`): the laws applied at a generic `CommRing`, at `ℝ`,
and at `ℚ` (the packed family) with concrete values; `equivFun` at
`Float`, which has no `CommRing`.
-/

namespace NumLean.Tests.SmallTensorEquiv

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor
open scoped Matrix

/-! ### Exact laws -/

section CommRing

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [CommRing R] {m n k : Nat}

example (x y : SmallTensor R h(n)) : x.dot y = vecEquiv x ⬝ᵥ vecEquiv y := dot_eq_dotProduct x y

example (A : SmallTensor R h(m, n)) (v : SmallTensor R h(n)) :
    vecEquiv (A.matVecMul v) = matrixEquiv A *ᵥ vecEquiv v := matrixEquiv_mulVec A v

example (A : SmallTensor R h(m, k)) (B : SmallTensor R h(k, n)) :
    matrixEquiv (A.matMul B) = matrixEquiv A * matrixEquiv B := matrixEquiv_mul A B

example (A : SmallTensor R h(n, n)) : A.trace = (matrixEquiv A).trace := trace_eq_trace A

example (A B : SmallTensor R h(m, n)) : A.ddot B = ((matrixEquiv A)ᵀ * matrixEquiv B).trace :=
  ddot_eq_trace A B

-- the sum forms are in the `x[i]` form; the same by `simp`
example (A : SmallTensor R h(m, n)) (v : SmallTensor R h(n)) (i : ℕ) (hi : i < m) :
    (A.matVecMul v)[i] = ∑ j : Fin n, A[i, (j : ℕ)] * v[(j : ℕ)] := by simp [SmallTensor.matVecMul]

example (x y : SmallTensor R h(n)) : x.dot y = ∑ i, vecEquiv x i * vecEquiv y i := by simp [dot_eq_sum]

example (a : R) (A : SmallTensor R h(m, n)) (x y : SmallTensor R h(n)) :
    vecEquiv (A.matVecMul (x + a • y)) =
      matrixEquiv A *ᵥ vecEquiv x + a • matrixEquiv A *ᵥ vecEquiv y := by
  rw [SmallTensor.matrixEquiv_mulVec, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]

end CommRing

/-! ### At `ℝ` and `ℚ` -/

example (x y : SmallTensor ℝ h(3)) : x.dot y = vecEquiv x ⬝ᵥ vecEquiv y := dot_eq_dotProduct x y

example (A B : SmallTensor ℝ h(3, 3)) : matrixEquiv (A.matMul B) = matrixEquiv A * matrixEquiv B :=
  matrixEquiv_mul A B

example (A B : SmallTensor ℚ h(2, 2)) : matrixEquiv (A.matMul B) = matrixEquiv A * matrixEquiv B :=
  matrixEquiv_mul A B

#guard
  let A : SmallTensor ℚ h(2, 3) := ⊞ i j => (i.val * 3 + j.val + 1 : ℚ)
  let v : SmallTensor ℚ h(3) := ⊞ i => (i.val + 1 : ℚ)
  let w := A.matVecMul v
  (List.finRange 2).all fun i => vecEquiv w i == (matrixEquiv A *ᵥ vecEquiv v) i

#guard
  let A : SmallTensor ℚ h(2, 3) := ⊞ i j => (i.val * 3 + j.val + 1 : ℚ)
  let B : SmallTensor ℚ h(3, 2) := A.transpose
  let C := A.matMul B
  (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    matrixEquiv C i j == (matrixEquiv A * matrixEquiv B) i j

#guard
  let A : SmallTensor ℚ h(2, 2) := ⊞ i j => (i.val * 2 + j.val + 1 : ℚ)
  A.trace == (matrixEquiv A).trace && A.ddot A == ((matrixEquiv A)ᵀ * matrixEquiv A).trace

/-! ### The module structure uses the instances of `Ops.lean` -/

section Diamonds

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

example [Ring R] (x y : SmallTensor R s) : (x + y) = SmallTensor.instAdd.add x y := rfl

example [Ring R] (a : R) (x : SmallTensor R s) :
    Module.toDistribMulAction.toSMul.smul a x = SmallTensor.instSMul.smul a x := rfl

end Diamonds

/-! ### `equivFun` needs no algebra: it applies at `Float` -/

example (x : SmallTensor Float h(3)) (i : FinHTuple h(3)) : SmallTensor.equivFun x i = x[i] := rfl

example (x y : SmallTensor Float h(3)) (h : SmallTensor.equivFun x = SmallTensor.equivFun y) : x = y :=
  SmallTensor.equivFun.injective h

end NumLean.Tests.SmallTensorEquiv
