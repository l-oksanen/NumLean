module

public import NumLean
public import Mathlib.Basic.Real.Basic
public meta import NumLean

@[expose] public section

/-!
Checks of the Mathlib images `STensor.toVec`/`toMatrix` and the exact laws of the contractions
(`NumLean/Data/STensor/Matrix.lean`): the laws applied at a generic `CommRing`, at `ℝ`, and at a
local family of `ℚ` (the function model, as for `ℝ`) with concrete values; the elementwise laws
applied at `Float`, which has no `CommRing`.
-/

namespace NumLean.Tests.STensorMatrix

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor
open scoped Matrix

/-- The function model of `ℚ`, for computable checks. -/
local instance : STensorOps ℚ (fun s => FinHTuple s → ℚ) where
  get x i := x i
  ofFn f := f
  const c := fun _ => c

/-! ### Exact laws -/

section CommRing

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [CommRing R] {m n k : Nat}

example (x y : STensor R h(n)) : x.dot y = x.toVec ⬝ᵥ y.toVec := dot_eq_dotProduct x y

example (A : STensor R h(m, n)) (v : STensor R h(n)) :
    (A.matVecMul v).toVec = A.toMatrix *ᵥ v.toVec := toVec_matVecMul A v

example (A : STensor R h(m, k)) (B : STensor R h(k, n)) :
    (A.matMul B).toMatrix = A.toMatrix * B.toMatrix := toMatrix_matMul A B

example (A : STensor R h(n, n)) : A.trace = A.toMatrix.trace := trace_eq_trace A

example (A B : STensor R h(m, n)) : A.ddot B = (A.toMatrixᵀ * B.toMatrix).trace :=
  ddot_eq_trace A B

-- the sum forms are in the `x[i]` form; the same by `simp`
example (A : STensor R h(m, n)) (v : STensor R h(n)) (i : ℕ) (hi : i < m) :
    (A.matVecMul v)[i] = ∑ j : Fin n, A[i, (j : ℕ)] * v[(j : ℕ)] := by simp [STensor.matVecMul]

example (x y : STensor R h(n)) : x.dot y = ∑ i, x.toVec i * y.toVec i := by simp [dot_eq_sum]

example (a : R) (A : STensor R h(m, n)) (x y : STensor R h(n)) :
    (A.matVecMul (x + a • y)).toVec = A.toMatrix *ᵥ x.toVec + a • A.toMatrix *ᵥ y.toVec := by
  rw [toVec_matVecMul, toVec_add, toVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]

end CommRing

/-! ### At `ℝ` and `ℚ` -/

example (x y : STensor ℝ h(3)) : x.dot y = x.toVec ⬝ᵥ y.toVec := dot_eq_dotProduct x y

example (A B : STensor ℝ h(3, 3)) : (A.matMul B).toMatrix = A.toMatrix * B.toMatrix :=
  toMatrix_matMul A B

example (A B : STensor ℚ h(2, 2)) : (A.matMul B).toMatrix = A.toMatrix * B.toMatrix :=
  toMatrix_matMul A B

#guard
  let A : STensor ℚ h(2, 3) := ⊞ i j => (i.val * 3 + j.val + 1 : ℚ)
  let v : STensor ℚ h(3) := ⊞ i => (i.val + 1 : ℚ)
  let w := A.matVecMul v
  (List.finRange 2).all fun i => w.toVec i == (A.toMatrix *ᵥ v.toVec) i

#guard
  let A : STensor ℚ h(2, 3) := ⊞ i j => (i.val * 3 + j.val + 1 : ℚ)
  let B : STensor ℚ h(3, 2) := A.transpose
  let C := A.matMul B
  (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    C.toMatrix i j == (A.toMatrix * B.toMatrix) i j

#guard
  let A : STensor ℚ h(2, 2) := ⊞ i j => (i.val * 2 + j.val + 1 : ℚ)
  A.trace == A.toMatrix.trace && A.ddot A == (A.toMatrixᵀ * A.toMatrix).trace

/-! ### Elementwise laws apply at `Float` -/

example (x y : STensor Float h(3)) : (x + y).toVec = x.toVec + y.toVec := toVec_add x y
example (x y : STensor Float h(3)) : (x - y).toVec = x.toVec - y.toVec := toVec_sub x y
example (x : STensor Float h(3)) : (-x).toVec = -x.toVec := toVec_neg x
example (a : Float) (x : STensor Float h(3)) : (a • x).toVec = a • x.toVec := toVec_smul a x
example : (0 : STensor Float h(3)).toVec = 0 := toVec_zero
example (A B : STensor Float h(2, 3)) : (A + B).toMatrix = A.toMatrix + B.toMatrix :=
  toMatrix_add A B
example (A B : STensor Float h(2, 3)) : (A - B).toMatrix = A.toMatrix - B.toMatrix :=
  toMatrix_sub A B
example (A : STensor Float h(2, 3)) : (-A).toMatrix = -A.toMatrix := toMatrix_neg A
example (a : Float) (A : STensor Float h(2, 3)) : (a • A).toMatrix = a • A.toMatrix :=
  toMatrix_smul a A
example : (0 : STensor Float h(2, 3)).toMatrix = 0 := toMatrix_zero
example (A : STensor Float h(2, 3)) : A.transpose.toMatrix = A.toMatrixᵀ := toMatrix_transpose A
example (u : STensor Float h(2)) (v : STensor Float h(3)) :
    (outer u v).toMatrix = Matrix.vecMulVec u.toVec v.toVec := toMatrix_outer u v

example (x y : STensor Float h(3)) (h : x.toVec = y.toVec) : x = y := toVec_injective h

end NumLean.Tests.STensorMatrix
