module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

@[expose] public section

/-!
Checks of the contractions of `NumLean/SmallTensor/LinAlg.lean`: generic code elaborates with only
`[SmallTensorOps R Rs]` and the scalar classes each operation uses, the component laws are `simp`
lemmas, values at `Float` at covered and fallback shapes, and the compiled code at `Float`:
straight-line scalar code with the operation counts of the closed form. The wrappers take their
tensors borrowed (`@&`), so that the compiler does not reuse an argument (see `Tests/SmallTensor/Set.lean`).
-/

namespace NumLean.Tests.SmallTensorLinAlg

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor NumLean.CodegenCheck

/-! ### Generic code -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {m n k : Nat}

def axpyMv [Add R] [Mul R] [Zero R] (a : R) (A : SmallTensor R h(m, n)) (x y : SmallTensor R h(n)) :
    SmallTensor R h(m) :=
  A.matVecMul (x + a • y)

example [Add R] [Mul R] [Zero R] (x y : SmallTensor R h(n)) : R := dot x y
example [ROps R] (x : SmallTensor R h(n)) : R := norm x
example [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, k)) (B : SmallTensor R h(k, n)) :
    SmallTensor R h(m, n) := A.matMul B
example [Add R] [Mul R] [Zero R] (A B : SmallTensor R h(m, n)) : R := ddot A B
example [Add R] [Zero R] (A : SmallTensor R h(n, n)) : R := A.trace
example [Mul R] (u : SmallTensor R h(m)) (v : SmallTensor R h(n)) : SmallTensor R h(m, n) := outer u v
example (A : SmallTensor R h(m, n)) : SmallTensor R h(n, m) := A.transpose

example [Add R] [Mul R] [Zero R] (x y : SmallTensor R h(n)) : inner R x y = dot x y := rfl
example [ROps R] (x : SmallTensor R h(n)) : RNorm.rnorm x = norm x := rfl

/-! ### Laws -/

example [Mul R] (u : SmallTensor R h(m)) (v : SmallTensor R h(n)) (i : Fin m) (j : Fin n) :
    (outer u v)[i, j] = u[i] * v[j] := by simp

example [Mul R] (u : SmallTensor R h(m)) (v : SmallTensor R h(n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (outer u v)[i, j] = u[i] * v[j] := by simp [hi, hj]

example (A : SmallTensor R h(m, n)) (i : Fin m) (j : Fin n) :
    A.transpose[j, i] = A[i, j] := by simp

example (A : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    A.transpose[j, i] = A[i, j] := by simp [hi, hj]

example [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, n)) (v : SmallTensor R h(n)) (i : ℕ)
    (hi : i < m) :
    (A.matVecMul v)[i] = unrolledSum fun (j : Fin n) => A[i, (j : ℕ)] * v[(j : ℕ)] := by
  simp

example [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, k)) (B : SmallTensor R h(k, n)) (i j : ℕ)
    (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = unrolledSum fun (l : Fin k) => A[i, (l : ℕ)] * B[(l : ℕ), j] := by
  simp [hi, hj]

example [Add R] [Mul R] [Zero R] (a : R) (A : SmallTensor R h(m, n)) (x y : SmallTensor R h(n)) (i : ℕ)
    (hi : i < m) :
    (axpyMv a A x y)[i] =
      unrolledSum fun (j : Fin n) => A[i, (j : ℕ)] * (x[(j : ℕ)] + a * y[(j : ℕ)]) := by
  simp [axpyMv]

end Generic

/-! ### At `ℝ` -/

example (x y : SmallTensor ℝ h(3)) : dot x y = x[0] * y[0] + x[1] * y[1] + x[2] * y[2] := by
  simp [SmallTensor.dot, Fin.sum_univ_succ, add_assoc]

example (x y : SmallTensor ℝ h(4)) : dot x y = ∑ i : Fin 4, x[i] * y[i] := by
  simp [SmallTensor.dot]

/-! ### Compiled code at `Float` -/

@[noinline] def dot3 (x y : @& SmallTensor Float h(3)) : Float := dot x y
@[noinline] def norm3 (x : @& SmallTensor Float h(3)) : Float := norm x
@[noinline] def outer33 (u v : @& SmallTensor Float h(3)) : SmallTensor Float h(3, 3) := outer u v
@[noinline] def matVec33 (A : @& SmallTensor Float h(3, 3)) (v : @& SmallTensor Float h(3)) :
    SmallTensor Float h(3) := A.matVecMul v
@[noinline] def matMul33 (A B : @& SmallTensor Float h(3, 3)) : SmallTensor Float h(3, 3) := A.matMul B
@[noinline] def transpose33 (A : @& SmallTensor Float h(3, 3)) : SmallTensor Float h(3, 3) := A.transpose
@[noinline] def trace33 (A : @& SmallTensor Float h(3, 3)) : Float := A.trace
@[noinline] def ddot33 (A B : @& SmallTensor Float h(3, 3)) : Float := ddot A B

run_meta do
  -- `(declaration, ctor_, Float.mul, Float.add)`
  for (d, ctors, muls, adds) in [(``dot3, 0, 3, 2), (``norm3, 0, 3, 2), (``outer33, 1, 9, 0),
      (``matVec33, 1, 9, 6), (``matMul33, 1, 27, 18), (``transpose33, 1, 0, 0),
      (``trace33, 0, 0, 2), (``ddot33, 0, 9, 8)] do
    for (needle, c) in [("ctor_", ctors), ("Float.mul", muls), ("Float.add", adds)] do
      let found ← countIn d needle
      unless found == c do
        throwError "{d}: {found} occurrences of `{needle}`, expected {c}:\n\
          {← irOfFamily d (boxed := false)}"
    assertIRLacks d ["_lam_", "app ", "pap ", "case", "Nat.", "HTuple"] (family := true)
      (boxed := false)
  unless (← countIn ``norm3 "Float.sqrt") == 1 do
    throwError "norm3: not one `Float.sqrt`:\n{← irOfFamily ``norm3 (boxed := false)}"

/-! ### Values at `Float` -/

-- covered shapes
#guard
  let x : SmallTensor Float h(3) := ⊞ i => i.val.toFloat + 1.0
  let y : SmallTensor Float h(3) := ⊞ i => 2.0 * (i.val.toFloat + 1.0)
  dot x y == 28.0 && norm x == Float.sqrt 14.0 && dot3 x y == 28.0 && norm3 x == Float.sqrt 14.0
    && inner Float x y == 28.0 && RNorm.rnorm x == Float.sqrt 14.0

#guard
  let A : SmallTensor Float h(3, 3) := ⊞ i j => i.val.toFloat * 3.0 + j.val.toFloat + 1.0
  let I : SmallTensor Float h(3, 3) := ⊞ i j => if i.val == j.val then 1.0 else 0.0
  let v : SmallTensor Float h(3) := ⊞ i => i.val.toFloat + 1.0
  let w := matVec33 A v
  let AI := matMul33 A I
  let At := transpose33 A
  w[0] == 14.0 && w[1] == 32.0 && w[2] == 50.0 &&
    (List.range 3).all (fun i => (List.range 3).all fun j => AI[i, j]! == A[i, j]!) &&
    At[0, 2] == 7.0 && At[2, 0] == 3.0 && trace33 A == 15.0 && ddot33 A A == 285.0 &&
    (outer33 v v)[1, 2] == 6.0 && (matMul33 A A)[0, 0] == 30.0 && (matMul33 A A)[2, 1] == 126.0

-- non-square
#guard
  let A : SmallTensor Float h(2, 3) := ⊞ i j => i.val.toFloat * 3.0 + j.val.toFloat + 1.0
  let B : SmallTensor Float h(3, 2) := A.transpose
  let C := A.matMul B
  let ones : SmallTensor Float h(3) := ⊞ _ => 1.0
  C[0, 0] == 14.0 && C[0, 1] == 32.0 && C[1, 1] == 77.0 && (A.matVecMul ones)[1] == 15.0

-- the fallback shapes: `h(17)` and `h(5, 5)`
#guard
  let x : SmallTensor Float h(17) := ⊞ i => i.val.toFloat
  dot x x == 1496.0 && norm x == Float.sqrt 1496.0

#guard
  let A : SmallTensor Float h(5, 5) := ⊞ i j => if i.val == j.val then 2.0 else 0.0
  let v : SmallTensor Float h(5) := ⊞ i => i.val.toFloat
  let w := A.matVecMul v
  let C := A.matMul A
  w[4] == 8.0 && w[1] == 2.0 && C[3, 3] == 4.0 && C[3, 2] == 0.0 && A.trace == 10.0 &&
    ddot A A == 20.0 && A.transpose[2, 2] == 2.0

end NumLean.Tests.SmallTensorLinAlg
