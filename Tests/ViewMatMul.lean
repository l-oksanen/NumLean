module

public import NumLean

@[expose] public section

/-!
# `*ᵥ` with `View` operands

The `View` products at identity views are the `Tensor` products: in exact arithmetic as theorems
(`View.vecMatMul_toView`, `View.matVecMul_toView`, `View.matMul_toView`, `ViewMatMul.lean`), and at
run time on `Float` tensors with small integer entries, where every product is exact and `==` is
meaningful. The run-time checks cover the four operand forms of each product (Tensor/Tensor,
View/View, Tensor/View, View/Tensor) and transposed and strided `mkView` operands, which are compared
with the product of their extracted values.
-/

namespace NumLean.Tests.ViewMatMul

open NumLean NumLean.Tensor

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"View *ᵥ test failed: {name}"

/-! ### Exact arithmetic: the equalities at `ℝ` -/

example (x : ℝ^[3]) (A : ℝ^[3, 4]) :
    View.vecMatMul x.toView.toView A.toView.toView = x *ᵥ A :=
  View.vecMatMul_toView x A

example (A : ℝ^[3, 4]) (y : ℝ^[4]) :
    View.matVecMul A.toView.toView y.toView.toView = A *ᵥ y :=
  View.matVecMul_toView A y

example (A : ℝ^[3, 4]) (B : ℝ^[4, 2]) :
    View.matMul A.toView.toView B.toView.toView = A *ᵥ B :=
  View.matMul_toView A B

/-- A vector indexed by the rank-2 type `Fin 2 × Fin 3`. -/
example (x : ℝ^[2, 3]) (A : Tensor ℝ ((Fin 2 × Fin 3) × Fin 4)) :
    View.vecMatMul x.toView.toView A.toView.toView = x *ᵥ A :=
  View.vecMatMul_toView x A

/-- The mixed instances are the `View` products at `toView`, so the same theorems apply. -/
example (x : ℝ^[3]) (A : ℝ^[3, 4]) : (x *ᵥ A.toView.toView : ℝ^[4]) = x *ᵥ A :=
  View.vecMatMul_toView x A

example (A : ℝ^[3, 4]) (y : ℝ^[4]) : (A.toView.toView *ᵥ y : ℝ^[3]) = A *ᵥ y :=
  View.matVecMul_toView A y

example (A : ℝ^[3, 4]) (B : ℝ^[4, 2]) : (A *ᵥ B.toView.toView : ℝ^[3, 2]) = A *ᵥ B :=
  View.matMul_toView A B

/-! ### Run time: `Float` tensors with small integer entries -/

/-- `x` and `y` agree on every entry. -/
def entriesEq {I : Type} {n : Nat} [IndexType I n] (x y : Tensor Float I) : Bool :=
  (List.finRange n).all fun k => x[(IndexType.fromFin k : I)] == y[(IndexType.fromFin k : I)]

/-- A small integer in `[-2, 2]`, as a `Float`. -/
def small (a b : Nat) : Float := ((7 * a + 3 * b + 1) % 5).toFloat - 2.0

/-- `∑ i, x[i] * A[i, j]`, entry by entry. -/
def refVecMat {m n : Nat} (x : Float^[m]) (A : Float^[m, n]) : Float^[n] :=
  Tensor.ofFn fun j : Fin n => Fin.foldl m (fun s i => s + x[i] * A[i, j]) 0

/-- `∑ j, A[i, j] * y[j]`, entry by entry. -/
def refMatVec {m n : Nat} (A : Float^[m, n]) (y : Float^[n]) : Float^[m] :=
  Tensor.ofFn fun i : Fin m => Fin.foldl n (fun s j => s + A[i, j] * y[j]) 0

/-- `∑ j, A[i, j] * B[j, l]`, entry by entry. -/
def refMatMul {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p]) : Float^[m, p] :=
  Tensor.ofFn fun il : Fin m × Fin p => Fin.foldl n (fun s j => s + A[il.1, j] * B[j, il.2]) 0

def x3 : Float^[3] := Tensor.ofFn fun i : Fin 3 => small i.val 5
def y4 : Float^[4] := Tensor.ofFn fun j : Fin 4 => small 4 j.val
def A34 : Float^[3, 4] := Tensor.ofFn fun ij : Fin 3 × Fin 4 => small ij.1.val ij.2.val
def B42 : Float^[4, 2] := Tensor.ofFn fun jl : Fin 4 × Fin 2 => small (jl.1.val + 3) jl.2.val
def C23 : Float^[2, 3] := Tensor.ofFn fun ij : Fin 2 × Fin 3 => small ij.2.val (ij.1.val + 1)

/-- A `4 × 3` matrix whose transpose is read through a view. -/
def base43 : Float^[4, 3] := Tensor.ofFn fun ji : Fin 4 × Fin 3 => small (ji.1.val + 2) ji.2.val

/-- The transpose of `base43`, `(i, j) ↦ base43[j, i]`. -/
def transposed : View Float (Fin 3 × Fin 4) (Fin 4 × Fin 3) :=
  base43.mkView ((FinHTupleMap.sndMap h(3) h(4)).prod (FinHTupleMap.fstMap h(3) h(4)))

/-- A `6 × 10` matrix whose rows `0, 2, 4` and columns `1, 3, 5, 7` are read through a view. -/
def big : Float^[6, 10] := Tensor.ofFn fun ij : Fin 6 × Fin 10 => small ij.1.val ij.2.val

/-- `(i, j) ↦ big[2 i, 1 + 2 j]`. -/
def strided : View Float (Fin 3 × Fin 4) (Fin 6 × Fin 10) :=
  big.mkView ((FinHTupleMap.strided1D 0 2 (by omega) : FinHTupleMap h(3) h(6)).pair
    (FinHTupleMap.strided1D 1 2 (by omega) : FinHTupleMap h(4) h(10)))

def run : IO Unit := do
  -- vector · matrix: the four operand forms against the Tensor product
  let xA : Float^[4] := x3 *ᵥ A34
  check "vecMat Tensor/Tensor" <| entriesEq xA (refVecMat x3 A34)
  check "vecMat View/View" <| entriesEq (x3.toView.toView *ᵥ A34.toView.toView) xA
  check "vecMat Tensor/View" <| entriesEq (x3 *ᵥ A34.toView.toView) xA
  check "vecMat View/Tensor" <| entriesEq (x3.toView.toView *ᵥ A34) xA
  -- matrix · vector
  let Ay : Float^[3] := A34 *ᵥ y4
  check "matVec Tensor/Tensor" <| entriesEq Ay (refMatVec A34 y4)
  check "matVec View/View" <| entriesEq (A34.toView.toView *ᵥ y4.toView.toView) Ay
  check "matVec Tensor/View" <| entriesEq (A34 *ᵥ y4.toView.toView) Ay
  check "matVec View/Tensor" <| entriesEq (A34.toView.toView *ᵥ y4) Ay
  -- matrix · matrix
  let AB : Float^[3, 2] := A34 *ᵥ B42
  check "matMul Tensor/Tensor" <| entriesEq AB (refMatMul A34 B42)
  check "matMul View/View" <| entriesEq (A34.toView.toView *ᵥ B42.toView.toView) AB
  check "matMul Tensor/View" <| entriesEq (A34 *ᵥ B42.toView.toView) AB
  check "matMul View/Tensor" <| entriesEq (A34.toView.toView *ᵥ B42) AB
  -- transposed and strided views against the product of their extracted values
  check "transposed matVec View/Tensor" <|
    entriesEq (transposed *ᵥ y4) (transposed.extract *ᵥ y4)
  check "transposed vecMat Tensor/View" <|
    entriesEq (x3 *ᵥ transposed) (x3 *ᵥ transposed.extract)
  check "transposed matMul View/Tensor" <|
    entriesEq (transposed *ᵥ B42) (transposed.extract *ᵥ B42)
  check "strided matVec View/View" <|
    entriesEq (strided *ᵥ y4.toView.toView) (strided.extract *ᵥ y4)
  check "strided matMul Tensor/View" <|
    entriesEq (C23 *ᵥ strided) (C23 *ᵥ strided.extract)
  check "strided vecMat View/View" <|
    entriesEq (x3.toView.toView *ᵥ strided) (x3 *ᵥ strided.extract)

end NumLean.Tests.ViewMatMul
