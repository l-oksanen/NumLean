module

public import NumLean
public meta import NumLean

/-! `*ᵥ` without the zero fill, bit for bit against the formulas of the previous implementation.

`matMul`, `matVecMul` and `vecMatMul` (`A *ᵥ B`, `A *ᵥ x`, `x *ᵥ A`) and `View.matMul`,
`View.matVecMul`, `View.vecMatMul` now call `tensorGemmNew`/`tensorGemvNew` (one fresh output, no
destination to fill). Before, they called `tensorGemm`/`tensorGemv … (some 0)` on a destination
`Tensor.replicate 0`, and the `View` products `InjectiveView.matMulAdd` & co on a zero
`InjectiveView` at `.id` (with `β = 1`). The references are spelled out below and the results are
compared through `toBits` of every part at `Float64`, `Float32` and `Complex64` (the native
instance), on `toView` operands and on a transposed view.

The results are equal bit for bit because each entry is `s + 0 * 0 = s`: the fold over the inner
index starts at `+0` and is never `-0` (`+0 + (-0) = +0`), so adding the zero destination entry
(scaled by `β = 0` or `1`) does not change the bits. The sizes include `nL ≥ 4` with `nL mod 4 ≠ 0`
(the native panel path), an inner dimension `0` and an empty output dimension. -/

@[expose] public section

namespace NumLean.Tests.MatMulNoFill

set_option backward.do.legacy false

open NumLean Tensor TensorRingOps

/-- Deterministic pseudo-random values in `[-1, 1)`. -/
def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"*ᵥ without zero fill test failed: {name}"

/-- A scalar type of a test run: its pseudo-random values and bit patterns. -/
structure TestScalar (Ks K : Type) [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where
  val : (seed i : Nat) → K
  bits : K → List UInt64

def float64Scalar : TestScalar (Buffer Float) Float where
  val := rand
  bits x := [x.toBits]

def float32Scalar : TestScalar (Buffer Float32) Float32 where
  val seed i := (rand seed i).toFloat32
  bits x := [x.toBits.toUInt64]

def complex64Scalar : TestScalar (Buffer Complex64) Complex64 where
  val seed i := ⟨rand seed (2 * i), rand seed (2 * i + 1)⟩
  bits z := [z.re.toBits, z.im.toBits]

section Generic

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K] [TensorType Ks]

/-- The bit patterns of the flat entries of a tensor. -/
def bitsOf {I : Type} {n : Nat} [IndexType I n] (S : TestScalar Ks K) (x : Tensor K I) :
    Array (List UInt64) :=
  x.flat.toVector.toArray.map S.bits

/-- Random matrix with a seed. -/
def mat (S : TestScalar Ks K) (m n seed : Nat) : Tensor K (Fin m × Fin n) :=
  Tensor.ofFn fun ij => S.val seed (ij.1.val * n + ij.2.val)

/-- Random vector with a seed. -/
def vec (S : TestScalar Ks K) (m seed : Nat) : Tensor K (Fin m) :=
  Tensor.ofFn fun i => S.val seed i.val

/-- Master's `matMul`: `tensorGemm … (some 0)` on a zero destination, row-major `unitBatch`
layouts. -/
def refMatMul {m n p : Nat} (A : Tensor K (Fin m × Fin n)) (B : Tensor K (Fin n × Fin p)) :
    Tensor K (Fin m × Fin p) :=
  let amap := ((Layout.rowMajor h(m, n)).cast h(m, n) _).unitBatch
  let bmap := ((Layout.rowMajor h(n, p)).cast h(n, p) _).unitBatch
  let cmap := ((Layout.rowMajor h(m, p)).cast h(m, p) _).unitBatch
  ofFlat (tensorGemm false false (1 : K) (some 0)
    A.flat amap B.flat bmap
    (Tensor.replicate (I := Fin (m * p * 1)) (0 : K)) cmap (by grind))

/-- Master's `matVecMul`: `tensorGemv … (some 0)` on a zero destination. -/
def refMatVecMul {m n : Nat} (A : Tensor K (Fin m × Fin n)) (y : Tensor K (Fin n)) :
    Tensor K (Fin m) :=
  let amap : Layout h(m, n) h(m * n * 1) := Layout.rowMajor h(m, n) |>.cast _ _
  let xmap : Layout h(m) h(m * 1) := (Layout.id h(m)).cast h(m) h(m * 1)
  let ymap : Layout h(n) h(n * 1) := (Layout.id h(n)).cast h(n) h(n * 1)
  ofFlat (tensorGemv false (1 : K) (some 0) (rows := h(m)) (cols := h(n))
    A.flat amap y.flat ymap (Tensor.replicate (I := Fin (m * 1)) (0 : K)) xmap (by grind))

/-- Master's `vecMatMul`: `tensorGemv … (some 0)` on a zero destination, column-major `A`. -/
def refVecMatMul {m n : Nat} (x : Tensor K (Fin m)) (A : Tensor K (Fin m × Fin n)) :
    Tensor K (Fin n) :=
  let amap : Layout h(n, m) h(m * n * 1) :=
    Layout.colMajor h(n, m) |>.cast _ _ rfl (by simp; ring)
  let xmap : Layout h(m) h(m * 1) := (Layout.id h(m)).cast h(m) h(m * 1)
  let ymap : Layout h(n) h(n * 1) := (Layout.id h(n)).cast h(n) h(n * 1)
  ofFlat (tensorGemv false (1 : K) (some 0) (rows := h(n)) (cols := h(m))
    A.flat amap x.flat xmap (Tensor.replicate (I := Fin (n * 1)) (0 : K)) ymap (by grind))

/-- A zero `InjectiveView` at `.id`. -/
def zeroDst (I : Type) {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape] :
    InjectiveView K I I :=
  (Tensor.replicate (I := I) (0 : K)).toView.toInjectiveView

/-- The transpose of an `n × m` matrix as a view `(i, j) ↦ base[j, i]`. -/
def transposedView {m n : Nat} (base : Tensor K (Fin n × Fin m)) :
    View K (Fin m × Fin n) (Fin n × Fin m) :=
  base.mkView ((FinHTupleMap.sndMap h(m) h(n)).prod (FinHTupleMap.fstMap h(m) h(n)))

/-- All the products of one size `(m, n, p)`: `A : m × n`, `B : n × p`, `x : n` (matVec) and
`z : m` (vecMat). -/
def sizeCase (S : TestScalar Ks K) (m n p : Nat) : IO Unit := do
  let nm := s!"{m}x{n}x{p}"
  let A := mat S m n 1
  let B := mat S n p 2
  let y := vec S n 3
  let z := vec S m 4
  let At := mat S n m 5          -- the base of the transposed view of an `m × n` matrix
  -- Tensor products
  check s!"{nm} matMul" <| bitsOf S (A *ᵥ B) == bitsOf S (refMatMul A B)
  check s!"{nm} matVecMul" <| bitsOf S (A *ᵥ y) == bitsOf S (refMatVecMul A y)
  check s!"{nm} vecMatMul" <| bitsOf S (z *ᵥ A) == bitsOf S (refVecMatMul z A)
  -- View products on `toView` operands against the `Add` forms on a zero destination
  check s!"{nm} View.matMul" <|
    bitsOf S (View.matMul A.toView.toView B.toView.toView)
      == bitsOf S (InjectiveView.matMulAdd A.toView.toView B.toView.toView
           (zeroDst (K := K) (Fin m × Fin p))).data
  check s!"{nm} View.matVecMul" <|
    bitsOf S (View.matVecMul A.toView.toView y.toView.toView)
      == bitsOf S (InjectiveView.matVecMulAdd A.toView.toView y.toView.toView
           (zeroDst (K := K) (Fin m))).data
  check s!"{nm} View.vecMatMul" <|
    bitsOf S (View.vecMatMul z.toView.toView A.toView.toView)
      == bitsOf S (InjectiveView.vecMatMulAdd z.toView.toView A.toView.toView
           (zeroDst (K := K) (Fin n))).data
  -- the View products agree with the Tensor products on identity views
  check s!"{nm} View.matMul = matMul" <|
    bitsOf S (View.matMul A.toView.toView B.toView.toView) == bitsOf S (A *ᵥ B)
  -- a transposed (non-identity) view as the matrix operand
  let T := transposedView (K := K) (m := m) (n := n) At
  check s!"{nm} View.matMul transposed" <|
    bitsOf S (View.matMul T B.toView.toView)
      == bitsOf S (InjectiveView.matMulAdd T B.toView.toView
           (zeroDst (K := K) (Fin m × Fin p))).data
  check s!"{nm} View.matVecMul transposed" <|
    bitsOf S (View.matVecMul T y.toView.toView)
      == bitsOf S (InjectiveView.matVecMulAdd T y.toView.toView
           (zeroDst (K := K) (Fin m))).data
  check s!"{nm} View.vecMatMul transposed" <|
    bitsOf S (View.vecMatMul z.toView.toView T)
      == bitsOf S (InjectiveView.vecMatMulAdd z.toView.toView T
           (zeroDst (K := K) (Fin n))).data

/-- Every size: `nL ≥ 4` with `nL mod 4 ≠ 0`, inner dimension `0`, empty output dimensions. -/
def suite (S : TestScalar Ks K) : IO Unit := do
  for (m, n, p) in [(3, 4, 5), (4, 6, 6), (5, 3, 7), (6, 5, 9), (2, 7, 13), (1, 1, 1),
      (3, 0, 4), (0, 3, 4), (3, 3, 0), (0, 0, 0), (1, 5, 4), (7, 2, 1)] do
    sizeCase S m n p

end Generic

def run : IO Unit := do
  suite float64Scalar
  suite float32Scalar
  suite complex64Scalar

end NumLean.Tests.MatMulNoFill
