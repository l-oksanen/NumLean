module

public import NumLean
public import Tests.GemmBatchConj

@[expose] public section

/-!
# Batched, shared and conjugate-transpose products

`Tensor.batchMatMul`, `batchMatMulSharedLeft`, `batchMatMulSharedRight`, `conjTransposeMatMul` and
`matMulConjTranspose` (`Algebra/VMul.lean`) and the `View` products `View.batchMatMul`,
`View.conjTransposeMatMul` and `View.matMulConjTranspose` (`Data/Tensor/View.lean`).

* **Exact arithmetic** (`example`s, checked at elaboration): the entry formulas at `ℝ` and `ℂ`
  by `simp`, the `matrixEquiv` forms of the conjugate-transpose products, and the `View` equalities
  at identity views.
* **Run time**, at `Float` (`Buffer Float`, the generic instance) and at `Complex64`
  (`Buffer Complex64`, the native instance), compared through `Float.toBits` of every part:
  * `batchMatMul` against `A_s *ᵥ B_s` for every slice;
  * the shared forms against `batchMatMul` with the shared operand replicated by `Tensor.ofFn`;
  * `conjTransposeMatMul A B` against `Ah *ᵥ B` with `Ah := fun (i, j) => star A[j, i]` (and
    `matMulConjTranspose` likewise); at `Float` also against the plain product of the transpose;
  * the `View` products at `toView` operands against the `Tensor` products, at transposed and
    strided `mkView` operands against the product of the extracted values, and
    `View.batchMatMul` with a broadcast view (a layout that ignores the batch coordinate) against
    `batchMatMulSharedLeft`/`Right`.

The comparisons are bit-equal because every compared entry is the same left fold over `j` from `0`
of the same products, and `star` is exact (the identity at `Float`, a sign flip of the imaginary
part at `Complex64`). The sizes cover batch `0`, `1` and `3`, inner dimension `0`, non-square
shapes, `nL ≥ 4` with `nL % 4 ≠ 0` and `nI, nL ≥ 8` (the native panel path).
-/

namespace NumLean.Tests.BatchConjMatMul

open NumLean NumLean.Tensor

/-! ### Exact arithmetic -/

example (A : ℝ^[2, 3, 4]) (B : ℝ^[2, 4, 5]) (s : Fin 2) (i : Fin 3) (l : Fin 5) :
    (A.batchMatMul B)[s, i, l] = ∑ j : Fin 4, A[s, i, j] * B[s, j, l] := by simp

example (A : ℝ^[3, 4]) (B : ℝ^[2, 4, 5]) (s : Fin 2) (i : Fin 3) (l : Fin 5) :
    (A.batchMatMulSharedLeft B)[s, i, l] = ∑ j : Fin 4, A[i, j] * B[s, j, l] := by simp

example (A : ℝ^[2, 3, 4]) (B : ℝ^[4, 5]) (s : Fin 2) (i : Fin 3) (l : Fin 5) :
    (A.batchMatMulSharedRight B)[s, i, l] = ∑ j : Fin 4, A[s, i, j] * B[j, l] := by simp

example (A : ℂ^[4, 3]) (B : ℂ^[4, 5]) (i : Fin 3) (l : Fin 5) :
    (A.conjTransposeMatMul B)[i, l] = ∑ j : Fin 4, star (A[j, i]) * B[j, l] := by simp

example (A : ℂ^[3, 4]) (B : ℂ^[5, 4]) (i : Fin 3) (l : Fin 5) :
    (A.matMulConjTranspose B)[i, l] = ∑ j : Fin 4, A[i, j] * star (B[l, j]) := by simp

open Matrix in
example (A : ℂ^[4, 3]) (B : ℂ^[4, 5]) :
    matrixEquiv (A.conjTransposeMatMul B) = (matrixEquiv A)ᴴ * matrixEquiv B := by simp

open Matrix in
example (A : ℂ^[3, 4]) (B : ℂ^[5, 4]) :
    matrixEquiv (A.matMulConjTranspose B) = matrixEquiv A * (matrixEquiv B)ᴴ := by simp

example (A : ℝ^[2, 3, 4]) (B : ℝ^[2, 4, 5]) :
    View.batchMatMul A.toView.toView B.toView.toView = A.batchMatMul B :=
  View.batchMatMul_toView A B

example (A : ℂ^[4, 3]) (B : ℂ^[4, 5]) :
    View.conjTransposeMatMul A.toView.toView B.toView.toView = A.conjTransposeMatMul B :=
  View.conjTransposeMatMul_toView A B

example (A : ℂ^[3, 4]) (B : ℂ^[5, 4]) :
    View.matMulConjTranspose A.toView.toView B.toView.toView = A.matMulConjTranspose B :=
  View.matMulConjTranspose_toView A B

/-! ### Run time -/

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"batch/conj matmul test failed: {name}"

/-- The scalar type of a run: pseudo-random entries, the bit patterns of a scalar, and whether
`star` is the identity. -/
structure Scalar (Ks K : Type) [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where
  elem : (seed k : Nat) → K
  bits : K → List UInt64
  real : Bool

def floatScalar : Scalar (Buffer Float) Float where
  elem seed k := GemmBatchConj.rand seed k
  bits x := [x.toBits]
  real := true

def complexScalar : Scalar (Buffer Complex64) Complex64 where
  elem seed k := ⟨GemmBatchConj.rand seed (2 * k), GemmBatchConj.rand seed (2 * k + 1)⟩
  bits z := [z.re.toBits, z.im.toBits]
  real := false

section Generic

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K]

/-- A pseudo-random `a × b` matrix. -/
def rand2 (S : Scalar Ks K) (seed a b : Nat) : Tensor K (Fin a × Fin b) :=
  Tensor.ofFn fun x : Fin a × Fin b => S.elem seed (x.1.val * b + x.2.val)

/-- A pseudo-random `a × b × c` tensor. -/
def rand3 (S : Scalar Ks K) (seed a b c : Nat) : Tensor K (Fin a × Fin b × Fin c) :=
  Tensor.ofFn fun x : Fin a × Fin b × Fin c =>
    S.elem seed ((x.1.val * b + x.2.1.val) * c + x.2.2.val)

/-- `x` and `y` agree bit for bit on every entry. -/
def bitsEq {I : Type} {n : Nat} [IndexType I n] (S : Scalar Ks K) (x y : Tensor K I) : Bool :=
  (List.finRange n).all fun k =>
    S.bits x[(IndexType.fromFin k : I)] == S.bits y[(IndexType.fromFin k : I)]

/-- The transpose-conjugate `(i, j) ↦ star A[j, i]`. -/
def conjT {a b : Nat} (A : Tensor K (Fin a × Fin b)) : Tensor K (Fin b × Fin a) :=
  Tensor.ofFn fun x : Fin b × Fin a => star (A[x.2, x.1])

/-- The transpose `(i, j) ↦ A[j, i]`. -/
def transp {a b : Nat} (A : Tensor K (Fin a × Fin b)) : Tensor K (Fin b × Fin a) :=
  Tensor.ofFn fun x : Fin b × Fin a => A[x.2, x.1]

/-- The slice `s` of a batch of matrices. -/
def slice {n a b : Nat} (A : Tensor K (Fin n × Fin a × Fin b)) (s : Fin n) :
    Tensor K (Fin a × Fin b) :=
  Tensor.ofFn fun x : Fin a × Fin b => A[s, x.1, x.2]

/-- The matrix `A` repeated over a batch of `n`. -/
def replicate {a b : Nat} (n : Nat) (A : Tensor K (Fin a × Fin b)) :
    Tensor K (Fin n × Fin a × Fin b) :=
  Tensor.ofFn fun x : Fin n × Fin a × Fin b => A[x.2.1, x.2.2]

/-- Every slice of `C` is the product of the slices. -/
def slicesEq {n a b c : Nat} (S : Scalar Ks K) (C : Tensor K (Fin n × Fin a × Fin c))
    (A : Tensor K (Fin n × Fin a × Fin b)) (B : Tensor K (Fin n × Fin b × Fin c)) : Bool :=
  (List.finRange n).all fun s =>
    bitsEq S (slice C s) ((slice A s *ᵥ slice B s : Tensor K (Fin a × Fin c)))

/-- The `Tensor` products of one shape, against their definitions. -/
def tensorCase (S : Scalar Ks K) (nS nI nJ nL : Nat) : IO Unit := do
  let nm := s!"({nS}, {nI}, {nJ}, {nL})"
  let A := rand3 S 1 nS nI nJ
  let B := rand3 S 2 nS nJ nL
  let C := A.batchMatMul B
  check s!"batchMatMul slices {nm}" <| slicesEq S C A B
  -- shared operands against the replicated ones
  let A2 := rand2 S 3 nI nJ
  let B2 := rand2 S 4 nJ nL
  check s!"batchMatMulSharedLeft {nm}" <|
    bitsEq S (A2.batchMatMulSharedLeft B) ((replicate nS A2).batchMatMul B)
  check s!"batchMatMulSharedRight {nm}" <|
    bitsEq S (A.batchMatMulSharedRight B2) (A.batchMatMul (replicate nS B2))
  -- conjugate-transpose products
  let At := rand2 S 5 nJ nI
  let Bt := rand2 S 6 nL nJ
  let AB := rand2 S 7 nJ nL
  let A3 := rand2 S 8 nI nJ
  check s!"conjTransposeMatMul {nm}" <|
    bitsEq S (At.conjTransposeMatMul AB) ((conjT At *ᵥ AB : Tensor K (Fin nI × Fin nL)))
  check s!"matMulConjTranspose {nm}" <|
    bitsEq S (A3.matMulConjTranspose Bt) ((A3 *ᵥ conjT Bt : Tensor K (Fin nI × Fin nL)))
  if S.real then
    check s!"conjTransposeMatMul = transpose product {nm}" <|
      bitsEq S (At.conjTransposeMatMul AB) ((transp At *ᵥ AB : Tensor K (Fin nI × Fin nL)))
    check s!"matMulConjTranspose = transpose product {nm}" <|
      bitsEq S (A3.matMulConjTranspose Bt) ((A3 *ᵥ transp Bt : Tensor K (Fin nI × Fin nL)))
  -- the View products at `toView` operands
  check s!"View.batchMatMul toView {nm}" <|
    bitsEq S (View.batchMatMul A.toView.toView B.toView.toView) C
  check s!"View.conjTransposeMatMul toView {nm}" <|
    bitsEq S (View.conjTransposeMatMul At.toView.toView AB.toView.toView)
      (At.conjTransposeMatMul AB)
  check s!"View.matMulConjTranspose toView {nm}" <|
    bitsEq S (View.matMulConjTranspose A3.toView.toView Bt.toView.toView)
      (A3.matMulConjTranspose Bt)
  -- a transposed `mkView` operand against the product of the extracted values
  let VT : View K (Fin nJ × Fin nI) (Fin nI × Fin nJ) :=
    A3.mkView ((FinHTupleMap.sndMap h(nJ) h(nI)).prod (FinHTupleMap.fstMap h(nJ) h(nI)))
  check s!"View.conjTransposeMatMul transposed view {nm}" <|
    bitsEq S (View.conjTransposeMatMul VT AB.toView.toView)
      (VT.extract.conjTransposeMatMul AB)
  let VT' : View K (Fin nI × Fin nJ) (Fin nJ × Fin nI) :=
    At.mkView ((FinHTupleMap.sndMap h(nI) h(nJ)).prod (FinHTupleMap.fstMap h(nI) h(nJ)))
  check s!"View.matMulConjTranspose transposed view {nm}" <|
    bitsEq S (View.matMulConjTranspose VT' Bt.toView.toView) (VT'.extract.matMulConjTranspose Bt)
  -- a batch of transposed matrices
  let BT := rand3 S 9 nS nJ nI
  let VB : View K (Fin nS × Fin nI × Fin nJ) (Fin nS × Fin nJ × Fin nI) :=
    BT.mkView ((FinHTupleMap.id h(nS)).pair
      ((FinHTupleMap.sndMap h(nI) h(nJ)).prod (FinHTupleMap.fstMap h(nI) h(nJ))))
  check s!"View.batchMatMul transposed batch {nm}" <|
    bitsEq S (View.batchMatMul VB B.toView.toView) (VB.extract.batchMatMul B)
  -- a broadcast view against the shared products
  let VL : View K (Fin nS × Fin nI × Fin nJ) (Fin nI × Fin nJ) :=
    A2.mkView (FinHTupleMap.sndMap h(nS) h(nI, nJ))
  check s!"View.batchMatMul broadcast left {nm}" <|
    bitsEq S (View.batchMatMul VL B.toView.toView) (A2.batchMatMulSharedLeft B)
  let VR : View K (Fin nS × Fin nJ × Fin nL) (Fin nJ × Fin nL) :=
    B2.mkView (FinHTupleMap.sndMap h(nS) h(nJ, nL))
  check s!"View.batchMatMul broadcast right {nm}" <|
    bitsEq S (View.batchMatMul A.toView.toView VR) (A.batchMatMulSharedRight B2)

/-- Strided operands: `(i, j) ↦ big[2 i, 1 + 2 j]` and a batch of them. -/
def stridedCase (S : Scalar Ks K) : IO Unit := do
  let big := rand2 S 10 6 10
  let sV : View K (Fin 3 × Fin 4) (Fin 6 × Fin 10) :=
    big.mkView ((FinHTupleMap.strided1D 0 2 (by omega) : FinHTupleMap h(3) h(6)).pair
      (FinHTupleMap.strided1D 1 2 (by omega) : FinHTupleMap h(4) h(10)))
  let B35 := rand2 S 11 3 5
  let B54 := rand2 S 12 5 4
  check "View.conjTransposeMatMul strided" <|
    bitsEq S (View.conjTransposeMatMul sV B35.toView.toView) (sV.extract.conjTransposeMatMul B35)
  check "View.matMulConjTranspose strided" <|
    bitsEq S (View.matMulConjTranspose sV B54.toView.toView) (sV.extract.matMulConjTranspose B54)
  let big3 := rand3 S 13 2 6 10
  let bV : View K (Fin 2 × Fin 3 × Fin 4) (Fin 2 × Fin 6 × Fin 10) :=
    big3.mkView ((FinHTupleMap.id h(2)).pair
      ((FinHTupleMap.strided1D 0 2 (by omega) : FinHTupleMap h(3) h(6)).pair
        (FinHTupleMap.strided1D 1 2 (by omega) : FinHTupleMap h(4) h(10))))
  let B245 := rand3 S 14 2 4 5
  check "View.batchMatMul strided" <|
    bitsEq S (View.batchMatMul bV B245.toView.toView) (bV.extract.batchMatMul B245)

/-- All the cases at one scalar. -/
def runScalar (S : Scalar Ks K) : IO Unit := do
  tensorCase S 0 2 3 5
  tensorCase S 1 3 4 5
  tensorCase S 3 4 5 7
  tensorCase S 3 3 0 5
  tensorCase S 2 0 3 4
  tensorCase S 2 9 6 10
  tensorCase S 3 8 7 9
  stridedCase S

end Generic

def run : IO Unit := do
  runScalar floatScalar
  runScalar complexScalar

end NumLean.Tests.BatchConjMatMul
