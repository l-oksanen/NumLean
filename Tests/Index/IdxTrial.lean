module

public import NumLean
public meta import NumLean
public meta import NumLean.Scalar.Internal.Float64.RealModel

@[expose] public section

/-!
# Trial of `R^[n] := Tensor R (Idx 0 n)`

This file is the trial of the replacement report (`ai/notes/int_index_findings.md`, section 2). It writes
the statements about the matrix-vector product twice: once at `R^[m, n]` (that is, `Fin`), as they stand in
`Tensor/Algebra/ProductsLemmas.lean` and `Tensor/Algebra/Equiv.lean`, and once at `Idx 0 m × Idx 0 n`,
with the same bridge lemmas, to show what changes in a statement and in a proof. Nothing here is imported
by `NumLean`.

* The local notation `R^ᶻ[n]` and `R^ᶻ[m, n]` for tensors over `Idx 0 n` and `Idx 0 m × Idx 0 n`.
* The entries, the sums over `Idx`, `Fin` and `Finset.Ico`, the Mathlib specification, the Euclidean form,
  and the specification against a `Fin`-indexed `Matrix`.
* A concrete 2 × 2 product at `ℝ` and at `Float64`.
-/

namespace NumLean.Tests.IdxTrial

open NumLean Tensor

/-- `R^ᶻ[n]` is `Tensor R (Idx 0 n)`: a vector with entries indexed by the integers `0 ≤ i < n`. -/
local notation:max R "^ᶻ[" n "]" => Tensor R (Idx 0 (n : Int))

/-- `R^ᶻ[m, n]` is `Tensor R (Idx 0 m × Idx 0 n)`: a matrix indexed by integers. -/
local notation:max R "^ᶻ[" m ", " n "]" => Tensor R (Idx 0 (m : Int) × Idx 0 (n : Int))

section notation_pins
variable (m n : Nat)

/-- info: ℝ^[Idx 0 ↑n] : Type -/
#guard_msgs in
#check ℝ^ᶻ[n]

/-- info: ℝ^[Idx 0 ↑m, Idx 0 ↑n] : Type -/
#guard_msgs in
#check ℝ^ᶻ[m, n]

example : ℝ^ᶻ[n] = Tensor ℝ (Idx 0 n) := rfl
example : ℝ^ᶻ[m, n] = Tensor ℝ (Idx 0 m × Idx 0 n) := rfl

end notation_pins

/-! ## The matrix-vector product

Generic in the scalar and the storage, like `Tensor/Algebra/ProductsLemmas.lean`. -/

section MatVec

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
  [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  {m n : Nat}

/-! ### The entries -/

/-- `Fin`: the entries of `A *ᵥ x`. -/
example (A : R^[m, n]) (x : R^[n]) (i : Fin m) :
    (A *ᵥ x)[i] = ∑ j : Fin n, A[i, j] * x[j] :=
  getElem_matVecMul A x i

/-- `Idx`: the same statement and the same lemma, `getElem_matVecMul`, which is generic in the index
types. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) (i : Idx 0 m) :
    (A *ᵥ x)[i] = ∑ j : Idx 0 n, A[i, j] * x[j] :=
  getElem_matVecMul A x i

/-- `Idx` with raw `Int` indices on the left of the product: `(A *ᵥ x)[i]` for `i : Int`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) (i : Int) (hi : 0 ≤ i ∧ i < m) :
    (A *ᵥ x)[i] = ∑ j : Idx 0 n, A[i, j] * x[j] :=
  getElem_matVecMul A x (Idx.ofInt i hi)

/-! ### The same sum over `Fin` and over `Finset.Ico` -/

/-- The sum over `Idx 0 n` as a sum over `Fin n`: `Idx.sum_eq_sum_fin`. Every entry is read at
`k.toIdx`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) (i : Idx 0 m) :
    (A *ᵥ x)[i] = ∑ k : Fin n, A[i, k.toIdx] * x[k.toIdx] := by
  rw [getElem_matVecMul, Idx.sum_eq_sum_fin]

/-- The sum over `Idx 0 n` as a sum over the integers `0 ≤ k < n`: `Idx.sum_eq_sum_Ico`. The summand
is read at the integer `k`, which has to carry its bounds in a `dite`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) (i : Idx 0 m) :
    (A *ᵥ x)[i] =
      ∑ k ∈ Finset.Ico (0 : Int) n, if h : 0 ≤ k ∧ k < n then A[i, k] * x[k] else 0 := by
  rw [getElem_matVecMul, Idx.sum_eq_sum_Ico]
  rfl

/-! ### The Mathlib specification: `matrixEquiv_mulVec` -/

/-- `Fin`: the entries of `A *ᵥ x` are Mathlib's `mulVec` of the matrix of entries. -/
example (A : R^[m, n]) (x : R^[n]) :
    linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x) :=
  matrixEquiv_mulVec A x

/-- `Idx`: the same lemma, now in `Matrix (Idx 0 m) (Idx 0 n) R` and `Idx 0 n → R`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) :
    linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x) :=
  matrixEquiv_mulVec A x

/-- The entries of the Mathlib objects are the entries of the tensors (`matrixEquiv_apply`,
`linearEquivFun_apply`), also at `Idx`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) (i : Idx 0 m) (j : Idx 0 n) :
    matrixEquiv A i j = A[i, j] ∧ linearEquivFun x j = x[j] :=
  ⟨matrixEquiv_apply A i j, linearEquivFun_apply x j⟩

/-! ### The Euclidean form: `toEuclidean_eq_toLp_linearEquivFun` -/

/-- `Fin`. -/
example (A : R^[m, n]) (x : R^[n]) :
    (A *ᵥ x).toEuclidean = WithLp.toLp 2 ((matrixEquiv A).mulVec (linearEquivFun x)) := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]

/-- `Idx`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) :
    (A *ᵥ x).toEuclidean = WithLp.toLp 2 ((matrixEquiv A).mulVec (linearEquivFun x)) := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]

end MatVec

section MatVecReal

variable {Rs : Type} [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ]
  [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] {m n : Nat}

/-- `Idx`, against Mathlib's `Matrix.toEuclideanLin` (which needs `RCLike`, hence `ℝ`). -/
example (A : ℝ^ᶻ[m, n]) (x : ℝ^ᶻ[n]) :
    (A *ᵥ x).toEuclidean = Matrix.toEuclideanLin (matrixEquiv A) x.toEuclidean := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec, toEuclidean_eq_toLp_linearEquivFun]
  rfl

/-! ### Against a `Fin`-indexed `Matrix (Fin m) (Fin n) ℝ`

Mathlib's `Matrix`, `Fin.sum_univ_succ`, `![…]` and `Matrix.det_fin_two` are about `Fin`. To use them on
a tensor over `Idx` the matrix and the vector are reindexed along `Idx.equivFin`. -/

/-- The reindexed matrix applied to the reindexed vector is the reindexed product. -/
example (A : ℝ^ᶻ[m, n]) (x : ℝ^ᶻ[n]) :
    (Matrix.reindex (Idx.equivFin m) (Idx.equivFin n) (matrixEquiv A)).mulVec
        (linearEquivFun x ∘ (Idx.equivFin n).symm) =
      linearEquivFun (A *ᵥ x) ∘ (Idx.equivFin m).symm := by
  funext k
  simp [Matrix.mulVec, dotProduct, Idx.sum_eq_sum_fin]

/-- The same, entry by entry: a Mathlib matrix `B` whose entries are those of `A`. The statement
needs `Fin.toIdx` at every entry. -/
example (A : ℝ^ᶻ[m, n]) (x : ℝ^ᶻ[n]) (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : ∀ i j, B i j = A[i.toIdx, j.toIdx]) (k : Fin m) :
    B.mulVec (fun j => x[j.toIdx]) k = (A *ᵥ x)[k.toIdx] := by
  simp [Matrix.mulVec, dotProduct, hB, Idx.sum_eq_sum_fin]

end MatVecReal

/-! ### The exact real image: `toRealVec`, `toRealMatrix`

For a scalar `R` with `[ToReal R]` (a float, say) the real values of the entries are `toRealVec` and
`toRealMatrix`. Their lemmas are generic in the index type too. -/

section RealImage

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R] {m n : Nat}

/-- `Fin`. -/
example (A : R^[m, n]) (x : R^[n]) (i : Fin m) (j : Fin n) :
    toRealMatrix A i j = toReal (A[i, j]) ∧ toRealVec x j = toReal (x[j]) :=
  ⟨toRealMatrix_apply A i j, toRealVec_apply x j⟩

/-- `Idx`: the same lemmas. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) (i : Idx 0 m) (j : Idx 0 n) :
    toRealMatrix A i j = toReal (A[i, j]) ∧ toRealVec x j = toReal (x[j]) :=
  ⟨toRealMatrix_apply A i j, toRealVec_apply x j⟩

/-- `Idx`: `toRealVec` and `toRealMatrix` are `linearEquivFun` and `matrixEquiv` of the entrywise
`toReal`. -/
example (A : R^ᶻ[m, n]) (x : R^ᶻ[n]) :
    toRealMatrix A = matrixEquiv (Tensor.ofFn (fun ij => toReal (A[ij])) : ℝ^ᶻ[m, n]) ∧
      toRealVec x = linearEquivFun (Tensor.ofFn (fun i => toReal (x[i])) : ℝ^ᶻ[n]) :=
  ⟨toRealMatrix_eq_matrixEquiv A, toRealVec_eq_linearEquivFun x⟩

end RealImage

/-! ## A 2 × 2 example at `ℝ`

`A = [[1, 2], [3, 4]]`, `x = [1, 2]`, `A x = [5, 11]`. -/

namespace Real2x2

/-- `Fin 2`: the matrix and the vector with `![…]`. -/
noncomputable def AFin : ℝ^[2, 2] := ⊞ (i j : Fin 2) => (![![1, 2], ![3, 4]] i j : ℝ)
noncomputable def xFin : ℝ^[2] := ⊞ (j : Fin 2) => (![1, 2] j : ℝ)

/-- `Idx 0 2`: the entries are a function of the integer indices; there is no `![…]`. -/
noncomputable def AIdx : ℝ^ᶻ[2, 2] := ⊞ (i j : Idx 0 2) => ((2 * i.val + j.val + 1 : Int) : ℝ)
noncomputable def xIdx : ℝ^ᶻ[2] := ⊞ (j : Idx 0 2) => ((j.val + 1 : Int) : ℝ)

example : (AFin *ᵥ xFin)[(0 : Fin 2)] = 5 := by
  rw [getElem_matVecMul, Fin.sum_univ_two]
  simp [AFin, xFin]
  norm_num

example : (AIdx *ᵥ xIdx)[(0 : Int)] = 5 := by
  rw [getElem_int_eq_getElem_idx _ 0 ⟨by decide, by decide⟩, getElem_matVecMul, Idx.sum_eq_sum_Ico]
  simp [AIdx, xIdx]
  -- no `Fin.sum_univ_two` for `Finset.Ico (0 : ℤ) 2`: the interval is spelled out by `decide`
  rw [show Finset.Ico (0 : Int) 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
  norm_num

/-- The second entry, through `Idx.sum_eq_sum_fin` and `Fin.sum_univ_two`: the `Fin` API is still there,
one rewrite away. -/
example : (AIdx *ᵥ xIdx)[(1 : Int)] = 11 := by
  rw [getElem_int_eq_getElem_idx _ 1 ⟨by decide, by decide⟩, getElem_matVecMul]
  -- the bound is the literal `2 : ℤ`, not `↑(2 : ℕ)`: `rw` does not see `Idx 0 ↑n` in it
  erw [Idx.sum_eq_sum_fin (n := 2)]
  rw [Fin.sum_univ_two]
  simp [AIdx, xIdx]
  norm_num

end Real2x2

/-! ## The same product at `Float64`, by `#guard` -/

namespace Float2x2

def A : Float64^ᶻ[2, 2] := ⊞ (i j : Idx 0 2) => (2 * i.val + j.val + 1).toNat.toFloat
def x : Float64^ᶻ[2] := ⊞ (j : Idx 0 2) => (j.val + 1).toNat.toFloat

#guard (A *ᵥ x)[(0 : Int)] == 5.0
#guard (A *ᵥ x)[(1 : Int)] == 11.0

end Float2x2

end NumLean.Tests.IdxTrial
