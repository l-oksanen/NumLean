module

public import NumLean.Data.Tensor.Algebra.Lawful
public import NumLean.Data.Scalars.Real
public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Tensor.Algebra.VMul

@[expose] public section

/-!
# Entry-coordinate equivalences of tensors

The bundled, `K`-linear versions of the canonical entry map `Tensor.equivFun` (`ToRn.lean`):

* `linearEquivFun : Tensor X I ≃ₗ[K] (I → X)`, the entries `x[i]` (`linearEquivFun_apply`), with
  inverse `Tensor.ofFn`; its underlying equivalence is `equivFun` (`linearEquivFun_toEquiv`);
* `matrixEquiv : Tensor X (I × J) ≃ₗ[K] Matrix I J X`, the entries `A[i, j]` of a matrix tensor
  (`matrixEquiv_apply`), built from `linearEquivFun` by currying.

* `toEuclidean : Tensor X I → EuclideanSpace X I`, the entries as a point of `ℓ²(I, X)`, which
  needs no algebra, and `euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I`, the isometric
  linear equivalence (`‖x‖ = √(∑ᵢ ‖x[i]‖²)`), whose inverse is `euclideanEquiv.symm`.
  `toEuclidean_matVecMul` and `toEuclidean_vecMatMul` read the Euclidean
  image of a matrix–vector product through Mathlib's `mulVec` and `vecMul`.

All are indexed by the tensor's own index types, so Mathlib's `*ᵥ`, `dotProduct` and `*` act on
their images. `toRealVec_eq_linearEquivFun` and `toRealMatrix_eq_matrixEquiv` relate the exact real
image of `ToRn.lean` to them. The `Fin`-indexed entry lemmas of `matVecMul`, `vecMatMul` and
`matMul` (`getElem_matVecMul_fin`, …) and the flat-layout lemmas of section `IndexLemmas` are the
index calculations behind the `mulVec`/`vecMul`/`mul` lemmas.
-/

namespace NumLean.Tensor

open TensorRingOps

private theorem mem_rangeNat_cast_id_leaf (n : Nat) (i : Fin n) :
    (i : Nat) ∈ ((Layout.id h(n)).cast h(n) h(n * 1)).rangeNat := by
  refine ⟨⟨h(i.1), i.2⟩, ?_⟩
  simp [Layout.id, FinHTupleMap.cast, FinHTupleMap.id, HTuple.toScalar]

private theorem rangeNatInv_cast_id_leaf (n : Nat) (i : Fin n)
    (hmem : (i : Nat) ∈ ((Layout.id h(n)).cast h(n) h(n * 1)).rangeNat) :
    ((Layout.id h(n)).cast h(n) h(n * 1)).rangeNatInv (i : Nat) hmem =
      (⟨h(i.1), i.2⟩ : FinHTuple h(n)) := by
  apply FinHTuple.ext
  apply HTuple.toScalar_injective
  have heval := ((Layout.id h(n)).cast h(n) h(n * 1)).eval_rangeNatInv (i : Nat) hmem
  simpa [Layout.id, FinHTupleMap.cast, FinHTupleMap.id, HTuple.toScalar] using heval

private abbrev rowMajorCast2D (m n : Nat) : Layout h(m, n) h(m * n * 1) :=
  FinHTupleMap.cast (Layout.rowMajor h(m, n)) h(m, n) h(m * n * 1) (by simp) (by simp)

private theorem rowMajorCast2D_mem_toFin {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n) :
    (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 * 1 ∈
      (rowMajorCast2D m n).rangeNat := by
  have hidx : (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 =
      (h(i.1, j.1) : HTuple Nat (.prod .leaf .leaf)).rowMajorIndex h(m, n) := by
    simp [toFin, IndexType.toFin_fromFin]
  have hmem : (h(i.1, j.1) : HTuple Nat (.prod .leaf .leaf)).rowMajorIndex h(m, n) ∈
      (rowMajorCast2D m n).rangeNat := ⟨⟨h(i.1, j.1), by simp [i.2, j.2]⟩, by
    simp [rowMajorCast2D, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.rowMajorMap,
      HTupleMap.eval_rowMajorMap]⟩
  simpa [Nat.mul_one, hidx] using hmem

private theorem rowMajorCast2D_rangeNatInv_toFin {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n)
    (hmem : (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 ∈
      (rowMajorCast2D m n).rangeNat) :
    (rowMajorCast2D m n).rangeNatInv
        ((IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1) hmem =
      (⟨h(i.1, j.1), by simp [i.2, j.2]⟩ : FinHTuple h(m, n)) := by
  have hdst : (rowMajorCast2D m n).Injective := by
    intro a b hab
    apply FinHTupleMap.injective_rowMajorMap h(m, n)
    apply FinHTuple.ext
    apply HTuple.toScalar_injective
    have hval := congrArg FinHTuple.val hab
    simpa [rowMajorCast2D, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.eval,
      FinHTupleMap.evalFin, FinHTupleMap.rowMajorMap, HTupleMap.eval_rowMajorMap] using hval
  apply hdst
  apply FinHTuple.ext
  apply HTuple.toScalar_injective
  have hidx : (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 =
      (h(i.1, j.1) : HTuple Nat (.prod .leaf .leaf)).rowMajorIndex h(m, n) := by
    simp [toFin, IndexType.toFin_fromFin]
  have hlhs := (rowMajorCast2D m n).eval_rangeNatInv
    ((IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1) hmem
  have hrhs : (((rowMajorCast2D m n) (h(i.1, j.1)) : HTuple Nat .leaf).toScalar) =
      ↑(IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)) := by
    rw [hidx]
    simp [rowMajorCast2D, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.rowMajorMap]
  simpa [FinHTupleMap.evalFin] using hlhs.trans hrhs.symm

private theorem rowMajorCast2D_left_offset {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n) :
    (((rowMajorCast2D m n)
        (h(i.1).prod (fromFin (I := FinHTuple h(n)) j).val) : HTuple Nat .leaf).toScalar) =
      offset (nX := 1) (fromFin (I := I) i, fromFin (I := J) j) := by
  have hjidx : (fromFin (I := FinHTuple h(n)) j).val.rowMajorIndex h(n) = j.1 := by
    rcases j with ⟨j, hj⟩
    rfl
  simpa [rowMajorCast2D, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.eval,
    FinHTupleMap.evalFin, FinHTupleMap.rowMajorMap, HTupleMap.eval_rowMajorMap,
    offset, toFin, IndexType.toFin_fromFin, finProdFinEquiv_apply_val,
    HTuple.rowMajorIndex] using hjidx

private theorem rowMajorCast2D_right_offset {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n) :
    (((rowMajorCast2D m n)
        ((fromFin (I := FinHTuple h(m)) i).val.prod h(j.1)) : HTuple Nat .leaf).toScalar) =
      offset (nX := 1) (fromFin (I := I) i, fromFin (I := J) j) := by
  have hiidx : (fromFin (I := FinHTuple h(m)) i).val.rowMajorIndex h(m) = i.1 := by
    rcases i with ⟨i, hi⟩
    rfl
  simpa [rowMajorCast2D, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.eval,
    FinHTupleMap.evalFin, FinHTupleMap.rowMajorMap, HTupleMap.eval_rowMajorMap,
    offset, toFin, IndexType.toFin_fromFin, finProdFinEquiv_apply_val,
    HTuple.rowMajorIndex] using (Or.inl hiidx : _ ∨ n = 0)


section Euclidean

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

/-- The entries of a tensor as a point of the Euclidean space `ℓ²(I, X)`. -/
def toEuclidean (x : Tensor X I) : EuclideanSpace X I :=
  WithLp.toLp 2 (equivFun x)

@[simp]
theorem toEuclidean_apply (x : Tensor X I) (i : I) : x.toEuclidean i = x[i] := rfl

end Euclidean

section LinearEquivFun

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [AddCommGroup X] [Module K X] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
    [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]

/-- The entries of a tensor, `K`-linearly: `Tensor.equivFun` as a linear equivalence. -/
def linearEquivFun : Tensor X I ≃ₗ[K] (I → X) :=
  { equivFun with
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro s x; funext i; simp }

theorem linearEquivFun_toEquiv :
    (linearEquivFun : Tensor X I ≃ₗ[K] (I → X)).toEquiv = equivFun := rfl

@[simp]
theorem linearEquivFun_apply (x : Tensor X I) (i : I) :
    (linearEquivFun (K := K) x) i = x[i] := rfl

@[simp]
theorem linearEquivFun_symm_apply (f : I → X) :
    (linearEquivFun (K := K)).symm f = Tensor.ofFn f := rfl

/-- `toEuclidean` is `linearEquivFun` read in `ℓ²(I, X)`. -/
theorem toEuclidean_eq_toLp_linearEquivFun (x : Tensor X I) :
    x.toEuclidean = WithLp.toLp 2 (linearEquivFun (K := K) x) := rfl

/-- The entries of a matrix tensor as a Mathlib `Matrix`, `K`-linearly. -/
def matrixEquiv : Tensor X (I × J) ≃ₗ[K] Matrix I J X :=
  linearEquivFun ≪≫ₗ LinearEquiv.curry K X I J ≪≫ₗ Matrix.ofLinearEquiv K

@[simp]
theorem matrixEquiv_apply (A : Tensor X (I × J)) (i : I) (j : J) :
    (matrixEquiv (K := K) A) i j = A[i, j] := rfl

@[simp]
theorem matrixEquiv_symm_apply (M : Matrix I J X) :
    (matrixEquiv (K := K)).symm M = Tensor.ofFn fun ij : I × J => M ij.1 ij.2 := rfl

end LinearEquivFun

section EuclideanEquiv

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RCLike K]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr X Ks]
    [HasFlatRepr X Ks nX] [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks]
    [HasFlatRepr.LawfulInner X Ks]
    {I nI} [IndexType I nI]

/-- `Tensor X I` is the Euclidean space `ℓ²(I, X)`: `linearEquivFun` is an isometry for
`‖x‖ = √(∑ᵢ ‖x[i]‖²)`. -/
noncomputable def euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I :=
  { linearEquivFun.trans (WithLp.linearEquiv 2 K (I → X)).symm with
    norm_map' := fun x => by
      change ‖(WithLp.toLp 2 (equivFun x) : EuclideanSpace X I)‖ = ‖x‖
      rw [PiLp.norm_eq_of_L2, norm_eq_sqrt_sum (K := K)]
      rfl }

@[simp]
theorem euclideanEquiv_apply (x : Tensor X I) : euclideanEquiv (K := K) x = x.toEuclidean := rfl

@[simp]
theorem euclideanEquiv_symm_apply (v : EuclideanSpace X I) :
    (euclideanEquiv (K := K)).symm v = Tensor.ofFn (WithLp.ofLp v) := rfl

end EuclideanEquiv



section MatrixEquiv

variable
    {R : Type} {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]
    {L nL} [IndexType L nL]

omit [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- Entry `i` of a tensor of scalars regrouped from its flat view. -/
theorem getElem_ofFlat_scalar {I' : Type*} {n : Nat} [IndexType I' n]
    (T : Tensor R (Fin (n * 1))) (i : I') :
    (ofFlat (X := R) (I := I') T)[i] = T[(toFin i).1]'(by have := (toFin i).2; omega) :=
  rfl

omit [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- Entry `i` of a tensor of scalars is entry `toFin i` of its flat view. -/
theorem getElem_eq_getElem_flat_scalar {I' : Type*} {n : Nat} [IndexType I' n]
    (A : Tensor R I') (i : I') :
    A[i] = A.flat[(toFin i).1]'(by have := (toFin i).2; omega) :=
  rfl

private theorem getElem_matVecMul_fin (A : Tensor R (I × J)) (x : Tensor R J)
    (i : Fin nI) :
    (A *ᵥ x)[fromFin (I := I) i] =
      ∑ j : Fin nJ, A[fromFin (I := I) i, fromFin (I := J) j] * x[fromFin (I := J) j] := by
  classical
  simp only [VMul.vmul, matVecMul]
  rw [getElem_ofFlat_scalar, get_tensorGemv]
  simp only [IndexType.toFin_fromFin]
  have h : i.1 ∈ ((Layout.id h(nI)).cast h(nI) h(nI * 1)).rangeNat :=
    mem_rangeNat_cast_id_leaf nI i
  rw [dite_eq_left h]
  have h' : ((Layout.id h(nI)).cast h(nI) h(nI * 1)).rangeNatInv i.1 h =
      ⟨i.1, by get_elem_tactic⟩ := rangeNatInv_cast_id_leaf nI i h
  simp [h']
  change (∑ x_1 ∈ (entries ((0 : HTuple Nat .leaf)...h(nJ))).toFinset, _) = _
  rw [FinHTuple.sum_zeroRange_eq_fin]
  simp only [HTuple.numel_leaf]
  apply Finset.sum_congr rfl
  intro j _
  rw [getElem_eq_getElem_flat_scalar A, getElem_eq_getElem_flat_scalar x]
  simp [IndexType.toFin_fromFin, Layout.rowMajor, FinHTupleMap.rowMajorMap, FinHTupleMap.cast,
    FinHTupleMap.eval, HTupleMap.eval_rowMajorMap, HTuple.numel_prod, HTuple.rowMajorIndex,
    HTuple.leaf_toScalar, toFin, FinHTuple.equivFin, FinHTuple.leafEquiv]
  rfl

private theorem getElem_vecMatMul_fin (x : Tensor R I) (A : Tensor R (I × J))
    (j : Fin nJ) :
    (x *ᵥ A)[fromFin (I := J) j] =
      ∑ i : Fin nI, x[fromFin (I := I) i] * A[fromFin (I := I) i, fromFin (I := J) j] := by
  classical
  simp only [VMul.vmul, vecMatMul]
  rw [getElem_ofFlat_scalar, get_tensorGemv]
  simp only [IndexType.toFin_fromFin]
  have h : j.1 ∈ ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1)).rangeNat :=
    mem_rangeNat_cast_id_leaf nJ j
  rw [dite_eq_left h]
  have h' : ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1)).rangeNatInv j.1 h =
      ⟨j.1, by get_elem_tactic⟩ := rangeNatInv_cast_id_leaf nJ j h
  simp [h']
  change (∑ x_1 ∈ (entries ((0 : HTuple Nat .leaf)...h(nI))).toFinset, _) = _
  rw [FinHTuple.sum_zeroRange_eq_fin]
  simp only [HTuple.numel_leaf]
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem_eq_getElem_flat_scalar A, getElem_eq_getElem_flat_scalar x]
  simp [IndexType.toFin_fromFin, Layout.colMajor, FinHTupleMap.colMajorMap,
    FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_colMajorMap, HTuple.numel_prod,
    HTuple.colMajorIndex, HTuple.leaf_toScalar, toFin,
    FinHTuple.equivFin, FinHTuple.leafEquiv]
  rw [mul_comm]
  rfl

private theorem getElem_matMul_fin (A : Tensor R (I × J)) (B : Tensor R (J × L))
    (i : Fin nI) (k : Fin nL) :
    (A *ᵥ B)[fromFin (I := I) i, fromFin (I := L) k] =
      ∑ j : Fin nJ, A[fromFin (I := I) i, fromFin (I := J) j] *
        B[fromFin (I := J) j, fromFin (I := L) k] := by
  simp only [VMul.vmul, matMul]
  rw [getElem_ofFlat_scalar, TensorRingOps.get_tensorGemm']
  simp only [one_mul, zero_mul, add_zero]
  have hmem : (IndexType.toFin (I := I × L) (fromFin (I := I) i, fromFin (I := L) k)).1 ∈
      (rowMajorCast2D nI nL).rangeNat := by
    simpa [Nat.mul_one] using rowMajorCast2D_mem_toFin (I := I) (J := L) i k
  rw [dite_eq_left hmem, rowMajorCast2D_rangeNatInv_toFin (I := I) (J := L) i k hmem]
  apply Finset.sum_congr rfl
  intro j _
  rw [getElem_eq_getElem_flat_scalar A, getElem_eq_getElem_flat_scalar B]
  simp only [HTuple.getElem_leaf]
  congr 2
  · exact (rowMajorCast2D_left_offset (I := I) (J := J) i j).trans (Nat.mul_one _)
  · exact (rowMajorCast2D_right_offset (I := J) (J := L) j k).trans (Nat.mul_one _)

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. -/
theorem getElem_matVecMul (A : Tensor R (I × J)) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  have h := getElem_matVecMul_fin A x (IndexType.toFin i)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact Equiv.sum_comp (IndexType.equivFin (I := J)).symm fun j => A[i, j] * x[j]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  have h := getElem_vecMatMul_fin x A (IndexType.toFin j)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact Equiv.sum_comp (IndexType.equivFin (I := I)).symm fun i => x[i] * A[i, j]

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. -/
theorem getElem_matMul (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  have h := getElem_matMul_fin A B (IndexType.toFin i) (IndexType.toFin l)
  simp only [IndexType.fromFin_toFin] at h
  rw [h]
  exact Equiv.sum_comp (IndexType.equivFin (I := J)).symm fun j => A[i, j] * B[j, l]

@[simp]
theorem matrixEquiv_mulVec (A : Tensor R (I × J)) (x : Tensor R J) :
    linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x) := by
  funext i
  simp [getElem_matVecMul, Matrix.mulVec, dotProduct]

@[simp]
theorem matrixEquiv_vecMul (A : Tensor R (I × J)) (x : Tensor R I) :
    linearEquivFun (x *ᵥ A) = Matrix.vecMul (linearEquivFun x) (matrixEquiv A) := by
  funext j
  simp [getElem_vecMatMul, Matrix.vecMul, dotProduct]

@[simp]
theorem matrixEquiv_mul (A : Tensor R (I × J)) (B : Tensor R (J × L)) :
    matrixEquiv (A *ᵥ B) = matrixEquiv A * matrixEquiv B := by
  ext i l
  simp [getElem_matMul, Matrix.mul_apply]

/-- The Euclidean image of `A *ᵥ x` is Mathlib's `mulVec` of the entry matrix and vector. -/
@[simp]
theorem toEuclidean_matVecMul (A : Tensor R (I × J)) (x : Tensor R J) :
    (A *ᵥ x).toEuclidean = WithLp.toLp 2 ((matrixEquiv A).mulVec (linearEquivFun x)) := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]

/-- The Euclidean image of `x *ᵥ A` is Mathlib's `vecMul` of the entry vector and matrix. -/
@[simp]
theorem toEuclidean_vecMatMul (A : Tensor R (I × J)) (x : Tensor R I) :
    (x *ᵥ A).toEuclidean = WithLp.toLp 2 (Matrix.vecMul (linearEquivFun x) (matrixEquiv A)) := by
  rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_vecMul]

end MatrixEquiv

section IndexLemmas

open IndexType

/-! ### Flat entries at the layouts of `matVecMul` and `matMul`

The exact index lemmas that read the flat entries of the `tensorGemv`/`tensorGemm` calls of
`matVecMul` and `matMul` as tensor entries. -/

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L : Type} {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

/-- The flat entry of a vector at a layout into `h(nI * 1)` whose value at `j` is `k` is the
entry `fromFin k`. -/
theorem getElem_flat_of_layout_eq {r : Rank} {shape : Shape r} (x : Tensor R I)
    (xmap : Layout shape h(nI * 1)) (j : FinHTuple shape) (k : Fin nI)
    (hk : (xmap j.val : Nat) = k.val) :
    x.flat[(xmap j.val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := I) k] := by
  rw [getElem_eq_getElem_flat_scalar x]
  apply getElem_nat_congr
  simpa [toFin_fromFin] using hk

/-- The flat entry `j` of a vector of scalars, `j : Fin (nI * 1)`, is the entry `fromFin j`. -/
theorem getElem_flat_cast (x : Tensor R I) (j : Fin nI) :
    x.flat[Fin.cast (Nat.mul_one nI).symm j] = x[fromFin (I := I) j] := by
  rw [getElem_eq_getElem_flat_scalar x, getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  simp [toFin_fromFin]

/-- The flat view of a vector at the vector layout of `matVecMul` (the identity on `h(nJ)`, cast
to `h(nJ * 1)`) is the entry `fromFin j`. -/
theorem getElem_flat_layout_id_cast (x : Tensor R J) (j : Fin nJ) :
    x.flat[(((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (fromFin (I := FinHTuple h(nJ)) j).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := J) j] :=
  getElem_flat_of_layout_eq x _ _ j (by
    simp [FinHTuple.fromFin_leaf, FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar])

/-- The flat view of a matrix at the matrix layout of `matVecMul` (row-major on `h(nI, nJ)`, cast
to `h(nI * nJ * 1)`) is the entry `(fromFin i, fromFin j)`. -/
theorem getElem_flat_rowMajor_cast (A : Tensor R (I × J)) (i : Fin nI) (j : Fin nJ) :
    A.flat[(((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (fromFin (I := FinHTuple h(nJ)) j)).val :
          Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      A[fromFin (I := I) i, fromFin (I := J) j] := by
  rw [getElem_eq_getElem_flat_scalar A]
  apply getElem_nat_congr
  simp [FinHTuple.fromFin_leaf, toFin_fromFin, toFin_prod, Layout.rowMajor,
    FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod]

section

variable [RingOps R] [Star R] [TensorRingOps Rs R]

/-- Entry `fromFin i` of `A *ᵥ x` is entry `⟨h(i), _⟩` of the `tensorGemv` call of `matVecMul`,
at its output layout. -/
theorem getElem_matVecMul_eq_tensorGemv (A : Tensor R (I × J)) (x : Tensor R J) (i : Fin nI) :
    (A *ᵥ x)[fromFin (I := I) i] =
      (tensorGemv (Ks := Rs) (K := R) (1 : R) 0 (rows := h(nI)) (cols := h(nJ))
        A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (Tensor.replicate (I := Fin (nI * 1)) (0 : R)) ((Layout.id h(nI)).cast h(nI) h(nI * 1))
        (by grind))[(((Layout.id h(nI)).cast h(nI) h(nI * 1))
          (⟨h(i.1), i.2⟩ : FinHTuple h(nI)).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  simp only [VMul.vmul, matVecMul]
  rw [getElem_ofFlat_scalar]
  apply getElem_nat_congr
  simp [toFin_fromFin, FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar]

/-- Entry `(fromFin i, fromFin k)` of `A *ᵥ B` is entry `⟨h(i), _⟩.prod ⟨h(k), _⟩` of the
`tensorGemm` call of `matMul`, at its output layout. -/
theorem getElem_matMul_eq_tensorGemm (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : Fin nI) (k : Fin nL) :
    (A *ᵥ B)[fromFin (I := I) i, fromFin (I := L) k] =
      (tensorGemm (Ks := Rs) (K := R) (1 : R) 0 (is := h(nI)) (js := h(nL)) (ks := h(nJ))
        A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        B.flat ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) h(nJ * nL * 1))
        (Tensor.replicate (I := Fin (nI * nL * 1)) (0 : R))
        ((Layout.rowMajor h(nI, nL)).cast h(nI, nL) h(nI * nL * 1))
        (by grind))[(((Layout.rowMajor h(nI, nL)).cast h(nI, nL) h(nI * nL * 1))
          ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (⟨h(k.1), k.2⟩ : FinHTuple h(nL))).val :
            Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  simp only [VMul.vmul, matMul]
  rw [getElem_ofFlat_scalar]
  apply getElem_nat_congr
  simp [toFin_fromFin, toFin_prod, Layout.rowMajor,
    FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod]

end

end IndexLemmas

section RealImage

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- `toRealVec` is the exact transfer `linearEquivFun` of the entrywise `toReal` tensor. -/
theorem toRealVec_eq_linearEquivFun (x : Tensor R I) :
    toRealVec x = linearEquivFun (Tensor.ofFn (fun i => toReal x[i]) : Tensor ℝ I) := by
  ext i
  simp

/-- `toRealMatrix` is the exact transfer `matrixEquiv` of the entrywise `toReal` tensor. -/
theorem toRealMatrix_eq_matrixEquiv (A : Tensor R (I × J)) :
    toRealMatrix A = matrixEquiv (Tensor.ofFn (fun ij => toReal A[ij]) : Tensor ℝ (I × J)) := by
  ext i j
  simp [toRealMatrix]

end RealImage
