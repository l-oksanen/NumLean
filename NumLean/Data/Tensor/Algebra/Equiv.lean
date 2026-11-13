module

public import NumLean.Data.Tensor.Algebra.Lawful
public import NumLean.Data.Scalars.Real.Algebra
public import NumLean.Data.Scalars.Real.HasFlatRepr
public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Tensor.Algebra.VMul
public import NumLean.Data.Tensor.Algebra.Internal.ProductEntries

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
  The Euclidean image of a product has no lemma of its own: rewrite with
  `toEuclidean_eq_toLp_linearEquivFun` and then `matrixEquiv_mulVec` or `matrixEquiv_vecMul`.

All are indexed by the tensor's own index types, so Mathlib's `*ᵥ`, `dotProduct` and `*` act on
their images. `toRealVec_eq_linearEquivFun` and `toRealMatrix_eq_matrixEquiv` relate the exact real
image of `ToRn.lean` to them. The entry lemmas `getElem_matVecMul`, `getElem_vecMatMul` and
`getElem_matMul` behind the `mulVec`/`vecMul`/`mul` lemmas read the kernel through
`getElem_gemvOut_eq_sum`/`getElem_gemmOutUnit_eq_sum` and the operand reads of
`Algebra/Internal/ProductEntries.lean`.
-/

namespace NumLean.Tensor

open TensorRingOps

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
    [AddCommMonoid X] [Module K X] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
    [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]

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
    (linearEquivFun x) i = x[i] := rfl

@[simp]
theorem linearEquivFun_symm_apply (f : I → X) :
    linearEquivFun.symm f = Tensor.ofFn f := rfl

instance instModuleFinite [Module.Finite K X] : Module.Finite K (Tensor X I) :=
  Module.Finite.equiv linearEquivFun.symm

instance instModuleFree [Module.Free K X] : Module.Free K (Tensor X I) :=
  Module.Free.of_equiv linearEquivFun.symm

/-- The dimension of `Tensor X I` is `nI` times that of `X`. -/
theorem finrank_eq [StrongRankCondition K] [Module.Free K X] [Module.Finite K X] :
    Module.finrank K (Tensor X I) = nI * Module.finrank K X := by
  rw [linearEquivFun.finrank_eq, Module.finrank_pi_fintype]; simp [IndexType.card_eq]

@[simp]
theorem finrank_scalar [StrongRankCondition K] : Module.finrank K (Tensor K I) = nI := by
  rw [finrank_eq, Module.finrank_self, mul_one]

/-- `toEuclidean` is `linearEquivFun` read in `ℓ²(I, X)`. -/
theorem toEuclidean_eq_toLp_linearEquivFun (x : Tensor X I) :
    x.toEuclidean = WithLp.toLp 2 (linearEquivFun x) := rfl

/-- The entries of a matrix tensor as a Mathlib `Matrix`, `K`-linearly. -/
def matrixEquiv : Tensor X (I × J) ≃ₗ[K] Matrix I J X :=
  linearEquivFun ≪≫ₗ LinearEquiv.curry K X I J ≪≫ₗ Matrix.ofLinearEquiv K

@[simp]
theorem matrixEquiv_apply (A : Tensor X (I × J)) (i : I) (j : J) :
    (matrixEquiv A) i j = A[i, j] := rfl

@[simp]
theorem matrixEquiv_symm_apply (M : Matrix I J X) :
    matrixEquiv.symm M = Tensor.ofFn fun ij : I × J => M ij.1 ij.2 := rfl

end LinearEquivFun

section EuclideanEquiv

variable
    {Ks : Type} {K} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RCLike K]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [NormedAddCommGroup X] [InnerProductSpace K X] [HasDefaultFlatRepr X Ks]
    [HasFlatRepr X Ks nX] [HasFlatRepr.LawfulInner X Ks]
    {I nI} [IndexType I nI]

/-- The norm of the entries in `ℓ²(I, X)` is the tensor norm: `√(∑ᵢ ‖x[i]‖²) = ‖x‖`. -/
@[simp]
theorem norm_toEuclidean (x : Tensor X I) : ‖x.toEuclidean‖ = ‖x‖ := by
  rw [toEuclidean, PiLp.norm_eq_of_L2, norm_eq_sqrt_sum]
  rfl

variable [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]

/-- `Tensor X I` is the Euclidean space `ℓ²(I, X)`: `linearEquivFun` is an isometry for
`‖x‖ = √(∑ᵢ ‖x[i]‖²)` (`norm_toEuclidean`).

`[RCLike K]` is kept although `X`'s own algebra needs only `LawfulAdd` and `LawfulSMul`:
`HasFlatRepr.LawfulInner`, the law that links `‖·‖` on `X` to its flat components, is stated over
Mathlib's `RCLike K`. -/
noncomputable def euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I :=
  { linearEquivFun.trans (WithLp.linearEquiv 2 K (I → X)).symm with
    norm_map' := norm_toEuclidean }

@[simp]
theorem euclideanEquiv_apply (x : Tensor X I) :
    (euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I) x = x.toEuclidean := rfl

@[simp]
theorem euclideanEquiv_symm_apply (v : EuclideanSpace X I) :
    (euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I).symm v =
      Tensor.ofFn (WithLp.ofLp v) := rfl

end EuclideanEquiv



section MatrixEquiv

variable
    {R : Type} {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

    {I nI} [IndexType I nI]
    {J nJ} [IndexType J nJ]
    {L nL} [IndexType L nL]

/-- Entry `i` of `A *ᵥ x` is `∑ j, A[i, j] * x[j]`. -/
theorem getElem_matVecMul (A : Tensor R (I × J)) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = ∑ j : J, A[i, j] * x[j] := by
  simp only [VMul.vmul, matVecMul]
  rw [getElem_gemvOut_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_rowMajor_cast,
    getElem_flat_id_cast]

/-- Entry `j` of `x *ᵥ A` is `∑ i, x[i] * A[i, j]`. -/
theorem getElem_vecMatMul (x : Tensor R I) (A : Tensor R (I × J)) (j : J) :
    (x *ᵥ A)[j] = ∑ i : I, x[i] * A[i, j] := by
  simp only [VMul.vmul, vecMatMul]
  rw [getElem_gemvOut_eq_sum (J := I)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_colMajor_cast,
    getElem_flat_id_cast]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Entry `(i, l)` of `A *ᵥ B` is `∑ j, A[i, j] * B[j, l]`. -/
theorem getElem_matMul (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I) (l : L) :
    (A *ᵥ B)[i, l] = ∑ j : J, A[i, j] * B[j, l] := by
  simp only [VMul.vmul, matMul]
  rw [getElem_gemmOutUnit_eq_sum (J := J)]
  simp only [starIf_false, one_mul, HTuple.getElem_leaf, getElem_flat_rowMajor_cast]

@[simp]
theorem matVecMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R J) = 0 := by
  ext i; simp [getElem_matVecMul]

@[simp]
theorem matVecMul_zero_left (x : Tensor R J) : (0 : Tensor R (I × J)) *ᵥ x = 0 := by
  ext i; simp [getElem_matVecMul]

@[simp]
theorem vecMatMul_zero_right (x : Tensor R I) : x *ᵥ (0 : Tensor R (I × J)) = 0 := by
  ext j; simp [getElem_vecMatMul]

@[simp]
theorem vecMatMul_zero_left (A : Tensor R (I × J)) : (0 : Tensor R I) *ᵥ A = 0 := by
  ext j; simp [getElem_vecMatMul]

@[simp]
theorem matMul_zero_right (A : Tensor R (I × J)) : A *ᵥ (0 : Tensor R (J × L)) = 0 := by
  refine Tensor.ext fun (i, l) => ?_; simp [getElem_matMul]

@[simp]
theorem matMul_zero_left (B : Tensor R (J × L)) : (0 : Tensor R (I × J)) *ᵥ B = 0 := by
  refine Tensor.ext fun (i, l) => ?_; simp [getElem_matMul]

/-- The sum of all entries of a tensor is the `Finset` sum of its entries. -/
theorem sum_eq_sum (x : Tensor R I) : x.sum = ∑ i : I, x[i] := by
  unfold Tensor.sum
  rw [tensorSum_eq_sum, ← IndexType.sum_fromFin (I := FinHTuple h(nI)) (n := nI)
      (fun i : FinHTuple h(nI) => (x.reindex (J := Fin nI) rfl)[Layout.id h(nI) i.val]),
    ← IndexType.sum_fromFin (I := I) (n := nI) (fun i => x[i])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] := by
    rw [Tensor.getElem_reindex]
    simp [IndexType.toFin]
  rw [Tensor.getElem_fin_eq_getElem_nat] at h
  refine Eq.trans (getElem_nat_congr _ (layout_id_fromFin nI j) _ j.2) h

/-- Entry `(i, j)` of `x.outer y` is `x[i] * y[j]`. -/
theorem getElem_outer (x : Tensor R I) (y : Tensor R J) (i : I) (j : J) :
    (x.outer y)[i, j] = x[i] * y[j] := by
  unfold Tensor.outer
  refine (getElem_matMul _ _ i j).trans ?_
  rw [Fin.sum_univ_one, getElem_reindex, getElem_reindex]
  have hx : ∀ h, (IndexType.fromFin (Fin.cast h (IndexType.toFin (i, (0 : Fin 1)))) : I) = i :=
    fun h => by
      have : Fin.cast h (IndexType.toFin (i, (0 : Fin 1))) = IndexType.toFin i := by
        ext; simp [IndexType.toFin_prod, finProdFinEquiv]
      rw [this, IndexType.fromFin_toFin]
  have hy : ∀ h, (IndexType.fromFin (Fin.cast h (IndexType.toFin ((0 : Fin 1), j))) : J) = j :=
    fun h => by
      have : Fin.cast h (IndexType.toFin ((0 : Fin 1), j)) = IndexType.toFin j := by
        ext; simp [IndexType.toFin_prod, finProdFinEquiv]
      rw [this, IndexType.fromFin_toFin]
  rw [hx, hy]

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

end MatrixEquiv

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
