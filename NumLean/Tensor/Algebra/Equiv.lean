module

public import NumLean.Tensor.Algebra.NormedLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.Internal.Real.HasFlatRepr
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Tensor.Algebra.Products
public import NumLean.Tensor.Internal.ProductEntries

/-!
# Entry-coordinate equivalences of tensors

The bundled, `K`-linear versions of the canonical entry map `Tensor.equivFun` (`ToRn.lean`):

* `linearEquivFun : Tensor X I ≃ₗ[K] (I → X)`, the entries `x[i]` (`linearEquivFun_apply`), with
  inverse `Tensor.ofFn`; its underlying equivalence is `equivFun` (`linearEquivFun_toEquiv`);
* `matrixEquiv : Tensor X (I × J) ≃ₗ[K] Matrix I J X`, the entries `A[i, j]` of a matrix tensor
  (`matrixEquiv_apply`), built from `linearEquivFun` by currying.

Through `linearEquivFun`, `Tensor X I` is `Module.Finite` and `Module.Free` over `K` when `X` is
(so `FiniteDimensional` over a field), with `finrank_eq` (`nI * finrank K X`) and the simp lemma
`finrank_scalar` (`finrank K (Tensor K I) = nI`).

* `toEuclidean : Tensor X I → EuclideanSpace X I`, the entries as a point of `ℓ²(I, X)`, which
  needs no algebra, and `euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I`, the isometric
  linear equivalence (`norm_toEuclidean : ‖x.toEuclidean‖ = ‖x‖`, `‖x‖ = √(∑ᵢ ‖x[i]‖²)`), whose inverse is `euclideanEquiv.symm`.
  The Euclidean image of a product has no lemma of its own: rewrite with
  `toEuclidean_eq_toLp_linearEquivFun` and then `matrixEquiv_mulVec` or `matrixEquiv_vecMul`.

All are indexed by the tensor's own index types, so Mathlib's `*ᵥ`, `dotProduct` and `*` act on
their images. `toRealVec_eq_linearEquivFun` and `toRealMatrix_eq_matrixEquiv` relate the exact real
image of `ToRn.lean` to them. The entry lemmas of the products and the `mulVec`/`vecMul`/`mul`
lemmas that follow from them (`matrixEquiv_mulVec`, `matrixEquiv_vecMul`, `matrixEquiv_mul`) are in
`Tensor/Algebra/ProductsLemmas.lean`.

Which map to use for what:

* exact reference of a bound: `‖x.toRn‖` (`‖x.toCn‖` over `ℂ`), which needs only `ToReal`;
* BLAS references: `toRealVec`/`toRealMatrix` with Mathlib's `*ᵥ`, `⬝ᵥ` and `*`;
* Mathlib linear algebra on the exact model: `matrixEquiv`/`linearEquivFun`;
* `ℓ²` geometry: `euclideanEquiv`;
* metric transport (e.g. `CompleteSpace`): `toRnIsometryEquiv` (`Tensor/Algebra/Normed.lean`). It is
  an `≃ᵢ`, not a linear isometry, because `Tensor X I` is a `K`-module, not an `ℝ`-module.
-/

@[expose] public section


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

end NumLean.Tensor
