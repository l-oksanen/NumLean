module

public import NumLean.Data.Tensor.Algebra.Ops
public import NumLean.Data.Tensor.Algebra.VMul
public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.Module.Lawful
public import NumLean.Interfaces.HasFlatRepr.Lawful
public import NumLean.Interfaces.UntypedIndex
public import NumLean.Interfaces.Algebra.Ring.Lawful
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace NumLean.Tensor

open Tensor


variable {X : Type u} {I : Type v}
  {Ks K nX nI} [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]


@[simp]
theorem getElem_zero [Zero K] [Zero X] [HasFlatRepr.LawfulZero X Ks] (i : I) :
    (0 : Tensor X I)[i] = 0 := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  conv_lhs => simp only [getComp_getElem_eq_get]; simp [Zero.zero, OfNat.ofNat]
  simp [HasFlatRepr.LawfulZero.getComp_zero]
  rfl


@[simp]
theorem getElem_one [One K] [One X] [HasFlatRepr.LawfulOne X Ks] (i : I) :
    (1 : Tensor X I)[i] = 1 := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  conv_lhs => simp only [getComp_getElem_eq_get]; simp [One.one, OfNat.ofNat]
  simp [HasFlatRepr.LawfulOne.getComp_one]
  rfl


open TensorRingOps
@[simp]
theorem getElem_add [CommRing K] [AddMonoid X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    (xs ys : Tensor X I) (i : I) :
    (xs + ys)[i] = xs[i] + ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [- get_tensorAxpy, HasFlatRepr.LawfulAdd.getComp_add, add_def]


@[simp]
theorem getElem_sub [CommRing K] [AddCommGroup X] [SMul K X] [HasFlatRepr.LawfulSub X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    (xs ys : Tensor X I) (i : I) :
    (xs - ys)[i] = xs[i] - ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [- get_tensorAxpy, HasFlatRepr.LawfulSub.getComp_sub, sub_def, ←sub_eq_add_neg]


@[simp]
theorem getElem_smul [CommRing K] [SMul K X] [HasFlatRepr.LawfulSMul K X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    (k : K) (xs : Tensor X I) (i : I) :
    (k • xs)[i] = k • xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [- get_tensorScal, HasFlatRepr.LawfulSMul.getComp_smul, smul_def]


@[simp]
theorem getElem_neg [CommRing K] [Neg X] [SMul K X]
    [HasFlatRepr.LawfulSMul K X Ks] [HasFlatRepr.LawfulNeg X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    (xs : Tensor X I) (i : I) :
    (- xs)[i] = - xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [- get_tensorScal, HasFlatRepr.LawfulSMul.getComp_smul, HasFlatRepr.LawfulNeg.getComp_neg, neg_def]


@[simp]
theorem nsmul_eq_smul [CommRing K] [TensorRingOps Ks K]
    (n : Nat) (x : Tensor X I) :
    Interfaces.Algebra.AddMonoidOps.nsmul n x = (n : K) • x := rfl

@[simp]
theorem zsmul_eq_smul [CommRing K] [TensorRingOps Ks K]
    (n : Int) (x : Tensor X I) :
    Interfaces.Algebra.AddGroupOps.zsmul n x = (n : K) • x := rfl


theorem getElem_axpy [CommRing K] [AddMonoid X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    (a : K) (xs ys : Tensor X I) (i : I) :
    (Axpy.axpy a xs ys)[i] = a • xs[i] + ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [- get_tensorAxpy, HasFlatRepr.LawfulAdd.getComp_add, HasFlatRepr.LawfulSMul.getComp_smul,
    axpy_def]
  exact add_comm _ _


instance instLawfulAxpy
    [CommRing K] [AddMonoid X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    LawfulAxpy K (Tensor X I) where
  axpy_eq a x y := by
    apply Tensor.ext; intro i
    simp only [getElem_axpy, getElem_add, getElem_smul]


instance instLawfulModuleOps
    [CommRing K] [AddCommMonoid X] [Module K X] [HasFlatRepr.LawfulAddMonoidOps X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    LawfulModuleOps K (Tensor X I) where
  mul_smul := by intros; apply Tensor.ext; intro; simp only [getElem_smul, mul_smul]
  one_smul := by intros; apply Tensor.ext; intro; simp only [getElem_smul, one_smul]
  smul_zero := by intros; apply Tensor.ext; intro; simp only [getElem_smul, getElem_zero, smul_zero]
  smul_add := by intros; apply Tensor.ext; intro; simp only [getElem_smul, getElem_add, smul_add]
  add_smul := by intros; apply Tensor.ext; intro; simp only [getElem_smul, getElem_add, add_smul]
  zero_smul := by intros; apply Tensor.ext; intro; simp only [getElem_smul, getElem_zero, zero_smul]


instance instLawfulAddMonoidOps
    [CommRing K] [AddCommMonoid X] [Module K X] [HasFlatRepr.LawfulAddMonoidOps X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    @Interfaces.Algebra.LawfulAddMonoidOps (Tensor X I) instAddMonoidOps where
  add_assoc := by intros; apply Tensor.ext; intro; simp only [getElem_add, add_assoc]
  zero_add := by intros; apply Tensor.ext; intro; simp only [getElem_add, getElem_zero, zero_add]
  add_zero := by intros; apply Tensor.ext; intro; simp only [getElem_add, getElem_zero, add_zero]
  nsmul_zero := by
    intro x
    rw [nsmul_eq_smul]
    apply Tensor.ext
    intro i
    simp
  nsmul_succ := by
    intro n x
    rw [nsmul_eq_smul, nsmul_eq_smul]
    apply Tensor.ext
    intro i
    simp only [getElem_smul, getElem_add, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  add_comm := by intros; apply Tensor.ext; intro; simp only [getElem_add, add_comm]


instance instAddMonoid
    [CommRing K] [AddCommMonoid X] [Module K X] [HasFlatRepr.LawfulAddMonoidOps X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    AddCommMonoid (Tensor X I) := Interfaces.Algebra.instAddCommMonoidOfOps


instance instLawfulAddGroupOps
    [CommRing K] [AddCommGroup X] [Module K X] [HasFlatRepr.LawfulAddGroupOps X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    @Interfaces.Algebra.LawfulAddGroupOps (Tensor X I) instAddGroupOps where
  sub_eq_add_neg := by
    intros
    apply Tensor.ext
    intro
    simp only [getElem_sub, getElem_add, getElem_neg, sub_eq_add_neg]
  zsmul_zero := by
    intro x
    rw [zsmul_eq_smul]
    apply Tensor.ext
    intro i
    simp
  zsmul_succ := by
    intro n x
    rw [zsmul_eq_smul, zsmul_eq_smul]
    apply Tensor.ext
    intro i
    simp [Nat.cast_succ, add_smul]
  zsmul_neg := by
    intro n x
    rw [zsmul_eq_smul, zsmul_eq_smul]
    apply Tensor.ext
    intro i
    simp only [getElem_smul, getElem_neg]
    rw [← neg_smul]
    congr 1
    norm_num [Int.cast_negSucc]
  neg_add_cancel := by
    intros
    apply Tensor.ext
    intro
    simp only [getElem_add, getElem_neg, getElem_zero, neg_add_cancel]


instance instAddCommGroup
    [CommRing K] [AddCommGroup X] [Module K X] [HasFlatRepr.LawfulAddGroupOps X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    AddCommGroup (Tensor X I) := Interfaces.Algebra.instAddCommGroupOfOps


instance instModule
    [CommRing K] [AddCommMonoid X] [Module K X] [HasFlatRepr.LawfulAddMonoidOps X Ks]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    Module K (Tensor X I) := instModuleOfOps


noncomputable
instance [CommRing K] [NormedAddCommGroup X] [Module K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] :
    NormedAddCommGroup (Tensor X I) where
  norm xs := Real.sqrt (∑ i : I, ‖xs[i]‖^2)
  dist_self := by intros; simp
  dist_comm := by
    intros
    simp only [← sub_eq_neg_add, getElem_sub]
    simp only [norm_sub_rev]
  dist_triangle := by
    intro x y z
    simp only [← sub_eq_neg_add, getElem_sub]
    let toLp : Tensor X I → PiLp 2 (fun _ : I ↦ X) :=
      fun xs ↦ WithLp.toLp 2 fun i ↦ xs[i]
    simpa [toLp, PiLp.dist_eq_sum, PiLp.norm_eq_sum, Real.sqrt_eq_rpow, dist_eq_norm', one_div] using
      dist_triangle (toLp x) (toLp y) (toLp z)
  eq_of_dist_eq_zero := by
    intro x y hxy
    ext i
    simp only [← sub_eq_neg_add, getElem_sub] at hxy
    have hsum : ∑ j : I, ‖y[j] - x[j]‖ ^ 2 = 0 := by
      exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hxy
    have hi : ‖y[i] - x[i]‖ ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hnorm : ‖y[i] - x[i]‖ = 0 := by
      exact sq_eq_zero_iff.mp hi
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

section Normed

variable [CommRing K] [NormedAddCommGroup X] [Module K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps X Ks]

theorem norm_eq_sqrt_sum (xs : Tensor X I) : ‖xs‖ = Real.sqrt (∑ i : I, ‖xs[i]‖^2) := by
  rfl

end Normed


noncomputable
instance [NormedField K] [NormedAddCommGroup X] [NormedSpace K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] :
    NormedSpace K (Tensor X I) where
  norm_smul_le := by
    intros
    rw [norm_eq_sqrt_sum]
    simp [norm_smul, mul_pow, ← Finset.mul_sum]
    rw [← norm_eq_sqrt_sum]

noncomputable
instance [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks]
    [HasFlatRepr.LawfulInner X Ks] :
    InnerProductSpace K (Tensor X I) where
  inner x y := ∑ i : I, inner K x[i] y[i]
  norm_sq_eq_re_inner := by
    intro x
    rw [norm_eq_sqrt_sum, Real.sq_sqrt]
    · simp [map_sum]
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  conj_inner_symm := by
    intro x y
    simp [map_sum, inner_conj_symm]
  add_left := by
    intro x y z
    simp [inner_add_left, Finset.sum_add_distrib]
  smul_left := by
    intro x y r
    simp [inner_smul_left, Finset.mul_sum]

theorem norm_getElem_sq_eq_sum_getComp [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
    [HasFlatRepr.LawfulInner X Ks] (x : Tensor X I) (i : I) :
    ‖x[i]‖ ^ 2 = ∑ j : Fin nX, ‖x.getComp i j.1 j.2‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner K X _ _ _ (x[i])]
  rw [@HasFlatRepr.LawfulInner.inner_eq_sum X Ks K nX _ _ _ _ _ (x[i]) (x[i])]
  simp [map_sum, RCLike.conj_mul, Tensor.getComp, getComp_getElem_eq_get]

open IndexType in
noncomputable def euclideanToFun [RCLike K] (x : Tensor X I) :
    EuclideanSpace K (Fin nI × Fin nX) :=
  WithLp.toLp 2 (fun (i,j) => x.getComp (fromFin i) j.1 j.2)

open IndexType in
def euclideanInvFun [Zero X] (x : EuclideanSpace K (Fin nI × Fin nX)) : Tensor X I :=
  let : Inhabited X := ⟨0⟩
  Tensor.ofFn (fun i => HasFlatRepr.fromVector Ks (.ofFn fun j => x ((toFin i),j)))

open IndexType in
@[simp]
theorem getComp_euclideanInvFun [Zero X] (x : EuclideanSpace K (Fin nI × Fin nX))
    (i : I) (j : Nat) (hj : j < nX) :
    (euclideanInvFun (X := X) (I := I) (Ks := Ks) x).getComp i j hj =
      x (toFin i, ⟨j, hj⟩) := by
  let : Inhabited X := ⟨0⟩
  calc
    (euclideanInvFun (X := X) (I := I) (Ks := Ks) x).getComp i j hj =
        HasFlatRepr.getComp (Ks := Ks) ((euclideanInvFun (X := X) (I := I) (Ks := Ks) x)[i]) j hj := by
      exact (getComp_getElem_eq_get (xs := euclideanInvFun (X := X) (I := I) (Ks := Ks) x) i j hj).symm
    _ = x (toFin i, ⟨j, hj⟩) := by
      unfold euclideanInvFun
      rw [getElem_ofFn]
      simp [HasFlatRepr.getComp_spec]

open IndexType in
def toEuclidean [RCLike K] (x : Tensor X I) : EuclideanSpace X (Fin nI) :=
  WithLp.toLp 2 fun i => x[fromFin (I := I) i]

open IndexType in
def fromEuclidean [Zero X] (x : EuclideanSpace X (Fin nI)) : Tensor X I :=
  letI : Inhabited X := ⟨0⟩
  Tensor.ofFn fun i => x (toFin i)

open IndexType in
def euclideanEquiv [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks]
    [HasFlatRepr.LawfulInner X Ks] :
    Tensor X I ≃ₗᵢ[K] EuclideanSpace X (Fin nI) where
  toFun := toEuclidean (X := X) (I := I) (Ks := Ks)
  invFun := fromEuclidean (X := X) (I := I) (Ks := Ks)
  left_inv := by
    intro x
    ext i
    simp [toEuclidean, fromEuclidean, IndexType.fromFin_toFin]
  right_inv := by
    intro x
    ext i
    simp [toEuclidean, fromEuclidean, IndexType.toFin_fromFin]
  map_add' := by
    intro x y
    ext i
    simp [toEuclidean]
  map_smul' := by
    intro k x
    ext i
    simp [toEuclidean]
  norm_map' := by
    intro x
    change ‖toEuclidean (X := X) (I := I) (Ks := Ks) x‖ = ‖x‖
    rw [norm_eq_sqrt_sum]
    have hnorm := PiLp.norm_eq_sum (show 0 < (2 : ENNReal).toReal by norm_num)
      (toEuclidean (X := X) (I := I) (Ks := Ks) x)
    calc
      ‖toEuclidean (X := X) (I := I) (Ks := Ks) x‖
          = (∑ i : Fin nI,
              ‖(toEuclidean (X := X) (I := I) (Ks := Ks) x).ofLp i‖ ^
                (2 : ENNReal).toReal) ^
              (1 / (2 : ENNReal).toReal) := hnorm
      _ = (∑ i : Fin nI,
            ‖(@getElem (Tensor X I) I X (fun _ _ => True) _ x (fromFin i) True.intro)‖ ^ 2) ^
              (1 / 2 : ℝ) := by
        simp [toEuclidean]
      _ = √(∑ i : I, ‖x[i]‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]
        congr 1
        exact Equiv.sum_comp (IndexType.equivFin (I := I)).symm (fun i : I => ‖x[i]‖ ^ 2)

theorem dist_getElem_le_dist [CommRing K] [NormedAddCommGroup X] [Module K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps X Ks]
    (i : I) (xs ys : Tensor X I) : dist xs[i] ys[i] ≤ dist xs ys := by
  classical
  rw [dist_eq_norm', dist_eq_norm', norm_eq_sqrt_sum]
  simp only [getElem_sub]
  exact Real.le_sqrt_of_sq_le <|
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ys[j] - xs[j]‖) (Finset.mem_univ i)

theorem continuous_getElem [CommRing K] [NormedAddCommGroup X] [Module K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps X Ks]
    (i : I) : Continuous fun xs : Tensor X I ↦ xs[i] := by
  rw [Metric.continuous_iff]
  intro xs ε hε
  refine ⟨ε, hε, ?_⟩
  intro ys hys
  exact lt_of_le_of_lt (dist_getElem_le_dist (i := i) ys xs) hys

variable {J : Type*} {nJ} [IndexType J nJ]

open IndexType in
def matrixEquiv [CommRing K] [AddCommGroup X] [Module K X]
    [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] :
    Tensor X (I × J) ≃ₗ[K] Matrix (Fin nI) (Fin nJ) X where
  toFun x := .of (fun i j => x[fromFin (I:=I) i, fromFin (I:=J) j])
  invFun x :=
    have : Inhabited X := ⟨0⟩
    .ofFn (fun (i,j) => x (toFin i) (toFin j))
  left_inv := by intros x; ext ⟨i,j⟩; simp
  right_inv := by intros x; ext ⟨i,j⟩; simp
  map_add' := by intro x y; funext i j; simp
  map_smul' := by intro s x; funext i j; simp


private theorem memRangeNatCastIdLeaf (n : Nat) (i : Fin n) :
    (i : Nat) ∈ ((Layout.id h(n)).cast h(n) h(n * 1)).rangeNat := by
  refine ⟨⟨h(i.1), i.2⟩, ?_⟩
  simp [Layout.id, FinHTupleMap.cast, FinHTupleMap.id, HTuple.toScalar]

private theorem rangeNatInvCastIdLeaf (n : Nat) (i : Fin n)
    (hmem : (i : Nat) ∈ ((Layout.id h(n)).cast h(n) h(n * 1)).rangeNat) :
    ((Layout.id h(n)).cast h(n) h(n * 1)).rangeNatInv (i : Nat) hmem =
      (⟨h(i.1), i.2⟩ : FinHTuple h(n)) := by
  apply FinHTuple.ext
  apply HTuple.toScalar_injective
  have heval := ((Layout.id h(n)).cast h(n) h(n * 1)).eval_rangeNatInv (i : Nat) hmem
  simpa [Layout.id, FinHTupleMap.cast, FinHTupleMap.id, HTuple.toScalar] using heval

private abbrev rowMajorCast (m n : Nat) : Layout h(m, n) h(m * n * 1) :=
  FinHTupleMap.cast (Layout.rowMajor h(m, n)) h(m, n) h(m * n * 1) (by simp) (by simp)

private theorem rowMajorCast_mem_toFin {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n) :
    (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 * 1 ∈
      (rowMajorCast m n).rangeNat := by
  have hidx : (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 =
      (h(i.1, j.1) : HTuple Nat (.prod .leaf .leaf)).rowMajorIndex h(m, n) := by
    simp [toFin, IndexType.toFin_fromFin, finProdFinEquiv_apply_val]
  have hmem : (h(i.1, j.1) : HTuple Nat (.prod .leaf .leaf)).rowMajorIndex h(m, n) ∈
      (rowMajorCast m n).rangeNat := ⟨⟨h(i.1, j.1), by simp [i.2, j.2]⟩, by
    simp [rowMajorCast, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.rowMajorMap,
      HTupleMap.eval_rowMajorMap]⟩
  simpa [Nat.mul_one, hidx] using hmem

private theorem rowMajorCast_rangeNatInv_toFin {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n)
    (hmem : (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 ∈
      (rowMajorCast m n).rangeNat) :
    (rowMajorCast m n).rangeNatInv
        ((IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1) hmem =
      (⟨h(i.1, j.1), by simp [i.2, j.2]⟩ : FinHTuple h(m, n)) := by
  have hdst : (rowMajorCast m n).Injective := by
    intro a b hab
    apply FinHTupleMap.injective_rowMajorMap h(m, n)
    apply FinHTuple.ext
    apply HTuple.toScalar_injective
    have hval := congrArg FinHTuple.val hab
    simpa [rowMajorCast, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.eval,
      FinHTupleMap.evalFin, FinHTupleMap.rowMajorMap, HTupleMap.eval_rowMajorMap] using hval
  apply hdst
  apply FinHTuple.ext
  apply HTuple.toScalar_injective
  have hidx : (IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1 =
      (h(i.1, j.1) : HTuple Nat (.prod .leaf .leaf)).rowMajorIndex h(m, n) := by
    simp [toFin, IndexType.toFin_fromFin, finProdFinEquiv_apply_val]
  have hlhs := (rowMajorCast m n).eval_rangeNatInv
    ((IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)).1) hmem
  have hrhs : (((rowMajorCast m n) (h(i.1, j.1)) : HTuple Nat .leaf).toScalar) =
      ↑(IndexType.toFin (I := I × J) (fromFin (I := I) i, fromFin (I := J) j)) := by
    rw [hidx]
    simp [rowMajorCast, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.rowMajorMap]
  simpa [FinHTupleMap.evalFin] using hlhs.trans hrhs.symm

private theorem rowMajorCast_left_offset {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n) :
    (((rowMajorCast m n)
        (h(i.1).prod (fromFin (I := FinHTuple h(n)) j).val) : HTuple Nat .leaf).toScalar) =
      offset (nX := 1) (fromFin (I := I) i, fromFin (I := J) j) := by
  have hjidx : (fromFin (I := FinHTuple h(n)) j).val.rowMajorIndex h(n) = j.1 := by
    rcases j with ⟨j, hj⟩
    rfl
  simpa [rowMajorCast, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.eval,
    FinHTupleMap.evalFin, FinHTupleMap.rowMajorMap, HTupleMap.eval_rowMajorMap,
    offset, toFin, IndexType.toFin_fromFin, finProdFinEquiv_apply_val,
    HTuple.rowMajorIndex] using hjidx

private theorem rowMajorCast_right_offset {I J m n} [IndexType I m] [IndexType J n]
    (i : Fin m) (j : Fin n) :
    (((rowMajorCast m n)
        ((fromFin (I := FinHTuple h(m)) i).val.prod h(j.1)) : HTuple Nat .leaf).toScalar) =
      offset (nX := 1) (fromFin (I := I) i, fromFin (I := J) j) := by
  have hiidx : (fromFin (I := FinHTuple h(m)) i).val.rowMajorIndex h(m) = i.1 := by
    rcases i with ⟨i, hi⟩
    rfl
  simpa [rowMajorCast, Layout.rowMajor, FinHTupleMap.cast, FinHTupleMap.eval,
    FinHTupleMap.evalFin, FinHTupleMap.rowMajorMap, HTupleMap.eval_rowMajorMap,
    offset, toFin, IndexType.toFin_fromFin, finProdFinEquiv_apply_val,
    HTuple.rowMajorIndex] using (Or.inl hiidx : _ ∨ n = 0)


section VMul

variable
    {I : Type u}
    {Rs R} [HasDefaultFlatRepr R Rs] [VectorType Rs R] [IndexType I nI]
    [RCLike R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
    [HasFlatRepr.LawfulInner R Rs]

variable {K : Type*} {nK} [IndexType K nK]

open Matrix

omit [HasFlatRepr.LawfulInner R Rs] in
private theorem getElem_matVecMul_fin (A : Tensor R (I × J)) (x : Tensor R J)
    (i : Fin nI) :
    (A *ᵥ x)[fromFin (I := I) i] =
      ∑ j : Fin nJ, A[fromFin (I := I) i, fromFin (I := J) j] * x[fromFin (I := J) j] := by
  classical
  simp [VMul.vmul, matVecMul, HasFlatRepr.get]
  have h : i.1 ∈ ((Layout.id h(nI)).cast h(nI) h(nI * 1)).rangeNat :=
    memRangeNatCastIdLeaf nI i
  rw [dite_eq_left h]
  have h' : ((Layout.id h(nI)).cast h(nI) h(nI * 1)).rangeNatInv i.1 h =
      ⟨i.1, by get_elem_tactic⟩ := rangeNatInvCastIdLeaf nI i h
  simp [h']
  change (∑ x_1 ∈ (entries ((0 : HTuple Nat .leaf)...h(nJ))).toFinset, _) = _
  rw [FinHTuple.sum_zeroRange_eq_fin]
  simp only [HTuple.numel_leaf]
  apply Finset.sum_congr rfl
  intro j _
  simp [HTuple.numel_leaf, getElem, get, HasFlatRepr.get,
    offset, mul_one, IndexType.toFin_fromFin, Layout.rowMajor, FinHTupleMap.rowMajorMap,
    FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap, HTuple.numel_prod,
    HTuple.rowMajorIndex, HTuple.leaf_toScalar, toFin, finProdFinEquiv_apply_val,
    FinHTuple.equivFin, FinHTuple.leafEquiv]
  rfl

omit [HasFlatRepr.LawfulInner R Rs] in
private theorem getElem_vecMatMul_fin (x : Tensor R I) (A : Tensor R (I × J))
    (j : Fin nJ) :
    (x *ᵥ A)[fromFin (I := J) j] =
      ∑ i : Fin nI, x[fromFin (I := I) i] * A[fromFin (I := I) i, fromFin (I := J) j] := by
  classical
  simp [VMul.vmul, vecMatMul, HasFlatRepr.get]
  have h : j.1 ∈ ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1)).rangeNat :=
    memRangeNatCastIdLeaf nJ j
  rw [dite_eq_left h]
  have h' : ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1)).rangeNatInv j.1 h =
      ⟨j.1, by get_elem_tactic⟩ := rangeNatInvCastIdLeaf nJ j h
  simp [h']
  change (∑ x_1 ∈ (entries ((0 : HTuple Nat .leaf)...h(nI))).toFinset, _) = _
  rw [FinHTuple.sum_zeroRange_eq_fin]
  simp only [HTuple.numel_leaf]
  apply Finset.sum_congr rfl
  intro i _
  simp [HTuple.numel_leaf, getElem, get, HasFlatRepr.get,
    offset, mul_one, IndexType.toFin_fromFin, Layout.colMajor, FinHTupleMap.colMajorMap,
    FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_colMajorMap, HTuple.numel_prod,
    HTuple.colMajorIndex, HTuple.leaf_toScalar, toFin, finProdFinEquiv_apply_val,
    FinHTuple.equivFin, FinHTuple.leafEquiv]
  rw [mul_comm]
  rfl

omit [HasFlatRepr.LawfulInner R Rs] in
private theorem getElem_matMul_fin (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (i : Fin nI) (k : Fin nK) :
    (A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k] =
      ∑ j : Fin nJ, A[fromFin (I := I) i, fromFin (I := J) j] *
        B[fromFin (I := J) j, fromFin (I := K) k] := by
  simp only [VMul.vmul, matMul, getElem_mk, HasFlatRepr.get]
  rw [TensorRingOps.get_tensorGemm']
  simp only [Nat.mul_one, one_mul, zero_mul, add_zero]
  have hmem := rowMajorCast_mem_toFin (I := I) (J := K) i k
  rw [dite_eq_left hmem]
  have hinv : (rowMajorCast nI nK).rangeNatInv
      ((IndexType.toFin (I := I × K) (fromFin (I := I) i, fromFin (I := K) k)).1)
      (by simpa [Nat.mul_one] using hmem) =
      (⟨h(i.1, k.1), by simp [i.2, k.2]⟩ : FinHTuple h(nI, nK)) := by
    exact rowMajorCast_rangeNatInv_toFin (I := I) (J := K) i k
      (by simpa [Nat.mul_one] using hmem)
  rw [hinv]
  apply Finset.sum_congr rfl
  intro j _
  congr
  · exact rowMajorCast_left_offset (I := I) (J := J) i j
  · exact rowMajorCast_right_offset (I := J) (J := K) j k

@[simp]
theorem euclideanEquiv_matVecMul (A : Tensor R (I × J)) (x : Tensor R J) :
    euclideanEquiv (A *ᵥ x) = WithLp.toLp 2 (matrixEquiv A *ᵥ euclideanEquiv x) := by
  ext i
  change (A *ᵥ x)[fromFin (I := I) i] =
    (matrixEquiv A).mulVec (toEuclidean (I := J) x) i
  rw [getElem_matVecMul_fin]
  simp [matrixEquiv, toEuclidean, Matrix.mulVec, dotProduct]

@[simp]
theorem euclideanEquiv_vecMatMul (A : Tensor R (I × J)) (y : Tensor R I) :
    euclideanEquiv (y *ᵥ A) = WithLp.toLp 2 (euclideanEquiv y ᵥ* matrixEquiv A) := by
  ext j
  change (y *ᵥ A)[fromFin (I := J) j] =
    (matrixEquiv A).vecMul (toEuclidean (I := I) y) j
  rw [getElem_vecMatMul_fin]
  simp [matrixEquiv, toEuclidean, Matrix.vecMul, dotProduct]

omit [HasFlatRepr.LawfulInner R Rs] in
@[simp]
theorem euclideanEquiv_matMul (A : Tensor R (I × J)) (B : Tensor R (J × K)) :
    matrixEquiv (A *ᵥ B) = (matrixEquiv A) * (matrixEquiv B) := by
  ext i k
  change (A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k] =
    ((matrixEquiv A) * (matrixEquiv B)) i k
  rw [getElem_matMul_fin]
  simp [matrixEquiv, Matrix.mul_apply]

end VMul

end NumLean.Tensor
