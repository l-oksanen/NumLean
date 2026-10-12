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

/-! ### Algebra on the flat data

`+`, `-`, `•`, `-·` and `0` on `Tensor X I` act entry-wise on the flat data `Ks (nI * nX)`
(`Ops.lean`), so their laws hold for every `X` and need only the scalar ops of `K`: the lawful
instances below take `[RingOps K] [LawfulRingOps K]` (a NumLean scalar, or a Mathlib `CommRing`
through the Mathlib→Ops bridge) and nothing on `X`. -/

theorem data_ext {xs ys : Tensor X I}
    (h : ∀ (k : Nat) (hk : k < nI * nX), VectorType.get xs.data k hk = VectorType.get ys.data k hk) :
    xs = ys := by
  rcases xs with ⟨xs⟩
  rcases ys with ⟨ys⟩
  simp only [mk.injEq]
  exact VectorType.ext _ _ h

section DataOps

variable [RingOps K] [LawfulRingOps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

omit [LawfulRingOps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
@[simp]
theorem get_data_zero (k : Nat) (hk : k < nI * nX) :
    VectorType.get (0 : Tensor X I).data k hk = 0 := by
  simp [zero_def, VectorType.get_spec, VectorType.replicate_spec]

open scoped Bridge in
@[simp]
theorem get_data_add (x y : Tensor X I) (k : Nat) (hk : k < nI * nX) :
    VectorType.get (x + y).data k hk = VectorType.get x.data k hk + VectorType.get y.data k hk := by
  simp [-get_tensorAxpy, add_def]

open scoped Bridge in
@[simp]
theorem get_data_sub (x y : Tensor X I) (k : Nat) (hk : k < nI * nX) :
    VectorType.get (x - y).data k hk = VectorType.get x.data k hk - VectorType.get y.data k hk := by
  simp [-get_tensorAxpy, sub_def, sub_eq_add_neg]

omit [LawfulRingOps K] in
@[simp]
theorem get_data_smul (a : K) (x : Tensor X I) (k : Nat) (hk : k < nI * nX) :
    VectorType.get (a • x).data k hk = a * VectorType.get x.data k hk := by
  simp [-get_tensorScal, smul_def]

open scoped Bridge in
@[simp]
theorem get_data_neg (x : Tensor X I) (k : Nat) (hk : k < nI * nX) :
    VectorType.get (-x).data k hk = -VectorType.get x.data k hk := by
  simp [-get_tensorScal, neg_def]

@[simp]
theorem getElem_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (xs ys : Tensor X I) (i : I) :
    (xs + ys)[i] = xs[i] + ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulAdd.getComp_add]

@[simp]
theorem getElem_sub [Sub X] [HasFlatRepr.LawfulSub X Ks] (xs ys : Tensor X I) (i : I) :
    (xs - ys)[i] = xs[i] - ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulSub.getComp_sub]

omit [LawfulRingOps K] in
@[simp]
theorem getElem_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (k : K) (xs : Tensor X I) (i : I) :
    (k • xs)[i] = k • xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulSMul.getComp_smul]

@[simp]
theorem getElem_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (xs : Tensor X I) (i : I) :
    (- xs)[i] = - xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulNeg.getComp_neg]

omit [LawfulRingOps K] [LawfulTensorRingOps Ks K] in
@[simp]
theorem nsmul_eq_smul (n : Nat) (x : Tensor X I) :
    Interfaces.Algebra.AddMonoidOps.nsmul n x = (n : K) • x := rfl

omit [LawfulRingOps K] [LawfulTensorRingOps Ks K] in
@[simp]
theorem zsmul_eq_smul (n : Int) (x : Tensor X I) :
    Interfaces.Algebra.AddGroupOps.zsmul n x = (n : K) • x := rfl

open scoped Bridge in
instance instLawfulModuleOps : LawfulModuleOps K (Tensor X I) where
  mul_smul := by intros; apply data_ext; intros; simp [mul_assoc]
  one_smul := by intros; apply data_ext; intros; simp
  smul_zero := by intros; apply data_ext; intros; simp
  smul_add := by intros; apply data_ext; intros; simp [mul_add]
  add_smul := by intros; apply data_ext; intros; simp [add_mul]
  zero_smul := by intros; apply data_ext; intros; simp

open scoped Bridge in
@[simp]
theorem get_data_axpy (a : K) (x y : Tensor X I) (k : Nat) (hk : k < nI * nX) :
    VectorType.get (Axpy.axpy a x y).data k hk =
      a * VectorType.get x.data k hk + VectorType.get y.data k hk := by
  simp [-get_tensorAxpy, axpy_def, add_comm]

open scoped Bridge in
/-- The fused tensor `axpy` computes `a • x + y`; no hypothesis on `X` (entry-wise on the flat
data, like the other `DataOps` laws). -/
instance instLawfulAxpy : LawfulAxpy K (Tensor X I) where
  axpy_eq a x y := by apply data_ext; intros; simp

open scoped Bridge in
@[simp]
theorem getElem_axpy [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks] (a : K) (xs ys : Tensor X I) (i : I) :
    (Axpy.axpy a xs ys)[i] = a • xs[i] + ys[i] := by
  rw [LawfulAxpy.axpy_eq, getElem_add, getElem_smul]

open scoped Bridge in
instance instLawfulAddMonoidOps :
    @Interfaces.Algebra.LawfulAddMonoidOps (Tensor X I) instAddMonoidOps where
  add_assoc := by intros; apply data_ext; intros; simp [add_assoc]
  zero_add := by intros; apply data_ext; intros; simp
  add_zero := by intros; apply data_ext; intros; simp
  nsmul_zero := by intros; apply data_ext; intros; simp
  nsmul_succ := by intros; apply data_ext; intros; simp [add_mul]
  add_comm := by intros; apply data_ext; intros; simp [add_comm]

open scoped Bridge in
instance instLawfulAddGroupOps :
    @Interfaces.Algebra.LawfulAddGroupOps (Tensor X I) instAddGroupOps where
  sub_eq_add_neg := by intros; apply data_ext; intros; simp [sub_eq_add_neg]
  zsmul_zero := by intros; apply data_ext; intros; simp
  zsmul_succ := by intros; apply data_ext; intros; simp [add_mul]
  zsmul_neg := by
    intros; apply data_ext; intros
    simp only [zsmul_eq_smul, get_data_smul, get_data_neg, Int.cast_negSucc, Int.ofNat_eq_natCast]
    push_cast
    ring
  neg_add_cancel := by intros; apply data_ext; intros; simp

instance instAddMonoid : AddCommMonoid (Tensor X I) := Bridge.instAddCommMonoidOfOps

instance instAddCommGroup : AddCommGroup (Tensor X I) := Bridge.instAddCommGroupOfOps

end DataOps


instance instModule [CommRing K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    Module K (Tensor X I) := Bridge.instModuleOfOps


/-! ### Normed tier

One source per class (hierarchy cleanup, rule 3): `Inner K (Tensor X I)` is the computable `dot`
(`VMul.lean`), `rnorm x = sqrt ⟪x, x⟫` (`Ops.lean`), and Mathlib's `NormedAddCommGroup`,
`NormedSpace`, `InnerProductSpace` and `CompleteSpace` are built from them through the
`NumLean.Bridge` terms: `‖x‖ = requiv (rnorm x)` and `⟪x, y⟫ = x.dot y` hold by `rfl`. The flat
formulas (`‖x‖ = √(∑ ‖xᵢ‖²)` and friends) are lemmas.

The scalar `K` is a lawful NumLean real scalar (`[ROps K] [LawfulDataROps K] [LawfulROps K]`, e.g.
`ℝ`); nothing is required of `X` beyond its flat representation. Mathlib's view of `K` is
`Bridge.instNormedFieldOfOps` (for `NormedSpace`) and `inferRCLike K` (for `InnerProductSpace`);
on `ℝ` both are Mathlib's own instances at instance transparency, so the instances below are found
at `ℝ` without opening `NumLean.Bridge`. -/

section Normed

variable [ROps K] [LawfulDataROps K] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

local notation "ρ" => LawfulDataRNorm.requiv (E := K)

omit [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
open scoped Bridge in
private theorem requiv_neg' (a : K) : ρ (-a) = -ρ a := by
  have h := LawfulROps.requiv_add (-a) a
  rw [neg_add_cancel, LawfulROps.requiv_zero] at h
  linarith

omit [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
private theorem requiv_ofReal' (r : ℝ) : ρ (ROps.ofReal (R := K) r) = r := by
  simp [ROps.ofReal]

omit [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
private theorem requiv_sqrt' (a : K) : ρ (ROps.sqrt a) = Real.sqrt (ρ a) := by
  rw [LawfulROps.sqrt_eq_ofReal, requiv_ofReal']
  rfl

omit [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
private theorem requiv_star' (a : K) : ρ (star a) = ρ a := by
  have h := LawfulRCOps.conj_re (R := K) a
  rwa [LawfulROps.re_eq, LawfulROps.re_eq] at h

omit [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
/-- `‖a‖ = |requiv a|` for the norm of the scalar itself. -/
private theorem requiv_rnorm_scalar (a : K) : ρ (RNorm.rnorm a) = |ρ a| := by
  have hsq := LawfulRCOps.rnorm_sq_eq_def (R := K) a
  rw [LawfulROps.re_eq, LawfulROps.im_eq_zero] at hsq
  have hnn : 0 ≤ ρ (RNorm.rnorm a) := by
    let _ := Bridge.instNormedFieldOfOps (R := K) (K := K)
    exact norm_nonneg a
  rw [← Real.sqrt_sq hnn, hsq, ← Real.sqrt_sq_eq_abs]
  simp [ROps.toReal, sq]

/-- The flat coordinates of a tensor, mapped to `ℝ` by `requiv`. An isometric linear bijection
(`norm_flatReal`, `flatReal_add`, `flatReal_smul`, `flatRealIsometryEquiv`). -/
noncomputable def flatReal (x : Tensor X I) : EuclideanSpace ℝ (Fin (nI * nX)) :=
  WithLp.toLp 2 fun k => ρ (VectorType.get x.data k.1 k.2)

omit [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
@[simp]
theorem flatReal_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    flatReal x k = ρ (VectorType.get x.data k.1 k.2) := rfl

omit [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
theorem flatReal_injective : Function.Injective (flatReal (X := X) (I := I) (Ks := Ks)) := by
  intro x y h
  apply data_ext
  intro k hk
  exact (LawfulDataRNorm.requiv (E := K)).injective (congrArg (· ⟨k, hk⟩) h)

omit [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
@[simp]
theorem flatReal_zero : flatReal (0 : Tensor X I) = 0 := by
  ext k; simp [LawfulROps.requiv_zero]

@[simp]
theorem flatReal_add (x y : Tensor X I) : flatReal (x + y) = flatReal x + flatReal y := by
  ext k; simp [LawfulROps.requiv_add]

@[simp]
theorem flatReal_neg (x : Tensor X I) : flatReal (-x) = -flatReal x := by
  ext k; simp [requiv_neg']

@[simp]
theorem flatReal_sub (x y : Tensor X I) : flatReal (x - y) = flatReal x - flatReal y := by
  ext k; simp [sub_eq_add_neg]

@[simp]
theorem flatReal_smul (a : K) (x : Tensor X I) : flatReal (a • x) = ρ a • flatReal x := by
  ext k; simp [LawfulROps.requiv_mul]

omit [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
theorem flatReal_surjective : Function.Surjective (flatReal (X := X) (I := I) (Ks := Ks)) := by
  intro w
  refine ⟨⟨VectorType.fromVector (Vector.ofFn fun k => (LawfulDataRNorm.requiv (E := K)).symm (w k))⟩, ?_⟩
  ext k
  simp [VectorType.get_spec]

open scoped Bridge in
/-- The inner product `dot` in flat coordinates. -/
theorem requiv_inner (x y : Tensor X I) :
    ρ (inner K x y) = inner ℝ (flatReal x) (flatReal y) := by
  rw [dot_def]
  simp only
  rw [LawfulTensorRingOps.tensorDot_eq_vector_tensorDot, Vector.tensorDot_eq_sum']
  have hmap : ∀ {n : Nat} (s : Finset (Fin n)) (f : Fin n → K),
      ρ (∑ i ∈ s, f i) = ∑ i ∈ s, ρ (f i) := by
    intro n s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [LawfulROps.requiv_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LawfulROps.requiv_add, ih]
  rw [hmap]
  simp only [PiLp.inner_apply, flatReal_apply, LawfulROps.requiv_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp [VectorType.get_spec]
  rw [mul_comm]
  rfl

/-- The tensor norm in flat coordinates. -/
theorem requiv_rnorm (x : Tensor X I) : ρ (RNorm.rnorm x) = ‖flatReal x‖ := by
  rw [rnorm_def, requiv_sqrt']
  change Real.sqrt (ρ (inner K x x)) = _
  rw [requiv_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

instance instLawfulDataNormedAddGroupOps : LawfulDataNormedAddGroupOps (Tensor X I) where
  requiv := LawfulDataRNorm.requiv (E := K)

instance instLawfulNormedAddGroupOps : LawfulNormedAddGroupOps (Tensor X I) where
  rnorm_zero := by
    change ρ _ = _
    rw [requiv_rnorm, flatReal_zero, norm_zero]
  rnorm_neg x := by
    change ρ _ = ρ _
    rw [requiv_rnorm, requiv_rnorm, flatReal_neg, norm_neg]
  rnorm_add_le x y := by
    change ρ _ ≤ ρ _ + ρ _
    rw [requiv_rnorm, requiv_rnorm, requiv_rnorm, flatReal_add]
    exact norm_add_le _ _
  eq_zero_of_rnorm_eq_zero x h := by
    change ρ _ = 0 at h
    rw [requiv_rnorm, norm_eq_zero] at h
    exact flatReal_injective (h.trans flatReal_zero.symm)

/-- `‖x‖ := requiv (rnorm x)`, `dist x y := ‖x - y‖` (`Bridge.instNormedAddCommGroupOfOps`). -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Tensor X I) :=
  Bridge.instNormedAddCommGroupOfOps

theorem norm_def (x : Tensor X I) : ‖x‖ = ρ (RNorm.rnorm x) := rfl

theorem norm_eq_sqrt_dot (x : Tensor X I) : ‖x‖ = Real.sqrt (ρ (x.dot (R := K) x)) := by
  rw [norm_def, rnorm_def, requiv_sqrt']

theorem norm_flatReal (x : Tensor X I) : ‖flatReal x‖ = ‖x‖ := (requiv_rnorm x).symm

theorem dist_flatReal (x y : Tensor X I) : dist (flatReal x) (flatReal y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← flatReal_sub, norm_flatReal]

/-- Flat coordinates as an isometric bijection onto a Euclidean space. -/
noncomputable def flatRealIsometryEquiv : Tensor X I ≃ᵢ EuclideanSpace ℝ (Fin (nI * nX)) where
  toEquiv := Equiv.ofBijective flatReal ⟨flatReal_injective, flatReal_surjective⟩
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_flatReal x y

/-- Finite tensors over a lawful real scalar are complete (gap N15). -/
instance instCompleteSpace : CompleteSpace (Tensor X I) :=
  flatRealIsometryEquiv.completeSpace

open scoped Bridge in
/-- `NormedSpace K` with `K`'s bridged normed field (Mathlib's `ℝ` at `K := ℝ`). -/
noncomputable instance instNormedSpace :
    @NormedSpace K (Tensor X I) Bridge.instNormedFieldOfOps _ :=
  { (Bridge.instModuleOfOps : Module K (Tensor X I)) with
    norm_smul_le := by
      intro a x
      rw [← norm_flatReal, ← norm_flatReal, flatReal_smul, norm_smul]
      apply le_of_eq
      congr 1
      exact (requiv_rnorm_scalar a).symm }

open scoped Bridge in
/-- `InnerProductSpace K` with `inner := dot` (`toInner` is the `VMul.lean` instance) and
`K`'s `RCLike` structure `inferRCLike K` (Mathlib's `ℝ` at `K := ℝ`). -/
noncomputable instance instInnerProductSpace :
    @InnerProductSpace K (Tensor X I) (inferRCLike K) _ :=
  letI := inferRCLike K
  { (instNormedSpace : NormedSpace K (Tensor X I)) with
    toInner := instInnerTensor
    norm_sq_eq_re_inner := by
      intro x
      change ‖x‖ ^ 2 = LawfulDataRCOps.reHom (R := K) (inner K x x)
      rw [LawfulROps.re_eq]
      change _ = ρ (inner K x x)
      rw [requiv_inner, real_inner_self_eq_norm_sq, norm_flatReal]
    conj_inner_symm := by
      intro x y
      apply (LawfulDataRNorm.requiv (E := K)).injective
      change ρ (star (inner K y x)) = _
      rw [requiv_star', requiv_inner, requiv_inner, real_inner_comm]
    add_left := by
      intro x y z
      apply (LawfulDataRNorm.requiv (E := K)).injective
      rw [LawfulROps.requiv_add, requiv_inner, requiv_inner, requiv_inner, flatReal_add,
        inner_add_left]
    smul_left := by
      intro x y r
      apply (LawfulDataRNorm.requiv (E := K)).injective
      change ρ (inner K (r • x) y) = ρ (star r * inner K x y)
      rw [LawfulROps.requiv_mul, requiv_star', requiv_inner, requiv_inner, flatReal_smul,
        real_inner_smul_left] }

omit [LawfulDataROps K] [LawfulROps K] [LawfulTensorRingOps Ks K] in
theorem inner_eq_dot (x y : Tensor X I) : inner K x y = x.dot y := rfl

end Normed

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
def toEuclidean (x : Tensor X I) : EuclideanSpace X (Fin nI) :=
  WithLp.toLp 2 fun i => x[fromFin (I := I) i]

open IndexType in
def fromEuclidean [Zero X] (x : EuclideanSpace X (Fin nI)) : Tensor X I :=
  letI : Inhabited X := ⟨0⟩
  Tensor.ofFn fun i => x (toFin i)

section NormedX

/-! ### `‖x‖ = √(∑ ‖xᵢ‖²)` and the Euclidean picture, for `X` with a compatible inner product -/

variable [ROps K] [LawfulDataROps K] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

local notation "ρ" => LawfulDataRNorm.requiv (E := K)

-- `RCLike K` is `inferRCLike K` (Mathlib's `RCLike ℝ` at `ℝ`, at instance transparency); it cannot be
-- a local instance (`RCLike`'s argument is a `semiOutParam`), so it is passed explicitly.
variable [NormedAddCommGroup X] [instX : @InnerProductSpace K X (inferRCLike K) _]
  [@HasFlatRepr.LawfulInner X Ks K nX _ _ (inferRCLike K) _]

open IndexType in
omit [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] [NormedAddCommGroup X]
  [@InnerProductSpace K X (inferRCLike K) _] [@HasFlatRepr.LawfulInner X Ks K nX _ _ (inferRCLike K) _] in
private theorem sum_flat (g : Fin (nI * nX) → ℝ) :
    ∑ k, g k = ∑ i : I, ∑ j : Fin nX,
      g ⟨(toFin i).1 * nX + j.1, by have := (toFin i).2; have := j.2; tbounds⟩ := by
  rw [← (IndexType.equivFin (I := I)).symm.sum_comp, ← Fintype.sum_prod_type',
    ← finProdFinEquiv.sum_comp]
  apply Fintype.sum_congr
  rintro ⟨a, j⟩
  congr 1
  ext
  simp [finProdFinEquiv_apply_val, IndexType.equivFin, IndexType.toFin_fromFin, Nat.mul_comm,
    Nat.add_comm]

theorem norm_eq_sqrt_sum (xs : Tensor X I) : ‖xs‖ = Real.sqrt (∑ i : I, ‖xs[i]‖^2) := by
  rw [← norm_flatReal xs, EuclideanSpace.norm_eq, sum_flat (I := I)]
  congr 1
  apply Fintype.sum_congr
  intro i
  rw [@norm_getElem_sq_eq_sum_getComp X I Ks K nX nI _ _ _ _ (inferRCLike K) _ _ _ xs i]
  apply Fintype.sum_congr
  intro j
  change _ = (ρ (RNorm.rnorm _)) ^ 2
  rw [requiv_rnorm_scalar, sq_abs, Real.norm_eq_abs, sq_abs]
  rfl

open IndexType in
/-- `Tensor X I` is the Euclidean space `ℓ²(Fin nI, X)`. -/
noncomputable def euclideanEquiv [HasFlatRepr.LawfulAdd X Ks]
    [@HasFlatRepr.LawfulSMul K X Ks K nX _ _
      instX.toModule.toDistribMulAction.toMulAction.toSMul _] :
    letI := inferRCLike K; Tensor X I ≃ₗᵢ[K] EuclideanSpace X (Fin nI) :=
  letI := inferRCLike K
  {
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
    simp only [toEuclidean]
    rw [getElem_smul]
    rfl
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
        exact Equiv.sum_comp (IndexType.equivFin (I := I)).symm (fun i : I => ‖x[i]‖ ^ 2) }

theorem dist_getElem_le_dist [HasFlatRepr.LawfulSub X Ks]
    (i : I) (xs ys : Tensor X I) : dist xs[i] ys[i] ≤ dist xs ys := by
  classical
  rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_sum]
  simp only [getElem_sub]
  exact Real.le_sqrt_of_sq_le <|
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖xs[j] - ys[j]‖) (Finset.mem_univ i)

theorem continuous_getElem [HasFlatRepr.LawfulSub X Ks]
    (i : I) : Continuous fun xs : Tensor X I ↦ xs[i] := by
  rw [Metric.continuous_iff]
  intro xs ε hε
  refine ⟨ε, hε, ?_⟩
  intro ys hys
  exact lt_of_le_of_lt (dist_getElem_le_dist (i := i) ys xs) hys

end NormedX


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
    simp [toFin, IndexType.toFin_fromFin]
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
    simp [toFin, IndexType.toFin_fromFin]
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
    [CommRing R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

variable {K : Type*} {nK} [IndexType K nK]

open Matrix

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
    HTuple.rowMajorIndex, HTuple.leaf_toScalar, toFin,
    FinHTuple.equivFin, FinHTuple.leafEquiv]
  rfl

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
    HTuple.colMajorIndex, HTuple.leaf_toScalar, toFin,
    FinHTuple.equivFin, FinHTuple.leafEquiv]
  rw [mul_comm]
  rfl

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
theorem toEuclidean_matVecMul (A : Tensor R (I × J)) (x : Tensor R J) :
    toEuclidean (A *ᵥ x) = WithLp.toLp 2 (matrixEquiv A *ᵥ toEuclidean x) := by
  ext i
  change (A *ᵥ x)[fromFin (I := I) i] =
    (matrixEquiv A).mulVec (toEuclidean (I := J) x) i
  rw [getElem_matVecMul_fin]
  simp [matrixEquiv, toEuclidean, Matrix.mulVec, dotProduct]

@[simp]
theorem toEuclidean_vecMatMul (A : Tensor R (I × J)) (y : Tensor R I) :
    toEuclidean (y *ᵥ A) = WithLp.toLp 2 (toEuclidean y ᵥ* matrixEquiv A) := by
  ext j
  change (y *ᵥ A)[fromFin (I := J) j] =
    (matrixEquiv A).vecMul (toEuclidean (I := I) y) j
  rw [getElem_vecMatMul_fin]
  simp [matrixEquiv, toEuclidean, Matrix.vecMul, dotProduct]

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
