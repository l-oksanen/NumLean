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
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [HasDefaultFlatRepr K Ks]

omit [HasDefaultFlatRepr K Ks] in
/-- An index below `nI * nX` is in bounds of the storage of a tensor. -/
theorem lt_size_data (x : Tensor X I) {k : Nat} (hk : k < nI * nX) : k < ArrayType.size x.data :=
  x.size_data ▸ hk

omit [HasDefaultFlatRepr K Ks] in
/-- Two tensors of the same type have storages of the same size. -/
theorem lt_size_data_of {x : Tensor X I} (y : Tensor X I) {k : Nat}
    (hk : k < ArrayType.size x.data) : k < ArrayType.size y.data := by
  rw [y.size_data]; rw [x.size_data] at hk; exact hk


omit [HasDefaultFlatRepr K Ks] in
@[simp]
theorem getElem_zero [Zero K] [Zero X] [HasFlatRepr.LawfulZero X Ks] (i : I) :
    (0 : Tensor X I)[i] = 0 := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  conv_lhs => simp only [getComp_getElem_eq_get]; simp [Zero.zero, OfNat.ofNat]
  simp [HasFlatRepr.LawfulZero.getComp_zero]
  rfl


omit [HasDefaultFlatRepr K Ks] in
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

`+`, `-`, `•`, `-·` and `0` on `Tensor X I` act entry-wise on the storage `data : Ks` (through
`Tensor.flat`, `Ops.lean`), so their laws hold for every `X` and need only the scalar ops of `K`: the lawful
instances below take `[RingOps K] [LawfulRingOps K]` (a NumLean scalar, or a Mathlib `CommRing`
through the Mathlib→Ops bridge) and nothing on `X`. -/

/-- Element `k` of the storage is entry `k` of the flat view. -/
theorem get_data_eq_getElem_flat (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size x.data) :
    ArrayType.get x.data k hk = x.flat[k]'(by rw [x.size_data] at hk; exact hk) :=
  (ArrayType.get_congr x.data (Nat.mul_one k) _ _).symm

omit [HasDefaultFlatRepr K Ks] in
theorem data_ext {xs ys : Tensor X I}
    (h : ∀ (k : Nat) (hk : k < nI * nX),
      ArrayType.get xs.data k (xs.lt_size_data hk) = ArrayType.get ys.data k (ys.lt_size_data hk)) :
    xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  exact ArrayType.ext (hxs.trans hys.symm) fun k hk => h k (hxs ▸ hk)

section DataOps

variable [RingOps K] [Star K] [LawfulRingOps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

omit [HasDefaultFlatRepr K Ks] [Star K] [LawfulRingOps K] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K] in
@[simp]
theorem get_data_zero (k : Nat) (hk : k < ArrayType.size (0 : Tensor X I).data) :
    ArrayType.get (0 : Tensor X I).data k hk = 0 := by
  simp [zero_def]

open scoped Bridge in
@[simp]
theorem get_data_add (x y : Tensor X I) (k : Nat) (hk : k < ArrayType.size (x + y).data) :
    ArrayType.get (x + y).data k hk =
      ArrayType.get x.data k (lt_size_data_of x hk) +
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [add_def, flat_ofFlat, get_tensorAxpy_id, one_mul]

open scoped Bridge in
@[simp]
theorem get_data_sub (x y : Tensor X I) (k : Nat) (hk : k < ArrayType.size (x - y).data) :
    ArrayType.get (x - y).data k hk =
      ArrayType.get x.data k (lt_size_data_of x hk) -
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [sub_def, flat_ofFlat, get_tensorAxpy_id, neg_one_mul, sub_eq_add_neg]

omit [LawfulRingOps K] in
@[simp]
theorem get_data_smul (a : K) (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size (a • x).data) :
    ArrayType.get (a • x).data k hk = a * ArrayType.get x.data k (lt_size_data_of x hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [smul_def, flat_ofFlat, get_tensorScal_id]

open scoped Bridge in
@[simp]
theorem get_data_neg (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size (-x).data) :
    ArrayType.get (-x).data k hk = -ArrayType.get x.data k (lt_size_data_of x hk) := by
  simp only [neg_def, get_data_smul, neg_one_mul]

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
theorem get_data_axpy (a : K) (x y : Tensor X I) (k : Nat)
    (hk : k < ArrayType.size (Axpy.axpy a x y).data) :
    ArrayType.get (Axpy.axpy a x y).data k hk =
      a * ArrayType.get x.data k (lt_size_data_of x hk) +
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [axpy_def, flat_ofFlat, get_tensorAxpy_id, add_comm]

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

open scoped Bridge in
/-- The sesquilinear `dot` as a sum over the flat data: `⟪x, y⟫ = ∑ₖ star xₖ * yₖ`. -/
theorem dot_eq_sum_data (x y : Tensor X I) :
    x.dot (R := K) y =
      ∑ k : Fin (nI * nX), star (ArrayType.get x.data k.1 (x.lt_size_data k.2)) *
        ArrayType.get y.data k.1 (y.lt_size_data k.2) := by
  rw [dot, TensorRingOps.tensorDot_eq_sum']
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [get_data_eq_getElem_flat]
  simp [FinHTuple.equivFin, FinHTuple.leafEquiv, IndexType.fromFin]
  rfl

end DataOps


instance instModule [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    Module K (Tensor X I) := Bridge.instModuleOfOps


open IndexType in
/-- A sum over the flat data `Fin (nI * nX)`, reindexed by the tensor index and the component. -/
theorem sum_fin_flat {M : Type*} [AddCommMonoid M] (g : Fin (nI * nX) → M) :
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

/-! ### Normed tier

One source per class (hierarchy cleanup, rule 3): `Inner K (Tensor X I)` is the computable,
sesquilinear `dot` (`VMul.lean`, `⟪x, y⟫ = ∑ star xᵢ * yᵢ`), `rnorm x = sqrt (re ⟪x, x⟫)`
(`Ops.lean`), and Mathlib's `NormedAddCommGroup`, `NormedSpace`, `InnerProductSpace` and
`CompleteSpace` are built from them through the `NumLean.Bridge` terms: `‖x‖ = requiv (rnorm x)`
and `⟪x, y⟫ = x.dot y` hold by `rfl`. The flat formulas (`‖x‖ = √(∑ ‖xᵢ‖²)` and friends) are
lemmas.

The scalar `K` is a lawful NumLean scalar over a lawful real scalar `R`
(`[RCOps R K] [ROps R] … [LawfulRCOpsOver R K]`): a real scalar (`K := R`, e.g. `ℝ`) or a complex
one (e.g. `ℂ` over `ℝ`). Nothing is required of `X` beyond its flat representation.
`NormedAddCommGroup` and `CompleteSpace` are generic in `K`. Mathlib's `NormedSpace K`/
`InnerProductSpace K` need Mathlib's view of `K` as a normed field/`RCLike`, given in two ways:
* a NumLean real scalar `K` (`[ROps K] …`): `Bridge.instNormedFieldOfOps`/`inferRCLike K`
  (Mathlib's own instances at `K := ℝ`, at instance transparency);
* a Mathlib `[RCLike K]` (`ℝ`, `ℂ`): Mathlib's instance itself. A bridged `RCLike ℂ` would not do:
  its metric `‖z - w‖` is not definitionally Mathlib's `dist` on `ℂ`, so `InnerProductSpace ℂ`
  stated over it is not found for Mathlib's `ℂ`. -/

section Normed

/- `RCOps R K` first: `R` is an `outParam`, fixed by `K` before `ROps R` is searched. -/
variable {R : Type} [RCOps R K] [ROps R] [LawfulDataROps R] [LawfulROps R]
  [LawfulDataRCOps (R := R) K] [LawfulRCOps (R := R) K] [LawfulRCOpsOver R K]

local notation "ρ" => LawfulDataRNorm.requiv (E := K)
local notation "reK" => LawfulDataRCOps.reHom (R := R) (K := K)
local notation "imK" => LawfulDataRCOps.imHom (R := R) (K := K)

omit [LawfulRCOps (R := R) K] in
private theorem requiv_sqrt_of_over (a : R) : ρ (ROps.sqrt a) = Real.sqrt (ρ a) := by
  simp only [LawfulRCOpsOver.requiv_eq (K := K)]
  rw [LawfulROps.sqrt_eq_ofReal]
  simp [ROps.ofReal, ROps.toReal]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
private theorem reK_star_mul_self (a : K) : reK (star a * a) = ρ (RNorm.rnorm a) ^ 2 := by
  rw [LawfulRCOps.mul_re, LawfulRCOps.conj_re, LawfulRCOps.conj_im, LawfulRCOps.rnorm_sq_eq_def]
  ring

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
private theorem star_zero' : star (0 : K) = 0 := by
  open scoped Bridge in
  have h := LawfulRCOps.star_add (R := R) (0 : K) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
private theorem star_sum' {n : Nat} (s : Finset (Fin n)) (f : Fin n → K) :
    star (∑ k ∈ s, f k) = ∑ k ∈ s, star (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [star_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LawfulRCOps.star_add, ih]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
private theorem reK_sum {n : Nat} (s : Finset (Fin n)) (f : Fin n → K) :
    reK (∑ k ∈ s, f k) = ∑ k ∈ s, reK (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LawfulRCOps.re_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LawfulRCOps.re_add, ih]

variable [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
/-- Conjugate symmetry of the sesquilinear `dot`: `star ⟪y, x⟫ = ⟪x, y⟫`. -/
theorem star_inner (x y : Tensor X I) : star (inner K y x) = inner K x y := by
  change star (y.dot x) = x.dot y
  rw [dot_eq_sum_data, dot_eq_sum_data, star_sum']
  apply Finset.sum_congr rfl
  intro k _
  rw [LawfulRCOps.star_mul, LawfulRCOps.star_star, mul_comm]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
theorem inner_add_left' (x y z : Tensor X I) :
    inner K (x + y) z = inner K x z + inner K y z := by
  change (x + y).dot z = x.dot z + y.dot z
  rw [dot_eq_sum_data, dot_eq_sum_data, dot_eq_sum_data, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [get_data_add, LawfulRCOps.star_add, add_mul]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
theorem inner_smul_left' (a : K) (x y : Tensor X I) :
    inner K (a • x) y = star a * inner K x y := by
  change (a • x).dot y = star a * x.dot y
  rw [dot_eq_sum_data, dot_eq_sum_data, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [get_data_smul, LawfulRCOps.star_mul, mul_comm (star _) (star a), mul_assoc]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
/-- `re ⟪x, x⟫ = ∑ₖ ‖xₖ‖²` over the flat data. -/
theorem reHom_inner_self (x : Tensor X I) :
    reK (inner K x x) =
      ∑ k : Fin (nI * nX), ρ (RNorm.rnorm (ArrayType.get x.data k.1 (x.lt_size_data k.2))) ^ 2 := by
  change reK (x.dot x) = _
  rw [dot_eq_sum_data, reK_sum]
  simp only [reK_star_mul_self]

/-- The tensor norm in flat coordinates: `‖x‖ = √(∑ₖ ‖xₖ‖²)`. -/
theorem requiv_rnorm_eq_sqrt_sum (x : Tensor X I) :
    ρ (RNorm.rnorm x) =
      Real.sqrt
        (∑ k : Fin (nI * nX), ρ (RNorm.rnorm (ArrayType.get x.data k.1 (x.lt_size_data k.2))) ^ 2) := by
  rw [rnorm_def, requiv_sqrt_of_over, ← LawfulRCOps.reHom_apply]
  exact congrArg Real.sqrt (reHom_inner_self x)

/-- The flat data as a vector of the Euclidean space `ℓ²(Fin (nI * nX), K)` (with the bridged
normed field `K`): an isometric linear bijection (`norm_flatK`). -/
def flatK (x : Tensor X I) : PiLp 2 (fun _ : Fin (nI * nX) => K) :=
  WithLp.toLp 2 fun k => ArrayType.get x.data k.1 (x.lt_size_data k.2)

open scoped Bridge in
theorem norm_flatK (x : Tensor X I) : ‖flatK x‖ = ρ (RNorm.rnorm x) := by
  rw [requiv_rnorm_eq_sqrt_sum, PiLp.norm_eq_of_L2]
  rfl

omit [HasDefaultFlatRepr K Ks] in
theorem flatK_injective : Function.Injective (flatK (X := X) (I := I) (Ks := Ks)) := by
  intro x y h
  apply data_ext
  intro k hk
  exact congrArg (fun v : PiLp 2 (fun _ : Fin (nI * nX) => K) => v ⟨k, hk⟩) h

omit [HasDefaultFlatRepr K Ks] in
theorem flatK_surjective : Function.Surjective (flatK (X := X) (I := I) (Ks := Ks)) := by
  intro w
  refine ⟨⟨ArrayType.ofFn (nI * nX) fun k => w k, ArrayType.size_ofFn ..⟩, ?_⟩
  ext k
  simp [flatK]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
theorem flatK_add (x y : Tensor X I) : flatK (x + y) = flatK x + flatK y := by
  ext k; simp [flatK]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
theorem flatK_neg (x : Tensor X I) : flatK (-x) = -flatK x := by
  ext k; simp [flatK]

omit [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K] in
open scoped Bridge in
theorem flatK_sub (x y : Tensor X I) : flatK (x - y) = flatK x - flatK y := by
  ext k; simp [flatK]

omit [ROps R] [LawfulDataROps R] [LawfulROps R] [LawfulDataRCOps (R := R) K]
  [LawfulRCOps (R := R) K] [LawfulRCOpsOver R K] in
open scoped Bridge in
theorem flatK_smul (a : K) (x : Tensor X I) : flatK (a • x) = a • flatK x := by
  ext k; simp [flatK]

omit [HasDefaultFlatRepr K Ks] [LawfulDataROps R] [LawfulROps R] [LawfulRCOpsOver R K]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
open scoped Bridge in
theorem flatK_zero : flatK (0 : Tensor X I) = 0 := by
  ext k; simp [flatK]

instance instLawfulDataNormedAddGroupOps : LawfulDataNormedAddGroupOps (Tensor X I) where
  requiv := LawfulDataRNorm.requiv (E := K)

omit [LawfulROps R] [LawfulRCOps (R := R) K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
instance instLawfulRNormOver : LawfulRNormOver R (Tensor X I) where
  requiv_eq := LawfulRCOpsOver.requiv_eq (K := K)

open scoped Bridge in
instance instLawfulNormedAddGroupOps : LawfulNormedAddGroupOps (Tensor X I) where
  rnorm_zero := by
    change ρ _ = _
    rw [← norm_flatK, flatK_zero, norm_zero]
  rnorm_neg x := by
    change ρ _ = ρ _
    rw [← norm_flatK, ← norm_flatK, flatK_neg, norm_neg]
  rnorm_add_le x y := by
    change ρ _ ≤ ρ _ + ρ _
    rw [← norm_flatK, ← norm_flatK, ← norm_flatK, flatK_add]
    exact norm_add_le _ _
  eq_zero_of_rnorm_eq_zero x h := by
    change ρ _ = 0 at h
    rw [← norm_flatK, norm_eq_zero] at h
    exact flatK_injective (h.trans flatK_zero.symm)

/-- `‖x‖ := requiv (rnorm x)`, `dist x y := ‖x - y‖` (`Bridge.instNormedAddCommGroupOfOps`). -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Tensor X I) :=
  Bridge.instNormedAddCommGroupOfOps

theorem norm_def (x : Tensor X I) : ‖x‖ = ρ (RNorm.rnorm x) := rfl

theorem norm_eq_sqrt_re_dot (x : Tensor X I) :
    ‖x‖ = Real.sqrt (ρ (RCOps.re (K := K) (x.dot (R := K) x))) := by
  rw [norm_def, rnorm_def, requiv_sqrt_of_over]

/-- `‖x‖² = re ⟪x, x⟫`. -/
theorem norm_sq_eq_reHom_inner (x : Tensor X I) : ‖x‖ ^ 2 = reK (inner K x x) := by
  rw [norm_def, requiv_rnorm_eq_sqrt_sum, reHom_inner_self,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

open scoped Bridge in
/-- `‖a • x‖ = ‖a‖ ‖x‖` with the scalar norm `requiv (rnorm a)` of `K`. -/
theorem norm_smul' (a : K) (x : Tensor X I) : ‖a • x‖ = ρ (RNorm.rnorm a) * ‖x‖ := by
  rw [norm_def, norm_def, ← norm_flatK, ← norm_flatK, flatK_smul, norm_smul]
  rfl

open scoped Bridge in
/-- Flat data as an isometric bijection onto `ℓ²(Fin (nI * nX), K)` (bridged structure on `K`). -/
noncomputable def flatKIsometryEquiv : Tensor X I ≃ᵢ PiLp 2 (fun _ : Fin (nI * nX) => K) where
  toEquiv := Equiv.ofBijective flatK ⟨flatK_injective, flatK_surjective⟩
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (flatK x) (flatK y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← flatK_sub, norm_flatK]
    rfl

open scoped Bridge in
/-- Finite tensors over a lawful scalar are complete (gap N15): `K` is complete
(`LawfulRCOps.complete`), hence so is `ℓ²(Fin (nI * nX), K)`. -/
instance instCompleteSpace : CompleteSpace (Tensor X I) :=
  haveI : CompleteSpace K := Bridge.completeSpace_of_lawfulRCOps (R := R)
  flatKIsometryEquiv.completeSpace

omit [ROps R] [LawfulDataROps R] [LawfulROps R] [LawfulDataRCOps (R := R) K]
  [LawfulRCOps (R := R) K] [LawfulRCOpsOver R K] [LawfulTensorRingOps Ks K] in
theorem inner_eq_dot (x y : Tensor X I) : inner K x y = x.dot y := rfl

end Normed

/-! #### `NormedSpace`/`InnerProductSpace` over a NumLean real scalar -/

section NormedReal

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

/-- The flat coordinates of a tensor over a real scalar, mapped to `ℝ` by `requiv`. An isometric
linear bijection (`norm_flatReal`, `flatReal_add`, `flatReal_smul`, `flatRealIsometryEquiv`). -/
noncomputable def flatReal (x : Tensor X I) : EuclideanSpace ℝ (Fin (nI * nX)) :=
  WithLp.toLp 2 fun k => ρ (ArrayType.get x.data k.1 (x.lt_size_data k.2))

omit [HasDefaultFlatRepr K Ks] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
@[simp]
theorem flatReal_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    flatReal x k = ρ (ArrayType.get x.data k.1 (x.lt_size_data k.2)) := rfl

omit [HasDefaultFlatRepr K Ks] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
theorem flatReal_injective : Function.Injective (flatReal (X := X) (I := I) (Ks := Ks)) := by
  intro x y h
  apply data_ext
  intro k hk
  exact (LawfulDataRNorm.requiv (E := K)).injective (congrArg (· ⟨k, hk⟩) h)

omit [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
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

omit [HasDefaultFlatRepr K Ks] [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
theorem flatReal_surjective : Function.Surjective (flatReal (X := X) (I := I) (Ks := Ks)) := by
  intro w
  refine ⟨⟨ArrayType.ofFn (nI * nX) fun k => (LawfulDataRNorm.requiv (E := K)).symm (w k),
    ArrayType.size_ofFn ..⟩, ?_⟩
  ext k
  simp

open scoped Bridge in
/-- The inner product `dot` in flat coordinates (`star` is the identity on a real scalar). -/
theorem requiv_inner (x y : Tensor X I) :
    ρ (inner K x y) = inner ℝ (flatReal x) (flatReal y) := by
  change ρ (x.dot y) = _
  rw [dot_eq_sum_data]
  have hmap : ∀ {n : Nat} (s : Finset (Fin n)) (f : Fin n → K),
      ρ (∑ i ∈ s, f i) = ∑ i ∈ s, ρ (f i) := by
    intro n s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [LawfulROps.requiv_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LawfulROps.requiv_add, ih]
  rw [hmap]
  simp only [PiLp.inner_apply, flatReal_apply, LawfulROps.requiv_mul, requiv_star']
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_comm]

/-- The tensor norm in flat coordinates. -/
theorem requiv_rnorm (x : Tensor X I) : ρ (RNorm.rnorm x) = ‖flatReal x‖ := by
  rw [← norm_def, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_reHom_inner,
    LawfulROps.re_eq]
  change ρ (inner K x x) = _
  rw [requiv_inner, real_inner_self_eq_norm_sq]

theorem norm_eq_sqrt_dot (x : Tensor X I) : ‖x‖ = Real.sqrt (ρ (x.dot (R := K) x)) := by
  have h : ρ (x.dot (R := K) x) = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_reHom_inner, LawfulROps.re_eq]
    rfl
  rw [h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_flatReal (x : Tensor X I) : ‖flatReal x‖ = ‖x‖ := (requiv_rnorm x).symm

theorem dist_flatReal (x y : Tensor X I) : dist (flatReal x) (flatReal y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← flatReal_sub, norm_flatReal]

/-- Flat coordinates as an isometric bijection onto a Euclidean space. -/
noncomputable def flatRealIsometryEquiv : Tensor X I ≃ᵢ EuclideanSpace ℝ (Fin (nI * nX)) where
  toEquiv := Equiv.ofBijective flatReal ⟨flatReal_injective, flatReal_surjective⟩
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_flatReal x y

open scoped Bridge in
/-- `NormedSpace K` with `K`'s bridged normed field (Mathlib's `ℝ` at `K := ℝ`). -/
noncomputable instance instNormedSpace :
    @NormedSpace K (Tensor X I) Bridge.instNormedFieldOfOps _ :=
  { (Bridge.instModuleOfOps : Module K (Tensor X I)) with
    norm_smul_le := by
      intro a x
      rw [norm_smul']
      rfl }

open scoped Bridge in
/-- `InnerProductSpace K` with `inner := dot` (`toInner` is the `VMul.lean` instance) and
`K`'s `RCLike` structure `inferRCLike K` (Mathlib's `ℝ` at `K := ℝ`). -/
noncomputable instance instInnerProductSpace :
    @InnerProductSpace K (Tensor X I) (inferRCLike K) _ :=
  -- The laws are elaborated before `inferRCLike K` is in scope (with it, `RCOps ?R K` and `Zero K`
  -- would also be found through `RCLike K`).
  have norm_sq := norm_sq_eq_reHom_inner (R := K) (X := X) (I := I) (Ks := Ks)
  have conj_symm := star_inner (R := K) (X := X) (I := I) (Ks := Ks)
  have add_left := inner_add_left' (R := K) (X := X) (I := I) (Ks := Ks)
  have smul_left := inner_smul_left' (R := K) (X := X) (I := I) (Ks := Ks)
  letI := inferRCLike K
  { (instNormedSpace : NormedSpace K (Tensor X I)) with
    toInner := instInnerTensor
    norm_sq_eq_re_inner := norm_sq
    conj_inner_symm := conj_symm
    add_left := add_left
    smul_left := fun x y r => smul_left r x y }

end NormedReal

/-! #### `NormedSpace`/`InnerProductSpace` over a Mathlib `RCLike` scalar (`ℝ`, `ℂ`) -/

section NormedRCLike

/- The ops of `K` (`RingOps`, `Star`, `RCOps ℝ K` and its laws) are Mathlib's, through the global
Mathlib→Ops instances. -/
variable [RCLike K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]

/-- `NormedSpace K` over Mathlib's normed field of an `RCLike K`. -/
noncomputable instance instNormedSpaceRCLike : NormedSpace K (Tensor X I) :=
  { (instModule : Module K (Tensor X I)) with
    norm_smul_le := by
      intro a x
      rw [norm_smul']
      rfl }

/-- `InnerProductSpace K` over a Mathlib `RCLike K` (e.g. `ℂ^[I]`), `inner := dot`. -/
noncomputable instance instInnerProductSpaceRCLike : InnerProductSpace K (Tensor X I) :=
  { (instNormedSpaceRCLike : NormedSpace K (Tensor X I)) with
    toInner := instInnerTensor
    norm_sq_eq_re_inner := norm_sq_eq_reHom_inner
    conj_inner_symm := star_inner
    add_left := inner_add_left'
    smul_left := fun x y r => inner_smul_left' r x y }

/-- `⟪x, y⟫ = ∑ᵢ ⟪xᵢ, yᵢ⟫` for entries `X` with an inner product compatible with the flat
representation. -/
theorem inner_eq_sum_inner [NormedAddCommGroup X] [InnerProductSpace K X]
    [@HasFlatRepr.LawfulInner X Ks K nX _ _ _ _] (x y : Tensor X I) :
    inner K x y = ∑ i : I, inner K x[i] y[i] := by
  change x.dot y = _
  rw [dot_eq_sum_data, sum_fin_flat (I := I)]
  apply Fintype.sum_congr
  intro i
  rw [HasFlatRepr.LawfulInner.inner_eq_sum (Ks := Ks) (K := K) (nX := nX)]
  apply Fintype.sum_congr
  intro j
  simp only [getComp_getElem_eq_get]
  rfl

end NormedRCLike

/-- `⟪x, y⟫ = ∑ᵢ star xᵢ * yᵢ` for a tensor of `RCLike` scalars (e.g. `ℂ^[I]`). -/
theorem inner_eq_sum_star {𝕜 : Type} {𝕜s : Type} [RCLike 𝕜] [HasDefaultFlatRepr 𝕜 𝕜s]
    [ArrayType 𝕜s 𝕜] [TensorRingOps 𝕜s 𝕜] [LawfulTensorRingOps 𝕜s 𝕜]
    [HasFlatRepr.LawfulInner 𝕜 𝕜s] (x y : Tensor 𝕜 I) :
    inner 𝕜 x y = ∑ i : I, star x[i] * y[i] := by
  rw [inner_eq_sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

omit [HasDefaultFlatRepr K Ks] in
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

omit [HasDefaultFlatRepr K Ks] in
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

/-! ### `‖x‖ = √(∑ ‖xᵢ‖²)` and the Euclidean picture, for `X` with a compatible Mathlib inner
product (`Tensor X I` carries `instInnerProductSpaceRCLike`) -/

variable [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]
  [HasFlatRepr.LawfulAddGroupOps (nX := nX) X Ks] [HasFlatRepr.LawfulInner X Ks]

omit [HasFlatRepr.LawfulAddGroupOps X Ks] in
theorem norm_eq_sqrt_sum (xs : Tensor X I) : ‖xs‖ = Real.sqrt (∑ i : I, ‖xs[i]‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg xs), @norm_sq_eq_re_inner K, inner_eq_sum_inner, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (@norm_sq_eq_re_inner K _ _ _ _ xs[i]).symm

open IndexType in
/-- `Tensor X I` is the Euclidean space `ℓ²(Fin nI, X)`. -/
def euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X (Fin nI) where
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
    simp [toEuclidean, getElem_add]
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
      _ = (∑ i : Fin nI, ‖x[fromFin (I := I) i]‖ ^ 2) ^ (1 / 2 : ℝ) := by
        simp [toEuclidean]
      _ = √(∑ i : I, ‖x[i]‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]
        congr 1
        exact Equiv.sum_comp (IndexType.equivFin (I := I)).symm (fun i : I => ‖x[i]‖ ^ 2)

theorem dist_getElem_le_dist (i : I) (xs ys : Tensor X I) : dist xs[i] ys[i] ≤ dist xs ys := by
  classical
  rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_sum]
  simp only [getElem_sub]
  exact Real.le_sqrt_of_sq_le <|
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖xs[j] - ys[j]‖) (Finset.mem_univ i)

theorem continuous_getElem (i : I) : Continuous fun xs : Tensor X I ↦ xs[i] := by
  rw [Metric.continuous_iff]
  intro xs ε hε
  refine ⟨ε, hε, ?_⟩
  intro ys hys
  exact lt_of_le_of_lt (dist_getElem_le_dist (i := i) ys xs) hys

end NormedX


variable {J : Type*} {nJ} [IndexType J nJ]

open IndexType in
def matrixEquiv [CommRing K] [Star K] [AddCommGroup X] [Module K X]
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
    {Rs : Type} {R} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [IndexType I nI]
    [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]

variable {K : Type*} {nK} [IndexType K nK]

open Matrix

omit [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- Entry `i` of a tensor of scalars regrouped from its flat view. -/
private theorem getElem_ofFlat_scalar {I' : Type*} {n : Nat} [IndexType I' n]
    (T : Tensor R (Fin (n * 1))) (i : I') :
    (ofFlat (X := R) (I := I') T)[i] = T[(toFin i).1]'(by have := (toFin i).2; omega) :=
  rfl

omit [CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- Entry `i` of a tensor of scalars is entry `toFin i` of its flat view. -/
private theorem getElem_eq_getElem_flat_scalar {I' : Type*} {n : Nat} [IndexType I' n]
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
  rw [getElem_eq_getElem_flat_scalar A, getElem_eq_getElem_flat_scalar x]
  simp [IndexType.toFin_fromFin, Layout.colMajor, FinHTupleMap.colMajorMap,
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
  simp only [VMul.vmul, matMul]
  rw [getElem_ofFlat_scalar, TensorRingOps.get_tensorGemm']
  simp only [one_mul, zero_mul, add_zero]
  have hmem : (IndexType.toFin (I := I × K) (fromFin (I := I) i, fromFin (I := K) k)).1 ∈
      (rowMajorCast nI nK).rangeNat := by
    simpa [Nat.mul_one] using rowMajorCast_mem_toFin (I := I) (J := K) i k
  rw [dite_eq_left hmem, rowMajorCast_rangeNatInv_toFin (I := I) (J := K) i k hmem]
  apply Finset.sum_congr rfl
  intro j _
  rw [getElem_eq_getElem_flat_scalar A, getElem_eq_getElem_flat_scalar B]
  simp only [HTuple.getElem_leaf]
  congr 2
  · exact (rowMajorCast_left_offset (I := I) (J := J) i j).trans (Nat.mul_one _)
  · exact (rowMajorCast_right_offset (I := J) (J := K) j k).trans (Nat.mul_one _)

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
