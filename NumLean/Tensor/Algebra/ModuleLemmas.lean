/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.OpsLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Tensor.LinAlg
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Algebra.Module
public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Index.UntypedIndex
public import NumLean.Algebra.Bridge.Ring

/-!
# Lemmas of the tensor module

The exact-arithmetic laws of the entry-wise tensor operations of `Tensor/Algebra/Ops.lean`, in the
namespace `Tensor.Lemmas` (`getElem_zero`, `getElem_add`, `get_data_smul`, `flatEquiv_add`, …), the
law instances `instLawfulModuleOps`, `instLawfulAxpy`, `instLawfulAddMonoidOps`,
`instLawfulAddGroupOps` (classes of laws, so they live with the lemmas they rest on), and the flat sum
formulas `dot_eq_sum_data`, `sum_fin_flat`. The data instances `AddCommMonoid`, `AddCommGroup` and
`Module` are declared in `Tensor/Algebra/Module.lean`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

@[simp]
theorem Lemmas.getElem_zero [Zero K] [Zero X] [HasFlatRepr.LawfulZero X Ks] (i : I) :
    (0 : Tensor X I)[i] = 0 := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  conv_lhs => simp only [getComp_getElem_eq_get]; simp [Zero.zero, OfNat.ofNat]
  simp [HasFlatRepr.LawfulZero.getComp_zero]
  rfl

@[simp]
theorem Lemmas.getElem_one [One K] [One X] [HasFlatRepr.LawfulOne X Ks] (i : I) :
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

section ZeroData

variable [Zero K]

@[simp]
theorem Lemmas.get_data_zero (k : Nat) (hk : k < ArrayType.size (0 : Tensor X I).data) :
    ArrayType.get (0 : Tensor X I).data k hk = 0 := by
  simp [zero_def]

end ZeroData

section DataOps

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

@[simp]
theorem Lemmas.nsmul_eq_smul (n : Nat) (x : Tensor X I) :
    AddMonoidOps.nsmul n x = (n : K) • x := rfl

@[simp]
theorem Lemmas.zsmul_eq_smul (n : Int) (x : Tensor X I) :
    AddGroupOps.zsmul n x = (n : K) • x := rfl

section Lawful

variable [LawfulTensorRingOps Ks K]

@[simp]
theorem Lemmas.get_data_smul (a : K) (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size (a • x).data) :
    ArrayType.get (a • x).data k hk = a * ArrayType.get x.data k (lt_size_data_of x hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [smul_def, flat_ofFlat, getElem_tensorScal_id]

@[simp]
theorem Lemmas.flatEquiv_smul (a : K) (x : Tensor X I) : flatEquiv (a • x) = a • flatEquiv x := by
  funext k; simp

@[simp]
theorem Lemmas.getElem_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (k : K) (xs : Tensor X I) (i : I) :
    (k • xs)[i] = k • xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulSMul.getComp_smul]

section LawfulRing

variable [LawfulRingOps K]

section BridgeLaws

open scoped Bridge

@[simp]
theorem Lemmas.get_data_add (x y : Tensor X I) (k : Nat) (hk : k < ArrayType.size (x + y).data) :
    ArrayType.get (x + y).data k hk =
      ArrayType.get x.data k (lt_size_data_of x hk) +
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [add_def, flat_ofFlat, getElem_tensorAxpy_id, one_mul]

@[simp]
theorem Lemmas.get_data_sub (x y : Tensor X I) (k : Nat) (hk : k < ArrayType.size (x - y).data) :
    ArrayType.get (x - y).data k hk =
      ArrayType.get x.data k (lt_size_data_of x hk) -
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [sub_def, flat_ofFlat, getElem_tensorAxpy_id, neg_one_mul, sub_eq_add_neg]

@[simp]
theorem Lemmas.get_data_neg (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size (-x).data) :
    ArrayType.get (-x).data k hk = -ArrayType.get x.data k (lt_size_data_of x hk) := by
  simp only [neg_def, get_data_smul, neg_one_mul]

@[simp]
theorem Lemmas.flatEquiv_add (x y : Tensor X I) : flatEquiv (x + y) = flatEquiv x + flatEquiv y := by
  funext k; simp

@[simp]
theorem Lemmas.flatEquiv_neg (x : Tensor X I) : flatEquiv (-x) = -flatEquiv x := by
  funext k; simp

@[simp]
theorem Lemmas.flatEquiv_sub (x y : Tensor X I) : flatEquiv (x - y) = flatEquiv x - flatEquiv y := by
  funext k; simp

instance instLawfulModuleOps : LawfulModuleOps K (Tensor X I) where
  mul_smul := by intros; apply data_ext; intros; simp [mul_assoc]
  one_smul := by intros; apply data_ext; intros; simp
  smul_zero := by intros; apply data_ext; intros; simp
  smul_add := by intros; apply data_ext; intros; simp [mul_add]
  add_smul := by intros; apply data_ext; intros; simp [add_mul]
  zero_smul := by intros; apply data_ext; intros; simp

@[simp]
theorem Lemmas.get_data_axpy (a : K) (x y : Tensor X I) (k : Nat)
    (hk : k < ArrayType.size (Axpy.axpy a x y).data) :
    ArrayType.get (Axpy.axpy a x y).data k hk =
      a * ArrayType.get x.data k (lt_size_data_of x hk) +
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [axpy_def, flat_ofFlat, getElem_tensorAxpy_id, add_comm]

/-- The fused tensor `axpy` computes `a • x + y`; no hypothesis on `X` (entry-wise on the flat
data, like the other `DataOps` laws). -/
instance instLawfulAxpy : LawfulAxpy K (Tensor X I) where
  axpy_eq a x y := by apply data_ext; intros; simp

instance instLawfulAddMonoidOps :
    @LawfulAddMonoidOps (Tensor X I) instAddMonoidOps where
  add_assoc := by intros; apply data_ext; intros; simp [add_assoc]
  zero_add := by intros; apply data_ext; intros; simp
  add_zero := by intros; apply data_ext; intros; simp
  nsmul_zero := by intros; apply data_ext; intros; simp
  nsmul_succ := by intros; apply data_ext; intros; simp [add_mul]
  add_comm := by intros; apply data_ext; intros; simp [add_comm]

instance instLawfulAddGroupOps :
    @LawfulAddGroupOps (Tensor X I) instAddGroupOps where
  sub_eq_add_neg := by intros; apply data_ext; intros; simp [sub_eq_add_neg]
  zsmul_zero := by intros; apply data_ext; intros; simp
  zsmul_succ := by intros; apply data_ext; intros; simp [add_mul]
  zsmul_neg := by
    intros; apply data_ext; intros
    simp only [Lemmas.zsmul_eq_smul, get_data_smul, get_data_neg, Int.cast_negSucc, Int.ofNat_eq_natCast]
    push_cast
    ring
  neg_add_cancel := by intros; apply data_ext; intros; simp

end BridgeLaws

@[simp]
theorem Lemmas.getElem_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (xs ys : Tensor X I) (i : I) :
    (xs + ys)[i] = xs[i] + ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulAdd.getComp_add]

@[simp]
theorem Lemmas.getElem_sub [Sub X] [HasFlatRepr.LawfulSub X Ks] (xs ys : Tensor X I) (i : I) :
    (xs - ys)[i] = xs[i] - ys[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulSub.getComp_sub]

@[simp]
theorem Lemmas.getElem_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (xs : Tensor X I) (i : I) :
    (- xs)[i] = - xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulNeg.getComp_neg]

section BridgeData

open scoped Bridge

@[simp]
theorem Lemmas.getElem_axpy [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks] (a : K) (xs ys : Tensor X I) (i : I) :
    (Axpy.axpy a xs ys)[i] = a • xs[i] + ys[i] := by
  rw [LawfulAxpy.axpy_eq, getElem_add, getElem_smul]

/-- The sesquilinear `dot` as a sum over the flat coordinates:
`⟪x, y⟫ = ∑ₖ star xₖ * yₖ`. -/
theorem Lemmas.dot_eq_sum_data (x y : Tensor X I) :
    x.dot (R := K) y =
      ∑ k : Fin (nI * nX), star (flatEquiv x k) * flatEquiv y k := by
  rw [dot, TensorRingOps.tensorDot_id_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flatEquiv_apply x k, flatEquiv_apply y k]

@[simp]
theorem Lemmas.axpy_zero [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks] (a : K) (x : Tensor X I) :
    Axpy.axpy a x (0 : Tensor X I) = a • x := by
  rw [LawfulAxpy.axpy_eq]; apply data_ext; intros; simp

@[simp]
theorem Lemmas.dot_zero_right (x : Tensor X I) : x.dot (R := K) (0 : Tensor X I) = 0 := by
  rw [dot_eq_sum_data]; simp

end BridgeData

end LawfulRing

end Lawful

end DataOps

open IndexType in
/-- A sum over the flat data `Fin (nI * nX)`, reindexed by the tensor index and the component. -/
theorem Lemmas.sum_fin_flat [Fintype I] {M : Type*} [AddCommMonoid M] (g : Fin (nI * nX) → M) :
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

open scoped Bridge in
variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] [LawfulRingOps K]
  [LawfulTensorRingOps Ks K] in
/-- `Tensor.dot` as a sum over the entries and their flat components. -/
theorem Lemmas.dot_eq_sum_getComp [Fintype I] (x y : Tensor X I) :
    x.dot (R := K) y =
      ∑ i : I, ∑ j : Fin nX,
        star (HasFlatRepr.getComp (Ks := Ks) x[i] j.1 j.2) *
          HasFlatRepr.getComp (Ks := Ks) y[i] j.1 j.2 := by
  rw [dot_eq_sum_data, sum_fin_flat (I := I)]
  simp only [flatEquiv_apply_get, getComp_getElem_eq_get]

end NumLean.Tensor
