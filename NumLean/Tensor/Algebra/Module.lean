module

public import NumLean.Tensor.Algebra.Ops
public import NumLean.Tensor.Algebra.ToRn
public import NumLean.Tensor.Algebra.Products
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Algebra.Module
public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Index.UntypedIndex
public import NumLean.Algebra.Bridge.Ring

/-!
# `Tensor X I` is a module

The exact-arithmetic laws of the entry-wise tensor operations of `Tensor/Algebra/Ops.lean`
(`getElem_zero`, `getElem_add`, `get_data_smul`, `flatEquiv_add`, …), the instances
`instLawfulModuleOps`, `instLawfulAxpy`, `instLawfulAddMonoidOps`, `instLawfulAddGroupOps`,
`instAddMonoid`, `instAddCommGroup`, `instModule` that `Ops.lean` lists, and the flat sum
formulas `dot_eq_sum_data`, `sum_fin_flat`, `dot_eq_sum_getComp`, and the laws `HasFlatRepr.smul_zero_of_flat`,
`neg_zero_of_flat`, `add_zero_of_flat`, `add_zero_right_of_flat`, `zero_add_of_flat`, `add_assoc_of_flat`: the
values of a flat representation obey the laws of the scalar operations, through the tensor on a one-point
index type.
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor


variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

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

`+`, `-`, `•`, `-·` and `0` on `Tensor X I` act entry-wise on the storage `data : Ks` (through
`Tensor.flat`, `Ops.lean`), so their laws hold for every `X` and need only the scalar ops of `K`: the lawful
instances below take `[RingOps K] [LawfulRingOps K]` (a NumLean scalar, or a Mathlib `CommRing`
through the Mathlib→Ops bridge) and nothing on `X`. -/

section ZeroData

variable [Zero K]

@[simp]
theorem get_data_zero (k : Nat) (hk : k < ArrayType.size (0 : Tensor X I).data) :
    ArrayType.get (0 : Tensor X I).data k hk = 0 := by
  simp [zero_def]

end ZeroData

section DataOps

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

@[simp]
theorem nsmul_eq_smul (n : Nat) (x : Tensor X I) :
    AddMonoidOps.nsmul n x = (n : K) • x := rfl

@[simp]
theorem zsmul_eq_smul (n : Int) (x : Tensor X I) :
    AddGroupOps.zsmul n x = (n : K) • x := rfl

section Lawful

variable [LawfulTensorRingOps Ks K]

@[simp]
theorem get_data_smul (a : K) (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size (a • x).data) :
    ArrayType.get (a • x).data k hk = a * ArrayType.get x.data k (lt_size_data_of x hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [smul_def, flat_ofFlat, getElem_tensorScal_id]

@[simp]
theorem flatEquiv_smul (a : K) (x : Tensor X I) : flatEquiv (a • x) = a • flatEquiv x := by
  funext k; simp

@[simp]
theorem getElem_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (k : K) (xs : Tensor X I) (i : I) :
    (k • xs)[i] = k • xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulSMul.getComp_smul]

section LawfulRing

variable [LawfulRingOps K]

section BridgeLaws

open scoped Bridge

@[simp]
theorem get_data_add (x y : Tensor X I) (k : Nat) (hk : k < ArrayType.size (x + y).data) :
    ArrayType.get (x + y).data k hk =
      ArrayType.get x.data k (lt_size_data_of x hk) +
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [add_def, flat_ofFlat, getElem_tensorAxpy_id, one_mul]

@[simp]
theorem get_data_sub (x y : Tensor X I) (k : Nat) (hk : k < ArrayType.size (x - y).data) :
    ArrayType.get (x - y).data k hk =
      ArrayType.get x.data k (lt_size_data_of x hk) -
        ArrayType.get y.data k (lt_size_data_of y hk) := by
  rw [get_data_eq_getElem_flat, get_data_eq_getElem_flat, get_data_eq_getElem_flat]
  simp only [sub_def, flat_ofFlat, getElem_tensorAxpy_id, neg_one_mul, sub_eq_add_neg]

@[simp]
theorem get_data_neg (x : Tensor X I) (k : Nat) (hk : k < ArrayType.size (-x).data) :
    ArrayType.get (-x).data k hk = -ArrayType.get x.data k (lt_size_data_of x hk) := by
  simp only [neg_def, get_data_smul, neg_one_mul]

@[simp]
theorem flatEquiv_add (x y : Tensor X I) : flatEquiv (x + y) = flatEquiv x + flatEquiv y := by
  funext k; simp

@[simp]
theorem flatEquiv_neg (x : Tensor X I) : flatEquiv (-x) = -flatEquiv x := by
  funext k; simp

@[simp]
theorem flatEquiv_sub (x y : Tensor X I) : flatEquiv (x - y) = flatEquiv x - flatEquiv y := by
  funext k; simp

instance instLawfulModuleOps : LawfulModuleOps K (Tensor X I) where
  mul_smul := by intros; apply data_ext; intros; simp [mul_assoc]
  one_smul := by intros; apply data_ext; intros; simp
  smul_zero := by intros; apply data_ext; intros; simp
  smul_add := by intros; apply data_ext; intros; simp [mul_add]
  add_smul := by intros; apply data_ext; intros; simp [add_mul]
  zero_smul := by intros; apply data_ext; intros; simp

@[simp]
theorem get_data_axpy (a : K) (x y : Tensor X I) (k : Nat)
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
    simp only [zsmul_eq_smul, get_data_smul, get_data_neg, Int.cast_negSucc, Int.ofNat_eq_natCast]
    push_cast
    ring
  neg_add_cancel := by intros; apply data_ext; intros; simp

end BridgeLaws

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

@[simp]
theorem getElem_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (xs : Tensor X I) (i : I) :
    (- xs)[i] = - xs[i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j h
  simp [HasFlatRepr.LawfulNeg.getComp_neg]

instance instAddMonoid : AddCommMonoid (Tensor X I) := Bridge.instAddCommMonoidOfOps

instance instAddCommGroup : AddCommGroup (Tensor X I) := Bridge.instAddCommGroupOfOps

section BridgeData

open scoped Bridge

@[simp]
theorem getElem_axpy [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks] (a : K) (xs ys : Tensor X I) (i : I) :
    (Axpy.axpy a xs ys)[i] = a • xs[i] + ys[i] := by
  rw [LawfulAxpy.axpy_eq, getElem_add, getElem_smul]

/-- The sesquilinear `dot` as a sum over the flat coordinates:
`⟪x, y⟫ = ∑ₖ star xₖ * yₖ`. -/
theorem dot_eq_sum_data (x y : Tensor X I) :
    x.dot (R := K) y =
      ∑ k : Fin (nI * nX), star (flatEquiv x k) * flatEquiv y k := by
  rw [dot, TensorRingOps.tensorDot_id_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flatEquiv_apply x k, flatEquiv_apply y k]

@[simp]
theorem axpy_zero [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks] (a : K) (x : Tensor X I) :
    Axpy.axpy a x (0 : Tensor X I) = a • x := by
  rw [LawfulAxpy.axpy_eq]; apply data_ext; intros; simp

@[simp]
theorem dot_zero_right (x : Tensor X I) : x.dot (R := K) (0 : Tensor X I) = 0 := by
  rw [dot_eq_sum_data]; simp

end BridgeData

end LawfulRing

end Lawful

end DataOps


variable [HasDefaultFlatRepr K Ks] in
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

open scoped Bridge in
variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] [LawfulRingOps K]
  [LawfulTensorRingOps Ks K] in
/-- `Tensor.dot` as a sum over the entries and their flat components. -/
theorem dot_eq_sum_getComp (x y : Tensor X I) :
    x.dot (R := K) y =
      ∑ i : I, ∑ j : Fin nX,
        star (HasFlatRepr.getComp (Ks := Ks) x[i] j.1 j.2) *
          HasFlatRepr.getComp (Ks := Ks) y[i] j.1 j.2 := by
  rw [Tensor.dot_eq_sum_data, Tensor.sum_fin_flat (I := I)]
  simp only [Tensor.flatEquiv_apply_get, Tensor.getComp_getElem_eq_get]

end NumLean.Tensor

namespace NumLean.HasFlatRepr

open Tensor

variable {X : Type*} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]
  [LawfulRingOps K] [LawfulTensorRingOps Ks K] [Zero X]

/-! ### The laws of the values of a flat representation

The values `0`, `+`, `-` and `•` of `X` act on the flat data like the scalar operations of `K` (the
`HasFlatRepr.Lawful*` classes), so `a • 0 = 0`, `-0 = 0`, `0 + 0 = 0`, `y + 0 = y`, `0 + y = y` and `+` is
associative. They are read off the tensor on a one-point index type, where the operations act on the flat
data (`Tensor.get_data_add`, …). -/

omit [Star K] in
private theorem neg_zero_scalar : -(0 : K) = 0 := by
  have := LawfulAddGroupOps.neg_add_cancel (0 : K)
  rwa [LawfulAddMonoidOps.add_zero] at this

theorem smul_zero_of_flat [SMul K X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) : a • (0 : X) = 0 := by
  have h : a • (0 : Tensor X Unit) = 0 := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_smul, Tensor.get_data_zero]
    exact LawfulSemiringOps.mul_zero a
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_smul, Tensor.getElem_zero] using this

theorem neg_zero_of_flat [Neg X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulNeg X Ks] :
    -(0 : X) = 0 := by
  have h : -(0 : Tensor X Unit) = 0 := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_neg, Tensor.get_data_zero]
    exact neg_zero_scalar
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_neg, Tensor.getElem_zero] using this

theorem add_zero_of_flat [Add X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks] :
    (0 : X) + 0 = 0 := by
  have h : (0 : Tensor X Unit) + 0 = 0 := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_add, Tensor.get_data_zero]
    exact LawfulAddMonoidOps.add_zero (0 : K)
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, Tensor.getElem_zero] using this

theorem add_zero_right_of_flat [Add X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks]
    (y : X) : y + 0 = y := by
  let t : Tensor X Unit := Tensor.ofFn fun _ => y
  have h : t + (0 : Tensor X Unit) = t := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_add, Tensor.get_data_zero]
    exact LawfulAddMonoidOps.add_zero _
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, Tensor.getElem_zero, t, Tensor.getElem_ofFn] using this

theorem zero_add_of_flat [Add X] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks]
    (y : X) : (0 : X) + y = y := by
  let t : Tensor X Unit := Tensor.ofFn fun _ => y
  have h : (0 : Tensor X Unit) + t = t := by
    apply Tensor.data_ext
    intro k hk
    rw [Tensor.get_data_add, Tensor.get_data_zero]
    exact LawfulAddMonoidOps.zero_add _
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, Tensor.getElem_zero, t, Tensor.getElem_ofFn] using this

omit [Zero X] in
theorem add_assoc_of_flat [Add X] [HasFlatRepr.LawfulAdd X Ks] (a b c : X) :
    a + b + c = a + (b + c) := by
  let ta : Tensor X Unit := Tensor.ofFn fun _ => a
  let tb : Tensor X Unit := Tensor.ofFn fun _ => b
  let tc : Tensor X Unit := Tensor.ofFn fun _ => c
  have h : ta + tb + tc = ta + (tb + tc) := by
    apply Tensor.data_ext
    intro k hk
    simp only [Tensor.get_data_add]
    exact LawfulAddMonoidOps.add_assoc _ _ _
  have := congrArg (fun t : Tensor X Unit => t[()]) h
  simpa only [Tensor.getElem_add, ta, tb, tc, Tensor.getElem_ofFn] using this

end NumLean.HasFlatRepr
