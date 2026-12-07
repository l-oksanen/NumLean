/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Algebra.Field
public import NumLean.Algebra.Bridge.Field
public import NumLean.Algebra.Module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Laws of `HasFlatRepr` for the arithmetic of components

The classes `HasFlatRepr.LawfulZero`, `LawfulOne`, `LawfulOfNat`, `LawfulNeg`, `LawfulAdd`,
`LawfulSub`, `LawfulMul`, `LawfulInv`, `LawfulDiv`, `LawfulSMul`, `LawfulAddMonoidOps`,
`LawfulAddGroupOps`, `LawfulPowNat`, `LawfulPowInt`, `LawfulStar` and `LawfulInner`: the
operations of `X` act componentwise through `getComp`. The laws hold for exact scalars, not for
floats in general, so they are separate from the class `HasFlatRepr` of
`NumLean/Storage/HasFlatRepr.lean`. The instances at a scalar `R` (`HasFlatRepr R Rs 1`) follow
the classes. From the classes, the values of `X` obey the laws of the scalar operations:
`smul_zero_of_flat`, `neg_zero_of_flat`, `add_zero_of_flat`, `add_zero_right_of_flat`,
`zero_add_of_flat` and `add_assoc_of_flat`.
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

class LawfulZero (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Zero X] [Zero K] : Prop where
  getComp_zero (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (0 : X) i h = 0

class LawfulOne (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [One X] [One K] : Prop where
  getComp_one (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (1 : X) i h = 1

class LawfulOfNat (X : Type u) (Ks : Type v) {K : Type w} (m : Nat) {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [OfNat X m] [OfNat K m] : Prop where
  getComp_ofNat (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (OfNat.ofNat m : X) i h = (OfNat.ofNat m : K)

class LawfulNeg (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Neg X] [Neg K] : Prop where
  getComp_neg (x : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (-x) i h = -getComp (Ks := Ks) (K := K) x i h

class LawfulAdd (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Add X] [Add K] : Prop where
  getComp_add (x y : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (x + y) i h =
      getComp (Ks := Ks) (K := K) x i h + getComp (Ks := Ks) (K := K) y i h

class LawfulSub (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Sub X] [Sub K] : Prop where
  getComp_sub (x y : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (x - y) i h =
      getComp (Ks := Ks) (K := K) x i h - getComp (Ks := Ks) (K := K) y i h

class LawfulMul (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Mul X] [Mul K] : Prop where
  getComp_mul (x y : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (x * y) i h =
      getComp (Ks := Ks) (K := K) x i h * getComp (Ks := Ks) (K := K) y i h

class LawfulInv (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Inv X] [Inv K] : Prop where
  getComp_inv (x : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) x⁻¹ i h = (getComp (Ks := Ks) (K := K) x i h)⁻¹

class LawfulDiv (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Div X] [Div K] : Prop where
  getComp_div (x y : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (x / y) i h =
      getComp (Ks := Ks) (K := K) x i h / getComp (Ks := Ks) (K := K) y i h

class LawfulSMul (R : Type u) (X : Type v) (Ks : Type w) {K : Type z} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [SMul R X] [SMul R K] : Prop where
  getComp_smul (a : R) (x : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (a • x) i h = a • getComp (Ks := Ks) (K := K) x i h

class LawfulAddMonoidOps (X : Type v) (Ks : Type w) {K : Type z}
    {nX : Nat} [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [RingOps K] [AddMonoidOps X] [SMul K X] : Prop extends
    LawfulZero X Ks, LawfulAdd X Ks, LawfulSMul K X Ks

class LawfulAddGroupOps (X : Type v) (Ks : Type w) {K : Type z}
    {nX : Nat} [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [RingOps K] [AddGroupOps X] [SMul K X] : Prop
    extends LawfulAddMonoidOps X Ks, LawfulSub X Ks, LawfulNeg X Ks

class LawfulPowNat (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [NatPow X] [NatPow K] : Prop where
  getComp_pow_nat (x : X) (m : Nat) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (x ^ m) i h = getComp (Ks := Ks) (K := K) x i h ^ m

class LawfulPowInt (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Pow X Int] [Pow K Int] : Prop where
  getComp_pow_int (x : X) (m : Int) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (x ^ m) i h = getComp (Ks := Ks) (K := K) x i h ^ m

class LawfulStar (X : Type u) (Ks : Type v) {K : Type w} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [Star X] [Star K] : Prop where
  getComp_star (x : X) (i : Nat) (h : i < nX) :
    getComp (Ks := Ks) (K := K) (star x) i h = star (getComp (Ks := Ks) (K := K) x i h)

open ComplexConjugate in
class LawfulInner (X : Type v) (Ks : Type w) {K : Type z} {nX : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [RCLike K] [Inner K X] : Prop where
  inner_eq_sum (x y : X) :
    Inner.inner K x y
    =
    ∑ i : Fin nX, conj (getComp (Ks := Ks) (K := K) x i.1 i.2) *
                  getComp (Ks := Ks) (K := K) y i.1 i.2

section ScalarInstances

variable {R : Type u} {Rs : Type v} [ArrayType Rs R]

instance [Zero R] : LawfulZero R Rs where
  getComp_zero := by intros; rfl

instance [One R] : LawfulOne R Rs where
  getComp_one := by intros; rfl

instance (m : Nat) [OfNat R m] : LawfulOfNat R Rs m where
  getComp_ofNat := by intros; rfl

instance [Neg R] : LawfulNeg R Rs where
  getComp_neg := by intros; rfl

instance [Add R] : LawfulAdd R Rs where
  getComp_add := by intros; rfl

instance [Sub R] : LawfulSub R Rs where
  getComp_sub := by intros; rfl

instance [Mul R] : LawfulMul R Rs where
  getComp_mul := by intros; rfl

instance [Inv R] : LawfulInv R Rs where
  getComp_inv := by intros; rfl

instance [Div R] : LawfulDiv R Rs where
  getComp_div := by intros; rfl

instance {S : Type w} [SMul S R] : LawfulSMul S R Rs where
  getComp_smul := by intros; rfl

instance [RingOps R] : LawfulAddMonoidOps R Rs where

instance [RingOps R] : LawfulAddGroupOps R Rs where

instance [NatPow R] : LawfulPowNat R Rs where
  getComp_pow_nat := by intros; rfl

instance [Pow R Int] : LawfulPowInt R Rs where
  getComp_pow_int := by intros; rfl

instance [Star R] : LawfulStar R Rs where
  getComp_star := by intros; rfl

instance [RCLike R] : LawfulInner R Rs where
  inner_eq_sum := by intros; simp[inner,getComp,mul_comm]

end ScalarInstances

section FlatLaws

/-! ### Laws of the values of a flat representation

The values `0`, `+`, `-` and `•` of `X` act on the components like the scalar operations of `K` (the
`Lawful*` classes above), so `a • 0 = 0`, `-0 = 0`, `0 + 0 = 0`, `y + 0 = y`, `0 + y = y` and `+` is
associative in `X`. Each is read off the components (`HasFlatRepr.ext`). -/

variable {K : Type} [RingOps K] [LawfulRingOps K]

private theorem neg_zero_scalar : -(0 : K) = 0 := by
  have := NumLean.LawfulAddGroupOps.neg_add_cancel (0 : K)
  rwa [NumLean.LawfulAddMonoidOps.add_zero] at this

/- Each law takes `[HasDefaultFlatRepr X Ks]` in its own signature: the proofs do not use it, but
its `Ks` is an `outParam` (it is not one in `HasFlatRepr`), so it determines `Ks` where a law is
applied. As a section variable it would be reported as unused. -/
variable {X : Type u} {Ks : Type} {nX : Nat} [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- `a • 0 = 0` in `X`, from the components. -/
theorem smul_zero_of_flat [HasDefaultFlatRepr X Ks] [Zero X] [SMul K X] [LawfulZero X Ks]
    [LawfulSMul K X Ks] (a : K) : a • (0 : X) = 0 :=
  HasFlatRepr.ext (Ks := Ks) _ _ fun i hi => by
    rw [LawfulSMul.getComp_smul, LawfulZero.getComp_zero]
    exact NumLean.LawfulSemiringOps.mul_zero a

/-- `-0 = 0` in `X`, from the components. -/
theorem neg_zero_of_flat [HasDefaultFlatRepr X Ks] [Zero X] [Neg X] [LawfulZero X Ks]
    [LawfulNeg X Ks] : -(0 : X) = 0 :=
  HasFlatRepr.ext (Ks := Ks) _ _ fun i hi => by
    rw [LawfulNeg.getComp_neg, LawfulZero.getComp_zero]
    exact neg_zero_scalar

/-- `0 + 0 = 0` in `X`, from the components. -/
theorem add_zero_of_flat [HasDefaultFlatRepr X Ks] [Zero X] [Add X] [LawfulZero X Ks]
    [LawfulAdd X Ks] : (0 : X) + 0 = 0 :=
  HasFlatRepr.ext (Ks := Ks) _ _ fun i hi => by
    rw [LawfulAdd.getComp_add, LawfulZero.getComp_zero]
    exact NumLean.LawfulAddMonoidOps.add_zero (0 : K)

/-- `y + 0 = y` in `X`, from the components. -/
theorem add_zero_right_of_flat [HasDefaultFlatRepr X Ks] [Zero X] [Add X] [LawfulZero X Ks]
    [LawfulAdd X Ks] (y : X) : y + 0 = y :=
  HasFlatRepr.ext (Ks := Ks) _ _ fun i hi => by
    rw [LawfulAdd.getComp_add, LawfulZero.getComp_zero]
    exact NumLean.LawfulAddMonoidOps.add_zero _

/-- `0 + y = y` in `X`, from the components. -/
theorem zero_add_of_flat [HasDefaultFlatRepr X Ks] [Zero X] [Add X] [LawfulZero X Ks]
    [LawfulAdd X Ks] (y : X) : (0 : X) + y = y :=
  HasFlatRepr.ext (Ks := Ks) _ _ fun i hi => by
    rw [LawfulAdd.getComp_add, LawfulZero.getComp_zero]
    exact NumLean.LawfulAddMonoidOps.zero_add _

/-- `+` is associative in `X`, from the components. -/
theorem add_assoc_of_flat [HasDefaultFlatRepr X Ks] [Add X] [LawfulAdd X Ks] (a b c : X) :
    a + b + c = a + (b + c) :=
  HasFlatRepr.ext (Ks := Ks) _ _ fun i hi => by
    simp only [LawfulAdd.getComp_add]
    exact NumLean.LawfulAddMonoidOps.add_assoc _ _ _

end FlatLaws

end HasFlatRepr

end NumLean
