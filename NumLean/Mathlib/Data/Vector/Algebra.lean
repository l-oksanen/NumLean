/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Module.Pi

/-!
# Pointwise algebra on `Vector α n`

`Vector α n` carries the pointwise operations: `One`, `Mul` (core's `Vector.instMul`, made an
instance here), `npow`, and the algebraic structures `Semigroup`, `Monoid`, `AddCommMonoid`,
`AddCommGroup`, `Module`, `Semiring`, `CommSemiring`, `Ring`. They are transferred along the
injective map `Vector.toFn : Vector α n → Fin n → α`, so the compiled operations are the pointwise
functions of `Vector`.

* `Vector.getElem_mul`, `Vector.getElem_instOne`, `Vector.getElem_npow`: entries of the operations.
* `Vector.toFn` with `toFn_injective` and the lemmas `toFn_zero`, `toFn_one`, `toFn_add`,
  `toFn_mul`, `toFn_neg`, `toFn_sub`, `toFn_smul`, `toFn_npow`, `toFn_natCast`, `toFn_intCast`.
* `Vector.toFnAddMonoidHom`: `toFn` as an additive monoid homomorphism.
-/

@[expose] public section

namespace Vector

variable {α : Type u} {R : Type v} {n : Nat}

instance [One α] : One (Vector α n) where
  one := Vector.replicate n 1

attribute [instance] Vector.instMul

attribute [simp] Vector.getElem_mul

@[simp] theorem getElem_instOne [One α] (i : Nat) (h : i < n) :
    (1 : Vector α n)[i] = 1 := by
  change (Vector.replicate n 1)[i] = 1
  exact Vector.getElem_replicate h

/-- Pointwise natural powers. -/
def npow [Pow α Nat] (k : Nat) (x : Vector α n) : Vector α n :=
  x.map fun a => a ^ k

@[simp]
theorem getElem_npow [Pow α Nat] (k : Nat) (x : Vector α n) (i : Nat) (hi : i < n) :
    (x.npow k)[i] = x[i] ^ k :=
  getElem_map _ _

/-- A vector as a function on `Fin n`: the injective map along which the pointwise algebra is
transferred. -/
def toFn (x : Vector α n) : Fin n → α := fun i => x[i]

theorem toFn_injective : Function.Injective (toFn : Vector α n → Fin n → α) :=
  fun _ _ h => Vector.ext fun i hi => congrFun h ⟨i, hi⟩

@[simp] theorem toFn_zero [Zero α] : toFn (0 : Vector α n) = 0 := funext fun _ => by simp [toFn]

@[simp] theorem toFn_one [One α] : toFn (1 : Vector α n) = 1 := funext fun _ => by simp [toFn]

@[simp] theorem toFn_add [Add α] (x y : Vector α n) : toFn (x + y) = toFn x + toFn y :=
  funext fun _ => by simp [toFn]

@[simp] theorem toFn_mul [Mul α] (x y : Vector α n) : toFn (x * y) = toFn x * toFn y :=
  funext fun _ => by simp [toFn]

@[simp] theorem toFn_neg [Neg α] (x : Vector α n) : toFn (-x) = -toFn x :=
  funext fun _ => by simp [toFn]

@[simp] theorem toFn_sub [Sub α] (x y : Vector α n) : toFn (x - y) = toFn x - toFn y :=
  funext fun _ => by simp [toFn]

@[simp] theorem toFn_smul [SMul R α] (c : R) (x : Vector α n) : toFn (c • x) = c • toFn x :=
  funext fun _ => by simp [toFn]

@[simp] theorem toFn_npow [Pow α Nat] (k : Nat) (x : Vector α n) :
    toFn (x.npow k) = toFn x ^ k :=
  funext fun _ => by simp [toFn]

section Transfer

/-! The pointwise algebra is transferred along the injective map `Vector.toFn`, with the
operations of `Vector` as the data, so the compiled `+`, `*`, `•`, `npow` and casts are the
pointwise functions. The casts are `Nat.unaryCast` and `Int.castDef`. -/

local instance instPowNat [Pow α Nat] : Pow (Vector α n) Nat := ⟨fun x k => x.npow k⟩

local instance instNatCast [Semiring α] : NatCast (Vector α n) := ⟨Nat.unaryCast⟩

local instance instIntCast [Ring α] : IntCast (Vector α n) := ⟨Int.castDef⟩

theorem toFn_natCast [Semiring α] (k : Nat) :
    toFn (k : Vector α n) = (k : Fin n → α) := by
  induction k with
  | zero =>
      have h : ((0 : Nat) : Vector α n) = 0 := rfl
      rw [h, toFn_zero]
      simp
  | succ k ih =>
      have h : ((k + 1 : Nat) : Vector α n) = (k : Vector α n) + 1 := rfl
      rw [h, toFn_add, toFn_one, ih]
      simp

theorem toFn_intCast [Ring α] (k : Int) :
    toFn (k : Vector α n) = (k : Fin n → α) := by
  cases k with
  | ofNat k =>
      have h : ((Int.ofNat k : Int) : Vector α n) = (k : Vector α n) := rfl
      rw [h, toFn_natCast]
      simp
  | negSucc k =>
      have h : ((Int.negSucc k : Int) : Vector α n) = -((k + 1 : Nat) : Vector α n) := rfl
      rw [h, toFn_neg, toFn_natCast]
      simp

instance instNumLeanSemigroup [Semigroup α] : Semigroup (Vector α n) :=
  Function.Injective.semigroup (toFn (α := α) (n := n)) toFn_injective toFn_mul

instance instNumLeanCommSemigroup [CommSemigroup α] : CommSemigroup (Vector α n) :=
  Function.Injective.commSemigroup (toFn (α := α) (n := n)) toFn_injective toFn_mul

instance instNumLeanMonoid [Monoid α] : Monoid (Vector α n) :=
  Function.Injective.monoid (toFn (α := α) (n := n)) toFn_injective toFn_one
    toFn_mul fun x k => toFn_npow k x

instance instNumLeanCommMonoid [CommMonoid α] : CommMonoid (Vector α n) :=
  Function.Injective.commMonoid (toFn (α := α) (n := n)) toFn_injective toFn_one
    toFn_mul fun x k => toFn_npow k x

instance instNumLeanAddCommMonoid [AddCommMonoid α] : AddCommMonoid (Vector α n) :=
  Function.Injective.addCommMonoid (toFn (α := α) (n := n)) toFn_injective toFn_zero toFn_add
    fun x k => toFn_smul k x

/-- `toFn` as an additive monoid homomorphism. -/
def toFnAddMonoidHom [AddCommMonoid α] : Vector α n →+ (Fin n → α) where
  toFun := toFn
  map_zero' := toFn_zero
  map_add' := toFn_add

instance instNumLeanAddCommGroup [AddCommGroup α] : AddCommGroup (Vector α n) :=
  Function.Injective.addCommGroup (toFn (α := α) (n := n)) toFn_injective toFn_zero toFn_add
    toFn_neg toFn_sub (fun x k => toFn_smul k x) fun x k => toFn_smul k x

instance instNumLeanModule [Semiring R] [AddCommMonoid α] [Module R α] : Module R (Vector α n) :=
  Function.Injective.module R (toFnAddMonoidHom (α := α) (n := n)) toFn_injective
    fun c x => toFn_smul c x

instance instNumLeanSemiring [Semiring α] : Semiring (Vector α n) :=
  Function.Injective.semiring (toFn (α := α) (n := n)) toFn_injective toFn_zero toFn_one toFn_add
    toFn_mul (fun k x => toFn_smul k x) (fun x k => toFn_npow k x) toFn_natCast

instance instNumLeanCommSemiring [CommSemiring α] : CommSemiring (Vector α n) :=
  Function.Injective.commSemiring (toFn (α := α) (n := n)) toFn_injective toFn_zero toFn_one
    toFn_add toFn_mul (fun k x => toFn_smul k x) (fun x k => toFn_npow k x) toFn_natCast

instance instNumLeanRing [Ring α] : Ring (Vector α n) :=
  Function.Injective.ring (toFn (α := α) (n := n)) toFn_injective toFn_zero toFn_one toFn_add
    toFn_mul toFn_neg toFn_sub (fun k x => toFn_smul k x) (fun k x => toFn_smul k x)
    (fun x k => toFn_npow k x) toFn_natCast toFn_intCast

end Transfer

end Vector
