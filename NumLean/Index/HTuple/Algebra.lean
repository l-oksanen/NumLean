/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple
public import NumLean.Index.HTupleLemmas
public import NumLean.Index.HTuple.Notation
public import NumLean.Index.Order

/-!
# Operations and algebra of `HTuple`

## Operations on `HTuple`

Pointwise `zero`, `one`, `add`, `mul`, `neg`, `sub`, `smul`, `basis`, `basisTuple` with their
instances and `simp` lemmas. They serve `HTuple` in `NumLean/Index/HTuple.lean`; the operations
across refined profiles are in `NumLean/Index/HTuple/Refines.lean`.

## Algebra of `HTuple`

`ext`, the algebraic instances (semiring, module, casts, ...) of `HTuple α p` and the dot product as
a sum over the leaves. It serves `HTuple` in `NumLean/Index/HTuple.lean`; the module structure
across refined profiles is in `NumLean/Index/HTuple/Refines.lean`.

The theorems that the definitions and instances do not need are in `Index/HTuple/AlgebraLemmas.lean`.
-/

@[expose] public section

namespace NumLean

namespace HTuple

variable {α : Type u}

/-- Pointwise zero tuple. -/
def zero [Zero α] : {p : Profile} → HTuple α p
  | .unit => .unit
  | .leaf => .leaf 0
  | .prod _ _ => .prod zero zero

/-- Pointwise one tuple. -/
def one [One α] : {p : Profile} → HTuple α p
  | .unit => .unit
  | .leaf => .leaf 1
  | .prod _ _ => .prod one one

/-- Pointwise addition of hierarchical tuples. -/
@[inline, specialize] def add [Add α] {p : Profile}
    (x y : HTuple α p) : HTuple α p :=
  map₂ (· + ·) x y

/-- Pointwise multiplication of hierarchical tuples. -/
@[inline, specialize] def mul [Mul α] {p : Profile}
    (x y : HTuple α p) : HTuple α p :=
  map₂ (· * ·) x y

/-- Pointwise negation of hierarchical tuples. -/
@[inline, specialize] def neg [Neg α] {p : Profile}
    (x : HTuple α p) : HTuple α p :=
  map (- ·) x

/-- Pointwise subtraction of hierarchical tuples. -/
@[inline, specialize] def sub [Sub α] {p : Profile}
    (x y : HTuple α p) : HTuple α p :=
  map₂ (· - ·) x y

/-- Pointwise scalar multiplication of hierarchical tuples. -/
@[inline, specialize] def smul {R : Type u} {α : Type v} [SMul R α] (r : R) {p : Profile}
    (x : HTuple α p) : HTuple α p :=
  map (r • ·) x

instance [Zero α] {p : Profile} : Zero (HTuple α p) where
  zero := zero

instance [One α] {p : Profile} : One (HTuple α p) where
  one := one

instance [Add α] {p : Profile} : Add (HTuple α p) where
  add := add

instance [Mul α] {p : Profile} : Mul (HTuple α p) where
  mul := mul

instance [Neg α] {p : Profile} : Neg (HTuple α p) where
  neg := neg

instance [Sub α] {p : Profile} : Sub (HTuple α p) where
  sub := sub

instance (priority := low) {R : Type u} {α : Type v} [SMul R α] {p : Profile} : SMul R (HTuple α p) where
  smul r x := smul r x

/-- The basis tuple whose selected leaf is `1` and all other leaves are `0`. -/
def basis [Zero α] [One α] : {p : Profile} → Index p → HTuple α p
  | .unit, i => nomatch i
  | .leaf, .leaf => .leaf 1
  | .prod _ _, .left i => .prod (basis i) 0
  | .prod _ _, .right i => .prod 0 (basis i)

/-- All basis tuples for a profile, arranged with the same profile. -/
def basisTuple [Zero α] [One α] : (p : Profile) → HTuple (HTuple α p) p
  | .unit => .unit
  | .leaf => .leaf (.leaf 1)
  | .prod left right =>
      .prod
        (map (fun x => HTuple.prod x (0 : HTuple α right)) (basisTuple left))
        (map (fun x => HTuple.prod (0 : HTuple α left) x) (basisTuple right))

@[simp]
theorem Lemmas.zero_unit [Zero α] : (0 : HTuple α .unit) = .unit := rfl

open NumLean.HTuple.Lemmas

@[simp]
theorem Lemmas.zero_leaf [Zero α] : (0 : HTuple α .leaf) = .leaf 0 := rfl

@[simp]
theorem Lemmas.zero_prod [Zero α] {p q : Profile} :
    (0 : HTuple α (.prod p q)) = .prod (0 : HTuple α p) (0 : HTuple α q) := rfl

@[simp]
theorem Lemmas.one_unit [One α] : (1 : HTuple α .unit) = .unit := rfl

@[simp]
theorem Lemmas.one_leaf [One α] : (1 : HTuple α .leaf) = .leaf 1 := rfl

@[simp]
theorem Lemmas.one_prod [One α] {p q : Profile} :
    (1 : HTuple α (.prod p q)) = .prod (1 : HTuple α p) (1 : HTuple α q) := rfl

@[simp]
theorem Lemmas.add_leaf [Add α] (x y : α) :
    (.leaf x : HTuple α .leaf) + .leaf y = .leaf (x + y) := rfl

@[simp]
theorem Lemmas.add_prod [Add α] {p q : Profile}
    (x₀ y₀ : HTuple α p) (x₁ y₁ : HTuple α q) :
    (.prod x₀ x₁ : HTuple α (.prod p q)) + .prod y₀ y₁ = .prod (x₀ + y₀) (x₁ + y₁) := rfl

@[simp]
theorem Lemmas.mul_leaf [Mul α] (x y : α) :
    (.leaf x : HTuple α .leaf) * .leaf y = .leaf (x * y) := rfl

@[simp]
theorem Lemmas.mul_prod [Mul α] {p q : Profile}
    (x₀ y₀ : HTuple α p) (x₁ y₁ : HTuple α q) :
    (.prod x₀ x₁ : HTuple α (.prod p q)) * .prod y₀ y₁ = .prod (x₀ * y₀) (x₁ * y₁) := rfl

@[simp]
theorem Lemmas.neg_leaf [Neg α] (x : α) :
    -(.leaf x : HTuple α .leaf) = .leaf (-x) := rfl

@[simp]
theorem Lemmas.neg_prod [Neg α] {p q : Profile} (x₀ : HTuple α p) (x₁ : HTuple α q) :
    -(.prod x₀ x₁ : HTuple α (.prod p q)) = .prod (-x₀) (-x₁) := rfl

@[simp]
theorem Lemmas.sub_leaf [Sub α] (x y : α) :
    (.leaf x : HTuple α .leaf) - .leaf y = .leaf (x - y) := rfl

@[simp]
theorem Lemmas.sub_prod [Sub α] {p q : Profile}
    (x₀ y₀ : HTuple α p) (x₁ y₁ : HTuple α q) :
    (.prod x₀ x₁ : HTuple α (.prod p q)) - .prod y₀ y₁ = .prod (x₀ - y₀) (x₁ - y₁) := rfl

@[simp]
theorem Lemmas.smul_leaf {R : Type u} {α : Type v} [SMul R α] (r : R) (x : α) :
    r • (.leaf x : HTuple α .leaf) = .leaf (r • x) := rfl

@[simp]
theorem Lemmas.smul_prod {R : Type u} {α : Type v} [SMul R α] {p q : Profile}
    (r : R) (x₀ : HTuple α p) (x₁ : HTuple α q) :
    r • (.prod x₀ x₁ : HTuple α (.prod p q)) = .prod (r • x₀) (r • x₁) := rfl

end HTuple

end NumLean

namespace NumLean

namespace HTuple

variable {α : Type u}
variable {R : Type v}

/-- Extensionality for hierarchical tuples. -/
theorem Lemmas.ext {p : Profile} {x y : HTuple α p} (h : ∀ i : Index p, x.get i = y.get i) : x = y := by
  induction p with
  | unit =>
      cases x
      cases y
      rfl
  | leaf =>
      cases x with | leaf xv =>
      cases y with | leaf yv =>
      have := h Index.leaf
      simp at this
      simp [this]
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      have h₀ : x₀ = y₀ := hp fun i => h (.left i)
      have h₁ : x₁ = y₁ := hq fun i => h (.right i)
      simp [h₀, h₁]

open NumLean.HTuple.Lemmas

@[simp]
theorem Lemmas.get_zero [Zero α] {p : Profile} (i : Index p) : (0 : HTuple α p).get i = 0 := by
  induction p with
  | unit => exact nomatch i
  | leaf => cases i; rfl
  | prod p q hp hq => cases i <;> simp [hp, hq]

@[simp]
theorem Lemmas.get_one [One α] {p : Profile} (i : Index p) : (1 : HTuple α p).get i = 1 := by
  induction p with
  | unit => exact nomatch i
  | leaf => cases i; rfl
  | prod p q hp hq => cases i <;> simp [hp, hq]

@[simp]
theorem Lemmas.get_add [Add α] {p : Profile} (x y : HTuple α p) (i : Index p) :
    (x + y).get i = x.get i + y.get i :=
  get_map₂ _ x y i

@[simp]
theorem Lemmas.get_mul [Mul α] {p : Profile} (x y : HTuple α p) (i : Index p) :
    (x * y).get i = x.get i * y.get i :=
  get_map₂ _ x y i

@[simp]
theorem Lemmas.get_neg [Neg α] {p : Profile} (x : HTuple α p) (i : Index p) :
    (-x).get i = -x.get i :=
  get_map _ x i

@[simp]
theorem Lemmas.get_sub [Sub α] {p : Profile} (x y : HTuple α p) (i : Index p) :
    (x - y).get i = x.get i - y.get i :=
  get_map₂ _ x y i

@[simp]
theorem Lemmas.get_smul [SMul R α] {p : Profile} (r : R) (x : HTuple α p) (i : Index p) :
    (r • x).get i = r • x.get i :=
  get_map _ x i

theorem Lemmas.get_injective {p : Profile} : Function.Injective (HTuple.get : HTuple α p → Index p → α) :=
  fun _ _ h => ext (congrFun h)

/-- Pointwise natural powers on hierarchical tuples. -/
def npow [Pow α Nat] {p : Profile} (n : Nat) (a : HTuple α p) : HTuple α p :=
  a.map (fun x => x ^ n)

@[simp]
theorem Lemmas.get_npow [Pow α Nat] {p : Profile} (n : Nat) (a : HTuple α p) (i : Index p) :
    (a.npow n).get i = a.get i ^ n :=
  get_map _ a i

/-- The constant tuple of a natural number. -/
def natCast [NatCast α] {p : Profile} (n : Nat) : HTuple α p :=
  ofFn fun _ => (n : α)

@[simp]
theorem Lemmas.get_natCast [NatCast α] {p : Profile} (n : Nat) (i : Index p) :
    (natCast n : HTuple α p).get i = n :=
  get_ofFn _ i

/-- The constant tuple of an integer. -/
def intCast [IntCast α] {p : Profile} (n : Int) : HTuple α p :=
  ofFn fun _ => (n : α)

@[simp]
theorem Lemmas.get_intCast [IntCast α] {p : Profile} (n : Int) (i : Index p) :
    (intCast n : HTuple α p).get i = n :=
  get_ofFn _ i

section Transfer

/-! The pointwise algebra is transferred along the injective map `HTuple.get`, with the operations
of `Index/HTuple/Algebra.lean` as the data, so the compiled `+`, `*`, `•`, `npow` and casts are the
pointwise
functions defined there. -/

local instance instPowNat [Pow α Nat] {p : Profile} : Pow (HTuple α p) Nat := ⟨fun a n => a.npow n⟩

local instance instNatCast [NatCast α] {p : Profile} : NatCast (HTuple α p) := ⟨natCast⟩

local instance instIntCast [IntCast α] {p : Profile} : IntCast (HTuple α p) := ⟨intCast⟩

/-- Pointwise semigroup structure on hierarchical tuples. -/
instance instSemigroup [Semigroup α] {p : Profile} : Semigroup (HTuple α p) :=
  Function.Injective.semigroup HTuple.get get_injective fun x y => funext (get_mul x y)

/-- Pointwise commutative semigroup structure on hierarchical tuples. -/
instance instCommSemigroup [CommSemigroup α] {p : Profile} : CommSemigroup (HTuple α p) :=
  Function.Injective.commSemigroup HTuple.get get_injective fun x y => funext (get_mul x y)

/-- Pointwise multiplicative monoid structure on hierarchical tuples. -/
instance instMonoid [Monoid α] {p : Profile} : Monoid (HTuple α p) :=
  Function.Injective.monoid HTuple.get get_injective (funext get_one)
    (fun x y => funext (get_mul x y)) fun x n => funext (get_npow n x)

/-- Pointwise commutative monoid structure on hierarchical tuples. -/
instance instCommMonoid [CommMonoid α] {p : Profile} : CommMonoid (HTuple α p) :=
  Function.Injective.commMonoid HTuple.get get_injective (funext get_one)
    (fun x y => funext (get_mul x y)) fun x n => funext (get_npow n x)

/-- Pointwise additive commutative monoid structure on hierarchical tuples. -/
instance instAddCommMonoid [AddCommMonoid α] {p : Profile} : AddCommMonoid (HTuple α p) :=
  Function.Injective.addCommMonoid HTuple.get get_injective (funext get_zero)
    (fun x y => funext (get_add x y)) fun x n => funext (get_smul n x)

/-- `HTuple.get` as an additive monoid homomorphism. -/
def getAddMonoidHom [AddCommMonoid α] {p : Profile} : HTuple α p →+ (Index p → α) where
  toFun := HTuple.get
  map_zero' := funext get_zero
  map_add' x y := funext (get_add x y)

/-- Pointwise additive commutative group structure on hierarchical tuples. -/
instance instAddCommGroup [AddCommGroup α] {p : Profile} : AddCommGroup (HTuple α p) :=
  Function.Injective.addCommGroup HTuple.get get_injective (funext get_zero)
    (fun x y => funext (get_add x y)) (fun x => funext (get_neg x))
    (fun x y => funext (get_sub x y)) (fun x n => funext (get_smul n x))
    fun x n => funext (get_smul n x)

/-- Pointwise module structure on hierarchical tuples. -/
instance instModule [Semiring R] [AddCommMonoid α] [Module R α] {p : Profile} :
    Module R (HTuple α p) :=
  Function.Injective.module R getAddMonoidHom get_injective fun c x => funext (get_smul c x)

instance instIsScalarTower [SMul R S] [SMul S α] [SMul R α] [IsScalarTower R S α]
    {p : Profile} : IsScalarTower R S (HTuple α p) where
  smul_assoc r s a := ext fun i => by simp [smul_assoc]

/-- Pointwise semiring structure on hierarchical tuples. -/
instance instSemiring [Semiring α] {p : Profile} : Semiring (HTuple α p) :=
  Function.Injective.semiring HTuple.get get_injective (funext get_zero) (funext get_one)
    (fun x y => funext (get_add x y)) (fun x y => funext (get_mul x y))
    (fun n x => funext (get_smul n x)) (fun x n => funext (get_npow n x))
    fun n => funext (get_natCast n)

/-- Pointwise commutative semiring structure on hierarchical tuples. -/
instance instCommSemiring [CommSemiring α] {p : Profile} : CommSemiring (HTuple α p) :=
  Function.Injective.commSemiring HTuple.get get_injective (funext get_zero) (funext get_one)
    (fun x y => funext (get_add x y)) (fun x y => funext (get_mul x y))
    (fun n x => funext (get_smul n x)) (fun x n => funext (get_npow n x))
    fun n => funext (get_natCast n)

/-- Pointwise ring structure on hierarchical tuples. -/
instance instRing [Ring α] {p : Profile} : Ring (HTuple α p) :=
  Function.Injective.ring HTuple.get get_injective (funext get_zero) (funext get_one)
    (fun x y => funext (get_add x y)) (fun x y => funext (get_mul x y))
    (fun x => funext (get_neg x)) (fun x y => funext (get_sub x y))
    (fun n x => funext (get_smul n x)) (fun n x => funext (get_smul n x))
    (fun x n => funext (get_npow n x)) (fun n => funext (get_natCast n))
    fun n => funext (get_intCast n)

/-- Pointwise commutative ring structure on hierarchical tuples. -/
instance instCommRing [CommRing α] {p : Profile} : CommRing (HTuple α p) :=
  Function.Injective.commRing HTuple.get get_injective (funext get_zero) (funext get_one)
    (fun x y => funext (get_add x y)) (fun x y => funext (get_mul x y))
    (fun x => funext (get_neg x)) (fun x y => funext (get_sub x y))
    (fun n x => funext (get_smul n x)) (fun n x => funext (get_smul n x))
    (fun x n => funext (get_npow n x)) (fun n => funext (get_natCast n))
    fun n => funext (get_intCast n)

end Transfer

end HTuple

end NumLean
