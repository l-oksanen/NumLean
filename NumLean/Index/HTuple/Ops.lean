module

public import NumLean.Index.HTuple
public import NumLean.Index.HTupleLemmas
public import NumLean.Index.HTupleNotation
public import NumLean.Index.Order

/-!
# Operations on `HTuple`

Pointwise `zero`, `one`, `add`, `mul`, `neg`, `sub`, `smul`, `basis`, `basisTuple` with their
instances and `simp` lemmas. They serve `HTuple` in `NumLean/Index/HTuple.lean`; the operations
across refined profiles are in `NumLean/Index/HTuple/Refines.lean`.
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
