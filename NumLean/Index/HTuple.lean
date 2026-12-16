/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic
public import NumLean.Storage.SetElem

/-!
# Hierarchical tuples

`HTuple α p` is a tuple of `α`s whose shape is the `HTuple.Profile` `p`: a tree with `unit`, `leaf`
and `prod` nodes, one `α` per leaf. It is the index and shape type of tensors (`HTuple Nat p` is a
shape, `HTuple.Index p` selects a leaf).

* `HTuple.Profile` with `size` (number of leaves), `tmul` (tensor product of profiles) and its
  `ToString`; the inductive `HTuple` with `decEq` and the `ToString` instance,
* leaf coercions `toScalar`, `CoeOut (HTuple α .leaf) α`, `Coe α (HTuple α .leaf)` and the
  `GetElem`/`SetElem` adapters that let `xs[i]` take an `i : HTuple idx .leaf`,
* `map`, `map₂`, `dotWith`, `dot`, `toList`, `toVector`, `fst`, `snd`,
* `HTuple.Index` (a leaf selector) with `toFin`, `ofFin`, `equivFin`, `prodEquiv`, and `ofFn`,
  `get`, `set`,
* `join` and `split` (an `HTuple` of `HTuple`s against the product profile).

The notation `h(..)` and `hp(..)` is in `NumLean/Index/HTuple/Notation.lean`; `numel` and the
row/column-major index functions are in `NumLean/Index/HTuple/Range.lean`. The `Profile` size and `tmul`
lemmas, the simp lemmas of the operations above and `joinEquiv` are in
`NumLean/Index/HTupleLemmas.lean`; the refinement relation on profiles is in
`NumLean/Index/HTuple/Refines.lean`.
-/

@[expose] public section

namespace NumLean

namespace HTuple

/-- The structural profile of a hierarchical tuple. -/
inductive Profile where
  | unit
  | leaf
  | prod (left right : Profile)
  deriving DecidableEq

namespace Profile

/-- Number of leaves in a profile. -/
@[inline] def size : Profile → Nat
  | .unit => 0
  | .leaf => 1
  | .prod left right => left.size + right.size

/-- Tensorial product of profiles, replacing each leaf of the second profile by the first profile. -/
@[inline] def tmul (p q : Profile) : Profile :=
  match q with
  | .unit => .unit
  | .leaf => p
  | .prod q₁ q₂ => .prod (tmul p q₁) (tmul p q₂)
mutual
  /-- Render a profile using the same compact shape as `hp(...)` notation. -/
  def toNotationString : Profile → String
    | .unit => ""
    | .leaf => "•"
    | .prod left right => toNotationComponentString left ++ "," ++ toNotationString right

  def toNotationComponentString : Profile → String
    | .unit => ""
    | .leaf => "•"
    | .prod left right => "(" ++ toNotationString (.prod left right) ++ ")"
end

instance : ToString Profile where
  toString p := "hp(" ++ p.toNotationString ++ ")"

end Profile

end HTuple

/-- A hierarchical tuple with profile-indexed leaves. -/
inductive HTuple (α : Type u) : HTuple.Profile → Type u where
  | unit : HTuple α .unit
  | leaf (value : α) : HTuple α .leaf
  | prod {left right : HTuple.Profile} (fst : HTuple α left) (snd : HTuple α right) :
    HTuple α (.prod left right)

namespace HTuple
/-- Decidable equality for a fixed hierarchical profile.  It is deliberately not a global
instance, so clients retain control over the equality decision used in finite-set expressions. -/
def decEq {α : Type u} [DecidableEq α] : {p : Profile} → (x y : HTuple α p) → Decidable (x = y)
  | .unit, .unit, .unit => isTrue rfl
  | .leaf, .leaf x, .leaf y =>
      if h : x = y then isTrue (by cases h; rfl) else isFalse (by
        intro hxy
        cases hxy
        exact h rfl)
  | .prod _ _, .prod x₀ x₁, .prod y₀ y₁ =>
      match decEq x₀ y₀, decEq x₁ y₁ with
      | isTrue h₀, isTrue h₁ => isTrue (by cases h₀; cases h₁; rfl)
      | isFalse h₀, _ => isFalse (by intro h; cases h; exact h₀ rfl)
      | _, isFalse h₁ => isFalse (by intro h; cases h; exact h₁ rfl)

mutual
  /-- Render an `HTuple` using the same compact shape as `h(...)` notation. -/
  def toNotationString [ToString α] : {p : Profile} → HTuple α p → String
    | .unit, .unit => ""
    | .leaf, .leaf x => toString x
    | .prod _ _, .prod left right => toNotationComponentString left ++ "," ++ toNotationString right

  def toNotationComponentString [ToString α] : {p : Profile} → HTuple α p → String
    | .unit, .unit => ""
    | .leaf, .leaf x => toString x
    | .prod _ _, .prod left right => "(" ++ toNotationString (.prod left right) ++ ")"
end
variable {α : Type u} {β : Type v} {γ : Type w}

instance [ToString α] : ToString (HTuple α p) where
  toString x := "h(" ++ x.toNotationString ++ ")"

@[coe]
def toScalar (x : HTuple α .leaf) : α := match x with | .leaf x => x

instance : CoeOut (HTuple α .leaf) α := ⟨toScalar⟩
instance : Coe α (HTuple α .leaf) := ⟨.leaf⟩

/-- We provide this instance because when we write `xs[i]` and `i : HTuple Nat .leaf` the index
does not get coerced to `Nat`. This instance will force `xs[i]` to be turned into `xs[i.toScalar]`.-/
@[reducible]
instance [GetElem cont idx elem dom] : GetElem cont (HTuple idx .leaf) elem (fun xs i => dom xs i) where
  getElem xs i h := xs[(i : idx)]'h


/-- We provide this instance because when we write `xs[i] := ...` and `i : HTuple Nat .leaf` the
index does not get coerced to `Nat`. This instance will force `xs[i] := ...` to be turned into
`xs[i.toScalar] := ...`.-/
@[reducible]
instance [inst : SetElem cont idx elem dom] :
    SetElem cont (HTuple idx .leaf) elem (fun xs i => dom xs i) where
  setElem xs i x h := setElem xs (i : idx) x h
  setElem_valid := inst.setElem_valid
/-- Map a function over every leaf of a hierarchical tuple. -/
@[inline, specialize] def map (f : α → β) : {p : Profile} → HTuple α p → HTuple β p
  | .unit, .unit => .unit
  | .leaf, .leaf value => .leaf (f value)
  | .prod _ _, .prod fst snd => .prod (map f fst) (map f snd)

/-- Combine two hierarchical tuples leafwise. -/
@[inline, specialize] def map₂ (f : α → β → γ) :
    {p : Profile} → HTuple α p → HTuple β p → HTuple γ p
  | .leaf, .leaf a, .leaf b => .leaf (f a b)
  | .unit, .unit, .unit => .unit
  | .prod _ _, .prod a₀ a₁, .prod b₀ b₁ => .prod (map₂ f a₀ b₀) (map₂ f a₁ b₁)

/-- Sum a leafwise operation over two hierarchical tuples of the same profile. -/
@[inline, specialize] def dotWith [Zero γ] [Add γ]
    (f : α → β → γ) : {p : Profile} → HTuple α p → HTuple β p → γ
  | .leaf, .leaf a, .leaf b => f a b
  | .unit, .unit, .unit => 0
  | .prod _ _, .prod x₀ x₁, .prod y₀ y₁ => dotWith f x₀ y₀ + dotWith f x₁ y₁

/-- Natural semimodule dot product `∑ idxᵢ • strideᵢ` over matching hierarchical tuples. -/
@[inline, specialize] def dot [Zero β] [Add β] [SMul α β] {p : Profile}
    (idx : HTuple α p) (stride : HTuple β p) : β :=
  dotWith (fun n d => n • d) idx stride
/-- The leaf values of a hierarchical tuple in left-to-right order. -/
@[inline] def toList : {p : Profile} → HTuple α p → List α
  | .unit, .unit => []
  | .leaf, .leaf value => [value]
  | .prod _ _, .prod fst snd => fst.toList ++ snd.toList

/-- `toList` as it is compiled: a tuple of one, two or three components whose form is known where it is called gives the list
without a call. -/
@[inline] def toListImpl : {p : Profile} → HTuple α p → List α
  | _, .leaf a => [a]
  | _, .prod (.leaf a) (.leaf b) => [a, b]
  | _, .prod (.leaf a) (.prod (.leaf b) (.leaf c)) => [a, b, c]
  | _, x => x.toList

/-- The compiled code of `toList` is `toList`. -/
@[csimp] theorem Lemmas.toList_eq_impl : @toList = @toListImpl := by
  funext α p x
  match p, x with
  | _, .unit | _, .leaf _ | _, .prod .unit _ | _, .prod (.prod _ _) _ | _, .prod (.leaf _) .unit | _, .prod (.leaf _) (.leaf _)
  | _, .prod (.leaf _) (.prod .unit _) | _, .prod (.leaf _) (.prod (.prod _ _) _) | _, .prod (.leaf _) (.prod (.leaf _) .unit)
  | _, .prod (.leaf _) (.prod (.leaf _) (.leaf _)) | _, .prod (.leaf _) (.prod (.leaf _) (.prod _ _)) => rfl

/-- Convert `HTuple` to `Vector` -/
def toVector {r} (x : HTuple α r) : Vector α r.size :=
  match x with
  | .unit => #v[]
  | .leaf x => #v[x]
  | .prod x y => x.toVector ++ y.toVector

/-- Left projection from a product-profile tuple. -/
@[inline] def fst {p q : Profile} : HTuple α (.prod p q) → HTuple α p
  | .prod x _ => x

/-- Right projection from a product-profile tuple. -/
@[inline] def snd {p q : Profile} : HTuple α (.prod p q) → HTuple α q
  | .prod _ y => y
/-- A selector for one leaf of a hierarchical tuple. -/
inductive Index : Profile → Type where
  | leaf : Index .leaf
  | left {left right : Profile} : Index left → Index (.prod left right)
  | right {left right : Profile} : Index right → Index (.prod left right)
  deriving DecidableEq, Repr

namespace Index

/-- Convert a hierarchical tuple leaf selector to a flat `Fin p.size`. -/
@[inline] def toFin : {p : Profile} → Index p → Fin p.size
  | .unit, i => nomatch i
  | .leaf, .leaf => ⟨0, by simp [Profile.size]⟩
  | .prod _ _, .left i => ⟨(toFin i).1, by
      exact Nat.lt_of_lt_of_le i.toFin.isLt (Nat.le_add_right _ _)⟩
  | .prod l _, .right i => ⟨l.size + i.toFin.1, by
      exact Nat.add_lt_add_left i.toFin.isLt l.size⟩

/-- Convert a flat leaf index to a hierarchical tuple leaf selector. -/
@[inline] def ofFin : (p : Profile) → Fin p.size → Index p
  | .unit, i => Fin.elim0 i
  | .leaf, _ => .leaf
  | .prod l r, i =>
      if hlt : i.1 < l.size then
        .left (ofFin l ⟨i.1, hlt⟩)
      else
        .right (ofFin r ⟨i.1 - l.size, by
          have hi : i.1 < l.size + r.size := by simpa [Profile.size] using i.2
          have hle : l.size ≤ i.1 := Nat.le_of_not_gt hlt
          omega⟩)

theorem Lemmas.toFin_ofFin : ∀ {p : Profile} (i : Fin p.size), (ofFin p i).toFin = i
  | .unit, i => Fin.elim0 i
  | .leaf, i => by
      fin_cases i
      rfl
  | .prod l r, i => by
      by_cases hlt : i.1 < l.size
      · apply Fin.ext
        simp [ofFin, hlt, toFin, Lemmas.toFin_ofFin]
      · apply Fin.ext
        have hle : l.size ≤ i.1 := Nat.le_of_not_gt hlt
        have hright : i.1 - l.size < r.size := by
          have hi : i.1 < l.size + r.size := by simpa [Profile.size] using i.2
          omega
        have hrec : (ofFin r ⟨i.1 - l.size, hright⟩).toFin = ⟨i.1 - l.size, hright⟩ :=
          Lemmas.toFin_ofFin (p := r) ⟨i.1 - l.size, hright⟩
        have hval : (ofFin r ⟨i.1 - l.size, hright⟩).toFin.1 = i.1 - l.size :=
          congrArg Fin.val hrec
        rw [ofFin]
        simp only [dite_eq_right hlt]
        change l.size + (ofFin r ⟨i.1 - l.size, hright⟩).toFin.1 = i.1
        rw [hval]
        exact Nat.add_sub_of_le hle

theorem Lemmas.ofFin_toFin : ∀ {p : Profile} (i : Index p), ofFin p i.toFin = i
  | .unit, i => nomatch i
  | .leaf, .leaf => rfl
  | .prod l r, .left i => by
      simp [toFin, ofFin, i.toFin.isLt, Lemmas.ofFin_toFin]
  | .prod l r, .right i => by
      have hnot : ¬ l.size + i.toFin.1 < l.size := by omega
      simp [toFin, ofFin, hnot, Lemmas.ofFin_toFin]

/-- Equivalence between hierarchical leaf selectors and flat finite indices. -/
@[inline] def equivFin (p : Profile) : Index p ≃ Fin p.size where
  toFun := toFin
  invFun := ofFin p
  left_inv := Lemmas.ofFin_toFin
  right_inv := Lemmas.toFin_ofFin

/-- The leaf selectors of a product profile are those of the left or of the right profile. -/
def prodEquiv (p q : Profile) : Index (.prod p q) ≃ Index p ⊕ Index q where
  toFun
    | .left i => .inl i
    | .right i => .inr i
  invFun := Sum.elim .left .right
  left_inv := by
    intro i
    cases i <;> rfl
  right_inv := by
    intro i
    cases i <;> rfl

instance (p : Profile) : Fintype (Index p) := Fintype.ofEquiv _ (equivFin p).symm

end Index

/-- Build a hierarchical tuple by giving a value for each leaf index. -/
@[inline, specialize] def ofFn : {p : Profile} → (Index p → α) → HTuple α p
  | .unit, _ => .unit
  | .leaf, f => .leaf (f .leaf)
  | .prod _ _, f => .prod (ofFn fun i => f (.left i)) (ofFn fun i => f (.right i))

/-- Read a leaf selected by `HTuple.Index`. -/
@[inline] def get : {p : Profile} → HTuple α p → Index p → α
  | .unit, .unit, i => nomatch i
  | .leaf, .leaf value, .leaf => value
  | .prod _ _, .prod fst _, .left i => fst.get i
  | .prod _ _, .prod _ snd, .right i => snd.get i

/-- Replace a leaf selected by `HTuple.Index`. -/
@[inline] def set : {p : Profile} → HTuple α p → Index p → α → HTuple α p
  | .unit, .unit, i, _ => nomatch i
  | .leaf, .leaf _, .leaf, value => .leaf value
  | .prod _ _, .prod fst snd, .left i, value => .prod (fst.set i value) snd
  | .prod _ _, .prod fst snd, .right i, value => .prod fst (snd.set i value)

/-- Flatten an `HTuple` of `HTuple`s by multiplying their profiles. -/
@[inline] def join {p : Profile} : {q : Profile} →
    HTuple (HTuple α p) q → HTuple α (p.tmul q)
  | .leaf, .leaf x => x
  | .unit, .unit => .unit
  | .prod _ _, .prod x₁ x₂ => .prod x₁.join x₂.join

/-- Split an `HTuple` over a product profile into an `HTuple` of `HTuple`s. -/
@[inline] def split {p : Profile} : {q : Profile} →
    HTuple α (p.tmul q) → HTuple (HTuple α p) q
  | .unit, .unit => .unit
  | .leaf, x => .leaf x
  | .prod _ _, .prod x₁ x₂ => .prod x₁.split x₂.split

end HTuple

end NumLean
