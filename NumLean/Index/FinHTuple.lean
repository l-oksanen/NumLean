/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple
public import NumLean.Index.HTuple.AlgebraLemmas
public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Index.HTupleLemmas
public import NumLean.Index.HTuple.Notation
public import NumLean.Index.HTuple.Range
public import NumLean.Index.HTuple.RangeLemmas
public import NumLean.Storage.SetElem
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Bounded hierarchical tuples

`FinHTuple ns` is the type of `HTuple Nat p` entries `i <ₑ ns` below the shape `ns`, the
analogue of `Fin n`. It offers:
* the structure `FinHTuple` with `ext`, its `CoeOut` to `HTuple Nat p`, the `CanLift` instance, and the
  `GetElem`/`SetElem` instances that let a container indexed by `HTuple Nat p` take a `FinHTuple ns`,
* the equivalences `leafEquiv`, `prodEquiv`, `unitEquiv`, and the row-major `equivFin` to
  `Fin ns.numel`, the `Fintype` instance and `card_eq_numel`,
* `ofEntry` and `zeroRangeEquiv`, the identification with the entries of `0...ns`,
* at a leaf shape `h(n)`: `toFin`, `toNat`, `ofFin`, `ofNatLt`, the coercions to `Fin n` and `Nat`
  and the `GetElem`/`SetElem` instances through `Fin n`.

The simp lemmas of the coercions and instances are in `NumLean/Index/FinHTupleLemmas.lean`; the
pretty printer is in `NumLean/Index/Internal/Pretty.lean`.
-/

@[expose] public section

namespace NumLean

open HTuple

/-- A bounded hierarchical tuple of natural numbers, analogous to `Fin n`. -/
structure FinHTuple {p : Profile} (ns : HTuple Nat p) where
  val : HTuple Nat p
  isLt : val <ₑ ns

attribute [inline] FinHTuple.val
attribute [grind ←, grind_htuple_order ←] FinHTuple.isLt

namespace FinHTuple

/-- Bounded hierarchical tuples are equal when their underlying tuples are equal. -/
@[ext]
theorem Lemmas.ext {p : Profile} {ns : HTuple Nat p} {i j : FinHTuple ns}
    (h : i.val = j.val) : i = j := by
  cases i
  cases j
  simp at h
  subst h
  rfl

open NumLean.FinHTuple.Lemmas


instance {p : Profile} {ns : HTuple Nat p} : CoeOut (FinHTuple ns) (HTuple Nat p) where
  coe i := i.val

instance {p : Profile} {ns : HTuple Nat p} :
    CanLift (HTuple Nat p) (FinHTuple ns) FinHTuple.val (fun i => i <ₑ ns) where
  prf i hi := ⟨⟨i, hi⟩, rfl⟩

instance {cont : Type u} {elem : Type v} {p : Profile} {ns : HTuple Nat p}
    {dom : cont → HTuple Nat p → Prop} [GetElem cont (HTuple Nat p) elem dom] :
    GetElem cont (FinHTuple ns) elem (fun xs i => dom xs i.val) where
  getElem xs i h := xs[i.val]'h

instance {cont : Type u} {elem : Type v} {p : Profile} {ns : HTuple Nat p}
    {dom : cont → HTuple Nat p → Prop} [SetElem cont (HTuple Nat p) elem dom] :
    SetElem cont (FinHTuple ns) elem (fun xs i => dom xs i.val) where
  setElem xs i x h := setElem xs i.val x h
  setElem_valid := by
    intro xs i j v hi
    exact SetElem.setElem_valid

/-- Bounded tuples over a leaf are ordinary finite indices. -/
@[inline, simps]
def leafEquiv (n : Nat) : FinHTuple h(n) ≃ Fin n where
  toFun i :=
    match i with
    | ⟨.leaf i, h⟩ => ⟨i, by simpa using h⟩
  invFun i := ⟨.leaf i.1, by simp [i.2]⟩
  left_inv := by
    intro i
    cases i with
    | mk val h =>
      cases val with
      | leaf i =>
        apply ext
        rfl
  right_inv := by intro i; rfl

/-- The pair of bounded tuples as a bounded tuple over the product shape. -/
@[inline]
def prod {p q : Profile} {ns : HTuple Nat p} {ms : HTuple Nat q}
    (i : FinHTuple ns) (j : FinHTuple ms) : FinHTuple (HTuple.prod ns ms) :=
  ⟨.prod i.val j.val, ⟨i.2, j.2⟩⟩

/-- Bounded tuples over a product are pairs of bounded tuples. -/
@[inline, simps]
def prodEquiv {p q : Profile} (ns : HTuple Nat p) (ms : HTuple Nat q) :
    FinHTuple (HTuple.prod ns ms) ≃ FinHTuple ns × FinHTuple ms where
  toFun i :=
    match i with
    | ⟨.prod i j, h⟩ => (⟨i, h.1⟩, ⟨j, h.2⟩)
  invFun i :=
    ⟨.prod i.1.val i.2.val, ⟨i.1.2, i.2.2⟩⟩
  left_inv := by
    intro i
    cases i with
    | mk val h =>
      cases val with
      | prod i j => rfl
  right_inv := by
    intro i
    cases i with
    | mk i j => rfl

/-- The unique bounded index of a rank-zero shape. -/
@[inline]
def unitEquiv : FinHTuple (h() : HTuple Nat .unit) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨.unit, True.intro⟩
  left_inv := by
    intro i
    apply ext
    cases i with
    | mk val h =>
      cases val
      rfl
  right_inv := by
    intro i
    apply Fin.ext
    change 0 = i.val
    exact congrArg Fin.val (Fin.eq_zero i).symm


/-- Canonical row-major equivalence between bounded hierarchical tuples and flat finite indices. -/
@[inline] def equivFin : {p : Profile} → (ns : HTuple Nat p) → FinHTuple ns ≃ Fin ns.numel
  | .unit, .unit => unitEquiv
  | .leaf, .leaf n => leafEquiv n
  | .prod _ _, .prod ns ms =>
      let f := prodEquiv ns ms
      let g := Equiv.prodCongr (equivFin ns) (equivFin ms)
      let h := finProdFinEquiv
      f.trans (g.trans h)

@[implicit_reducible]
def fintype {p : Profile} (ns : HTuple Nat p) : Fintype (FinHTuple ns) :=
  Fintype.ofEquiv (Fin ns.numel) (equivFin ns).symm

instance {p : Profile} {ns : HTuple Nat p} : Fintype (FinHTuple ns) :=
  fintype ns

theorem Lemmas.card_eq_numel {p : Profile} (ns : HTuple Nat p) :
    Fintype.card (FinHTuple ns) = ns.numel := by
  simpa using Fintype.card_congr (equivFin ns)

theorem Lemmas.val_mem_zero_shape {p : Profile} {ns : HTuple Nat p} (i : FinHTuple ns) :
    i.val ∈ ((0 : HTuple Nat p)...ns) :=
  HTuple.Range.mem_zero_iff_lt.2 i.isLt

/-- An entry of the enumeration `entries (0...ns)` as a bounded tuple. -/
@[inline]
def ofEntry {p : HTuple.Profile} {ns : HTuple Nat p}
    (j : {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)}) : FinHTuple ns :=
  ⟨j.1, (HTuple.Range.lt_of_mem_zero_range j.2)⟩

/-- The zero-origin tuple range `0...ns` is exactly the subtype representation of
`FinHTuple ns`. -/
def zeroRangeEquiv {p : Profile} (ns : HTuple Nat p) :
    {idx : HTuple Nat p // idx ∈ ((0 : HTuple Nat p)...ns)} ≃ FinHTuple ns where
  toFun := ofEntry
  invFun idx := ⟨idx.val, val_mem_zero_shape idx⟩
  left_inv := by
    intro idx
    apply Subtype.ext
    rfl
  right_inv := by
    intro idx
    apply ext
    rfl

@[coe]
def toFin {n} (i : FinHTuple h(n)) : Fin n :=
  leafEquiv n i

@[coe]
def toNat {n} (i : FinHTuple h(n)) : Nat :=
  leafEquiv n i

/-- Build a scalar bounded tuple from a `Fin`. -/
def ofFin {n} (i : Fin n) : FinHTuple h(n) :=
  (leafEquiv n).symm i

/-- Build a scalar bounded tuple from a natural number and a bound proof. -/
def ofNatLt {n} (i : Nat) (hi : i < n) : FinHTuple h(n) :=
  ofFin ⟨i, hi⟩

instance {n : Nat} : CanLift Nat (FinHTuple h(n)) (fun i => (i : Nat)) (fun i => i < n) where
  prf i hi := ⟨ofNatLt i hi, rfl⟩

instance : Coe (FinHTuple (.leaf n)) (Fin n) := ⟨fun i => i.toFin⟩
instance : CoeOut (FinHTuple (.leaf n)) Nat := ⟨fun i => i.toNat⟩

variable {n} (i : FinHTuple h(n)) (j : Fin n)

instance [GetElem cont (Fin n) elem dom] :
    GetElem cont (FinHTuple (.leaf n)) elem (fun xs i => dom xs i.toFin) where
  getElem xs i h := xs[i.toFin]'h

instance [SetElem cont (Fin n) elem dom] :
    SetElem cont (FinHTuple (.leaf n)) elem (fun xs i => dom xs i.toFin) where
  setElem xs i x h := setElem xs i.toFin x h
  setElem_valid := by
    intro xs i j v hi
    exact SetElem.setElem_valid

end FinHTuple

end NumLean
