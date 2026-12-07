/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# `IndexType`

The class `IndexType I n` (`I` is in bijection with `Fin n`, with `toFin`/`fromFin`) and its basic
lemmas: `fromFin_toFin`, `toFin_fromFin`, `fromFin_eq_of_val`, `toNat_toUSize_lt`, `toNat_toUSize_of_lt`, `equivFin`,
`sum_fromFin`, `card_eq`, `ofEquiv`.

The instances are in `NumLean/Index/IndexTypeLemmas.lean`: `Empty`, `Unit`, `Fin n`, `Bool`,
products `α × β` and sums `α ⊕ β`.
-/

@[expose] public section

namespace NumLean

open Function

/--
Type `I` is isomorphic to `Fin n`.

`toFin`/`fromFin` are the conversions, and `left_inv`/`right_inv` say they are mutually inverse,
for every `n` and without further hypotheses.
-/
class IndexType (I : Type*) (n : outParam Nat) where
  toFin : I → Fin n
  fromFin : Fin n → I

  left_inv : LeftInverse fromFin toFin
  right_inv : RightInverse fromFin toFin

  /-- The flat index as a machine word: `toFin i` when `n < USize.size / 2` (`toUSize_eq`); compiled
  tensor reads and writes compute their storage offset from it without `Nat` arithmetic
  (`Tensor.getImpl`). An instance overrides it to compute in `USize` (the product instance does).

  The law asks nothing of larger index types, so the `USize` code may compute intermediate values up
  to `2 * n` without overflow: a packed triangle divides `i * (i + 1)`, which is at most `2 * n`, by
  two. -/
  toUSize : I → USize := fun i => (toFin i).1.toUSize
  toUSize_eq : n < USize.size / 2 → ∀ i, toUSize i = (toFin i).1.toUSize := by intros; rfl
  /-- The size `n` as a machine word, when `n < USize.size / 2` (`sizeUSize_eq`). -/
  sizeUSize : USize := n.toUSize
  sizeUSize_eq : n < USize.size / 2 → sizeUSize = n.toUSize := by intros; rfl

export IndexType (toFin fromFin)

namespace IndexType

variable {I n} [IndexType I n]

@[simp]
theorem fromFin_toFin (i : I) : fromFin (toFin i) = i :=
  IndexType.left_inv i

@[simp]
theorem toFin_fromFin (i : Fin n) : toFin (fromFin i : I) = i :=
  IndexType.right_inv i

/-- A position stored as `(toFin i).1` is `i`. -/
theorem fromFin_eq_of_val (i : I) (q : Nat) (hq : q < n) (h : q = (toFin i).1) :
    (fromFin ⟨q, hq⟩ : I) = i := by
  rw [show (⟨q, hq⟩ : Fin n) = toFin i from Fin.ext h]
  exact fromFin_toFin i

/-- The machine word of an index is a position below `n`, when `n < USize.size / 2`. -/
theorem toNat_toUSize_lt (i : I) (h : n < USize.size / 2) : (toUSize i).toNat < n := by
  rw [toUSize_eq h, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (toFin i).2

/-- The machine word of an index is `toFin i` when `n < USize.size / 2`. -/
theorem toNat_toUSize_of_lt (i : I) (h : n < USize.size / 2) : (toUSize i).toNat = (toFin i).1 := by
  rw [toUSize_eq h, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_trans (toFin i).2 (Nat.lt_of_lt_of_le h (Nat.div_le_self _ _)))

/-- `I` is in bijection with `Fin n`. -/
def equivFin : I ≃ Fin n where
  toFun := toFin
  invFun := fromFin
  left_inv := IndexType.left_inv
  right_inv := IndexType.right_inv

/-- A `Fintype` structure on `I` from the bijection with `Fin n`. Not an instance: `IndexType` carries
no `Fintype` (building `Finset.univ` at run time would list all indices), and concrete index types
have Mathlib's instances. For a proof that sums over `I` although its statement does not:
`let := IndexType.fintype I`. -/
@[reducible]
def fintype (I : Type*) {n} [IndexType I n] : Fintype I :=
  Fintype.ofEquiv (Fin n) (equivFin (I := I)).symm

/-- An index type is finite. A `Prop`, so unlike a `Fintype` instance it costs nothing at run time
and has no diamonds; it gives Mathlib's `Module.Finite` on `I → X`. -/
instance (priority := low) toFinite : Finite I :=
  Finite.of_equiv (Fin n) (equivFin (I := I)).symm

/-- A sum over `Fin n` at the coordinates `fromFin j` is the sum over `I`. -/
theorem sum_fromFin [Fintype I] {α : Type*} [AddCommMonoid α] (f : I → α) :
    ∑ j : Fin n, f (fromFin j) = ∑ i : I, f i :=
  Equiv.sum_comp (equivFin (I := I)).symm f

/-- The index type has `n` elements. -/
theorem card_eq [Fintype I] : Fintype.card I = n :=
  (Fintype.card_congr (equivFin (I := I))).trans (Fintype.card_fin n)

/-- Transport an `IndexType` structure along an equivalence `e : I ≃ J`. -/
@[reducible]
def ofEquiv {J : Type*} (I : Type*) {n} [IndexType I n] (e : I ≃ J) : IndexType J n where
  toFin y := toFin (e.symm y)
  fromFin i := e (fromFin i)
  toUSize y := toUSize (e.symm y)
  toUSize_eq h y := toUSize_eq h (e.symm y)
  sizeUSize := sizeUSize I
  sizeUSize_eq h := sizeUSize_eq (I := I) h
  left_inv := fun y => by
    dsimp only
    rw [IndexType.fromFin_toFin, Equiv.apply_symm_apply]
  right_inv := fun i => by
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact IndexType.toFin_fromFin i

end IndexType

end NumLean

/-! ## `IndexType` instances

Instances of `IndexType` for `Empty`, `Unit`, `Fin n`, `Bool`, products `α × β` and sums `α ⊕ β`,
with the conversion lemmas `toFin_fin`/`fromFin_fin`, `toFin_bool`/`fromFin_bool`, `toFin_prod`/`fromFin_prod` and
`toFin_sum`/`fromFin_sum`. The class is in `NumLean/Index/IndexType.lean`. -/
namespace NumLean

open Function

namespace IndexType

----------------------------------------------------------------------------------------------------
-- Instances ---------------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

section Instances

instance : IndexType Empty 0 where
  toFin x := x.elim
  fromFin i := i.elim0
  left_inv := fun x => x.elim
  right_inv := fun i => i.elim0

instance : IndexType Unit 1 where
  toFin _ := 0
  fromFin _ := ()
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _

instance : IndexType (Fin n) n where
  toFin x := x
  fromFin i := i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `false ↦ 0`, `true ↦ 1` (the order of `finTwoEquiv`, see `toFin_bool`), written out so that
compiled code does not go through the `Equiv`. -/
@[inline]
instance : IndexType Bool 2 where
  toFin b := if b then 1 else 0
  fromFin i := i.1 == 1
  left_inv := by decide
  right_inv := by decide

theorem toFin_bool (b : Bool) : (toFin b : Fin 2) = finTwoEquiv.symm b := by
  revert b; decide

/-- Product of index types, row-major: `toFin (a, b) = toFin b + nJ * toFin a` and
`fromFin k = (fromFin (k / nJ), fromFin (k % nJ))`.

This is the same order as `finProdFinEquiv` (see `toFin_prod`/`fromFin_prod`, which hold by `rfl`),
but spelled out as `Nat` arithmetic so the compiler inlines it: going through the `Equiv` builds a
structure and applies its `toFun` closure on every access. -/
@[inline]
instance instProd {I J nI nJ} [IndexType I nI] [IndexType J nJ] : IndexType (I × J) (nI * nJ) where
  toFin := fun ab =>
    ⟨(toFin ab.2).1 + nJ * (toFin ab.1).1, (finProdFinEquiv (toFin ab.1, toFin ab.2)).2⟩
  fromFin := fun k => (fromFin k.divNat, fromFin k.modNat)
  toUSize := fun ab => toUSize ab.2 + sizeUSize J * toUSize ab.1
  toUSize_eq := fun h ab => by
    have ha := (toFin ab.1).2
    have hb := (toFin ab.2).2
    have hI : nI < USize.size / 2 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right nI (by omega)) h
    have hJ : nJ < USize.size / 2 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nJ (by omega)) h
    rw [toUSize_eq hI, toUSize_eq hJ, sizeUSize_eq hJ]
    show _ = USize.ofNat ((toFin ab.2).1 + nJ * (toFin ab.1).1)
    simp [Nat.toUSize]
  sizeUSize := sizeUSize I * sizeUSize J
  sizeUSize_eq := fun h => by
    have h0 : 0 < USize.size / 2 := by rcases USize.size_eq with h' | h' <;> rw [h'] <;> decide
    rcases Nat.eq_zero_or_pos nI with hI | hI
    · rw [sizeUSize_eq (I := I) (by omega), hI, Nat.zero_mul]; exact USize.zero_mul
    rcases Nat.eq_zero_or_pos nJ with hJ | hJ
    · rw [sizeUSize_eq (I := J) (by omega), hJ, Nat.mul_zero]; exact USize.mul_zero
    rw [sizeUSize_eq (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right nI hJ) h),
      sizeUSize_eq (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nJ hI) h)]
    simp [Nat.toUSize]
  left_inv := fun ab => by
    change
      (fromFin (finProdFinEquiv.symm (finProdFinEquiv (toFin ab.1, toFin ab.2))).1,
        fromFin (finProdFinEquiv.symm (finProdFinEquiv (toFin ab.1, toFin ab.2))).2) = ab
    rw [Equiv.symm_apply_apply]
    simp
  right_inv := fun i => by
    change finProdFinEquiv (toFin (fromFin (finProdFinEquiv.symm i).1 : I),
      toFin (fromFin (finProdFinEquiv.symm i).2 : J)) = i
    rw [IndexType.toFin_fromFin, IndexType.toFin_fromFin, Equiv.apply_symm_apply]

/-- The product instance's flat index is `finProdFinEquiv` of the factors' indices. -/
theorem toFin_prod {I J nI nJ} [IndexType I nI] [IndexType J nJ] (a : I) (b : J) :
    toFin (a, b) = finProdFinEquiv (toFin a, toFin b) := rfl

/-- The product instance's `fromFin` splits by `finProdFinEquiv.symm`. -/
theorem fromFin_prod {I J nI nJ} [IndexType I nI] [IndexType J nJ] (k : Fin (nI * nJ)) :
    (fromFin k : I × J) =
      (fromFin (finProdFinEquiv.symm k).1, fromFin (finProdFinEquiv.symm k).2) := rfl

/-- Disjoint union, `inl` first: `toFin (inl a) = toFin a`, `toFin (inr b) = m + toFin b`.

Same order as `finSumFinEquiv` (see `toFin_sum`/`fromFin_sum`), written out so that compiled code
does not go through the `Equiv`. -/
@[inline]
instance instSum {α β} [IndexType α m] [IndexType β n] : IndexType (α ⊕ β) (m + n) where
  toFin := fun x =>
    match x with
    | .inl a => ⟨(toFin a).1, by have := (toFin a).2; omega⟩
    | .inr b => ⟨m + (toFin b).1, by have := (toFin b).2; omega⟩
  fromFin := fun i =>
    if h : i.1 < m then .inl (fromFin ⟨i.1, h⟩)
    else .inr (fromFin ⟨i.1 - m, by have := i.2; omega⟩)
  left_inv := fun x => by
    cases x with
    | inl a => simp
    | inr b => simp
  right_inv := fun i => by
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte, IndexType.toFin_fromFin]
    · simp only [h, ↓reduceDIte, IndexType.toFin_fromFin]
      ext; simp; omega

theorem toFin_sum {α β} [IndexType α m] [IndexType β n] (x : α ⊕ β) :
    toFin x = finSumFinEquiv (Sum.map toFin toFin x) := by
  cases x <;> rfl

theorem fromFin_sum {α β} [IndexType α m] [IndexType β n] (i : Fin (m + n)) :
    (fromFin i : α ⊕ β) = Sum.map fromFin fromFin (finSumFinEquiv.symm i) := by
  have h := toFin_sum (fromFin i : α ⊕ β)
  rw [IndexType.toFin_fromFin] at h
  conv_rhs => rw [h, Equiv.symm_apply_apply]
  cases (fromFin i : α ⊕ β) <;> simp

end Instances

end IndexType

end NumLean
