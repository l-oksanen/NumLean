module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# `IndexType`

The class `IndexType I n` (`I` is in bijection with `Fin n`, with `toFin`/`fromFin`) and its basic
lemmas: `fromFin_toFin`, `toFin_fromFin`, `equivFin`, `sum_fromFin`, `card_eq`, `ofEquiv`.

The instances are in `NumLean/Index/Instances/IndexType.lean`: `Empty`, `Unit`, `Fin n`, `Bool`,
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
class IndexType (I : Type*) (n : outParam Nat) extends Fintype I where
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

/-- `I` is in bijection with `Fin n`. -/
def equivFin : I ≃ Fin n where
  toFun := toFin
  invFun := fromFin
  left_inv := IndexType.left_inv
  right_inv := IndexType.right_inv

/-- A sum over `Fin n` at the coordinates `fromFin j` is the sum over `I`. -/
theorem sum_fromFin {α : Type*} [AddCommMonoid α] (f : I → α) :
    ∑ j : Fin n, f (fromFin j) = ∑ i : I, f i :=
  Equiv.sum_comp (equivFin (I := I)).symm f

/-- The index type has `n` elements. -/
theorem card_eq : Fintype.card I = n :=
  (Fintype.card_congr (equivFin (I := I))).trans (Fintype.card_fin n)

/-- Transport an `IndexType` structure along an equivalence `e : I ≃ J`. -/
@[reducible]
def ofEquiv {J : Type*} (I : Type*) {n} [IndexType I n] (e : I ≃ J) : IndexType J n where
  toFintype := Fintype.ofEquiv I e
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
