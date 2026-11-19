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

  /-- The flat index as a machine word: `toFin i` reduced modulo the word size (`toUSize_eq`, which
  holds for every `n`). It is `toFin i` itself when `n < USize.size`; compiled tensor reads and
  writes compute their storage offset from it without `Nat` arithmetic (`Tensor.getImpl`). An
  instance overrides it to compute in `USize` (the product instance does). -/
  toUSize : I → USize := fun i => (toFin i).1.toUSize
  toUSize_eq : ∀ i, toUSize i = (toFin i).1.toUSize := by intros; rfl
  /-- The size `n` as a machine word, reduced modulo the word size (`sizeUSize_eq`). -/
  sizeUSize : USize := n.toUSize
  sizeUSize_eq : sizeUSize = n.toUSize := by rfl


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

/-- The machine word of an index is a position below `n`, for every `n`: it is `toFin i` reduced modulo the
word size. -/
theorem toNat_toUSize_lt (i : I) : (toUSize i).toNat < n := by
  rw [toUSize_eq, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (toFin i).2

/-- The machine word of an index is `toFin i` when `n < USize.size`. -/
theorem toNat_toUSize_of_lt (i : I) (h : n < USize.size) : (toUSize i).toNat = (toFin i).1 := by
  rw [toUSize_eq, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_trans (toFin i).2 h)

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
  toUSize_eq y := toUSize_eq (e.symm y)
  sizeUSize := sizeUSize I
  sizeUSize_eq := sizeUSize_eq
  left_inv := fun y => by
    dsimp only
    rw [IndexType.fromFin_toFin, Equiv.apply_symm_apply]
  right_inv := fun i => by
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact IndexType.toFin_fromFin i

end IndexType

end NumLean
