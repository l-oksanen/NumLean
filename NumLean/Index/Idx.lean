/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs
public import NumLean.Index.IndexType

/-!
# Idx: integer indices with bounds

`Idx lo hi` is the integer `i` with `lo ≤ i < hi`, for `lo hi : Int`. It is the specification-level
index type behind integer indexing: `Idx 0 n` is `Fin n` over `Int`, and `Idx (-1) n` has the index
`-1`.

* `Idx`, its coercion to `Int` (`CoeOut`, as for `Subtype`), `DecidableEq` (derived), `ToString`,
  the order (`LE`, `LT`, `LinearOrder`, built from the derived `DecidableEq`, so that there is no
  diamond), and the construction `Idx.ofInt` of an index from an `Int` with the bounds found by
  `get_elem_tactic`.
* `Idx.toFin`, `Fin.toIdx` and `Idx.equivFin : Idx 0 n ≃ Fin n`.
* Arithmetic: `i + k` and `i - k` (`k : Int` or `Nat`) are raw `Int`; the typed shifts are `Idx.addInt`,
  `Idx.subInt` and `Idx.rev`.

There is no `OfNat (Idx lo hi)`: instance resolution does not evaluate `decide`, so a literal
instance could not check its bound. Literals are raw indices (`x[3]`, `x[-1]`) or `Idx.ofInt 3`.

The lemmas are in `NumLean/Index/IdxLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- The integers `i` with `lo ≤ i < hi`, as a type. `val` is the integer. -/
@[ext]
structure Idx (lo hi : Int) where
  /-- The integer value of the index. -/
  val : Int
  /-- The index is at least the lower bound. -/
  lo_le : lo ≤ val
  /-- The index is below the upper bound. -/
  lt_hi : val < hi
  deriving DecidableEq, Repr

namespace Idx

variable {lo hi : Int}

attribute [coe] Idx.val

instance : CoeOut (Idx lo hi) Int := ⟨Idx.val⟩

instance : ToString (Idx lo hi) := ⟨fun i => toString i.val⟩

instance : LE (Idx lo hi) := ⟨fun i j => i.val ≤ j.val⟩

instance : LT (Idx lo hi) := ⟨fun i j => i.val < j.val⟩

instance (i j : Idx lo hi) : Decidable (i ≤ j) := inferInstanceAs (Decidable (i.val ≤ j.val))

instance (i j : Idx lo hi) : Decidable (i < j) := inferInstanceAs (Decidable (i.val < j.val))

/-- The order of `Idx lo hi` is the order of the integer values. Its `DecidableEq` is the derived one. -/
instance instLinearOrder : LinearOrder (Idx lo hi) where
  le_refl i := Int.le_refl i.val
  le_trans _ _ _ hij hjk := Int.le_trans hij hjk
  lt_iff_le_not_ge i j := Int.lt_iff_le_and_not_ge
  le_antisymm i j hij hji := Idx.ext (Int.le_antisymm hij hji)
  le_total i j := Int.le_total i.val j.val
  toDecidableEq := inferInstance
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance

/-- The index with value `k`; the bounds are found by `get_elem_tactic`. -/
def ofInt (k : Int) (h : lo ≤ k ∧ k < hi := by get_elem_tactic) : Idx lo hi :=
  ⟨k, h.1, h.2⟩

/-- The value of an index of `Idx 0 n` as a natural number. -/
def toFin {n : Nat} (i : Idx 0 n) : Fin n :=
  ⟨i.val.toNat, by have := i.lo_le; have := i.lt_hi; omega⟩

/-! ### Arithmetic

`i + k` and `i - k` are raw integers (`Int`): the bounds of a typed `i + k` would depend on the value `k`,
which `HAdd` cannot express. The typed shifts are `addInt`, `subInt` and `rev`. The right operand is `Int`
or `Nat`, because a numeral inside `x[·]` elaborates as `Nat`. There is no `Nat - Idx` (`n - 1 - i` with
`n : Nat` would subtract `n - 1` in `Nat`): write `(n : Int) - 1 - i` or `i.rev`. The instances are not
default instances: that captures unrelated numerals.
-/

instance : HAdd (Idx lo hi) Int Int := ⟨fun i k => (i : Int) + k⟩

instance : HSub (Idx lo hi) Int Int := ⟨fun i k => (i : Int) - k⟩

instance : HAdd (Idx lo hi) Nat Int := ⟨fun i k => (i : Int) + (k : Int)⟩

instance : HSub (Idx lo hi) Nat Int := ⟨fun i k => (i : Int) - (k : Int)⟩

/-- The index `i + k`, with the bounds shifted by `k`. -/
def addInt (i : Idx lo hi) (k : Int) : Idx (lo + k) (hi + k) :=
  ⟨i.val + k, by have := i.lo_le; omega, by have := i.lt_hi; omega⟩

/-- The index `i - k`, with the bounds shifted by `k`. -/
def subInt (i : Idx lo hi) (k : Int) : Idx (lo - k) (hi - k) :=
  ⟨i.val - k, by have := i.lo_le; omega, by have := i.lt_hi; omega⟩

/-- The reverse of an index, `lo + hi - 1 - i` (for `lo = 0`, `hi - 1 - i`); the analogue of `Fin.rev`. -/
def rev (i : Idx lo hi) : Idx lo hi :=
  ⟨lo + hi - 1 - i.val, by have := i.lt_hi; omega, by have := i.lo_le; omega⟩

end Idx

/-- The index of `Idx 0 n` with the value of `i`. -/
def _root_.Fin.toIdx {n : Nat} (i : Fin n) : Idx 0 n :=
  ⟨(i.val : Int), by omega, by omega⟩

/-- `Idx 0 n` is `Fin n` through `Idx.toFin` and `Fin.toIdx`. -/
def Idx.equivFin (n : Nat) : Idx 0 n ≃ Fin n where
  toFun := Idx.toFin
  invFun := Fin.toIdx
  left_inv i := by
    apply Idx.ext
    have := i.lo_le
    simp only [Idx.toFin, Fin.toIdx]
    omega
  right_inv i := by
    apply Fin.ext
    simp [Idx.toFin, Fin.toIdx]

end NumLean
