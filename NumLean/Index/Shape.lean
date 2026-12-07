/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.FinHTuple
public import NumLean.Index.IndexType
public import NumLean.Index.HTuple.Range

/-!
# Tensor ranks, shapes, indices and the tensor index type classes

* `Tensor.Rank` (`= HTuple.Profile`), `Tensor.Shape p` (`= HTuple Nat p`), `Tensor.Index p`
  (`= HTuple Nat p`), with the leading axis of a shape: `Shape.leading`, `Shape.withLeading`,
  `Shape.SameExceptLeading` with its decision procedure `Shape.decSameExceptLeading`,
  `Shape.HasLeadingAxis`,
* `Tensor.indexTypeOfShape`, the dense index type `Unit`, `Fin n` or a product of those that a
  shape stands for, and the class `Tensor.IndexTypeOfShape shape I` that computes it by instance
  search (its instances are here),
* the classes `TensorIndexTypeOfRank` and `TensorIndexType` (an `IndexType I n` with a row-major
  equivalence to `FinHTuple shape`), the conversions `TensorIndexType.toFinHTuple` and
  `fromFinHTuple`, and the class `TensorIndexType.RowMajor`.

The instances are in `NumLean/Index/TensorIndexTypeLemmas.lean`: `TensorIndexTypeOfRank` for
`Unit` and for every `IndexType` at rank 1 and for `FinHTuple shape` and products, `TensorIndexType`
for `FinHTuple shape`, `Fin n`, `Unit` and products, `IndexType (FinHTuple shape)`
(`finHTupleIndexType`), `RowMajor` for the same types, and `indexTypeOfShapeIndexType`,
`indexTypeOfShapeTensorIndexType`. The `Decidable (Shape.SameExceptLeading s t)` instance and the
lemmas on the leading axis (`SameExceptLeading.rank_eq`, `leading_withLeading`,
`numel_withLeading_leading_add`) are in `NumLean/Index/ShapeLemmas.lean`.
-/

@[expose] public section

namespace NumLean
namespace Tensor

/-- The rank structure of a tensor: `.leaf` is one axis, `.prod p q` combines two structures.
`hp(•)` is a vector (rank 1), `hp(•,•)` a matrix, `hp((•,•),(•,•))` a matrix of matrices. An
`abbrev` of `HTuple.Profile`, so its operations and notation apply, and Lean may print the unfolded
type. -/
abbrev Rank := HTuple.Profile

/-- The axis sizes of a tensor with rank `p`, written `h(n)` for a vector, `h(m, n)` for a matrix,
`h(h(m, n), h(k, l))` for a matrix whose rows and columns are two-dimensional. An `abbrev` of
`HTuple Nat p`, so `shape.prod shape'`, `shape.numel` and the notation apply, and Lean may print the
unfolded type. -/
abbrev Shape (p : Rank) := HTuple Nat p

namespace Shape

/-! ### The leading axis

The leading axis of a shape is its leftmost leaf. Growing an array along it (`NDArray.push`,
`NDArray.append`) changes that size and nothing else. -/

/-- The size of the leading (leftmost) axis: `h(m, n).leading = m`; the unit shape has none, so
it counts as `0`. -/
@[inline]
def leading : {r : Rank} → Shape r → Nat
  | _, .unit => 0
  | _, .leaf n => n
  | _, .prod l _ => leading l

/-- Replace the size of the leading axis, keeping the other axes. -/
@[inline]
def withLeading : {r : Rank} → Shape r → Nat → Shape r
  | _, .unit, _ => .unit
  | _, .leaf _, n => .leaf n
  | _, .prod l r, n => .prod (withLeading l n) r

/-- Two shapes agree except in the size of the leading axis. The profiles may a priori differ;
`SameExceptLeading.rank_eq` shows that they do not. -/
inductive SameExceptLeading : {p q : Rank} → Shape p → Shape q → Prop
  | leaf (m n : Nat) : SameExceptLeading (.leaf m) (.leaf n)
  | prod {p p' q : Rank} {l : Shape p} {l' : Shape p'} (r : Shape q) :
      SameExceptLeading l l' → SameExceptLeading (.prod l r) (.prod l' r)

/-- Structural decision procedure for `SameExceptLeading`. -/
def decSameExceptLeading : {p q : Rank} → (s : Shape p) → (t : Shape q) →
    Decidable (SameExceptLeading s t)
  | _, _, .leaf m, .leaf n => isTrue (.leaf m n)
  | _, _, .prod (right := q₁) l r, .prod (right := q₂) l' r' =>
    if hq : q₁ = q₂ then by
      subst hq
      exact match HTuple.decEq r r' with
        | isTrue hr => by
          subst hr
          exact match decSameExceptLeading l l' with
            | isTrue h => isTrue (.prod r h)
            | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    else isFalse (by intro h'; cases h'; exact hq rfl)
  | _, _, .unit, .unit => isFalse (by intro h; cases h)
  | _, _, .unit, .leaf _ => isFalse (by intro h; cases h)
  | _, _, .unit, .prod _ _ => isFalse (by intro h; cases h)
  | _, _, .leaf _, .unit => isFalse (by intro h; cases h)
  | _, _, .leaf _, .prod _ _ => isFalse (by intro h; cases h)
  | _, _, .prod _ _, .unit => isFalse (by intro h; cases h)
  | _, _, .prod _ _, .leaf _ => isFalse (by intro h; cases h)


/-- The profile has a leading axis, that is, its leftmost leaf is not `unit`. Only the shape of a
unit leading factor has no axis size to read. -/
def HasLeadingAxis : Rank → Prop
  | .unit => False
  | .leaf => True
  | .prod l _ => HasLeadingAxis l

end Shape

/-- An unbounded index of rank `p`: `h(i)` into a vector, `h(i, j)` into a matrix,
`h(h(i, j), h(k, l))` into a matrix of matrices. The bounds come from a range `0...shape` or from
`FinHTuple shape`. An `abbrev` of `HTuple Nat p`, so its operations apply, and Lean may print the
unfolded type. -/
abbrev Index (p : Rank) := HTuple Nat p

/-- Convert a shape to its recursively structured dense index type. -/
def indexTypeOfShape {r} (shape : Shape r) : Type :=
  match shape with
  | .unit => Unit
  | .leaf n => Fin n
  | .prod s s' => indexTypeOfShape s × indexTypeOfShape s'

/-- This class statically evaluates `indexTypeOfShape shape` and provides its result as
`I : outParam Type`: `Unit`, `Fin n` and products of those. `Tensor.reshape` uses it to find the
index type of the target shape. -/
class IndexTypeOfShape {r} (shape : Shape r) (I : outParam Type) where
  valid : indexTypeOfShape shape = I

instance : IndexTypeOfShape h() Unit where
  valid := rfl

instance : IndexTypeOfShape h(n) (Fin n) where
  valid := rfl

instance {I I'} [inst : IndexTypeOfShape s I] [inst' : IndexTypeOfShape s' I'] :
    IndexTypeOfShape (.prod s s') (I × I') where
  valid := by rw [indexTypeOfShape, inst.valid, inst'.valid]

end Tensor

open Tensor

/-- `I` is a tensor index type of rank `rank`, with the rank given as an input. Use it for lookups at
a known rank (e.g. `Tensor/View.lean`); `TensorIndexType` is the variant whose rank and shape
are `outParam`s inferred from `I`. -/
class TensorIndexTypeOfRank (I : Type u) (n : outParam Nat) (rank : Rank)
  (shape : outParam (Shape rank)) [IndexType I n] where

  card_eq_numel : n = shape.numel

  -- Tensor-shaped view of this flat index type.
  tensorEquiv : I ≃ FinHTuple shape

/-- `I` is a tensor index type whose rank and shape are `outParam`s, inferred from `I` (its canonical
rank). It extends `TensorIndexTypeOfRank`, which takes the rank as an input. -/
class TensorIndexType (I : Type u) (n : outParam Nat) (rank : outParam Rank)
  (shape : outParam (HTuple ℕ rank)) [IndexType I n]
    extends TensorIndexTypeOfRank I n rank shape

namespace TensorIndexType

open TensorIndexTypeOfRank

section API
variable {I : Type u} {n : Nat} {rank} {shape : HTuple ℕ rank}
    [IndexType I n] [TensorIndexType I n rank shape]

/-- Convert a flat index type to its tensor-shaped index. -/
def toFinHTuple (i : I) : FinHTuple shape := tensorEquiv i

/-- Convert a tensor-shaped index back to the flat index type. -/
def fromFinHTuple (idx : FinHTuple shape) : I := tensorEquiv.symm idx

@[simp]
theorem fromFinHTuple_toFinHTuple (i : I) :
    fromFinHTuple (toFinHTuple i) = i := by
  simp [fromFinHTuple, toFinHTuple]

@[simp]
theorem toFinHTuple_fromFinHTuple (idx : FinHTuple shape) :
    toFinHTuple (fromFinHTuple (I := I) idx) = idx := by
  simp [fromFinHTuple, toFinHTuple]

end API

/-- The flat position of `I` is the row-major offset of its tensor-shaped index. Every index type of
this file has it (`Unit`, `Fin n`, `FinHTuple shape` and their products); it is what makes a flat
storage of `I`-indexed values readable as the row-major storage of `shape`-indexed values (the
zero-copy conversions of `NumLean/SmallTensor/Convert.lean`). -/
class RowMajor (I : Type u) (n : outParam Nat) (rank : outParam Rank)
    (shape : outParam (HTuple ℕ rank)) [IndexType I n] [TensorIndexType I n rank shape] : Prop where
  toFin_eq_rowMajorIndex (i : I) :
    (toFin i).1 = (TensorIndexTypeOfRank.tensorEquiv (shape := shape) i).1.rowMajorIndex shape

end TensorIndexType

end NumLean
