module

public import NumLean.Index.FinHTuple
public import NumLean.Index.IndexType
public import NumLean.Index.Range

/-!
# Tensor ranks, shapes, indices and the tensor index type classes

* `Tensor.Rank` (`= HTuple.Profile`), `Tensor.Shape p` (`= HTuple Nat p`), `Tensor.Index p`
  (`= HTuple Nat p`), with the leading axis of a shape: `Shape.leading`, `Shape.withLeading`,
  `Shape.SameExceptLeading` with its decision procedure `Shape.decSameExceptLeading`,
  `Shape.HasLeadingAxis`,
* `Tensor.indexTypeOfShape`, the dense index type `Unit`, `Fin n` or a product of those that a
  shape stands for,
* the classes `TensorIndexTypeOfRank` and `TensorIndexType` (an `IndexType I n` with a row-major
  equivalence to `FinHTuple shape`), the conversions `TensorIndexType.toFinHTuple` and
  `fromFinHTuple`, and the class `TensorIndexType.RowMajor`.

The instances are in `NumLean/Index/Instances/TensorIndexType.lean`: `TensorIndexTypeOfRank` for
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

/-- The rank structure of a tensor.

`Rank` describes how tensor indices are structured. For ordinary tensors, `.leaf` is used for a
single-axis index, while `.prod p q` combines two index structures, such as the row and column
coordinates of a matrix.

The notation `hp(...)` is syntax for building `HTuple.Profile` values: `•` means `.leaf`, commas
build nested `.prod` nodes, and parentheses keep explicit grouping.

Examples:
- `hp(•)` is `.leaf`, rank 1, used for vectors.
- `hp(•,•)` is `.prod .leaf .leaf`, rank 2, used for matrices.
- `hp(•,•,•,•)` is rank 4, used for ordinary four-axis tensors.
- `hp((•,•),(•,•))` is also rank 4, but grouped as a matrix of matrices.

This plays the role usually called tensor rank, dimension count, or axis structure in libraries
such as NumPy, PyTorch, or XLA, except NumLean keeps this structure at the type level.

**Note:** This is an abbreviation for `HTuple.Profile`. Because it is an abbreviation, it inherits
all `HTuple.Profile` notation and operations, such as `.prod` and `hp(...)`. Lean may display the
resulting type as `HTuple.Profile` instead of `Tensor.Rank`, but the two are definitionally the
same. -/
abbrev Rank := HTuple.Profile

/-- Shape of a tensor.

`Shape p` stores the axis sizes for a tensor whose index structure is `p`. For example,
`Shape hp(•)` is a one-dimensional length, while `Shape hp(•,•)` is a pair of sizes that can be
read as matrix rows and columns.

The notation `h(...)` builds an `HTuple` matching the profile: `h(n)` is a leaf value, commas build
products, and nested `h(...)` terms preserve grouping. Thus `Shape hp(•,•)` is a readable spelling
of `HTuple Nat (.prod .leaf .leaf)`.

Examples:
- `h(n) : Shape hp(•)` is the shape of a vector of length `n`.
- `h(m,n) : Shape hp(•,•)` is the shape of an `m × n` matrix.
- `h(b,c,y,x) : Shape hp(•,•,•,•)` is a common rank-4 tensor shape, such as
  batch/channel/height/width.
- `h(h(m,n), h(k,l)) : Shape hp((•,•),(•,•))` is a rank-4 shape grouped as a matrix whose rows
  and columns are themselves two-dimensional indices.

This is the NumLean analogue of a shape tuple in NumPy or PyTorch, such as `(m, n)`, except the
rank/profile `p` is tracked in the type.

**Note:** This is an abbreviation for `HTuple Nat p`. Because it is an abbreviation, it inherits
all `HTuple` operations, such as `shape.prod shape'`, `shape.numel`, and tuple notation like
`h(m,n)`. Lean may display the resulting type as `HTuple Nat p` instead of `Tensor.Shape p`, but
the two are definitionally the same. -/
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

/-- An unbounded tensor index with rank/profile `p`.

`Index p` is a tuple of natural coordinates matching the tensor rank/profile `p`. For a matrix
profile, this is the familiar `(i, j)` coordinate; for a vector profile, it is a single coordinate.

The notation is the same as for shapes: `h(i)` is a leaf coordinate, `h(i,j)` is a product of two
coordinates, and nested `h(...)` terms mirror nested `hp(...)` profiles. The difference is semantic:
`Shape` describes extents, while `Index` describes positions inside those extents.

Examples:
- `h(i) : Index hp(•)` is an index into a vector.
- `h(i,j) : Index hp(•,•)` is a row/column index into a matrix.
- `h(b,c,y,x) : Index hp(•,•,•,•)` is an index into a rank-4 tensor, such as
  batch/channel/height/width.
- `h(h(i,j), h(k,l)) : Index hp((•,•),(•,•))` is a rank-4 index grouped as an outer
  two-dimensional index and an inner two-dimensional index.

Bounds are supplied separately by membership in a range such as `0...shape`, or by using
`FinHTuple shape` when a statically bounded index is needed.

**Note:** This is an abbreviation for `HTuple Nat p`. Because it is an abbreviation, it inherits
all `HTuple` operations, such as `i.prod j`, `i.fst`, `i.snd`, and tuple notation like `h(i,j)`.
Lean may display the resulting type as `HTuple Nat p` instead of `Tensor.Index p`, but the two are
definitionally the same. -/
abbrev Index (p : Rank) := HTuple Nat p

/-- Convert a shape to its recursively structured dense index type. -/
def indexTypeOfShape {r} (shape : Shape r) : Type :=
  match shape with
  | .unit => Unit
  | .leaf n => Fin n
  | .prod s s' => indexTypeOfShape s × indexTypeOfShape s'

end Tensor

open Tensor

/-- `I` is a tensor index type of rank `rank`, with the rank given as an input. Use it for lookups at
a known rank (e.g. `Data/Tensor/View.lean`); `TensorIndexType` is the variant whose rank and shape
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
zero-copy conversions of `NumLean/Data/SmallTensor/Convert.lean`). -/
class RowMajor (I : Type u) (n : outParam Nat) (rank : outParam Rank)
    (shape : outParam (HTuple ℕ rank)) [IndexType I n] [TensorIndexType I n rank shape] : Prop where
  toFin_eq_rowMajorIndex (i : I) :
    (toFin i).1 = (TensorIndexTypeOfRank.tensorEquiv (shape := shape) i).1.rowMajorIndex shape

end TensorIndexType

end NumLean
