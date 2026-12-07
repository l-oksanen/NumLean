/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Internal.Triangular
public import NumLean.Index.UntypedIndex

/-!
# Triangular index types

Index types of packed storage: `R^[TriangularIndex n]` is an upper triangular `n × n` matrix stored in
`n * (n + 1) / 2` scalars.

* `TriangularIndex n k part order`: the entries `(i, j)` of an `n × n` matrix on one side of the
  diagonal. `part` is `.upper` (`i + k ≤ j`, the default) or `.lower` (`j + k ≤ i`); `k = 0` (the
  default) includes the diagonal, `k = 1` leaves it out, a larger `k` leaves out `k` diagonals.
  `order` is `.rowMajor` (the default) or `.colMajor`: the entries are numbered row by row or
  column by column.
* `UpperTriangularIndex n k`, `LowerTriangularIndex n k` and `StrictUpperTriangularIndex n`,
  `StrictLowerTriangularIndex n` name the row-major ones.
* `UpperHessenbergIndex n`: the entries `i ≤ j + 1` of an `(n + 1) × n` matrix, column by column: the
  matrix `H̄ₙ` of `n` Arnoldi steps, whose leading columns are the matrices of fewer steps.
* `TriangularIndex.size`, `UpperHessenbergIndex.size`: the numbers of entries; `transpose` swaps
  `i` and `j`, `upper` and `lower`, and the two orders, and keeps the numbering.

These are the shapes whose rows, or columns, are a *stair*: each is one entry longer or shorter than
the one before, so the place of an entry is one formula.
```
triangle                                Hessenberg
x x x x   rows:    4 3 2 1   a stair    x x x x   rows:    4 4 3 2 1   not a stair
. x x x   columns: 1 2 3 4   a stair    x x x x   columns: 2 3 4 5     a stair
. . x x                                 . x x x
. . . x                                 . . x x
                                        . . . x
```
A triangle is a stair by rows and by columns, so it has both orders; a Hessenberg matrix is one by
columns only. Every type here is a stair, so there is no side condition, and a compiled read `A[x]` is
that one formula in `USize`, with no branch and no check, also in generic code specialized at the
type (`Tests/IR/TriangularIR.lean`).

Instances: `Fintype`, `IndexType`, and `UntypedIndex` from raw pairs `(i, j) : Nat × Nat`, so `A[(i, j)]`
reads the entry `(i, j)`.

The lemmas (sizes, the coordinates of `transpose`) are in `NumLean/Index/TriangularLemmas.lean`; the
numberings of a stair, their inverses, their machine-word forms and the proofs in
`NumLean/Index/Internal/Triangular.lean`.
-/

@[expose] public section

namespace NumLean

namespace TriangularIndex

/-- The side of the diagonal. -/
inductive Part where
  /-- On and above the `k`-th diagonal: `i + k ≤ j`. -/
  | upper
  /-- On and below the `k`-th diagonal below the main one: `j + k ≤ i`. -/
  | lower
  deriving DecidableEq, Repr

/-- The order of the entries. -/
inductive Order where
  /-- Row by row. -/
  | rowMajor
  /-- Column by column. -/
  | colMajor
  deriving DecidableEq, Repr

/-- The entry `(i, j)` is in the triangle. -/
@[reducible] def Part.Holds : Part → Nat → Nat → Nat → Prop
  | .upper, k, i, j => i + k ≤ j
  | .lower, k, i, j => j + k ≤ i

instance (part : Part) (k i j : Nat) : Decidable (part.Holds k i j) := by
  cases part <;> unfold Part.Holds <;> infer_instance

/-- The other side of the diagonal. -/
def Part.flip : Part → Part
  | .upper => .lower
  | .lower => .upper

/-- The other order. -/
def Order.flip : Order → Order
  | .rowMajor => .colMajor
  | .colMajor => .rowMajor

end TriangularIndex

open TriangularIndex in
/-- The entries `(i, j)` of an `n × n` matrix on the side `part` of the diagonal, without the `k`
diagonals next to it, numbered in the order `order`. -/
@[ext]
structure TriangularIndex (n : Nat) (k : Nat := 0) (part : Part := .upper)
    (order : Order := .rowMajor) where
  /-- The row. -/
  i : Fin n
  /-- The column. -/
  j : Fin n
  /-- The entry is in the triangle. -/
  le : part.Holds k i j
  deriving DecidableEq

/-- The upper triangle `i + k ≤ j`, row by row. -/
abbrev UpperTriangularIndex (n : Nat) (k : Nat := 0) := TriangularIndex n k .upper .rowMajor

/-- The lower triangle `j + k ≤ i`, row by row. -/
abbrev LowerTriangularIndex (n : Nat) (k : Nat := 0) := TriangularIndex n k .lower .rowMajor

/-- The entries strictly above the diagonal, row by row. -/
abbrev StrictUpperTriangularIndex (n : Nat) := UpperTriangularIndex n 1

/-- The entries strictly below the diagonal, row by row. -/
abbrev StrictLowerTriangularIndex (n : Nat) := LowerTriangularIndex n 1

namespace TriangularIndex

open Internal.Triangular (shrinkFin shrinkLo shrinkHi shrink_le growFin growLo growHi grow_le)

/-- The number of entries, `(n - k) * (n - k + 1) / 2`, in every part and order. -/
def size (n : Nat) (k : Nat := 0) : Nat := Internal.Triangular.size n k

variable {n k : Nat} {part : Part} {order : Order}

/-- The flat index. An entry has a smaller and a larger coordinate (`i ≤ j` in the upper triangle,
`j ≤ i` in the lower one); the lines of the smaller one get shorter, those of the larger one longer. -/
@[inline] def toFin (x : TriangularIndex n k part order) : Fin (size n k) :=
  match part, order, x with
  | .upper, .rowMajor, x => shrinkFin x.i x.j x.le
  | .upper, .colMajor, x => growFin x.i x.j x.le
  | .lower, .rowMajor, x => growFin x.j x.i x.le
  | .lower, .colMajor, x => shrinkFin x.j x.i x.le

/-- The entry at a flat index (one `Nat.sqrt`). -/
@[inline] def fromFin (f : Fin (size n k)) : TriangularIndex n k part order :=
  match part, order with
  | .upper, .rowMajor => ⟨shrinkLo f, shrinkHi f, shrink_le f⟩
  | .upper, .colMajor => ⟨growLo f, growHi f, grow_le f⟩
  | .lower, .rowMajor => ⟨growHi f, growLo f, grow_le f⟩
  | .lower, .colMajor => ⟨shrinkHi f, shrinkLo f, shrink_le f⟩

theorem Lemmas.fromFin_toFin (x : TriangularIndex n k part order) : fromFin (toFin x) = x := by
  cases part <;> cases order <;> ext <;> simp [fromFin, toFin]

open NumLean.TriangularIndex.Lemmas

theorem Lemmas.toFin_fromFin (f : Fin (size n k)) :
    toFin (fromFin f : TriangularIndex n k part order) = f := by
  cases part <;> cases order
  · exact Internal.Triangular.shrinkFin_lo_hi f
  · exact Internal.Triangular.growFin_lo_hi f
  · exact Internal.Triangular.growFin_lo_hi f
  · exact Internal.Triangular.shrinkFin_lo_hi f

/-- The flat index in machine words: one formula for each part and order, with no branch. -/
@[inline] def toUSize (x : TriangularIndex n k part order) : USize :=
  match part, order with
  | .upper, .rowMajor => Internal.Triangular.shrinkUSize n k x.i x.j
  | .upper, .colMajor => Internal.Triangular.growUSize k x.i x.j
  | .lower, .rowMajor => Internal.Triangular.growUSize k x.j x.i
  | .lower, .colMajor => Internal.Triangular.shrinkUSize n k x.j x.i

theorem Lemmas.toUSize_eq (h : size n k < USize.size / 2) (x : TriangularIndex n k part order) :
    toUSize x = (toFin x).1.toUSize := by
  cases part <;> cases order
  · exact Internal.Triangular.shrinkUSize_eq x.le x.j.2 h
  · exact Internal.Triangular.growUSize_eq x.le x.j.2 h
  · exact Internal.Triangular.growUSize_eq x.le x.i.2 h
  · exact Internal.Triangular.shrinkUSize_eq x.le x.i.2 h

/-- The transpose: the entry `(j, i)` of the other triangle in the other order, at the same flat
index. -/
@[inline] def transpose (x : TriangularIndex n k part order) :
    TriangularIndex n k part.flip order.flip :=
  ⟨x.j, x.i, by cases part <;> exact x.le⟩

instance : Fintype (TriangularIndex n k part order) :=
  Fintype.ofEquiv _ ⟨fromFin, toFin, toFin_fromFin, fromFin_toFin⟩

@[inline] instance : IndexType (TriangularIndex n k part order) (size n k) where
  toFin := toFin
  fromFin := fromFin
  left_inv := fromFin_toFin
  right_inv := toFin_fromFin
  toUSize := toUSize
  toUSize_eq := toUSize_eq
  sizeUSize := Internal.Triangular.sizeUSize n k
  sizeUSize_eq := Internal.Triangular.sizeUSize_eq

/-- The raw pair `(i, j)` names the entry `(i, j)`. -/
@[inline] instance : UntypedIndex (TriangularIndex n k part order) (Nat × Nat)
    (fun ij => ij.1 < n ∧ ij.2 < n ∧ part.Holds k ij.1 ij.2) where
  ofRaw ij h := ⟨⟨ij.1, h.1⟩, ⟨ij.2, h.2.1⟩, h.2.2⟩
  ofRaw_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩ _ _ h
    simp only [TriangularIndex.mk.injEq, Fin.mk.injEq] at h
    simp [h]

end TriangularIndex

/-- The entries `i ≤ j + 1` of an `(n + 1) × n` matrix, column by column: column `j` holds its rows
`0 … j + 1`. -/
@[ext]
structure UpperHessenbergIndex (n : Nat) where
  /-- The row. -/
  i : Fin (n + 1)
  /-- The column. -/
  j : Fin n
  /-- The entry is on or above the first subdiagonal. -/
  le : i.1 ≤ j.1 + 1
  deriving DecidableEq

namespace UpperHessenbergIndex

open Internal.Triangular (hessFin hessRow hessCol hess_le)

/-- The number of entries, `n * (n + 3) / 2`. -/
def size (n : Nat) : Nat := Internal.Triangular.hessSize n

variable {n : Nat}

/-- The flat index: column `j` starts at `j * (j + 3) / 2`. -/
@[inline] def toFin (x : UpperHessenbergIndex n) : Fin (size n) := hessFin x.i x.j x.le

/-- The entry at a flat index (one `Nat.sqrt`). -/
@[inline] def fromFin (f : Fin (size n)) : UpperHessenbergIndex n :=
  ⟨hessRow f, hessCol f, hess_le f⟩

theorem Lemmas.fromFin_toFin (x : UpperHessenbergIndex n) : fromFin (toFin x) = x := by
  ext <;> simp [fromFin, toFin]

open NumLean.UpperHessenbergIndex.Lemmas

theorem Lemmas.toFin_fromFin (f : Fin (size n)) : toFin (fromFin f) = f :=
  Internal.Triangular.hessFin_row_col f

/-- The flat index in machine words: `j * (j + 3) / 2 + i`. -/
@[inline] def toUSize (x : UpperHessenbergIndex n) : USize := Internal.Triangular.hessUSize x.i x.j

instance : Fintype (UpperHessenbergIndex n) :=
  Fintype.ofEquiv _ ⟨fromFin, toFin, toFin_fromFin, fromFin_toFin⟩

@[inline] instance : IndexType (UpperHessenbergIndex n) (size n) where
  toFin := toFin
  fromFin := fromFin
  left_inv := fromFin_toFin
  right_inv := toFin_fromFin
  toUSize := toUSize
  toUSize_eq h x := Internal.Triangular.hessUSize_eq x.le x.j.2 h
  sizeUSize := Internal.Triangular.hessSizeUSize n
  sizeUSize_eq := Internal.Triangular.hessSizeUSize_eq

/-- The raw pair `(i, j)` names the entry `(i, j)`. -/
@[inline] instance : UntypedIndex (UpperHessenbergIndex n) (Nat × Nat)
    (fun ij => ij.1 < n + 1 ∧ ij.2 < n ∧ ij.1 ≤ ij.2 + 1) where
  ofRaw ij h := ⟨⟨ij.1, h.1⟩, ⟨ij.2, h.2.1⟩, h.2.2⟩
  ofRaw_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩ _ _ h
    simp only [UpperHessenbergIndex.mk.injEq, Fin.mk.injEq] at h
    simp [h]

end UpperHessenbergIndex

end NumLean
