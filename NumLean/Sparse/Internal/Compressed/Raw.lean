module

public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.Internal.Compressed.Pattern
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix

/-!
# `CompressedPattern`, `CsrMatrix`, `CscMatrix`: raw access for foreign code

SuiteSparse's compressed formats are three arrays: the pointers (`int32_t` in `cs_di`, `int64_t` in
`cs_dl`), the indices (the same) and the values (`double`). This file is where the widths of the words
are named (the rest of the library speaks `Nat` entries). `pointersBuffer32` and `indicesBuffer32` hand
out the arrays as `Buffer UInt32`, `pointersBuffer64` and `indicesBuffer64` as `Buffer UInt64`, with no
copy when the stored words have that width (`IndexArray.toBuffer32`/`toBuffer64`) and a converted copy
otherwise. The bounds that the words need (`nnz < 2 ^ 31` and `nInner ≤ 2 ^ 31`, resp. `2 ^ 63`) are
hypotheses: the entries of the pointers are at most `nnz` (`OffsetsValid`) and those of the indices are
below `nInner`, so the bytes are those of arrays of the signed type. The values are `A.values.data`
(`valuesData`: a `Buffer Float64` at `Float64`), in the layout of the entries.

The matrices have the arrays of SuiteSparse's compressed column format `cs`: `CscMatrix` directly, and
`CsrMatrix` as the `cs` of its transpose (the row pointers are the column pointers of the transpose).

`ofBuffers32` and `ofBuffers64` wrap the arrays of foreign code without a copy
(`IndexArray.ofBuffer32`/`ofBuffer64`) and check the invariant (`mk?`): a word that is not below the
number of inner indices, such as a negative `int32_t`, makes the result `none`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

theorem pointers_bounded (m : Nat) (h : p.nnz < m) : p.pointers.Bounded m := fun i =>
  Nat.lt_of_le_of_lt (p.pointersValid.le_nValues i) h

theorem indices_bounded (m : Nat) (h : nInner ≤ m) : p.indices.Bounded m := p.bounded.mono h

/-- The pointers as 32-bit words (`int32_t` of `cs_di`): the stored buffer if the pointers are stored in
32-bit words, a copy otherwise. -/
def pointersBuffer32 (h : p.nnz < 2 ^ 31) : Buffer UInt32 :=
  p.pointers.toBuffer32 (p.pointers_bounded _ h)

/-- The indices as 32-bit words (`int32_t` of `cs_di`): the stored buffer if the indices are stored in
32-bit words, a copy otherwise. -/
def indicesBuffer32 (h : nInner ≤ 2 ^ 31) : Buffer UInt32 :=
  p.indices.toBuffer32 (p.indices_bounded _ h)

/-- The pointers as 64-bit words (`int64_t` of `cs_dl`): the stored buffer if the pointers are stored in
64-bit words, a copy otherwise. -/
def pointersBuffer64 (h : p.nnz < 2 ^ 63) : Buffer UInt64 :=
  p.pointers.toBuffer64 (p.pointers_bounded _ h)

/-- The indices as 64-bit words (`int64_t` of `cs_dl`): the stored buffer if the indices are stored in
64-bit words, a copy otherwise. -/
def indicesBuffer64 (h : nInner ≤ 2 ^ 63) : Buffer UInt64 :=
  p.indices.toBuffer64 (p.indices_bounded _ h)

@[simp] theorem size_pointersBuffer32 (h : p.nnz < 2 ^ 31) :
    (p.pointersBuffer32 h).size = nOuter + 1 :=
  IndexArray.size_toBuffer32 _ _

@[simp] theorem size_indicesBuffer32 (h : nInner ≤ 2 ^ 31) : (p.indicesBuffer32 h).size = p.nnz :=
  IndexArray.size_toBuffer32 _ _

@[simp] theorem size_pointersBuffer64 (h : p.nnz < 2 ^ 63) :
    (p.pointersBuffer64 h).size = nOuter + 1 :=
  IndexArray.size_toBuffer64 _ _

@[simp] theorem size_indicesBuffer64 (h : nInner ≤ 2 ^ 63) : (p.indicesBuffer64 h).size = p.nnz :=
  IndexArray.size_toBuffer64 _ _

theorem get_pointersBuffer32 (h : p.nnz < 2 ^ 31) (i : Fin (nOuter + 1)) :
    ((p.pointersBuffer32 h).get i (by rw [size_pointersBuffer32]; exact i.2)).toNat = p.pointers[i] :=
  IndexArray.get_toBuffer32 _ _ i

theorem get_indicesBuffer32 (h : nInner ≤ 2 ^ 31) (k : Fin p.nnz) :
    ((p.indicesBuffer32 h).get k (by rw [size_indicesBuffer32]; exact k.2)).toNat = p.indices[k] :=
  IndexArray.get_toBuffer32 _ _ k

theorem get_pointersBuffer64 (h : p.nnz < 2 ^ 63) (i : Fin (nOuter + 1)) :
    ((p.pointersBuffer64 h).get i (by rw [size_pointersBuffer64]; exact i.2)).toNat = p.pointers[i] :=
  IndexArray.get_toBuffer64 _ _ i

theorem get_indicesBuffer64 (h : nInner ≤ 2 ^ 63) (k : Fin p.nnz) :
    ((p.indicesBuffer64 h).get k (by rw [size_indicesBuffer64]; exact k.2)).toNat = p.indices[k] :=
  IndexArray.get_toBuffer64 _ _ k

/-- The pattern of 32-bit foreign arrays, wrapped without a copy, if they satisfy the invariant. -/
def ofBuffers32 {k : Nat} (pointers : Buffer UInt32) (hp : pointers.size = nOuter + 1)
    (indices : Buffer UInt32) (hi : indices.size = k) : Option (CompressedPattern nOuter nInner) :=
  mk? (IndexArray.ofBuffer32 pointers hp) (IndexArray.ofBuffer32 indices hi)

/-- The pattern of 64-bit foreign arrays, wrapped without a copy, if they satisfy the invariant. -/
def ofBuffers64 {k : Nat} (pointers : Buffer UInt64) (hp : pointers.size = nOuter + 1)
    (indices : Buffer UInt64) (hi : indices.size = k) : Option (CompressedPattern nOuter nInner) :=
  mk? (IndexArray.ofBuffer64 pointers hp) (IndexArray.ofBuffer64 indices hi)

end CompressedPattern

section Matrices

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CsrMatrix

/-- The row pointers as 32-bit words (the column pointers of `cs_di` for the transpose). -/
abbrev pointersBuffer32 (A : CsrMatrix X I J) (h : A.nnz < 2 ^ 31) : Buffer UInt32 :=
  A.pattern.pointersBuffer32 h

/-- The column indices as 32-bit words (the row indices of `cs_di` for the transpose). -/
abbrev indicesBuffer32 (A : CsrMatrix X I J) (h : nJ ≤ 2 ^ 31) : Buffer UInt32 :=
  A.pattern.indicesBuffer32 h

/-- The row pointers as 64-bit words (the column pointers of `cs_dl` for the transpose). -/
abbrev pointersBuffer64 (A : CsrMatrix X I J) (h : A.nnz < 2 ^ 63) : Buffer UInt64 :=
  A.pattern.pointersBuffer64 h

/-- The column indices as 64-bit words (the row indices of `cs_dl` for the transpose). -/
abbrev indicesBuffer64 (A : CsrMatrix X I J) (h : nJ ≤ 2 ^ 63) : Buffer UInt64 :=
  A.pattern.indicesBuffer64 h

/-- The flat data of the values: `Buffer Float64` at `Float64`, `values[k]` at the position `k`. -/
abbrev valuesData (A : CsrMatrix X I J) : Ks := A.values.data

theorem size_valuesData (A : CsrMatrix X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

/-- The matrix of 32-bit foreign arrays (row pointers, column indices) and values, wrapped without a copy
for the arrays of indices, if they satisfy the invariant. -/
def ofBuffers32 {k : Nat} (pointers : Buffer UInt32) (hp : pointers.size = nI + 1)
    (indices : Buffer UInt32) (hi : indices.size = k) (values : Tensor X (Fin k)) :
    Option (CsrMatrix X I J) :=
  mk? (IndexArray.ofBuffer32 pointers hp) (IndexArray.ofBuffer32 indices hi) values

/-- The matrix of 64-bit foreign arrays (row pointers, column indices) and values, wrapped without a copy
for the arrays of indices, if they satisfy the invariant. -/
def ofBuffers64 {k : Nat} (pointers : Buffer UInt64) (hp : pointers.size = nI + 1)
    (indices : Buffer UInt64) (hi : indices.size = k) (values : Tensor X (Fin k)) :
    Option (CsrMatrix X I J) :=
  mk? (IndexArray.ofBuffer64 pointers hp) (IndexArray.ofBuffer64 indices hi) values

end CsrMatrix

namespace CscMatrix

/-- The column pointers as 32-bit words (`p` of `cs_di`). -/
abbrev pointersBuffer32 (A : CscMatrix X I J) (h : A.nnz < 2 ^ 31) : Buffer UInt32 :=
  A.pattern.pointersBuffer32 h

/-- The row indices as 32-bit words (`i` of `cs_di`). -/
abbrev indicesBuffer32 (A : CscMatrix X I J) (h : nI ≤ 2 ^ 31) : Buffer UInt32 :=
  A.pattern.indicesBuffer32 h

/-- The column pointers as 64-bit words (`p` of `cs_dl`). -/
abbrev pointersBuffer64 (A : CscMatrix X I J) (h : A.nnz < 2 ^ 63) : Buffer UInt64 :=
  A.pattern.pointersBuffer64 h

/-- The row indices as 64-bit words (`i` of `cs_dl`). -/
abbrev indicesBuffer64 (A : CscMatrix X I J) (h : nI ≤ 2 ^ 63) : Buffer UInt64 :=
  A.pattern.indicesBuffer64 h

/-- The flat data of the values: `Buffer Float64` at `Float64` (`x` of `cs_di`/`cs_dl`). -/
abbrev valuesData (A : CscMatrix X I J) : Ks := A.values.data

theorem size_valuesData (A : CscMatrix X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

/-- The matrix of 32-bit foreign arrays (column pointers, row indices) and values, wrapped without a copy
for the arrays of indices, if they satisfy the invariant. -/
def ofBuffers32 {k : Nat} (pointers : Buffer UInt32) (hp : pointers.size = nJ + 1)
    (indices : Buffer UInt32) (hi : indices.size = k) (values : Tensor X (Fin k)) :
    Option (CscMatrix X I J) :=
  mk? (IndexArray.ofBuffer32 pointers hp) (IndexArray.ofBuffer32 indices hi) values

/-- The matrix of 64-bit foreign arrays (column pointers, row indices) and values, wrapped without a copy
for the arrays of indices, if they satisfy the invariant. -/
def ofBuffers64 {k : Nat} (pointers : Buffer UInt64) (hp : pointers.size = nJ + 1)
    (indices : Buffer UInt64) (hi : indices.size = k) (values : Tensor X (Fin k)) :
    Option (CscMatrix X I J) :=
  mk? (IndexArray.ofBuffer64 pointers hp) (IndexArray.ofBuffer64 indices hi) values

end CscMatrix

end Matrices

end NumLean
