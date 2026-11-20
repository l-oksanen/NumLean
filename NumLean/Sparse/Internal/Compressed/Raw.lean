module

public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.Compressed
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CscMatrix

/-!
# `CompressedPattern`, `CsrMatrix`, `CscMatrix`: raw access for foreign code

SuiteSparse's compressed formats are three arrays: the pointers (`int32_t` in `cs_di`, `int64_t` in
`cs_dl`), the indices (the same) and the values (`double`). This file is where the widths of the words
are named (the rest of the library speaks `Nat` entries). `pointersBuffer W` and `indicesBuffer W` hand
out the arrays as `Buffer UInt32` (`W := UInt32`) or `Buffer UInt64` (`W := UInt64`), with no
copy when the stored words have that width (`IndexArray.toBuffer`) and a converted copy
otherwise. The bounds that the words need (`nnz < IndexWord.bound W` and `nInner ≤ IndexWord.bound W`, that
is `2 ^ 31` resp. `2 ^ 63`) are
hypotheses: the entries of the pointers are at most `nnz` (`OffsetsValid`) and those of the indices are
below `nInner`, so the bytes are those of arrays of the signed type. The values are `A.values.data`
(`valuesData`: a `Buffer Float64` at `Float64`), in the layout of the entries.

The matrices have the arrays of SuiteSparse's compressed column format `cs`: `CscMatrix` directly, and
`CsrMatrix` as the `cs` of its transpose (the row pointers are the column pointers of the transpose).

`ofBuffers` wraps the arrays of foreign code of either width without a copy
(`IndexArray.ofBuffer`) and checks the invariant (`mk?`): a word that is not below the
number of inner indices, such as a negative `int32_t`, makes the result `none`.
-/

@[expose] public section

namespace NumLean

open IndexArray (IndexWord)

namespace CompressedPattern

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

theorem Lemmas.pointers_bounded (m : Nat) (h : p.nnz < m) : p.pointers.Bounded m := fun i =>
  Nat.lt_of_le_of_lt (IndexArray.Lemmas.OffsetsValid.le_nValues p.pointersValid i) h

theorem Lemmas.indices_bounded (m : Nat) (h : nInner ≤ m) : p.indices.Bounded m := IndexArray.Lemmas.Bounded.mono p.bounded h

variable {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]

/-- The pointers as words of `W` (`W := UInt32`: the `int32_t` of `cs_di`, `W := UInt64`: the `int64_t` of
`cs_dl`): the stored buffer if the pointers are stored in words of `W`, a copy otherwise. -/
def pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (h : p.nnz < IndexWord.bound W) : Buffer W :=
  p.pointers.toBuffer W (CompressedPattern.Lemmas.pointers_bounded p _ h)

/-- The indices as words of `W` (`int32_t` of `cs_di`, `int64_t` of `cs_dl`): the stored buffer if the
indices are stored in words of `W`, a copy otherwise. -/
def indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (h : nInner ≤ IndexWord.bound W) : Buffer W :=
  p.indices.toBuffer W (CompressedPattern.Lemmas.indices_bounded p _ h)

@[simp] theorem Lemmas.size_pointersBuffer (h : p.nnz < IndexWord.bound W) :
    (p.pointersBuffer W h).size = nOuter + 1 :=
  IndexArray.Lemmas.size_toBuffer _ _

@[simp] theorem Lemmas.size_indicesBuffer (h : nInner ≤ IndexWord.bound W) :
    (p.indicesBuffer W h).size = p.nnz :=
  IndexArray.Lemmas.size_toBuffer _ _

theorem Lemmas.get_pointersBuffer (h : p.nnz < IndexWord.bound W) (i : Fin (nOuter + 1)) :
    IndexWord.toNat ((p.pointersBuffer W h).get i (by rw [size_pointersBuffer]; exact i.2)) =
      p.pointers[i] :=
  IndexArray.Lemmas.get_toBuffer _ _ i

theorem Lemmas.get_indicesBuffer (h : nInner ≤ IndexWord.bound W) (k : Fin p.nnz) :
    IndexWord.toNat ((p.indicesBuffer W h).get k (by rw [size_indicesBuffer]; exact k.2)) =
      p.indices[k] :=
  IndexArray.Lemmas.get_toBuffer _ _ k

/-- The pattern of foreign arrays of words of `W`, wrapped without a copy, if they satisfy the invariant. -/
def ofBuffers {k : Nat} (pointers : Buffer W) (hp : pointers.size = nOuter + 1)
    (indices : Buffer W) (hi : indices.size = k) : Option (CompressedPattern nOuter nInner) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi)

end CompressedPattern

section Matrices

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CsrMatrix

/-- The row pointers (the column pointers of `cs_di`/`cs_dl` for the transpose) as words of `W`. -/
abbrev pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CsrMatrix X I J) (h : A.nnz < IndexWord.bound W) : Buffer W :=
  A.pattern.pointersBuffer W h

/-- The column indices (the row indices of `cs_di`/`cs_dl` for the transpose) as words of `W`. -/
abbrev indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CsrMatrix X I J) (h : nJ ≤ IndexWord.bound W) : Buffer W :=
  A.pattern.indicesBuffer W h

/-- The flat data of the values: `Buffer Float64` at `Float64`, `values[k]` at the position `k`. -/
abbrev valuesData (A : CsrMatrix X I J) : Ks := A.values.data

theorem Lemmas.size_valuesData (A : CsrMatrix X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

/-- The matrix of foreign arrays of words of `W` (row pointers, column indices) and values, wrapped without a copy
for the arrays of indices, if they satisfy the invariant. -/
def ofBuffers {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] {k : Nat}
    (pointers : Buffer W) (hp : pointers.size = nI + 1) (indices : Buffer W) (hi : indices.size = k)
    (values : Tensor X (Fin k)) : Option (CsrMatrix X I J) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi) values

end CsrMatrix

namespace CscMatrix

/-- The column pointers (`p` of `cs_di`/`cs_dl`) as words of `W`. -/
abbrev pointersBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CscMatrix X I J) (h : A.nnz < IndexWord.bound W) : Buffer W :=
  A.pattern.pointersBuffer W h

/-- The row indices (`i` of `cs_di`/`cs_dl`) as words of `W`. -/
abbrev indicesBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    (A : CscMatrix X I J) (h : nI ≤ IndexWord.bound W) : Buffer W :=
  A.pattern.indicesBuffer W h

/-- The flat data of the values: `Buffer Float64` at `Float64` (`x` of `cs_di`/`cs_dl`). -/
abbrev valuesData (A : CscMatrix X I J) : Ks := A.values.data

theorem Lemmas.size_valuesData (A : CscMatrix X I J) : ArrayType.size A.valuesData = A.nnz * nX :=
  A.values.size_data

/-- The matrix of foreign arrays of words of `W` (column pointers, row indices) and values, wrapped without a copy
for the arrays of indices, if they satisfy the invariant. -/
def ofBuffers {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] {k : Nat}
    (pointers : Buffer W) (hp : pointers.size = nJ + 1) (indices : Buffer W) (hi : indices.size = k)
    (values : Tensor X (Fin k)) : Option (CscMatrix X I J) :=
  mk? (IndexArray.ofBuffer pointers hp) (IndexArray.ofBuffer indices hi) values

end CscMatrix

end Matrices

end NumLean
