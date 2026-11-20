module

public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.Internal.Compressed.CompressByInner
public import NumLean.Sparse.CompressedLemmas

/-!
# CSR ↔ CSC: `transpose` and the conversions

* `CsrMatrix.transpose A : CscMatrix X J I` and `CscMatrix.transpose A : CsrMatrix X J I` are the same layout
  read the other way: the rows of a CSR matrix are the columns of its transpose, and no data moves
  (`Lemmas.getElem_transpose`, `Lemmas.transpose_transpose`, `Lemmas.getElem_toDense_transpose`).
* `CsrMatrix.toCsc` and `CscMatrix.toCsr` are the real conversions: the entries move into the layout of the
  other index (`CompressedLayout.compressByInner`, at run time a counting sort by the other index), and the dense
  matrix is kept exactly (`Lemmas.toDense_toCsc`, `Lemmas.toDense_toCsr`). `CscMatrix.ofDense x` is
  `(CsrMatrix.ofDense x).toCsc`.
* The COO tensor of a CSC matrix is the `CooTensor.transpose` of that of its transpose
  (`CscMatrix.Lemmas.toCoo_eq_transpose`), so `CscMatrix.Lemmas.toDense_toCoo` follows from the CSR statement.

The laws are in `Sparse/CsrCscConversionLemmas.lean`.
-/

@[expose] public section

namespace NumLean

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CsrMatrix

/-- The transpose of a CSR matrix: the CSC matrix of the same layout, no data moved. -/
def transpose (A : CsrMatrix X I J) : CscMatrix X J I := ⟨A.layout⟩

/-- The same matrix in CSC layout: the entries compressed by the column index. A real conversion that
moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other index);
`transpose` is the free reinterpretation (`Lemmas.toDense_toCsc`). -/
def toCsc [Zero X] (A : CsrMatrix X I J) : CscMatrix X I J := ⟨A.layout.compressByInner⟩

end CsrMatrix

namespace CscMatrix

/-- The transpose of a CSC matrix: the CSR matrix of the same layout, no data moved. -/
def transpose (A : CscMatrix X I J) : CsrMatrix X J I := ⟨A.layout⟩

/-- The same matrix in CSR layout: the entries compressed by the row index. A real conversion that
moves every entry (`CompressedLayout.compressByInner`; at run time a counting sort by the other index);
`transpose` is the free reinterpretation (`Lemmas.toDense_toCsr`). -/
def toCsr [Zero X] (A : CscMatrix X I J) : CsrMatrix X I J := ⟨A.layout.compressByInner⟩

/-- The CSC matrix of the entries of `x` that are not `0` (`!(x[i, j] == 0)`): `CsrMatrix.ofDense x`
converted to CSC. For `Float64` the entries `-0.0` are dropped and `NaN` is kept, as in
`SparseVector.ofDense` (`Lemmas.toDense_ofDense`). -/
def ofDense [Zero X] [BEq X] (x : Tensor X (I × J)) : CscMatrix X I J := (CsrMatrix.ofDense x).toCsc

end CscMatrix

end NumLean
